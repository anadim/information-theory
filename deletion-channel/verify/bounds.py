"""Replay integer reverse-window certificates. See PAPER.md for the proof."""

import argparse
from array import array
import ctypes
import hashlib
import json
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import ceil, comb, factorial, floor, gcd, isqrt, lcm, prod
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import zlib


HERE = Path(__file__).resolve().parent
INDEX = ("anchors.json", "paired.json", "extended.json", "wide.json", "first.json", "fitted.json")
T = 1 << 96
PLACES = 10**12
CHUNK = 1 << 24
GRID = sorted({F(i, 40) for i in range(2, 40)}
              | {F(557, 8192), F(67, 100), F(6, 7), F(8, 9), F(16, 17), F(32, 33),
                 F(64, 65), F(99, 100), F(118, 119), F(128, 129), F(454, 455)})


def require(test, reason):
    if not test:
        raise ValueError(reason)


def decimal(x):
    n = x * PLACES
    require(n >= 0 and n.denominator == 1, "not a nonnegative displayed value")
    return f"{int(n)//PLACES}.{int(n)%PLACES:012d}"


def log_unit(a, b):
    require(0 < b <= a <= 2*b, "log range")
    u, v = a-b, a+b
    u2, v2 = u*u, v*v
    lo = 0
    for j in range(1, 65, 2):
        lo += 2*T*u // (j*v)
        u *= u2
        v *= v2
    require(9*T < 4*65*3**65, "log tail")
    return lo, lo+33


L2, U2 = log_unit(2, 1)


@cache
def log_ratio(a, b):
    """Enclose T ln(a/b), for positive integers of either ordering."""
    require(min(a, b) > 0, "log argument")
    if a < b:
        lo, hi = log_ratio(b, a)
        return -hi, -lo
    e = a.bit_length()-b.bit_length()
    e -= a < b << e
    lo, hi = log_unit(a, b << e)
    return lo + e*L2, hi + e*U2


def loss_upper(unit, x):
    """Upper T ln(unit/x); share a coarse log across many nearby selectors."""
    shift = max(0, x.bit_length()-12)
    if not shift or unit % (1 << shift):
        return log_ratio(unit, x)[1]
    prefix = x >> shift
    base = prefix << shift
    hi = log_ratio(unit >> shift, prefix)[1]
    # Subtract only a lower partial sum for ln(x/base), whose terms are nonnegative.
    u, v = x-base, x+base
    u2, v2 = u*u, v*v
    for j in (1, 3, 5, 7):
        hi -= 2*T*u//(j*v)
        u *= u2
        v *= v2
    return hi


def parameters(spec):
    d = F(spec["d"])
    label = spec["label"]
    require(label.isascii() and label.isalnum() and 0 < d < 1, "anchor metadata")
    k, m = spec["k"], spec["depth"]
    require(type(k) is int and type(m) is int and 2 <= k <= 16 and 1 <= m <= 128,
            "unsupported window")
    size, unit, scale = 1 << (k-1), spec["unit"], spec["scale"]
    require(type(unit) is int and unit > 1 and type(scale) is int and scale > 0
            and T % scale == 0, "witness scales")
    q = spec["q"]
    widths = (size, 2*size) if "radius" in spec else (size,)
    require(len(q) in widths and all(type(x) is int and 0 < x < unit and x+y == unit
            for x, y in zip(q, reversed(q))), "predictor complements")
    if "energy" in spec:
        require(spec["tilt"] == 0 and len(spec["energy"]) == len(q)
                and all(type(x) is int for x in spec["energy"]), "signed energy")
    return label, m, size, unit, d


def read_rows(spec):
    label, m, size, unit, d = parameters(spec)
    exterior_price = spec.get("local", False)
    require(type(exterior_price) is bool and (not exterior_price or (spec["k"] >= 3 and d >= F(4, 5))),
            "local polynomial domain")
    leaves = {}
    parts = spec["parts"]
    require(type(parts) is int and 1 <= parts <= 1000, "invalid shard count")
    for part in range(parts):
        with (HERE / "rows" / f"{label}-{part:03d}.jsonl").open(encoding="ascii") as stream:
            for line in stream:
                n, x, h, r0, r1, *local = json.loads(line)
                require(type(n) is int and type(x) is int and 1 <= n <= m and 0 <= x < 1 << (n-1),
                        "raw prefix")
                word = f"{x:0{n}b}"
                require(word not in leaves and len(h) == 2*size and all(type(t) is int for t in h),
                        "duplicate leaf or potential shape")
                for row in (r0, r1):
                    require(len(row) == size and all(type(t) is int and 0 < t < unit for t in row),
                            "invalid selector")
                require(len(local) == (2 if exterior_price else 0) and
                        all(len(row) == size//2 and all(type(v) is int and v >= 0 for v in row)
                            for row in local), "exterior price shape")
                leaves[word] = (array("q", h), (array("I", r0), array("I", r1)),
                                tuple(array("I", row) for row in local))
    words = sorted(leaves)
    require(sum(1 << (m-len(w)) for w in words) == 1 << (m-1)
            and not any(y.startswith(x) for x, y in zip(words, words[1:])), "prefix partition")
    return leaves


def price_push(values, word, p, s, k):
    """Sum over subsequences shorter than k, collecting the first k keeps separately."""
    m = len(word)
    base = min(values)
    shifted = [x-base for x in values]
    # Each lane sums at most binom(m,j) terms for some j < k. No carries cross lanes.
    limit = max(shifted)*comb(m, min(k-1, m//2))
    width = max(1, (limit.bit_length()+7)//8)
    bits = 8*width
    partial = [int.from_bytes(b"".join(x.to_bytes(width, "little") for x in shifted), "little")]
    partial.extend([0]*(k-1))
    saturated = 0
    for i, bit in enumerate(word):
        if i >= k-1:
            lane = (partial[-1] >> bits) if bit == "1" else (partial[-1] & ((1 << bits)-1))
            saturated = (p+s)*saturated + p**(i+1-k)*lane
        for j in range(min(i+1, k-1), 0, -1):
            split = bits << (k-j)
            term = partial[j-1]
            partial[j] += (term >> split) if bit == "1" else (term & ((1 << split)-1))
    v = [saturated*s**k + base*(p+s)**m]
    for j in reversed(range(k)):
        v = [x for x in v for _ in range(2)]
        if j <= m:
            factor = p**(m-j)*s**j
            if j == 0:
                seq = shifted
            else:
                data = partial[j].to_bytes(len(v)*width, "little")
                seq = (int.from_bytes(data[i:i+width], "little") for i in range(0, len(data), width))
            v = [x+factor*y for x, y in zip(v, seq, strict=True)]
    return v


def exterior(row, radius=4, factor=1, first=None, denominator=1):
    """Price the first occurrence of each color in the register beyond the raw leaf."""
    width = len(row)//2
    values = [0]*(8*width)
    for i, code in enumerate(row):
        if not code:
            continue
        mult, t = divmod(code, 16)
        prefix = width+i % width
        for j, cost in enumerate((t*(t+1), -2*radius*t, 2*radius**2)):
            # 0^j 1 followed by the context, or the bit complement of that word.
            block = 4 >> j
            add = mult*cost*factor
            if first is not None and not j:
                add = -(-mult*factor*first[t]//denominator)
            for z in range(prefix*block, (prefix+1)*block):
                values[z if i < width else -1-z] += add
    return values


def packed_arrays(spec, count):
    """Three typed arrays, each split separately; no pickle or native struct layout."""
    checksum = hashlib.sha256()
    part = 0
    result = []
    layout = [("i", 4*count)]
    if "source" not in spec:
        layout.extend([("H", 2*count), ("I", 2*count if spec["radius"] else 0)])
    for code, size in layout:
        values = array(code)
        for offset in range(0, size, CHUNK):
            path = HERE / "rows" / f"{spec['label']}-{part:03d}.hex"
            part += 1
            text = path.read_bytes()
            require(0 < len(text) < 50_000_000 and text.endswith(b"\n")
                    and not text[:-1].translate(None, b"0123456789abcdef"), "shard encoding")
            block = zlib.decompressobj()
            length = min(CHUNK, size-offset)
            data = block.decompress(bytes.fromhex(text.decode("ascii")), length+1)
            require(len(data) == length and block.eof and not block.unused_data
                    and not block.unconsumed_tail, "shard length or trailing bytes")
            checksum.update(data)
            values.frombytes(data)
        if sys.byteorder != "little":
            values.byteswap()
        result.append(values)
    require(part == spec["parts"] and checksum.hexdigest() == spec["array_sha256"],
            "incomplete or changed integer arrays")
    return result


@cache
def anchors():
    return [spec for file in INDEX
            for spec in json.loads((HERE / file).read_text(encoding="ascii"))]


@cache
def chord_grid():
    grid = array("q")
    for i in range(65536, 131073):
        lo, hi = log_unit(i, 65536)
        require(lo >> 56 == hi >> 56, "indeterminate chord coefficient")
        grid.append(lo >> 56)
    return grid


def onset(spec):
    p = F(spec["d"])
    require("start" not in spec or ("source" in spec and "intermediate" in spec
            and spec["start"]["odds_inv"] == spec["intermediate"]["odds_inv"]), "pair price cutoff")
    if "intermediate" not in spec:
        return p
    h = F(spec["intermediate"]["odds_inv"])
    require(0 <= h <= 128, "first thinning cutoff")
    if "flag" in spec:
        ratio = F(spec["flag"].get("ratio", h))
        require(h <= ratio <= 128 and ratio > 0, "invalid first-mask odds")
        h = ratio
    return 1-(1-p)/(1+h)


def pascal_test(row, odds, early=False):
    a, b = odds.as_integer_ratio()
    n = len(row)-1
    v = [x*b**i*a**(n-i) for i, x in enumerate(row)]
    prefix = []
    for i in range(max(3*n, round(2*n*odds))):
        if early and i % 16 == 0 and min(v) >= 0:
            break
        prefix.append(v[0])
        v = [x+y for x, y in zip(v, v[1:]+[0])]
    return prefix+v


def joint_prefix(h, j, k, values):
    """Check the quadratic after dividing by the mass at the two initial counts."""
    require(len(values) == 6 and all(type(x) is int for x in (*values, j, k))
            and 0 <= j <= 64 and 0 <= k <= 64, "two-gap support")
    f, g, u, x, y, z = values
    a, b = h*(j+1), h*(k+1)
    p, q = F(x, a*(a+h)), F(z, b*(b+h))
    r, s, t = (F(g, a)-p)/2, (F(u, b)-q)/2, F(y, 2*a*b)
    det = f*(p*q-t*t)-r*(r*q-s*t)+s*(r*t-s*p)
    require(min(f, p, q, f*p-r*r, f*q-s*s, p*q-t*t, det) >= 0, "indefinite two-gap price")


@cache
def early_transform(n, h):
    """Coefficients for the short replacement Pascal columns; checked after rounding."""
    m, rem = divmod(64/h, 1)
    g = [F(0)]+[comb(m, j)+rem*comb(m, j-1) for j in range(1, n)]
    powers = [[F(1)]+[F(0)]*(n-1)]
    for _ in range(n-1):
        prev = powers[-1]
        powers.append([sum(prev[i-j]*g[j] for j in range(i+1)) for i in range(n)])
    return [[x*h**j/64**i for i, x in enumerate(row)] for j, row in enumerate(powers)]


def intermediate_prices(data, words, den, width=1, repair=None):
    """A price on the first thinning, in addition to the price on the final marks."""
    original = F(data["odds_inv"])
    h = original if repair is None else repair
    if repair is not None:
        require(original == 64 and h in (F(3, 7), F(13, 7)) and width == 1, "repair odds")
    tune = h == F(3, 7) and repair is not None
    require(data.get("unit", 1 << 46) == 1 << 46
            and set(data) <= {"reverse", "gaps", "odds_inv", "pascal", "c00", "c01", "unit"}
            and (h or not any(data.get(k) for k in ("gaps", "pascal", "c00", "c01"))),
            "unsupported intermediate price")
    flip = str.maketrans("01", "10")
    prices = {}

    def add(w, x, weight=100):
        require(w.startswith("0") and not set(w)-set("01") and type(x) is int, "prefix price")
        prices[w] = prices.get(w, 0)-(-weight*x//100)

    def gap(color, length):
        return color.translate(flip)*length+color

    for w, value in data["reverse"]:
        weight = (111, 132, 103)[(len(w) > 10)+(len(w) > 15)] if tune else 100
        add(w, value, weight)
        rev = w[::-1]
        add(rev if rev[0] == "0" else rev.translate(flip), -value, weight)
    scales = ((112, 135, 151, 146), (152, 175, 171, 172), (124, 155, 147, 147),
              (128, 130, 110, 127), (115, 149, 103, 142))
    a, divisor = h.as_integer_ratio()
    for v, u, j, x, y, z in data["gaps"]:
        require(v and all(type(t) is int for t in (j, x, y, z)) and 0 <= j <= 64 and z > 0,
                "shifted gap support")
        # The forward difference changes sign at the first integer with 2*z*n+b >= 0.
        quad, linear, const = divisor**2*z, a*divisor*(j+2), a*a*(j+1)*(j+2)*x
        if repair is not None:
            pivot = max(1, isqrt(const//quad))
            y = max(y, *(-((quad*i*(i-1)+const)//(linear*i)) for i in (pivot, pivot+1)))
        n = max(0, -(linear*y//(2*quad)))
        require(quad*n*(n-1)+linear*y*n+const >= 0, "negative shifted gap")
        weight = scales[min(4, j)][(4*x > z)+(x > z)+(x > 4*z)] if tune else 100
        for i, value in enumerate((x, y, z), j):
            add(v+gap(v[-1], i)+u, value, weight)
    for v, u, col in data.get("pascal", []):
        if tune:
            continue
        if repair is not None:
            require(len(col) == 5 and all(type(x) is int for x in col), "early column")
            col = [ceil(sum(c*x for c, x in zip(row, col, strict=True)))
                   for row in early_transform(len(col), h)]
        require(v and 1 <= len(col) <= 65 and all(type(x) is int for x in col)
                and min(pascal_test(col, F(h), True)) >= 0, "intermediate Pascal sign")
        for i, value in enumerate(col):
            add(v+gap(v[-1], i)+u, value)
    for tag, scales in (("c00", (76, 2, 72, 108)), ("c01", (67, 100, 110, 75))):
        for v, u, j, k, col in data.get(tag, []):
            joint_prefix(original, j, k, col)
            if repair is not None:
                col = col.copy()
                col[1] += ceil(col[3]*(1/h-1/original)/(j+2))
                col[2] += ceil(col[5]*(1/h-1/original)/(k+2))
            weight = scales[2*(j+k > 0)+(col[4] > 0)] if tune else 100
            require(v, "missing left anchor")
            c = v[-1] if tag == "c00" else v[-1].translate(flip)
            shifts = ((0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2))
            for (a, b), x in zip(shifts, col, strict=True):
                add(v+gap(v[-1], j+a)+gap(c, k+b)+u, x, weight)
    seen = set()
    costs = array("q")
    for w in words:
        for j in range(1 << width):
            text = f"{j:0{width}b}"+w
            if text[0] == "1":
                text = text.translate(flip)
            total = 0
            for length in range(1, len(text)+1):
                key = text[:length]
                if key in prices:
                    total += prices[key]
                    seen.add(key)
            rounded = den*total*4 if repair is not None else -(-width*den*total//64)
            require(abs(rounded) < 1 << (54 if repair is not None else 50), "intermediate price overflow")
            costs.append(rounded)
    require(seen == prices.keys(), "unresolved price on the action partition")
    print(f"  {len(seen)} intermediate prefixes; first inverse odds {h}", flush=True)
    return costs


def first_prices(spec, words, edges, text, native):
    """Price both first-mask alternatives on the same queue, omitting the tested site on a drop."""
    rule = spec["flag"]
    bits, unit = rule["bits"], rule["unit"]
    block = 2 if "source" in spec else 1
    p, den = F(spec["d"]).as_integer_ratio()
    h = F(rule.get("ratio", spec["intermediate"]["odds_inv"]))
    require(h > 0 and onset(spec) >= max(F(c)/(1+F(c)) for c in spec["odds"])
            and type(bits) is int and 1 <= bits <= min(8, spec["k"])
            and type(unit) is int and 0 < unit <= 1 << 24 and min(map(len, words)) >= block,
            "first-mask domain")
    size = 1 << bits
    offsets, tokens, logs = array("i", [0]), array("i"), array("q")
    ids = {}
    bets = rule.get("bets")
    if bets is None:
        stakes = rule["stakes"]
        require(stakes and all(type(end) is int and type(a) is int for end, a in stakes)
                and sorted({end for end, _ in stakes}) == [end for end, _ in stakes], "queue stakes")
    else:
        require(bits == 6 and min(map(len, words)) >= 4 and len(bets) == 9*7*4*size
                and all(type(x) is int and -unit < x < unit*h for x in bets), "fitted queue table")

    @cache
    def loss(num, dropped):
        ratio = 1-F(num, unit)/h if dropped else 1+F(num, unit)
        require(ratio > 0, "invalid first-mask probability")
        cost = log_ratio(ratio.denominator, ratio.numerator)[1]*(h if dropped else F(1))
        x = ceil(den*(1 << 40)*cost/T)
        require(abs(x) <= 1 << 46, "first-mask loss range")
        return x

    for i, w in enumerate(words):
        for action in range(1 << block):
            v = f"{action:0{block}b}"+w
            dest = i
            for j in reversed(range(block)):
                dest = edges[4*(2*dest+int(v[j] != v[j+1]))+2]
            m = len(words[dest])
            require(m <= len(v) and all((c == v[0]) == (b == "0")
                                        for c, b in zip(v, words[dest])), "pending prefix")
            for j in range(m, len(v)):
                count = (2*bits*v.count(v[j], 0, j)+j)//(2*j)
                if bets is None:
                    a = next((x for end, x in stakes if j < end), 0)
                    key = a, count
                elif j < 64:
                    bucket = sum(j >= end for end in (18, 21, 24, 28, 32, 36, 40, 50))
                    run = 0
                    while run < 4 and v[j-1-run] == v[j]:
                        run += 1
                    key = 4*(7*bucket+count)+(3 if run == 4 else min(2, run))
                else:
                    key = -1
                if key not in ids:
                    ids[key] = len(ids)
                    if bets is None:
                        row = [a*(bits-z.bit_count()-count) for z in range(size)]
                    elif key == -1:
                        row = [0]*size
                    else:
                        row = bets[key*size:(key+1)*size]
                    for dropped in (False, True):
                        logs.extend(loss(x, dropped) for x in row)
                tokens.append(2*ids[key]+int(v[j]))
            offsets.append(len(tokens))
    bills = array("q", [0])*((len(offsets)-1)*size)
    prepare = native.prepare
    prepare.argtypes = [ctypes.c_int]*2+[ctypes.c_void_p]*6
    prepare.restype = None
    prepare(len(words), block, *(a.buffer_info()[0] for a in (edges, text, offsets, tokens, logs, bills)))
    print(f"  {len(tokens)} prepared sites, {len(ids)} first-mask rows, {bits} unread bits", flush=True)

    def control(index):
        i, action = divmod(index, 1 << block)
        v = f"{action:0{block}b}"+words[i]
        lo, hi = offsets[index:index+2]
        exact = [0]*size
        for j, token in enumerate(tokens[lo:hi], len(v)-(hi-lo)):
            row, flip = divmod(token, 2)
            for drop in range(2):
                pos = (2*row+drop)*size
                values = logs[pos:pos+size]
                pushed = price_push(values[::-1] if flip else values, v[:j]+v[j+drop:], p, den-p, bits)
                exact = [x+y*den**drop for x, y in zip(exact, pushed, strict=True)]
        norm = den**len(v)
        require(all(0 <= x*norm-y <= 2*len(v)*(hi-lo)*norm for x, y in
                    zip(bills[index*size:(index+1)*size], exact, strict=True)), "first-mask push")

    return bills, control


def guarded(spec):
    """Upper-round each stochastic step and compare extremal edges to exact pushes."""
    label, depth, h, unit, d = parameters(spec)
    p, den = d.as_integer_ratio()
    s, n, r = den-p, 2*h, spec["radius"]
    paired = "source" in spec
    early = "reprice" in spec
    causal = "flag" in spec
    require(not (causal and early), "two first-stage mechanisms")
    parent = spec
    if paired or early:
        parent, = (s for s in anchors() if s["label"] == spec["reprice" if early else "source"])
        require("source" not in parent and parent["scale"] == 1 << 30
                and all(parent[k] == spec[k] for k in ("d", "depth", "k", "unit", "radius", "q")),
                "paired geometry")
    if early:
        require(not paired and parent["label"] == "v086" and d == F(6, 7)
                and spec["parts"] == 0 and "start" not in spec, "earlier raw bank")
    leaves, alphabet = parent["leaves"], parent["selectors"]
    require(den <= 40 and 8 <= n <= 8192 and type(r) is int and 0 <= r <= 9 and r*s <= p
            and 1 <= len(leaves) <= 120000 and 2*n*len(leaves) < 1 << 31
            and not {"pair", "sweep", "local"} & spec.keys(),
            "guarded geometry or exterior domain")
    require(unit == 1 << 23 and spec["scale"] == 1 << (32 if paired else 30) and spec["tilt"] == 0
            and all(abs(x) <= spec["scale"] for x in spec["energy"])
            and 0 < len(alphabet) <= 65536 and all(type(x) is int and 0 < x < unit for x in alphabet),
            "guarded energy or selector scale")
    require([array(c).itemsize for c in "BiHIq"] == [1, 4, 2, 4, 8], "integer layout")
    words = []
    for m, x in leaves:
        require(type(m) is int and type(x) is int and 1 <= m <= depth and 0 <= x < 1 << (m-1),
                "folded prefix")
        words.append(f"{x:0{m}b}")
    order = sorted(words)
    require(sum(1 << (depth-len(w)) for w in words) == 1 << (depth-1)
            and not any(y.startswith(x) for x, y in zip(order, order[1:])), "guarded partition")
    ids = {w: i for i, w in enumerate(words)}
    flip = str.maketrans("01", "10")
    edges, text = array("i"), array("B")
    for w in words:
        for b in "01":
            key = b+w if b == "0" else "0"+w.translate(flip)
            j = next((j for j in range(1, len(key)+1) if key[:j] in ids), None)
            require(j is not None, "guarded transition needs more letters")
            edges.extend((len(text), len(w), ids[key[:j]], len(key)-j))
        text.extend(map(int, w))

    tick = 1 << (48 if early else 40)
    factor = den*(tick//parent["scale"])

    def scaled(x):
        return -(-x*tick//T)

    def loss(x):
        return scaled(log_ratio(unit, x)[1])

    # Add one nat to the predictor and shift the signed bias for unsigned pushes.
    base = scaled(p*log_ratio(p, den)[1]+s*log_ratio(s, den)[1])-s*tick
    pred = array("q", (s*(tick+loss(x)-y*(tick//spec["scale"]))
                       for x, y in zip(spec["q"], spec["energy"], strict=True)))
    pred_stride = n//len(pred)
    keep = array("q", (s*loss(x) for x in alphabet))
    drop = array("q", (p*loss(unit-x) for x in alphabet))
    require(min(pred) >= 0 and max(pred)+max(keep)+max(drop) < 1 << (56 if early else 50),
            "guarded log range")
    potential, codes, local = packed_arrays(parent, len(words)*n)
    peaks = array("q", [0])*(2*len(words))
    if early:
        prices = intermediate_prices(parent["intermediate"], words, den,
                                     repair=F(spec["intermediate"]["odds_inv"]))
    else:
        prices = intermediate_prices(spec["intermediate"], words, den) if "intermediate" in spec else None
    start = intermediate_prices(spec["start"], words, den, 2) if "start" in spec else None
    delta = first = values = grid = residual = pairs = supplement = charges = None
    bits = spec["flag"]["bits"] if causal else 0
    require(type(bits) is int and 0 <= bits <= min(8, spec["k"]) and bool(bits) == causal,
            "first-mask bit width")
    stride = 0
    if r and (paired or onset(spec) > d):
        a, b = (onset(spec)/(1-onset(spec))).as_integer_ratio()
        require(r*b <= a <= 8192, "panel cutoff")
        first = array("q")
        for t in range(16):
            # Successive differences have sign t*a - r*b*m.
            last = (t*a)//(r*b)+1
            top = max(2*r*t*m*b*a-r*r*m*(m-1)*b*b for m in range(last+1))
            require(0 <= top <= a*a*t*(t+1), "lattice panel")
            first.append(top)
        first.append(a*a)
    if paired:
        width = spec.get("bias_depth", spec["k"])
        require(type(width) is int and 1 <= width <= spec["k"], "paired bias depth")
        stride = spec["k"]-width
        delta, = packed_arrays(spec, (len(words)*n) >> stride)
        if "displacement" in spec:
            ref, = (x for x in anchors() if x["label"] == spec["displacement"])
            require(causal and ref["source"] == parent["label"]
                    and ref.get("bias_depth", spec["k"]) == spec["k"], "full displacement")
            supplement, = packed_arrays(ref, len(words)*n)
        grid, values = chord_grid(), array("q", alphabet)
        residual = array("q", [0])*(len(peaks)*n)
        pairs = array("q", [0])*len(peaks)
    with tempfile.TemporaryDirectory() as tmp:
        lib = Path(tmp) / "guarded.so"
        subprocess.run(["g++", "-std=c++20", "-O3", "-march=native", "-fopenmp", "-shared",
                        "-fPIC", "-Wall", "-Wextra", "-Werror", f"-DWIDTH={n}", f"-DRADIUS={r}",
                        f"-DFACTOR={factor}",
                        *([f"-DFLAG_BITS={bits}"] if causal else []),
                        *(["-DFULL_PREDICTOR"] if pred_stride == 1 else []),
                        f"-DDROP={p}", f"-DTOTAL={den}", HERE / "guarded.cpp", "-o", lib], check=True)
        native = ctypes.CDLL(str(lib))
        scan = native.scan
        args = (edges, text, potential, codes, local, pred, keep, drop, prices, start, peaks,
                delta, first, values, grid, residual, pairs)
        if causal:
            charges, control = first_prices(spec, words, edges, text, native)
            args += (charges, supplement)
        scan.argtypes = [ctypes.c_int]*3+[ctypes.c_void_p]*len(args)
        scan.restype = ctypes.c_int
        require(scan(len(peaks), len(alphabet), stride, *(a.buffer_info()[0] if a else None for a in args)) == 0,
                "selector outside codebook")
        if early:
            balance = native.balance
            balance.argtypes = [ctypes.c_int, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p]
            balance.restype = None
            vector = array("q", [0])*len(words)
            balance(len(words), *(a.buffer_info()[0] for a in (edges, peaks, vector)))

    def bias(i):
        v = potential[i*n:i*n+n]
        if supplement is not None:
            v = [x+y for x, y in zip(v, supplement[i*n:i*n+n], strict=True)]
        if paired:
            return [x+delta[(i*n+j) >> stride] for j, x in enumerate(v)]
        return v

    def prepared(index, z):
        return charges[(index << bits)+(z >> (spec["k"]-bits))] if causal else 0

    scores = pairs if paired else peaks
    worst = max(scores)
    for edge in {0, 1, scores.index(worst)}:
        i, b = divmod(edge, 2)
        w = words[i]
        _, m, dest, e = edges[4*edge:4*edge+4]
        row = codes[edge*h:edge*h+h]
        g = [keep[row[z//2]]+pred[(n-1-z if b else z)//pred_stride]
             + (drop[row[z % h]] if z//h == b else 0) for z in range(n)]
        cost = price_push(g, w, p, s, spec["k"])
        v = bias(dest)
        future = price_push(v[::-1] if b else v, w[m-e:], p, s, spec["k"])
        panel = exterior(local[edge*h//2:(edge+1)*h//2], r, factor, first,
                         first[16] if first else 1) if r else [0]*n
        norm = den**m
        extra = prices[edge] if prices else 0
        if causal:
            for j in range(2 if paired else 1):
                control(4*i+2*j+b if paired else edge)
        exact = max(x+factor*den**(m-e)*y+norm*(z+extra-factor*old+(0 if paired else prepared(edge, l)))
                    for l, (x, y, z, old) in enumerate(zip(cost, future, panel, bias(i), strict=True)))
        require(0 <= peaks[edge]*norm-exact <= (m+e)*norm, "guarded push disagrees with exact row")
        if paired:
            left = codes[dest*n:dest*n+h]
            saving = []
            for z in range(n):
                l = alphabet[left[z//2 if not b else -1-z//2]]
                x = (unit-l)*alphabet[row[z//2]]
                y = l*(unit-alphabet[row[z % h]] if z//h == b else unit)
                hi = log_ratio((x+y)**2, 4*x*y)[1]
                saving.append(-(-p*s*tick*hi//(den*T)))
            credit = price_push(saving, w, p, s, spec["k"])
            checks = []
            for change in (0, 1):
                pos = (2*dest+change)*n
                v = residual[pos:pos+n]
                more = price_push(v[::-1] if b else v, w[m-e:], p, s, spec["k"])
                index = 4*i+2*(change ^ b)+b
                bonus = start[index] if start else 0
                checks.append(max(norm*(residual[edge*n+z]+bonus+prepared(index, z))+den**(m-e)*more[z]
                                  -(0 if change else credit[z]) for z in range(n)))
            require(0 <= pairs[edge]*norm-max(checks) <= (m+e+2048)*norm, "pair control")
    if early:
        worst = max(x+vector[edges[4*i+2]]-vector[i//2] for i, x in enumerate(peaks))
    span = 2 if paired else 1
    peak = -(-(worst+span*base)*T//(span*den*tick))
    require(peak > 0, "nonpositive raw peak")
    print(f"{label}: {4*span*n*len(words)} rows including complements; "
          f"peak <= {peak}/{T} nats per input", flush=True)
    return F(peak*den, s)


def bellman(spec):
    leaves = read_rows(spec)
    d = F(spec["d"])
    p, den = d.numerator, d.denominator
    s = den-p
    q, unit = spec["q"], spec["unit"]
    size, scale = len(q), T//spec["scale"]
    powers = [den**i for i in range(spec["depth"]+3)]
    base = p*log_ratio(p, den)[1] + s*log_ratio(s, den)[1]
    alphabet = set(q)
    for _, rows, _ in leaves.values():
        for row in rows:
            alphabet.update(row)
    loss = {x: loss_upper(unit, x) for x in alphabet | {unit-a for a in alphabet}}
    del alphabet
    tilt = spec["tilt"]
    require(type(tilt) is int and 0 <= tilt < 10**6, "mark tilt")
    pred = [[base+s*loss[x] for x in col] for col in (q, q[::-1])]
    for b in (0, 1):
        pred[b][b*(size-1)] -= s*(tilt*L2//10**6)
        if "energy" in spec:
            psi = spec["energy"][::1-2*b]
            pred[b] = [x-s*scale*y for x, y in zip(pred[b], psi, strict=True)]
    flip = str.maketrans("01", "10")

    def push(f, word):
        for c in word:
            start = size if c == "1" else 0
            v = [0]*(2*size)
            v[::2] = v[1::2] = f[start:start+size]
            if s == 1:
                f = [p*x+y for x, y in zip(f, v)]
            else:
                f = [p*x+s*y for x, y in zip(f, v)]
        return f

    peak = 0
    pair = spec.get("pair", False)
    require(type(pair) is bool, "pair flag")
    residual = {}
    controls = set()
    for w, (h, rows, local) in leaves.items():
        norm = powers[len(w)+1]
        current = [a*(norm*scale) for a in h]
        for b, row in enumerate(rows):
            raw = str(b)+w
            key = raw.translate(flip) if b else raw
            j = next((i for i in range(1, len(key)+1) if key[:i] in leaves), None)
            require(j is not None, "successor depends on unavailable text")
            h1 = leaves[key[:j]][0]
            future = push(h1[::-1] if b else h1, raw[j:])
            charged = [0]*(2*size)
            charged[::2] = charged[1::2] = [x+s*loss[r] for x, r in zip(pred[b], row)]
            # Mismatch forces a drop, so its coding loss is exactly zero.
            for z, r in enumerate(row, b*size):
                charged[z] += p*loss[unit-r]
            cost = price_push(charged, w, p, s, spec["k"])
            if (len(w), b) not in controls:
                require(cost == push(charged, w), "packed price control")
                controls.add((len(w), b))
            factor = powers[j]*scale
            values = (x+y*factor-z for x, y, z in zip(cost, future, current, strict=True))
            if local:
                weight = norm*scale
                values = (x+weight*y for x, y in zip(values, exterior(local[b]), strict=True))
            if pair:
                residual[w, b] = ([-(-x//norm) for x in values], key[:j], raw[j:])
            else:
                peak = max(peak, -(-max(values)//norm))
    if pair:
        for (w, b), (first, dest, exit_word) in residual.items():
            right = leaves[w][1][b]
            left = leaves[dest][1][0]
            if b:
                left = left[::-1]
            savings = []
            for z in range(2*size):
                l = left[z//2]
                x = (unit-l)*right[z//2]
                y = l*(unit-right[z % size] if z//size == b else unit)
                square = (x-y)**2
                u = T*square//(square+8*x*y)
                savings.append(2*u+2*u**3//(3*T*T))
            credit = [p*s*u//powers[len(w)+2] for u in price_push(savings, w, p, s, spec["k"])]
            for switch in (0, 1):
                second = residual[dest, switch][0]
                more = push(second[::-1] if b else second, exit_word)
                norm = powers[len(exit_word)]
                worst = max(x-(-y//norm)-(0 if switch else z)
                            for x, y, z in zip(first, more, credit, strict=True))
                peak = max(peak, -(-worst//2))
    require(peak > 0, "empty or vacuous maximum")
    print(f"{spec['label']}: {len(leaves)*8*size*(2 if pair else 1)} rows including complements; "
          f"peak <= {peak}/{T} nats per input", flush=True)
    return F(peak*den, s)


def exteriors(data):
    if "outside" in data:
        yield data["outside"]
    yield from data.get("additional", [])


def physical(data, cutoff):
    """Values up to the tail threshold, then every forward difference there."""
    base = F(data.get("base_odds", cutoff))
    require(0 < base <= cutoff, "price outside its certified domain")

    single, pair, alternating = data["prices"]
    k, scale = data["r"], data["unit"]
    require(type(k) is int and 0 <= k <= 8 and type(scale) is int and scale > 0, "price units")
    n = len(pair)
    require(1 <= len(single) <= 65 and n <= len(single) and len(alternating) == n
            and all(len(row) == n for grid in (pair, alternating) for row in grid), "gap support")
    columns = single+[col for grid in (pair, alternating) for row in grid for col in row]
    require(all(len(col) == 1 << k and all(type(x) is int for x in col) for col in columns),
            "price shape")
    total = 0
    for c in range(1 << k):
        v = pascal_test([col[c] for col in single], base)
        require(min(v) >= 0, "negative one-gap test")
        total += len(v)
        for grid in (pair, alternating):
            axis = [pascal_test([col[c] for col in row], base) for row in grid]
            for column in zip(*axis, strict=True):
                v = pascal_test(column, base)
                require(min(v) >= 0, "negative two-gap test")
                total += len(v)
    for left, right, columns in exteriors(data):
        require(type(left) is int and type(right) is int and 0 <= left <= 6 and 0 <= right <= 6
                and len(columns) == 1 << (left+right), "exterior contexts")
        for col in columns:
            require(1 <= len(col) == len(columns[0]) <= 65
                    and all(type(x) is int for x in col), "exterior column")
            v = pascal_test(col, cutoff, True)
            require(min(v) >= 0, "negative exterior price")
            total += len(v)
    for cuts, axis, col in data.get("slices", []):
        require(len(cuts) == 3 and all(type(x) is int and 1 <= x <= 64 for x in cuts)
                and type(axis) is int and 0 <= axis <= 2, "three-gap dimensions")
        dims = [c+1 for c in cuts]
        require(len(col) == dims[0]*dims[1]*dims[2] and all(type(x) is int for x in col),
                "three-gap entries")
        stride = 1
        for dim in dims[axis+1:]:
            stride *= dim
        block = stride*dims[axis]
        for start in range(0, len(col), block):
            for i in range(stride):
                v = pascal_test(col[start+i:start+block:stride], cutoff)
                require(min(v) >= 0, "negative three-gap slice")
                total += len(v)
    return total


def outside_charge(text, outside):
    left, right, columns = outside
    # Shorter offsets are needed to close the tree under prepending a letter.
    for pos in range(left+1):
        if pos >= len(text):
            return None
        color = text[pos]
        end = pos+1+len(columns[0])
        j = text.find(color, pos+1, end)
        if j < 0:
            if len(text) < end:
                return None
        elif len(text) <= j+right:
            return None
    if j < 0:
        return 0
    context = 0
    for c in text[:left]+text[j+1:j+1+right]:
        context = 2*context+int(c != color)
    return columns[context][j-left-1]


def charge(word, bit, data):
    """None means the visible future is still too short to decide the price."""
    if data is None:
        return 0
    single, pair, alternating = data["prices"]
    r = data["r"]
    extra = 0
    for exterior_data in exteriors(data):
        value = outside_charge(bit+word, exterior_data)
        if value is None:
            return None
        extra += value
    for cuts, _, col in data.get("slices", []):
        start = index = 0
        for color, cut in zip((bit, "1" if bit == "0" else "0", bit), cuts, strict=True):
            stop = start+cut+1
            pos = word.find(color, start, stop)
            if pos < 0:
                if len(word) < stop:
                    return None
                break
            index = index*(cut+1)+pos-start
            start = pos+1
        else:
            extra += col[index]

    def context(pos):
        value = 0
        for x in word[pos+1:pos+1+r]:
            value = 2*value+int(x != word[pos])
        return value

    j = word.find(bit, 0, len(single))
    if j < 0:
        return extra if len(word) >= len(single) else None
    if len(word) <= j+r:
        return None
    result = single[j][context(j)]+extra
    if j < len(pair):
        end = j+1+len(pair)
        for final in "01":
            i = word.find(final, j+1, end)
            if i < 0 and len(word) >= end:
                continue
            if i < 0 or len(word) <= i+r:
                return None
            grid = pair if final == bit else alternating
            result += grid[j][i-j-1][context(i)]
    return result


@cache
def exp_up(x):
    require(abs(x) <= F(1, 2), "price range")
    y = F(1)
    for i in range(24, 0, -1):
        y = 1+x*y/i
    return ceil(T*(y+F(2, 2**25*factorial(25))))


def pressure(spec, cutoff):
    data = None
    if cutoff:
        columns = json.loads((HERE / "gaps.json").read_text(encoding="ascii"))
        data = columns[spec["label"]][str(cutoff)]
    return mark_pressure(spec, cutoff, data)


def mark_pressure(spec, cutoff, data):
    """Build the complete two-color context tree and check every transition."""
    require(bool(cutoff) == (data is not None), "missing or extra price")
    tests = physical(data, cutoff) if data is not None else 0
    q, unit = spec["q"], spec["unit"]
    k = len(q).bit_length()-1
    require(1 << k == len(q), "mark predictor width")
    states = {}
    pending = [""]
    while pending:
        word = pending.pop()
        if len(word) < k or any(charge(word, b, data) is None for b in "01"):
            pending.extend((word+"1", word+"0"))
        else:
            states[word] = len(states)

    def prob(b, word):
        x = q[int(word, 2)]
        return x if b == "0" else unit-x

    def energy(b, word):
        i = int(word, 2)
        return spec["energy"][i if b == "0" else -1-i]

    rows = []
    for word in states:
        z = word[:k]
        entries = []
        for bit in "01":
            extended = bit+word
            dest = next((states[extended[:i]] for i in range(k, len(extended)+1)
                         if extended[:i] in states), None)
            require(dest is not None, "mark successor depends on unavailable text")
            root = isqrt(T*T*prob(bit, z)*prob(z[-1], extended[:k][::-1]))+1
            price = F(charge(word, bit, data), data["unit"] if data else 1)
            if "energy" in spec:
                price += F(energy(bit, z)+energy(z[-1], extended[:k][::-1]), 2*spec["scale"])
            if z == bit*k:
                price += F(spec["tilt"]*U2, T*10**6)
            entries.extend((-(-(root*exp_up(price))//(unit*T)), dest))
        rows.append(entries)
    print(f"  {tests} gap tests; {len(rows)} pressure states", flush=True)

    def image(v):
        return [a*v[i]+b*v[j] for a, i, b, j in rows]

    v = [T]*len(rows)
    for _ in range(240):
        w = image(v)
        norm = max(w)
        v = [x*T//norm for x in w]
    require(min(v) > 0, "nonpositive pressure vector")
    # The maximum row ratio is the certificate; iteration need not converge.
    lam = max(F(x, T*y) for x, y in zip(image(v), v, strict=True))
    return log_ratio(lam.numerator, lam.denominator)[1]


def sweep_input(spec):
    """Prepare the integer-only, single-width balanced recurrence."""
    d = F(spec["d"])
    p, den = d.as_integer_ratio()
    s = den-p
    rate = 100*d
    require(rate in (40, 45, 55, 60), "unsupported middle anchor")
    recipe = spec["sweep"]
    k, r = (10, 7) if rate == 60 else (11, 6)
    t, g, bal = 1 << 23, 1 << 14, 480
    require((spec["k"], recipe["r"], spec["unit"], recipe["bal"]) == (k+1, r, g, bal)
            and spec["tilt"] == 0 and not {"local", "pair", "energy"} & spec.keys(),
            "middle geometry or units")
    q, prior, caps = spec["q"], recipe["prior"], recipe["caps"]
    require(len(q) == len(prior) == 1 << k and
            all(type(x) is int and x >= g//16 and x+y == g for x, y in zip(q, reversed(q)))
            and all(type(x) is int and x > 0 for x in prior), "middle predictor or prior")
    require(1 <= len(caps) <= 16 and all(type(x) is int and 2 <= x <= 50 for x in caps)
            and caps == sorted(caps, reverse=True), "switch caps")
    require(den*(sum(prior)+caps[0]*len(prior)+1) < 2**32 and 18*den*t+den < 2**32
            and 200*t < 2**31, "integer range")
    active = [1]
    leaves = volume = 0
    for length in range(1, caps[0]+1):
        nxt = [0]*(length+1)
        for switches, count in enumerate(active):
            if length >= caps[min(switches, len(caps)-1)]:
                leaves += count
                volume += count << (caps[0]-length)
            else:
                nxt[switches] += count
                nxt[switches+1] += count
        active = nxt
    steps, target = recipe["steps"], recipe["maximum"]
    require(not any(active) and volume == 1 << (caps[0]-1) and 0 < leaves < 8000000
            and type(steps) is int and 0 < steps <= 3000 and type(target) is int
            and 0 < target < t, "middle partition or target")

    costs = [0]
    for x in range(1, g+1):
        if x & (x-1):
            costs.append(ceil(F(t*log_ratio(g, x)[1], L2)))
        else:
            costs.append(t*(15-x.bit_length()))
    ent = -(t*(p*log_ratio(den, p)[0]+s*log_ratio(den, s)[0])//(den*U2))
    root = T//2
    for _ in range(10):
        root = isqrt(root*T-1)+1
    x, soft = T, [ceil(F(t, bal))]
    for _ in range(22 << 10):
        x = -(-x*root//T)
        soft.append(ceil(F(t*log_ratio(T+x, T)[1], bal*L2)))
    require(soft == sorted(soft, reverse=True) and soft[-1] >= 0 and max(costs) == 14*t
            and max(costs[x] for x in q) <= 4*t and -t <= ent <= 0,
            "middle lookup tables")
    lines = [[int(rate), leaves, steps, target, len(caps), *caps], prior, costs,
             [costs[x] for x in q], [ent, *soft]]
    return "".join(" ".join(map(str, row))+"\n" for row in lines)


def certify(spec, executable=None):
    anchor = F(spec["d"])
    start_at = onset(spec)
    require("intermediate" not in spec or "radius" in spec and "sweep" not in spec,
            "intermediate price requires a packed bank")
    require(spec["odds"] and len(set(spec["odds"])) == len(spec["odds"]), "missing or repeated cutoff")
    if "sweep" in spec:
        require(executable is not None, "missing CPU replay")
        subprocess.run([executable], input=sweep_input(spec), text=True, check=True)
        peak = F(spec["sweep"]["maximum"], 1 << 23)/(1-anchor)
    elif "radius" in spec:
        peak = guarded(spec)
    else:
        peak = bellman(spec)
    for label, target in zip(spec["odds"], spec["ceilings"], strict=True):
        odds = F(label)
        require(odds >= 0, "negative inverse odds")
        start = max(start_at, odds/(1+odds))
        charge = pressure(spec, odds)
        if "sweep" in spec:
            alpha = 1-F(1, spec["sweep"]["bal"])
            value = peak+alpha*F(charge, U2 if charge < 0 else L2)
        else:
            value = (peak+charge)/L2
        require(0 < value <= 1, "normalized endpoint")
        upper = F(ceil(value*PLACES), PLACES)
        require(decimal(upper) == target, f"incorrect coefficient: computed {decimal(upper)}, index {target}")
        print(f"  d >= {start} (cutoff {odds}): <= {decimal(upper)} bits per survivor", flush=True)
        yield start, upper


# Each entry lists the starts of adjacent root pairs. Except at the
# first depth, the opening for the negative part also has a root at 1.
DEPTHS = (7, 8, 10, 12, 13, 14)
OPENINGS = {
    "o050": ((1, 3, 5, 7, 9, 11), (2, 4, 6, 8, 10), (2, 4, 6, 8), (2, 4, 6), (2, 4), (2, 4)),
    "o100": ((1, 3, 5, 7, 9, 12), (2, 4, 6, 8, 11), (2, 4, 6, 9), (2, 4, 7), (2, 5), (2, 5)),
    "o125": ((1, 3, 5, 7, 10, 13), (2, 4, 6, 9, 12), (2, 4, 7, 10), (2, 5, 8), (2, 6), (3, 6)),
    "o150": ((1, 3, 5, 7, 10, 14), (2, 4, 6, 9, 13), (2, 4, 7, 11), (2, 5, 9), (3, 7), (3, 7)),
    "o175": ((1, 3, 5, 7, 10, 15), (2, 4, 6, 9, 14), (2, 4, 7, 12), (2, 5, 10), (3, 7), (3, 8)),
}
LONG_POINTS = {"n050": F(1, 20), "n557": F(557, 8192), "n075": F(3, 40), "n100": F(1, 10),
               "n125": F(1, 8), "n150": F(3, 20), "n175": F(7, 40)}


def two_paths(k, stop):
    words = {(0,)*k}
    for j in range(1, stop):
        for i in range(1, min(j+1, k)):
            lead = [x for x in range(k) if x != j]
            lag = [x for x in range(1, k) if x != i]
            w = [0]*k
            w[i] = 1
            for x, y in zip(lead, lag):
                require(x < y, "path order")
                w[y] = w[x]
            words.add(tuple(w))
    return words


@cache
def masks(k, refine):
    """Subsequence tries, sharing identical rooted subtrees across raw words."""
    nodes, roots = {}, []

    def visit(y):
        a, b = dropped.get(y, 0), kept.get(y, 0)
        children = []
        for z in (2*y, 2*y+1):
            if z in dropped or z in kept:
                require(a*kept.get(z, 0) >= b*dropped.get(z, 0), "prefix keep fraction")
                children.append(visit(z))
        key = k+1-y.bit_length(), a, b, tuple(sorted(children))
        return nodes.setdefault(key, len(nodes))

    def suffix(depth, hist, prefix):
        nonlocal dropped, kept
        if refine and depth == 12 and prefix not in active:
            roots.extend([None]*8)
            return
        if depth == k-1:
            dropped = hist
            # A high sentinel retains the length when prepending the first zero.
            kept = {y+(1 << (y.bit_length()-1)): v for y, v in hist.items()}
            require(sum(hist.values()) == 1 << (k-1), "mask count")
            roots.append(visit(1))
            return
        for c in (0, 1):
            more = hist.copy()
            for y, v in hist.items():
                more[2*y+c] = more.get(2*y+c, 0)+v
            suffix(depth+1, more, 2*prefix+c)

    dropped, kept = {}, {}
    if refine:
        require(k == 16, "sparse refinement depth")
        active = {sum(x << i for i, x in enumerate(reversed(w))) for w in two_paths(13, 14)}-{0}
    suffix(0, {1: 1}, 0)
    require(len(roots) == 1 << (k-1), "mask coverage")
    return tuple(nodes), roots


def mask_bill(k, a, b, reference=None, refine=False):
    """Fit at fixed odds; evaluate the same rounded losses at a/b, possibly formal."""
    nodes, roots = masks(k, refine)
    weight = [a**j*b**(k-j) for j in range(k+1)]
    c, d = reference.as_integer_ratio() if reference is not None else (a, b)
    fit = [c**j*d**(k-j) for j in range(k+1)]
    fits = []
    for j, drop, keep, children in nodes:
        x, y = drop*fit[j], keep*fit[j]
        dx, dy = drop*weight[j], keep*weight[j]
        rim = list(children)
        while rim:
            top = rim[0]
            for child in rim[1:]:
                if fits[child][1]*fits[top][0] > fits[top][1]*fits[child][0]:
                    top = child
            u, v, tail, _, du, dv = fits[top]
            if v*x <= u*y:
                break
            rim.remove(top)
            rim.extend(tail)
            x, y = x+u, y+v
            dx, dy = dx+du, dy+dv
        require(all(fits[i][1]*x <= fits[i][0]*y for i in rim), "nonmonotone mask code")
        cost = sum(fits[i][3] for i in rim)
        if x and y:
            g = gcd(x, y)
            l0, l1 = log_ratio((x+y)//g, x//g)[1], log_ratio((x+y)//g, y//g)[1]
            require(max(l0, l1) < 1024*T, "mask loss range")
            cost += dx*l0+dy*l1
        fits.append((x, y, rim, cost, dx, dy))
    return [fits[i][3] if i is not None else None for i in roots]


def omissions(f, width):
    """Sum over one omitted interior bit; the initial zero is implicit."""
    out = [0]*(2*len(f))
    for i in range(1, width-1):
        step = 1 << i
        for z in range(0, len(f), step):
            lo, hi = 2*z, 2*(z+step)
            out[lo:hi] = [x+y for x, y in zip(out[lo:hi], f[z:z+step]*2, strict=True)]
    return out


def opened_bill(panels, a, b, depths=DEPTHS, reference=None, repair=None, constant=None):
    roots = [tuple(z for h in starts for z in (h, h+1)) for starts in panels]
    require(roots[0] and all(type(z) is int and z >= 1 for r in roots for z in r), "lattice roots")
    n = max(k+len(r)+int(k != depths[0]) for k, r in zip(depths, roots, strict=True))
    mult = lcm(*(prod(r) for r in roots))
    if reference is not None:
        require(0 < reference <= F(1, 3) and n <= 18 and mult < 2**56
                and 0 <= a-POLY <= 47 and 1 <= b <= 144 << 8
                and all(len(r) <= 12 and max(r, default=0) <= 24 for r in roots), "polynomial range")
    rows = [[0]*(1 << i) for i in range(n)]

    def add(k, f, r):
        if not any(f):
            return
        v = [prod(h-i for h in r) for i in range(len(r)+1)]
        for j in range(len(r)+1):
            if j:
                f = omissions(f, k+j)
            # Repeated omissions count each subset j! times.
            require(v[0] % factorial(j) == 0, "opening normalization")
            scale = (v[0]//factorial(j))*(mult//prod(r))*a**j*b**(n-k-j)
            dst = rows[k+j-1]
            rows[k+j-1] = [x+scale*y for x, y in zip(dst, f, strict=True)]
            v = [y-x for x, y in zip(v, v[1:])]

    last, previous = 0, []
    for k, r in zip(depths, roots, strict=True):
        require(last < k, "opening order")
        bill = mask_bill(k, a, b, reference, constant is not None and k == 16)
        if constant is not None and not last:
            require(depths == (13, 16), "constant run replacement")
            bill[0] = constant
        if last:
            factor = (a+b)**(k-last)
            # An omitted refinement retains the shorter bound on the entire cylinder.
            diff = [x-factor*previous[i >> (k-last)] if x is not None else 0 for i, x in enumerate(bill)]
            pos = [max(0, x if repair is None else repair(x, k)) if x else 0 for x in diff]
            add(k, [x-y for x, y in zip(diff, pos, strict=True)], (1,)+r)
            add(k, pos, r)
        else:
            add(k, bill, r)
        last, previous = k, bill
    for i in range(1, n):
        rows[i] = [x+rows[i-1][j//2] for j, x in enumerate(rows[i])]
    return rows[-1], mult*b**n


def shift_weight(x):
    require(abs(x) <= 8*T, "shift exponent")
    y = T
    if x >= 0:
        u = (x+15)//16
        for j in range(24, 0, -1):
            y = T-(-u*y//(j*T))
        y += 1
        for _ in range(4):
            y = -(-y*y//T)
        return y
    u = -x//16
    for j in range(24, 0, -1):
        y = T+u*y//(j*T)
    for _ in range(4):
        y = y*y//T
    return -(-T*T//y)


def small(label):
    if label in LONG_POINTS:
        d, span = LONG_POINTS[label], 20
        roots = OPENINGS.get("o"+label[1:], OPENINGS["o100"])
        panels, depths = roots[:4]+roots[3:], DEPTHS+(15,)
    else:
        d, span = F(int(label[1:]), 1000), 19
        panels, depths = OPENINGS[label], DEPTHS
    s = 1-d
    a, b = (d/s).as_integer_ratio()
    row, den = opened_bill(panels, a, b, depths)
    size = len(row)
    require(size == 1 << (span-1) and 2*T < 2**25*factorial(25), "shift extent or exponential tail")
    weights = []
    for i, x in enumerate(row):
        rev = int(f"{i:0{span}b}"[::-1], 2)
        other = row[rev if rev < size else 2*size-1-rev]
        weights.append(shift_weight(-(-(x+other)//(2*den))))
    half = size//2
    dest = list(range(half))+list(reversed(range(half)))
    edges = list(zip(weights[::2], dest[::2], weights[1::2], dest[1::2], strict=True))
    v = [T]*half
    for _ in range(96):
        w = [x*v[i]+y*v[j] for x, i, y, j in edges]
        scale = max(w)
        v = [x*T//scale for x in w]
    require(min(v) > 0, "shift vector")
    lam = max(-(-(x*v[i]+y*v[j])//z) for (x, i, y, j), z in zip(edges, v, strict=True))
    value = (s*log_ratio(lam, T)[1]+d*log_ratio(*d.as_integer_ratio())[1]
             +s*log_ratio(*s.as_integer_ratio())[1])/L2
    require(0 < value < s, "shift bound")
    raw = F(ceil(value*PLACES), PLACES)
    print(f"{label}: {len(edges)} shift states; ratio <= {lam}/{T}; "
          f"C({d}) <= {decimal(raw)} bits per input", flush=True)
    return d, raw/s


POLY_BITS = 640
POLY = 1 << POLY_BITS
LOW_C, HIGH_C, LAST_C = F("1.741640"), F("1.779"), F("1.764999")
LINEAR = F("1.154163765109574")
HIGH_ROOTS = (
    ((1, 3, 5, 7, 9, 12), (2, 4, 6, 9), (2, 4, 7), (2, 5), (2, 5)),
    ((1, 3, 5, 7, 9, 13), (2, 4, 6, 9), (2, 4, 7), (2, 5), (2, 6)),
    ((1, 3, 5, 7, 11), (2, 4, 6, 10), (2, 4, 8), (2, 6)),
    ((1, 3, 5, 7, 11), (2, 4, 7, 10), (2, 5, 8), (3, 6)),
    ((1, 3, 5, 8, 11), (2, 4, 7, 10), (2, 5, 8), (3, 6)),
    ((1, 3, 5, 8, 11), (2, 4, 7, 11), (2, 5, 9), (3, 7)),
    ((1, 3, 5, 8, 12), (2, 4, 7, 11), (2, 5, 9), (3, 7)),
    ((1, 3, 5, 8, 12), (2, 4, 7, 11), (2, 5, 9), (3, 7)),
    ((1, 3, 5, 8, 12), (2, 4, 7, 11), (2, 5, 9), (3, 7)),
    ((1, 3, 5, 8, 12), (2, 4, 7, 12), (2, 5, 10), (3, 8)),
    ((1, 3, 5, 7, 10, 15), (2, 4, 6, 9, 14), (2, 4, 7, 12), (2, 4, 7, 12), (2, 5, 10), (2, 5, 10), (3, 8)),
    ((1, 3, 5, 7, 11, 15), (2, 4, 6, 10, 14), (2, 4, 7, 12), (2, 4, 8, 12), (2, 5, 10), (2, 6, 10), (3, 8)),
    ((1, 3, 5, 8, 11, 15), (2, 4, 7, 10, 14), (2, 4, 7, 12), (2, 5, 8, 12), (2, 5, 10), (3, 6, 10), (3, 6, 11)),
    ((1, 3, 5, 8, 11, 16), (2, 4, 7, 10, 15), (2, 4, 8, 12), (2, 5, 8, 13), (2, 6, 10), (3, 6, 11), (4, 8)),
    ((1, 3, 5, 8, 11, 16), (2, 4, 7, 10, 15), (2, 5, 8, 13), (2, 5, 8, 13), (3, 6, 11), (3, 6, 11), (4, 9)),
    ((1, 3, 5, 8, 11, 16), (2, 4, 7, 10, 15), (2, 5, 8, 13), (2, 5, 8, 13), (3, 6, 11), (3, 6, 11), (4, 9)),
)


@cache
def xlog(i):
    if i == 0:
        return 0, 0
    lo, hi = log_ratio(i, 1)
    return i*lo, i*hi


def linear_term():
    lo = sum(xlog(i)[0] >> (i+1) for i in range(1, 112))
    hi = sum(-(-xlog(i)[1] >> (i+1)) for i in range(1, 112))
    hi += -(-T*(112**2+224+3) >> 112)
    require(F(".893")*T < lo < hi < F(".893142")*T
            and LINEAR < 1+F(T-hi, U2) < 1+F(T-lo, L2) < LINEAR+F(1, 10**15),
            "linear coefficient")
    return lo


def coefficients(x, degree):
    result = []
    for _ in range(degree+1):
        centered = x+POLY//2
        x, digit = centered >> POLY_BITS, centered & (POLY-1)
        result.append(digit-POLY//2)
    require(x == 0, "polynomial degree")
    return result


def shift_test(exponents, tail=()):
    n = len(exponents)//2
    span = n.bit_length()+1
    require(n == 1 << (span-2) and len(exponents) == 2*n, "shift size")
    dest = list(range(n))+list(reversed(range(n)))
    if tail:
        for i in range(2*n):
            x = i if i % 2 == 0 else (1 << span)-1-i
            age = (x & -x).bit_length()-1 if x else span
            exponents[i] += tail[age]
        dest[0] = n
        for age in range(span, 53):
            dest.extend((n+min(age+1, 52)-span, 1))
            exponents.extend((exponents[0]-tail[span]+tail[min(age+1, 52)], exponents[1]))
    w = [shift_weight(x) for x in exponents]
    edges = list(zip(w[::2], dest[::2], w[1::2], dest[1::2], strict=True))
    v = [T]*len(edges)
    for step in range(128):
        y = [a*v[i]+b*v[j] for a, i, b, j in edges]
        if step >= span and min(v) > 0 and all(x <= 2*T*z for x, z in zip(y, v, strict=True)):
            return
        norm = max(y)
        v = [x*T//norm for x in y]
    raise ArithmeticError("no positive-vector certificate for band")


def closed_band(a, b, roots, depths, center, target):
    """Centered odds (a+t)/b. Charge both endpoints for the chord defect."""
    def repair(x, k):
        c = coefficients(x, k)
        return c[0]+sum(map(abs, c[1:]))

    u, v = F(a-1, b), F(a+1, b)
    require(0 < u < v <= F(1, 3) and target in (LOW_C, HIGH_C, LAST_C), "band range")
    tail, constant = [], None
    if depths == (13, 16):
        logd = log_ratio(u.numerator+u.denominator, u.numerator)[1]
        run = [0]+[xlog(i)[1]-xlog(i-1)[0] for i in range(1, 52)]
        base = xlog(13)[0]-xlog(12)[1]
        require(run[13] <= T+logd < 32*T, "run cap")
        tail = [0]*14+[x-base for x in run[14:]+[T+logd]]
        extra = ceil((F(31*T, 10)+2*logd)/b)
        constant = (a+POLY)*(a+b+POLY)**12*(run[13]+(a+POLY)*extra)
    rows, den = opened_bill(roots, a+POLY, b, depths, F(a, b), repair, constant)
    span = len(rows).bit_length()
    require(span in (17, 18) and 3*target*L2 > (1+v)*T, "span or decreasing curvature")
    bend = (target*U2/T-(1+u)/2)/(1+u)**3
    if target != LOW_C:
        require(not tail, "run tail needs separate reversal")
        den *= 2
    else:
        require(bend <= F(3, 4), "low-band curvature")
        bend = F(3, 4)
    charge = ceil(bend*den*T/(b*b))
    values = [], []
    for i, price in enumerate(rows):
        if target != LOW_C:
            rev = int(f"{i:0{span}b}"[::-1], 2)
            price += rows[min(rev, (1 << span)-1-rev)]
        c = coefficients(price, span+bool(tail))
        allowance = max(0, charge-c[2])+sum(map(abs, c[3:]))
        values[0].append(-(-(sum(c[::2])-sum(c[1::2])+allowance)//den))
        values[1].append(-(-(sum(c)+allowance)//den))
    for costs, r in zip(values, (u, v), strict=True):
        budget = floor((center-T)*r+target*L2*r*r/(1+r)+log_ratio(*(1+r).as_integer_ratio())[0])
        shift_test([x-budget for x in costs], [-(-x*r.numerator//r.denominator) for x in tail])


@cache
def two_drops(k):
    """Enumerate two-chain equalities, not all 2^k possible inputs."""
    det = total = 0
    for w in two_paths(k, k-1):
        tables = {}
        for i, j in combinations(range(k), 2):
            text = w[:i]+w[i+1:j]+w[j+1:]
            tables.setdefault(text, [0]*4)[2*(i != 0)+(j != k-1)] += 1
        for a, b, c, d in tables.values():
            require(b*c >= a*d, "path determinant")
            det += b*c-a*d
            total += sum(xlog(z)[1] for z in (a, b, c, d, a+b+c+d))
            total -= sum(xlog(z)[0] for z in (a+b, c+d, a+c, b+d))
    require(det == (k-1)*(k-2), "missing two-drop table")
    return F(total, T << (k-1))


def tiny_band(q, a, lead, ratio, gap, error, target):
    """Uniform constants on all dyadic intervals at and below 2^-q."""
    n, r = 4*q, F(1, 2**q-1)
    h = T+log_ratio(n, 1)[1]
    require(q >= 11 and F(".893142")+lead*r < F(".894")
            and shift_weight(ceil(r*h)) <= 2*ratio*T <= a*T
            and ratio*F(101, 100)**4 < F(3, 5), "renewal distortion")
    var = F(5, 8)*ratio**100*100**4
    for j in range(1, 100):
        lo, hi = log_ratio(j, 1)
        dev = max(F(".894")-F(lo, T), F(hi, T)-F(".893"))
        var += ratio**j*(j*dev)**2/4
    require(var < lead and shift_weight(ceil(n*r*T)) < F("1.025")*T
            and F("1.025")+n*r/2 < F("1.05"), "renewal or shell bound")
    require(2*(n+2)*r**2*F("1.05")*n*h < gap*T
            and gap*shift_weight(ceil(gap*T)) < 2*error*T, "signed exponential")
    pos = sum(a**k*two_drops(k) for k in range(3, 27))
    require(a*F(27, 50) < F(3, 5), "two-drop tail")
    pos += a**27*26*25*F(5, 2 << 25)
    for k in range(4, 81):
        pos += a**k*sum(F(2**j*comb(k-2, j-1)*comb(k-1, j-1), j << (k-1))*r**(j-2)
                        for j in range(3, k))
    require(2*r < F(".032")**2 and a*F("1.032")**2 < F("1.1"), "many-drop tail")
    pos += 2*a/r*F(".55")**80/F(".45")+r*a**4/(1-a/2)**3
    neg = sum((2-a)**(k+1)*(k-1)*F(xlog(k)[0]-2*xlog(k-1)[1]+xlog(k-2)[0], T << (k-1))
              for k in range(2, 21))
    residual = (1+error)*pos-(1-error)*neg
    require(2*n*n*r < 2 and shift_weight(2*T) < 8*T and 32*n*r*U2+F("1.025")*T < 3*T
            and 2*n*F("1.025")*(T+q*U2)/2**q < T//2 and shift_weight(T//2) < 2*T
            and shift_weight(ceil(n*(a-1)*T)) < 5*T//4, "unclosed paths")
    coefficient = lead+residual+F(32, 2**(2*q))
    require(coefficient > 0 and (coefficient*(1+r)+F(1, 2)+r/6)*T < target*L2,
            "dyadic bound")


def band_upper(d):
    require(0 < d <= F(1, 4), "outside small-deletion bands")
    c = F("1.730359") if d <= F(1, 4096) else LOW_C if d <= F(1, 10) else HIGH_C if d < F(1, 5) else LAST_C
    return 1-d*(F(log_ratio(d.denominator, d.numerator)[0], U2)+LINEAR)+c*d*d


def bands():
    require(2*T < 2**25*factorial(25), "exponential tail")
    center = linear_term()
    tiny_band(12, F("1.0013"), F(".807"), F(".5006"), F(".0015"), F(".001"), F("1.730359"))
    print("0 < d <= 1/4096: quadratic coefficient 1.730359", flush=True)
    cursor = F(1, 4609)
    for j in range(8, -1, -1):
        for i in range(4, 8):
            split = 2 if (j, i) == (1, 4) else 1
            b = (144 << j)*split
            for a in range(2*i*split+1, 2*(i+1)*split, 2):
                d = F(a+1, b+a+1)
                require(cursor == F(a-1, b+a-1) < d, "low band coverage")
                if j >= 2:
                    depths = (13, 16)
                    roots = ((1,) if j >= 5 else (1, 3), ())
                else:
                    depths = (7, 10, 12, 14)
                    roots = (((1, 3, 5, 7, 9), (2, 4, 6), (2, 4), (2,)) if j or i == 4
                             else ((1, 3, 5, 7, 10), (2, 4, 7), (2, 5), (3,)))
                closed_band(a, b, roots, depths, center, LOW_C)
                print(f"[{cursor}, {d}]: quadratic coefficient 1.741640", flush=True)
                cursor = d
    require(cursor == F(1, 10), "low band coverage")
    extension(center)
    return [(d, band_upper(d)/(1-d)) for d in GRID if d <= F(1, 4)]


def extension(center):
    cursor = F(1, 10)
    for a, roots in zip(range(17, 48, 2), HIGH_ROOTS, strict=True):
        d = F(a+1, 145+a)
        require(cursor == F(a-1, 143+a) < d, "centered band coverage")
        depths = (6, 8, 10, 12, 13) if a < 21 else (6, 8, 10, 12) if a < 37 else (5, 6, 7, 8, 9, 10, 11)
        target = HIGH_C if a < 37 else LAST_C
        closed_band(a, 144, roots, depths, center, target)
        print(f"[{cursor}, {d}]: quadratic coefficient {target}", flush=True)
        cursor = d
    require(cursor == F(1, 4), "high band coverage")
    return [(d, band_upper(d)/(1-d)) for d in GRID if F(1, 10) < d <= cursor]


def lower(d):
    """IID within-run savings and the analytic lower theorems; round down."""
    s = 1-d
    entropy_cost = sum(p*log_ratio(p.denominator, p.numerator)[1] for p in (s, d))
    gain = sum(s**k*d**(m-k)*comb(m, k)*log_ratio(comb(m, k), 1)[0] / (1 << (m+1))
               for m in range(2, 29) for k in range(1, m))
    u = 1-s**4/8
    quartic = F(log_ratio(u.denominator, u.numerator)[0], U2)
    bound = max(s-entropy_cost/L2+gain/U2, quartic, F(23, 1000) if d == F(1, 2) else 0)
    return F(floor(bound*PLACES), PLACES)


def table(certificates):
    upper = [(F(0), F(1)), (F(1, 2), F(12, 25)), *certificates]
    lows = [(d, lower(d)/(1-d)) for d in GRID]
    gaps = [u-l for a, u in upper for b, l in lows if a <= b]
    require(min(gaps) > 0, "no strict separation between normalized anchors")
    for d in GRID:
        lo = max(l for b, l in lows if d <= b)*(1-d)
        hi = min(u for a, u in upper if a <= d)*(1-d)
        yield f"| {d} | {decimal(F(floor(lo*PLACES), PLACES))} | {decimal(F(ceil(hi*PLACES), PLACES))} |"
    yield f"| left limsup, normalized | 0 | {decimal(min(u for _, u in upper))} |"


def domain_controls():
    columns = json.loads((HERE / "prices.json").read_text(encoding="ascii"))
    require(set(columns) == {"3", "4", "256"}, "control cutoffs")
    for label, pair in columns.items():
        require(len(pair) == 2 and all(len(c) == 22 for c in pair), "control shape")
        prices = [[0, 0]]+[list(row) for row in zip(*pair, strict=True)]
        physical({"prices": [prices, [], []], "unit": 10**10, "r": 1}, F(label))
    require([8*c[0]+c[1] for c in columns["256"]] == [-2614733, -1993646],
            "off-domain signs at deletion 4/5")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--only", help="check a single witness label instead of the full table")
    args = parser.parse_args()
    index = anchors()
    require(len({s["label"] for s in index}) == len(index) > 0, "missing or duplicate anchors")
    selected = [s for s in index if not args.only or s["label"] == args.only]
    os.environ.setdefault("OMP_NUM_THREADS", "2")
    with tempfile.TemporaryDirectory() as tmp:
        exe = None
        if any("sweep" in spec for spec in selected):
            exe = Path(tmp) / "middle"
            subprocess.run(["g++", "-std=c++20", "-O3", "-march=native", "-fopenmp",
                            "-Wall", "-Wextra", "-Werror", HERE / "middle.cpp", "-o", exe], check=True)
        records = [result for spec in selected for result in certify(spec, exe)]
    records.extend(small(label) for label in (*OPENINGS, *LONG_POINTS) if not args.only or args.only == label)
    if not args.only or args.only == "bands":
        records.extend(bands())
    elif args.only == "extension":
        records.extend(extension(linear_term()))
    require(records, "no matching certificates")
    if not args.only:
        domain_controls()
        lines = "\n".join(table(records))
        print(lines)
        page = (HERE.parent / "ALL_D_BOUNDS.md").read_text(encoding="utf-8")
        require(page.count(lines+"\n") == 1, "published table differs")
        print("All normalized anchor comparisons and published rows passed.")


if __name__ == "__main__":
    main()
