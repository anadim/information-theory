#!/usr/bin/env python3
"""Exact finite certificates for noiseless index coding; no input files required."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb


def check(ok, *context):
    if not ok:
        raise ArithmeticError(context)


def subsets(items):
    return tuple(frozenset(s) for k in range(len(items) + 1)
                 for s in combinations(items, k))


PAIRS = {"A": (5, 6), "B": (7, 8), "C": (1, 2), "D": (3, 4)}
PARENTS = subsets("ABCD")
E = frozenset(range(1, 9))
SETS = subsets(E)


def points(labels):
    return frozenset(i for x in labels for i in PAIRS[x])


EXCEPTIONS = {points(s) for s in ("AC", "AD", "BC", "BD", "CD")}


def rank(s):
    return min(len(s), 4) - int(s in EXCEPTIONS)


def parse(text):
    return [(int(i), frozenset(map(int, side)))
            for i, side in (word.split(":") for word in text.split())]


def closure(seed, requests):
    known = set(seed)
    while True:
        before = len(known)
        for i, side in requests:
            if side <= known:
                known.add(i)
        if len(known) == before:
            return known


def instances():
    for x in SETS:
        check(all(rank(x) <= rank(x | {i}) <= rank(x) + 1 for i in E),
              "rank increment", x)
        check(all(rank(x) + rank(y) >= rank(x | y) + rank(x & y) for y in SETS),
              "submodularity", x)
    circuits = [s for s in SETS if rank(s) < len(s)
                and all(rank(s - {i}) == len(s) - 1 for i in s)]
    check(sum(rank(s) == len(s) == 4 for s in SETS) == 65, "bases")
    check(Counter(map(len, circuits)) == {4: 5, 5: 36}, "circuits")
    full = [(i, c - {i}) for c in circuits for i in sorted(c)]
    check(len(full) == 200 and sum(len(n) for _, n in full) == 780,
          "circuit incidences")
    check([sum(i == j for j, _ in full) for i in sorted(E)] == [24]*4 + [26]*4,
          "bundle sizes")
    thin = [(i, n) for i, n in full if len(n) == 3]
    transversals = product(*(PAIRS[x] for x in "ABCD"))
    thin += [(int(i), frozenset(s)) for i, s in zip("6668774388412255", transversals)]
    thin += parse("1:5678 5:1378 7:1356 3:1257")
    nine = parse("1:256 2:5678 3:5678 4:123 5:1378 6:345 7:2356 8:127 8:347")
    check(len(set(thin)) == 40 and set(thin) <= set(full), "thin sublist")
    check(Counter(i for i, _ in thin) == {i: 5 for i in E}, "thin degrees")
    check(len(set(nine)) == 9 and set(nine) <= set(full), "nine sublist")
    check(Counter(i for i, _ in nine) == {i: 1 + (i == 8) for i in E},
          "only split demand eight")
    forcing = []
    for s in SETS:
        target = {i for i in E if rank(s | {i}) == rank(s)}
        check(closure(s, full) == closure(s, thin) == target, "closure", s)
        if (len(s) == 3 and s != target
                or all(len(s & set(pair)) == 1 for pair in PAIRS.values())
                or E - s in map(frozenset, PAIRS.values())):
            forcing.append({(i, n) for i, n in full if n <= s and i not in s})
    check(len(forcing) == 40 and all(forcing)
          and sum(map(len, forcing)) == len(set.union(*forcing)),
          "disjoint necessary rule sets")
    return full, thin, nine


def mi(x, y, z=""):
    return [(1, x + z), (1, y + z), (-1, z), (-1, x + y + z)]


def neg(terms):
    return [(-c, s) for c, s in terms]


def expand(terms):
    result = Counter()
    for c, s in terms:
        if s:
            result["".join(sorted(set(s)))] += c
    return {s: c for s, c in result.items() if c}


def converse(nine):
    j = mi("C", "D", "A") + mi("C", "D", "B") + mi("A", "B") + neg(mi("C", "D"))
    z = j + mi("C", "D", "A") + mi("C", "A", "D") + mi("D", "A", "C")
    # R is a conditional copy of A over CD, independent of AB given CD.
    positive = (mi("A", "R", "C") + mi("A", "B", "R") + mi("CD", "R", "AB")
                + mi("B", "R", "D") + mi("C", "D", "RB") + mi("B", "R", "C")
                + mi("R", "A", "D") + mi("C", "D", "AR") + mi("A", "R", "CDB"))
    copy_zeros = (2 * mi("AB", "R", "CD") + mi("A", "R", "CD")
                  + mi("C", "D", "R") + neg(mi("C", "D", "A"))
                  + mi("C", "R", "D") + neg(mi("C", "A", "D"))
                  + mi("D", "R", "C") + neg(mi("D", "A", "C")))
    check(expand(positive) == expand(z + copy_zeros), "copy identity")
    for terms, target in ((j, Q(11, 3)), (z, Q(23, 6))):
        expr = expand(terms)
        check(sum(c * rank(points(s)) for s, c in expr.items()) == -1, "rank violation")
        constant = 0
        for x, pair in (("A", "AC"), ("C", "CD"), ("D", "AD")):
            check(any(points(pair) <= closure(points(x) | {i}, nine)
                      for i in points(pair) - points(x)), "one extra letter", x, pair)
            units = -expr.pop(x, 0)
            check(0 <= units <= expr[pair], "charge", pair)
            expr[pair] -= units
            constant += units
        spans = 0
        for s, c in expr.items():
            if c > 0:
                check(any(points(s) <= closure(seed, nine)
                          for seed in combinations(points(s), 3)), "three letters", s)
                constant += 3 * c
            elif c < 0:
                check(closure(points(s), nine) == E, "spanning term", s)
                spans -= c
        check(Q(constant, spans) == target, "storage bound", constant, spans)


def atom_entropy(s):
    """Return the coefficients of 1 and log2(3) from six equiprobable rows."""
    rows = []
    for a, b in product(range(2), repeat=2):
        row = {"A": a, "B": b, "C": a & b, "D": a | b}
        rows.extend([tuple(row[x] for x in sorted(s))] * (1 + (a == b)))
    h = [Q(1), Q(1)]
    for count in Counter(rows).values():
        residue = count
        for j, p in enumerate((2, 3)):
            while residue % p == 0:
                h[j] -= Q(count, 6)
                residue //= p
        check(residue == 1, "unexpected log prime", count)
    return h


def profiles():
    determining = set()
    for s in PARENTS:
        p = int(bool(s)) + sum(min(2, len(s & set(x))) for x in ("ABC", "ABD"))
        q = sum(bool(s & set(x)) for x in ("ACD", "BCD"))
        h, g = atom_entropy(s)
        check(0 <= g <= 1, "rounding direction", s)
        # Coefficients of n,t after substituting log2(3) = 2t/n.
        weights = (h - Q(2, 3) * p + q, 2 * g + p - q)
        r = rank(points(s))
        check(weights == ((0, r) if r < 4 else (-1, 5)), "type profile", s, weights)
        linear = p + q + sum(bool(s & set(x)) for x in ("AC", "AD", "BC", "BD"))
        check(linear == min(3 * r, 11), "linear parents", s)
        if len(s) >= 3 or set("AB") <= s:
            check((h, g, p, q) == (Q(1, 3), 1, 5, 2), "determining parents", s)
            determining.add(points(s))
    # A common minimizing affine term at both endpoints proves the entire interval.
    for s in SETS:
        target = tuple(min(rank(s), z) for z in (3, 4))
        costs = [tuple(min(rank(points(j)), z) + len(s - points(j)) for z in (3, 4))
                 for j in PARENTS]
        check(target in costs and all(a >= target[0] and b >= target[1] for a, b in costs),
              "child minimum", s)
    # With injective parent maps, an exceptional triple recovers its missing half.
    triples = [(i, s - {i}) for s in EXCEPTIONS for i in s]
    transversals = 0
    for s in SETS:
        if len(s) != 4 or rank(s) != 4:
            continue
        if all(s.intersection(pair) for pair in PAIRS.values()):
            transversals += 1
        else:
            recovered = closure(s, triples)
            check(any(j <= recovered for j in determining), "basis propagation", s)
    check(transversals == 16, "transversal count")
    # Check the affine completion coefficient by coefficient, in quarter units.
    components = ((4, 4, 4, 4, 4), (2, 2, 4, 3, 4),
                  (4, 2, 4, 4, 4), (2, 4, 4, 6, 8))
    for i, j, x, y in (unit(a, 4) for a in range(4)):
        weights = (2*j, 4*(x+y-i), 4*y-2*j, 4*y-2*i)
        scale = x+4*y-2*i
        delta = [sum(a*b for a, b in zip(weights, col)) for col in zip(*components)]
        check(delta == [4*(d + scale*v) for d, v in zip((i, j, x, y, 0), (2, 2, 3, 3, 4))],
              "profile completion", (i, j, x, y))


def finite_bound():
    check(Q(4, 3) - Q(1, 14) == Q(2 * 53, 84) and 3**53 > 2**84, "strict 1/14 margin")
    n, t = 60_000_000, 47_548_875
    lo, hi = Q(126797, 80000), Q(24727, 15601)
    check(3**lo.denominator > 2**lo.numerator and 3**hi.denominator < 2**hi.numerator,
          "logarithm bracket")
    check(n % 6 == 0 and 2*n//3 <= t <= n and 2*t <= n*lo < n*hi < 2*t + 2,
          "type rounding")
    slack = 4 * n.bit_length()
    check((1 << slack) >= (n + 1)**4, "type loss")
    upper, lower = slack + 14, 12
    failure = len(SETS) * (Q(len(PARENTS) << slack, 1 << upper) + Q(4, 1 << lower))
    check(failure <= Q(1, 2), "bad projection mass")
    bits = upper + lower + (2 * 200 - 1).bit_length()
    check(200 * (1 << (upper + lower)) <= 1 << (bits - 1), "list failure")
    loss = upper + 2 + 8 * bits
    group = 8*t - (5*t - n - loss) + (8*t).bit_length()
    check(loss == 1232 and group + 8*t == 583_038_886, "cover", group, loss)
    check(Q(group, t) < Q(13, 3) - Q(1, 14), "finite nonlinear rate")

    n2, t2, extra = 3_840_000, 3_043_128, 8
    check(n2 % 6 == 0 and 2*n2//3 <= t2 <= n2 and 2*t2 <= n2*lo < n2*hi < 2*t2 + 2,
          "injection type rounding")
    w, z = t2 + extra, 5*t2 - n2
    check(3*t2 <= z <= 4*t2 and 2*t2 + 2 <= 2*w, "injection sizes")
    for j in PARENTS:
        bound = min(rank(points(j)) * t2, z)
        if points(j) in EXCEPTIONS:
            check(bound - 2*t2 == t2, "conditional pair size", j)
        if len(j) <= 2:
            check(z - bound <= t2 * (4-len(j)), "conditional tuple size", j)
    pair_loss = 4 * len(EXCEPTIONS) * Q(4, 1 << extra)
    transversal_loss = 16 * sum(comb(4, j) * Q(4, 1 << (extra*(4-j))) for j in range(3))
    check(pair_loss + transversal_loss < Q(1, 2), "injection collision budget")
    type_loss = 3 * n2.bit_length()
    check(1 << type_loss >= (n2+1)**3, "three free type counts")
    short = 8*w - z + type_loss + 1 + (8*w).bit_length()
    check((w, short, short + 8*w) == (3_043_136, 12_969_540, 37_314_628), "short cover")
    check(Q(short + 8*w, w) < Q(37, 3) - Q(1, 14)
          and 515*w - 42*(short + 8*w) == 664, "finite strict margin")
    return (t, group), (w, short)


def replacement(requests, mains=False, k=1):
    check(k >= 1 and (not mains or k == 1), "replacement type")
    bundles = {i: set() for i, _ in requests}
    for j, (i, _) in enumerate(requests):
        bundles[i].add((i, j))
    aux = {(i, -j) for i in bundles for j in range(1, k)}
    graph = dict(bundles) if mains else {}
    for j, (i, side) in enumerate(requests):
        outside = side if mains else {v for x in side for v in bundles[x]}
        graph[i, j] = (bundles[i] - {(i, j)}) | outside | aux
    vertices = set(graph) | aux
    for v in aux:
        graph[v] = {u for u in vertices if u[0] != v[0]}
    check(all(v not in side and side <= vertices for v, side in graph.items()),
          "invalid side set")
    return graph


def binary_max(requests, parities):
    vertices = {x for x, _ in requests}
    span = next(s for s in subsets(vertices) if closure(s, requests) == vertices)
    rows = []
    for bits in product(range(2), repeat=len(vertices)):
        row = dict(zip(vertices, bits))
        if all(sum(row[v] for v in support) % 2 == 0 for support in parities):
            rows.append(row)
    for i, side in requests:
        values = {tuple(row[x] for x in side) for row in rows}
        pairs = {(tuple(row[x] for x in side), row[i]) for row in rows}
        check(len(values) == len(pairs), "binary decoder", i, side)
    check(len(rows) == 1 << len(span), "binary projection bound")
    return len(rows)


def binary_counts(requests):
    # Translate one row to zero. Every difference must be compatible with zero.
    labels = sorted({i for i, _ in requests})
    bit = {i: 1 << j for j, i in enumerate(labels)}
    masks = [(bit[i], sum(bit[j] for j in side)) for i, side in requests]
    allowed = {v for v in range(1, 1 << len(labels))
               if all(not v & i or v & n for i, n in masks)}
    counts = Counter()

    def visit(size, pool):
        counts[size] += 1
        while pool:
            v = pool.pop()
            visit(size + 1, {u for u in pool if u ^ v in allowed})

    visit(1, allowed.copy())
    return counts


def scalar_and_binary(full, thin):
    # Integer decoder relations work after reduction in every characteristic.
    rows = ((0, 0, 1), (0, 0, 1), (1, 1, 0), (1, 1, 1),
            (1, 0, 0), (1, 0, 1), (0, 1, 0), (0, 1, 1))
    check({unit(i, 3) for i in range(3)} <= set(rows), "three free symbols")
    for i, side in full:
        columns = tuple(zip(*(rows[j-1] for j in side)))
        check(any(tuple(sum(a*b for a, b in zip(coeff, col)) for col in columns)
                  == rows[i-1] for coeff in product((-1, 0, 1), repeat=len(side))),
              "integral scalar recovery", i, side)

    counts = binary_counts(full)
    check(max(counts) == 8 and counts[8] == 4, "binary storage", counts)
    for requests, exponent in ((full, 195), (thin, 35)):
        size = max(counts) << (len(requests) - len(E))
        check(size == 1 << exponent and (size << 13) == 1 << (len(requests) + len(E)),
              "binary main-and-share lift", len(requests))


def binary_tests():
    small = parse("1:2 1:3 2:1 3:1")
    checks = [{1, 2}, {1, 3}]
    main = replacement(small, mains=True)
    copies = [main[1] | main[2], main[1] | main[3]]
    masks = [{(1, -1), (3, -1)}, {(2, -1)}]
    original = binary_max(small, checks)
    u = binary_max(main.items(), checks + [{i} | main[i] for i in (1, 2, 3)])
    c = binary_max(replacement(small).items(), copies)
    d = binary_max(replacement(small, k=2).items(), [x | y for x, y in zip(copies, masks)])
    check(u == c == 2 * original and d == 8 * c, "binary storage")
    density = Q(original, 2**3)
    check(density / (1 + 3*(4-2)*density) <= Q(d, 2**7) <= min(Q(c, 2**4), Q(1, 4)),
          "finite auxiliary bounds")

    # All pairs interfere before cloning. After cloning a column may depend on the request.
    boundary = parse("1:34 2:14 3:24 4:23 4:13 4:12")
    check(max(binary_counts(boundary)) == 2, "one-bit groupcast optimum")
    for requests, k, bits in ((boundary, 1, 2), (boundary + parse("5:"), 2, 3)):
        graph = replacement(requests, k=k)
        cols = {(i, j): v for j, ((i, _), v) in enumerate(
            zip(requests, (1, 2, 3, 2, 3, 1, 4)))}
        if k == 2:
            cols.update({(i, -1): 4 if i != 5 else 1 for i in range(1, 6)})
        checks = [{x for x in cols if cols[x] & (1 << j)} for j in range(bits)]
        check(set(cols) == set(graph), "boundary vertices")
        check(binary_max(graph.items(), checks) == 1 << (len(graph) - bits),
              "one-bit exception", k)


def determinant(matrix):
    """Fraction-free elimination over the integers, including row swaps."""
    rows = [list(row) for row in matrix]
    n = len(rows)
    check(n and all(len(row) == n for row in rows), "nonsquare minor")
    divisor = sign = 1
    for k in range(n-1):
        pivot = next((j for j in range(k, n) if rows[j][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            rows[k], rows[pivot] = rows[pivot], rows[k]
            sign *= -1
        for i in range(k+1, n):
            for j in range(k+1, n):
                value = rows[k][k]*rows[i][j] - rows[i][k]*rows[k][j]
                rows[i][j], remainder = divmod(value, divisor)
                check(not remainder, "inexact minor division")
        divisor = rows[k][k]
    return sign * rows[-1][-1]


def integral_encoder_rows():
    parents = ("a b c d e f", "a b c g h i", "a b d g j k", "b c e h fj ik")
    masks = ("00+ ++0 -+0", "-0+ +00 00-", "00- -0- +00", "+0- +-- 00-",
             "0++ ++- +0-", "-++ +0+ 0-0", "00+ +++ 0+0", "+0+ 00- ++-")
    coeff = {"+": 1, "0": 0, "-": -1}
    maps = [tuple(tuple(coeff[x] for x in row) for row in block.split()) for block in masks]
    rows = []
    for i, block in enumerate(maps):
        parent = parents[i//2].split()
        for j, row in enumerate(block):
            rows.append(tuple(int(x in parent[j+3]) + sum(
                a for a, term in zip(row, parent[:3]) if x in term) for x in "abcdefghijk"))
    check(len(rows) == 24, "integral generator size")
    for j, (a, b) in enumerate(zip(maps[::2], maps[1::2])):
        difference = [[x-y for x, y in zip(r, s)] for r, s in zip(a, b)]
        check(determinant(difference) == (-1)**j, "parent recovery", j)
    check(all(abs(m[0][2]) == 1 for m in maps) and all(abs(m[1][0]) == 1 for m in maps[:4]),
          "individual half recovery")

    def project(s):
        return [rows[3*(i-1)+j] for i in sorted(s) for j in range(3)]

    # A unit minor cannot disappear modulo any prime.
    for s in combinations(sorted(E), 3):
        block = project(s)
        check(any(abs(determinant([[r[j] for j in cols] for r in block])) == 1
                  for cols in combinations(range(11), 9)), "triple unit minor", s)
    for s in SETS:
        if len(s) != 4:
            continue
        if s in EXCEPTIONS:
            terms = {term for i in s for term in parents[(i-1)//2].split()}
            check(len(terms) == 9, "exception upper bound", s)
        else:
            block = project(s)
            check(any(abs(determinant(block[:i]+block[i+1:])) == 1 for i in range(12)),
                  "basis unit minor", s)
    for i, s in enumerate(product(*(PAIRS[x] for x in "CDAB"))):
        block = project(s)
        omit = 10 if i in (2, 4, 9, 10) else 11
        check(determinant(block[:omit]+block[omit+1:]) == coeff["-++++-++----+++-"[i]],
              "transversal certificate", i)
    return rows


def rref(rows, prime):
    """Pivot-indexed row basis over a prime field."""
    basis = {}

    def eliminate(row, j, pivot):
        if not row[j]:
            return row
        return tuple((a - row[j] * b) % prime for a, b in zip(row, pivot))

    for row in rows:
        row = tuple(x % prime for x in row)
        for j, pivot in basis.items():
            row = eliminate(row, j, pivot)
        if any(row):
            i = next(k for k, a in enumerate(row) if a)
            inv = pow(row[i], -1, prime)
            row = tuple((a * inv) % prime for a in row)
            for j in basis:
                basis[j] = eliminate(basis[j], i, row)
            basis[i] = row
    return basis


def field17_rows():
    # Coefficients in increasing degree. A two-character term denotes a sum.
    polys = ("a b c d e f", "a b c g h i", "a b d g j k", "b c e h fj ik")
    rows = []
    for j, poly in enumerate(polys):
        for x in range(j + 1, j + 7):
            rows.append(tuple(sum(pow(x, d, 17) for d, term in enumerate(poly.split())
                                  if c in term) % 17 for c in "abcdefghijk"))
    return rows


def encoder(rows, prime):
    for s in SETS:
        projected = (rows[3*(i-1) + j] for i in s for j in range(3))
        check(len(rref(projected, prime)) == min(3 * rank(s), 11), "projection", prime, s)
    pivots = rref(zip(*rows), prime)
    checks = [tuple(-pivots[j][i] % prime if j in pivots else int(i == j) for j in range(24))
              for i in range(24) if i not in pivots]
    check(len(rref(checks, prime)) == 13, "parity rank")
    check(all(sum(a*b for a, b in zip(h, col)) % prime == 0
              for h in checks for col in zip(*rows)), "annihilator")
    columns = list(zip(*checks))
    return {i: tuple(columns[3*i-3:3*i]) for i in E}


def check_code(requests, code, length, prime):
    check({i for i, _ in requests} == set(code), "wrong vertex set")
    check(all(len(cols) == 3 and all(len(c) == length for c in cols)
              for cols in code.values()), "broadcast dimensions")
    for i, side in requests:
        hidden = set(code) - side - {i}
        noise = {col for j in hidden for col in code[j]}
        check(len(rref(noise | set(code[i]), prime)) == len(rref(noise, prime)) + 3,
              "cannot decode", prime, i, side)


def unit(j, n):
    return tuple(int(i == j) for i in range(n))


def lifts(full, thin, nine, rows, prime):
    seed = encoder(rows, prime)
    check_code(full, seed, 13, prime)
    for requests, order, arcs in ((full, 208, 5788), (thin, 48, 340)):
        graph = replacement(requests, mains=True)
        check((len(graph), sum(map(len, graph.values()))) == (order, arcs), "share arcs")
        code = {}
        for i in E:
            block = tuple(unit(3*(i-1) + j, 24) for j in range(3))
            code[i] = tuple(c + u for c, u in zip(seed[i], block))
            for v in graph[i]:
                code[v] = tuple((0,) * 13 + tuple(-x % prime for x in u) for u in block)
        check_code(graph.items(), code, 37, prime)
    for requests, k, order in ((full, 1, 200), (full, 4, 224), (full, 5, 232), (nine, 1, 9)):
        graph = replacement(requests, k=k)
        check(len(graph) == order, "clone/auxiliary order")
        length = max(13, 3*k)
        code = {}
        for i in E:
            block = tuple(c + (0,) * (length - 13) for c in seed[i])
            complement = sorted(set(range(length)) - set(rref(block, prime)))
            for v in graph:
                if v[0] == i:
                    j = -v[1]
                    code[v] = block if j <= 0 else tuple(
                        unit(x, length) for x in complement[3*j-3:3*j])
        check_code(graph.items(), code, length, prime)
    graph = replacement(nine)
    partition = ("15", "27", "36", "4", "8")
    cliques = [{v for v in graph if str(v[0]) in part} for part in partition]
    check(set.union(*cliques) == set(graph) and sum(map(len, cliques)) == 9,
          "clique cover")
    check(all(c - {v} <= graph[v] for c in cliques for v in c), "clique decoding")
    incompatible = [v for v in graph if v[0] in (2, 4, 5, 6)] + [(8, 8)]
    check(len(incompatible) == 5 and all(a not in graph[b] or b not in graph[a]
          for a, b in combinations(incompatible, 2)), "fractional clique lower bound")


def scalar_control():
    side = dict(parse("1:23 2:47 3:789 4:38 5:46 6:29 7:15 8:16 9:35"))
    for seed, order in (("789", "342165"), ("236", "184579"),
                        ("235", "179684"), ("239", "168457")):
        known = set(map(int, seed))
        for i in map(int, order):
            check(side[i] <= known, "control span", seed, i)
            known.add(i)
        check(known == set(side), "incomplete control span")
    for cycle in ({1, 2, 4, 8}, {3, 9}):
        check(all(side[i] & cycle for i in cycle), "scalar storage", cycle)

    # After b=theta*h, c=theta*j both sides are multi-affine except in theta (degree two).
    for args in product(range(3), *([range(2)] * 9)):
        theta, a, d, h, j, ell, x, y, r, s = args
        b, c = theta*h, theta*j
        v = d*x+c*y
        lhs = determinant(((a*x+b*y, v, y), (a*r, d*r, s), (b, 0, 1)))
        check(lhs == theta*(v*(h*s-ell*a*r) + a*r*(ell*v-j*y)), "scalar identity", args)

    def mul(x, y):
        return [[sum(a*b for a, b in zip(row, col)) for col in zip(*y)] for row in x]

    def add(x, y, sign=1):
        return [[a + sign*b for a, b in zip(u, v)] for u, v in zip(x, y)]

    def inverse(m):
        det = determinant(m)
        check(abs(det) == 1, "non-unit control matrix")
        inv = [[det * (-1)**(i+j) * determinant([row[:i]+row[i+1:]
                for row in m[:j]+m[j+1:]]) for j in range(4)] for i in range(4)]
        check(mul(m, inv) == identity, "integer inverse")
        return inv

    identity = [list(unit(i, 4)) for i in range(4)]
    a = [[0, 1, 1, 0], [1, 1, 0, 1], [0, 0, 0, 1], [0, 0, 1, 1]]
    b = [list(row) for row in zip(*a)]
    c = mul(a, inverse(b))
    d = mul(add(a, identity, -1), inverse(add(b, identity, -1)))
    check(all(determinant(m) == 1 for m in (
        a, b, add(a, identity, -1), add(b, identity, -1), c, d)),
          "invertible two-neighbor coefficients")
    check(mul(c, b) == a and mul(d, b) == add(add(a, d), identity, -1),
          "control block identities")
    block = [u + v + w for middle, last in ((identity, identity), (c, a), (d, add(a, d)))
             for u, v, w in zip(identity, middle, last)]
    check(determinant(block) == 1, "control 789 unit determinant")


def calibration(t, group):
    for order, offset, isolated, extra, total in (
            (208, 8, 184, 0, 3304), (48, 8, 184, 0, 904),
            (9, 0, 64, 0, 199), (9, 0, 64, 120, 319)):
        check(15 * order + isolated + extra == total, "joined order")
        check(15 * (group + offset*t) < isolated*t, "padded nonlinear side")
        linear = 15 * (Q(13, 3) + offset) + extra
        check((isolated + extra, linear) == ((64, 65) if total == 199 else (184, 185)),
              "fieldwise side", total)
        check(15 * (5 + offset) + extra == linear + 10, "scalar cost", total)
        for residue in (0, 1, 2):
            num = (13 + 3*offset) * (3 + residue)
            rounded = 15 * ((num + 2)//3) + (3 + residue)*extra
            check(rounded - linear*(3 + residue) == (0, 10, 5)[residue],
                  "linear attainment obstruction", total, residue)


def main():
    full, thin, nine = instances()
    converse(nine)
    profiles()
    budgets = finite_bound()
    scalar_and_binary(full, thin)
    binary_tests()
    lifts(full, thin, nine, integral_encoder_rows(), 2)
    lifts(full, thin, nine, field17_rows(), 17)
    scalar_control()
    for t, group in budgets:
        calibration(t, group)
    print("PASS: 65 bases; 41 circuits; 200 incidences; 256 closures and projection ranks")
    print("PASS: 40 disjoint rule requirements; scalar recoveries; binary storage maximum 8")
    print("PASS: copy and rank converses; 16 parent profiles; 256 child minima; completion")
    for t, group in budgets:
        print(f"PASS: zero-error existence bound {group + 8*t}/{t} < 37/3 - 1/14 (208 vertices)")
    print("PASS: width 3 in every characteristic: 56 triple and 65 basis unit minors")
    print("PASS: F_2 and F_17 decoders; three lifts; finite binary clone exception 3 -> 2")
    print("PASS: 184 vs 185 (3304/904/319 vertices); 64 vs 65 (199); linear iff 3 divides width")
    print("PASS: separate nine-vertex control: vector 6 vs scalar 7, all fields")


if __name__ == "__main__":
    main()
