#!/usr/bin/env python3
"""Finite checks for arc descriptions, distributed losses and private feedback.

Run with python3 -B -I -O. Only integers and fractions are used. The checks
do not prove asymptotic converses, evaluate arbitrary index costs or run Lean.
"""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import prod
from operator import itemgetter


def require(ok, what):
    if not ok:
        raise SystemExit(f"FAIL: {what}")


class Law:
    """Rows are equiprobable atoms, possibly repeated. All outputs are 2^(N bits)."""

    def __init__(self, names, rows):
        self.rows = tuple(rows)
        self.n = len(self.rows)
        self.index = {name: i for i, name in enumerate(names)}
        require(self.n and len(self.index) == len(names)
                and all(len(row) == len(names) for row in self.rows), "law shape")
        self.entropies = {(): F(1)}

    def h(self, fields):
        key = tuple(sorted({self.index[x] for x in fields}))
        if key not in self.entropies:
            counts = Counter(map(itemgetter(*key), self.rows))
            self.entropies[key] = F(self.n ** self.n, prod(c ** c for c in counts.values()))
        return self.entropies[key]

    def cond(self, x, given=""):
        return self.h(x + given) / self.h(given)

    def info(self, x, y, given=""):
        return self.cond(x, given) / self.cond(x, given + y)


def conflicts(words, views):
    edges = [0] * len(words)
    for i, j in combinations(range(len(words)), 2):
        if any(x != y and s == t for x, y, s, t in
               zip(words[i], words[j], views[i], views[j])):
            edges[i] |= 1 << j
            edges[j] |= 1 << i
    return tuple(edges)


@cache
def color_and_pack(edges):
    # A color class is a set of source tuples simultaneously served by one J.
    sets = [0]
    for i, neighbors in enumerate(edges):
        sets += [s | (1 << i) for s in sets if not s & neighbors]

    @cache
    def colors(mask):
        if not mask:
            return 0
        first = mask & -mask
        return 1 + min(colors(mask ^ s) for s in sets if s & first and s & mask == s)

    return colors((1 << len(edges)) - 1), max(s.bit_count() for s in sets)


def partitions(n):
    if n == 1:
        yield (0,)
        return
    for prefix in partitions(n - 1):
        for label in range(max(prefix) + 2):
            yield prefix + (label,)


def solo_maps(words, target):
    # A solo decoder separates target fibers. Inside each, allow every partition.
    sizes = [len({x[i] for x in words}) for i in range(2)]
    for choices in product(partitions(sizes[1 - target]), repeat=sizes[target]):
        labels = tuple((x[target], choices[x[target]][x[1 - target]]) for x in words)
        yield len(set(labels)), labels


def check_arc_budgets():
    words = list(product(range(2), repeat=3))
    arcs = list(permutations(range(3), 2))
    for mask in range(64):
        edges = [e for k, e in enumerate(arcs) if mask & (1 << k)]
        views = [tuple(tuple(x[j] for k, j in edges if k == i)
                       for i in range(3)) for x in words]
        colors, storage = color_and_pack(conflicts(words, views))
        dag = any(all(p[i] < p[j] for i, j in edges) for p in permutations(range(3)))
        width = 3 if dag else 1 if len(edges) == 6 else 2
        require((colors, storage) == (1 << width, 1 << (3 - width)), f"digraph {mask}")

    words = list(product(range(4), range(2)))
    forward, reverse = (list(solo_maps(words, i)) for i in (1, 0))
    cases = 0
    for reciprocal in (False, True):
        options = reverse if reciprocal else [(1, (None,) * len(words))]
        best = {(c, d): 9 for c in range(1, 4)
                for d in (range(2, 4) if reciprocal else (0,))}
        for (l, left), (r, right) in product(forward, options):
            common, _ = color_and_pack(conflicts(words, list(zip(left, right))))
            cases += 1
            for c, d in best:
                if l <= 1 << c and r <= 1 << d:
                    best[c, d] = min(best[c, d], common)
        for (c, d), result in best.items():
            residual = max(3 - c, 3 - d) if reciprocal else (3 - c) + 1
            require(result == 1 << residual, f"unequal budgets {c, d}: {result}")
    print(f"PASS arc budgets: 64 digraphs; {cases} solo-map configurations, 9 budget pairs")


def check_indegree_bound():
    # Each nonempty subset can be a conditional success fiber for fixed J.
    words = list(product(range(2), repeat=3))
    fibers = [Law("abc", subset) for n in range(1, 9) for subset in combinations(words, n)]
    arcs = list(permutations(range(3), 2))
    for mask in range(64):
        edges = [e for k, e in enumerate(arcs) if mask & (1 << k)]
        side = ["".join("abc"[j] for k, j in edges if k == i) for i in range(3)]
        degree = [sum(c in row for row in side) for c in "abc"]
        views = [tuple(tuple(x["abc".index(c)] for c in row) for row in side) for x in words]
        _, storage = color_and_pack(conflicts(words, views))
        for law in fibers:
            missing = prod(law.cond(c, row) for c, row in zip("abc", side))
            require(law.h("abc") <= storage ** law.n * missing, f"storage on fiber {mask}")
            deficits = prod((2 ** law.n / law.h(c)) ** d for c, d in zip("abc", degree))
            require(deficits <= (8 ** law.n / law.h("abc")) ** max(degree),
                    f"weighted entropy deficit {mask}")

    for leaves in range(5):
        source = list(product(range(4), repeat=leaves + 1))
        # Constant arcs and constant center guess; J carries the leaves only.
        winners = [x for x in source if x[-1] == 0]
        p = F(len(winners), len(source))
        size = len({x[:-1] for x in source})
        require(p ** (1 + leaves) * 4 ** (2 * leaves + 1) == size, "in-star equality")
    print("PASS indegree converse: 16320 graph/fiber pairs; equality on 5 in-stars")


def check_finite_md():
    # One arc, one bit per source. For fixed decoders an optimal encoder can
    # cover precisely the distinct consistent tuples in the decoder table.
    for j, l in product((1, 2, 4), repeat=2):
        if j * l > 8:
            continue
        best = 0
        for vertex2, solo in product(product(range(2), repeat=j), product(range(2), repeat=l)):
            for vertex1 in product(range(2), repeat=j * l):
                covered = {(vertex1[a * l + b], solo[b])
                           for a in range(j) for b in range(l) if vertex2[a] == solo[b]}
                best = max(best, len(covered))
        require(F(best, 4) ** 2 * 8 <= j * l, f"success bound {j, l}")
        require((best == 4) == (j * l == 8), f"zero-error threshold {j, l}")

    # All binary row spaces on two 2-bit words, not just coordinate projections.
    spaces = {frozenset({0})}
    for row in range(1, 16):
        spaces |= {s | {x ^ row for x in s} for s in spaces}
    require(len(spaces) == 67, "binary subspace enumeration")
    rank = {s: len(s).bit_length() - 1 for s in spaces}
    for needed in (0, 1, 2):
        left = [s for s in spaces if len(s & {4, 8}) >= needed]
        right = [s for s in spaces if len(s & {1, 2}) >= needed]
        best = 13
        for common in spaces:
            for l in left:
                if sum(any(x ^ b in l for x in common) for b in (1, 2)) < needed:
                    continue
                for r in right:
                    if sum(any(x ^ b in r for x in common) for b in (4, 8)) >= needed:
                        best = min(best, rank[l] + rank[r] + rank[common])
        require(best == 3 * needed, f"linear reciprocal pair, {needed} coordinates")

    ternary = Law("xh", ((x, (x + d) % 3) for x in range(3) for d in (0, 0, 0, 0, 1, 2)))
    require(3 * sum(x != y for x, y in ternary.rows) == ternary.n
            and ternary.info("x", "h") == 2 ** (ternary.n // 3), "ternary interior point")
    # Four demands on a reciprocal pair, one on an isolate. D=1/4, epsilon=1/100.
    def rate(k):
        return 2 ** 100 / Law("e", ((i < k,) for i in range(100))).h("e")

    require(4 * 24 + 29 == 5 * 25 and rate(24) ** 3 * rate(29) < rate(25) ** 4,
            "pooling the losses strictly improves the sum")
    print("PASS finite MD: success, binary linear minima, ternary 1/3, pooled-loss counterexample")


def check_conditional_source():
    letter = [(s, s ^ (i == 0), s ^ (j == 0))
              for s, i, j in product(range(2), range(3), range(3))]
    single = Law("sxy", letter)
    require(single.info("x", "y", "s") == 1 < single.info("x", "y"), "role of S")
    for f, g in product(range(16), repeat=2):
        blocks, sites = [], []
        for (s, x, y), (t, a, b) in product(letter, repeat=2):
            u, v = (f >> (2 * x + a)) & 1, (g >> (2 * y + b)) & 1
            blocks.append((s, t, u, v))
            sites.extend(((s, x, y, u, v, (0, t), 0), (t, a, b, u, v, (1, s), 1)))
        w, z = Law("stuv", blocks), Law("sxyuvqj", sites)
        require(z.info("xu", "yv", "sq") == z.info("u", "s", "xq")
                == z.info("v", "s", "yq") == 1, f"site factorization {f, g}")
        # There are twice as many site rows: the exponent already includes n=2.
        require(w.cond("u", "st") >= z.info("x", "u", "sq")
                and w.cond("v", "st") >= z.info("y", "v", "sq"), "site rate converse")
        require(z.info("xy", "uv", "sq") ==
                z.info("x", "u", "sq") * z.info("y", "v", "sq"), "product cut collapse")
        if f == g == 10:
            require(z.info("u", "v", "sxyj") > 1, "bare time does not suffice")
    print("PASS distributed converse: all 256 pairs of binary two-site encoders with side data")


def check_binding_losses():
    atoms = list(product(range(2), repeat=4))

    def joint(rows):
        return tuple(F(1, 4) * (rows[x] if u else 1 - rows[x])
                     * (rows[2 + y] if v else 1 - rows[2 + y]) for x, y, u, v in atoms)

    def loss(masses):
        return sum(p for p, (x, y, u, v) in zip(masses, atoms) if x ^ y ^ u ^ v)

    def round_mix(p):
        k = int(2 * p)
        t = 2 * p - k
        return ((F(k, 2), 1 - t), (F(k + 1, 2), t))

    kernel = (F(1, 3), F(2, 3), F(1, 5), F(4, 5))
    target = joint(kernel)
    require(loss(target) == F(2, 5), "binding XOR and complementary losses")
    for rows in product((F(0), F(1, 2), F(1)), repeat=4):
        require(loss(joint(rows)) != F(2, 5), "no single half-grid table hits the face")
    mixed = [F(0)] * len(atoms)
    for choices in product(*(round_mix(p) for p in kernel)):
        grid, weights = zip(*choices)
        mixed = [s + prod(weights) * p for s, p in zip(mixed, joint(grid))]
    require(tuple(mixed) == target, "row mixtures preserve the whole joint law")

    shared = [(x, y, x ^ n, y ^ n) for x, y, n, m in atoms]
    separate = [(x, y, x ^ n, y ^ m) for x, y, n, m in atoms]
    for i in (0, 1):
        marginal = itemgetter(i, i + 2)
        require(Counter(map(marginal, shared)) == Counter(map(marginal, separate)),
                "identical individual source/auxiliary marginals")
    require([sum(x ^ y ^ u ^ v for x, y, u, v in rows) for rows in (shared, separate)]
            == [0, len(atoms) // 2], "marginal replacement changes the joint loss")
    print("PASS binding losses: exact (2/5, 3/5) by mixing only; marginal replacement trap")


def check_parity():
    streams = []
    for q, p in ((F(1, 3), F(1, 4)), (F(1, 2), F(1, 8)), (F(1, 4), F(1, 4))):
        stream = [(int(h ^ e), int(h), int(e))
                  for h in (i < q.numerator for i in range(q.denominator))
                  for e in (i < p.numerator for i in range(p.denominator))]
        law = Law("xhn", stream)
        require(law.info("x", "h") == law.h("x") / law.h("n"), "reverse BSC rate")
        streams.append((stream, 1 - 2 * p))
    for mask in range(1, 8):
        chosen = [i for i in range(3) if mask & (1 << i)]
        votes = Counter()
        for row in product(*(s for s, _ in streams)):
            votes[tuple(t[1] for t in row), sum(row[i][0] for i in chosen) % 2] += 1
        errors = 0
        for h in product(range(2), repeat=3):
            guess = sum(h[i] for i in chosen) % 2
            require(votes[h, guess] >= votes[h, 1 - guess], f"MAP parity {mask}")
            errors += votes[h, 1 - guess]
        require(F(errors, sum(votes.values())) ==
                (1 - prod(streams[i][1] for i in chosen)) / 2, f"bias product {mask}")

    def g(k):
        return 2 ** 8 / Law("n", ((i < k,) for i in range(8))).h("n")

    # Same triple bias (1/4)^3 when using b=1/2 on 1/8 of the sites and silence otherwise.
    require(g(3) ** 8 > g(2), "strict time-sharing gain with three sensors")
    print("PASS parity: all 7 biased-bit demands; strict three-sensor time-sharing gain")


def check_residual():
    letter = [(x, x ^ (i == 0)) for x, i in product(range(2), range(4))]
    blocks, sites = [], []
    for (x, y), (a, b) in product(letter, repeat=2):
        u, v = x ^ a, y ^ b
        blocks.append((x, a, u, v))
        sites.extend(((x, y, u, v, u ^ v, (0, a)), (a, b, u, v, u ^ v, (1, x))))
    w, z = Law("xauv", blocks), Law("xyuvzq", sites)
    half = F(2 ** w.n)

    def defect(outside):
        return w.cond("xa", outside) / z.cond("x", outside + "q")

    full = defect("uv")
    require(1 < full <= z.info("x", "xy", "z"), "positive residual with V=X")
    cuts = []
    for inside, outside in (("u", "v"), ("v", "u"), ("uv", "")):
        obs = inside.translate(str.maketrans("uv", "xy"))
        f = z.info(obs, inside, outside + "q")
        require(defect(outside) >= 1 and half ** len(inside) * full >= f * defect(outside),
                f"signed defect bound on {inside}")
        cuts.append(f)
    a, b, joint = cuts
    require(joint >= a * b, "supermodularity")
    paid = max(max(1, a / half) * max(1, b / half), joint / half ** 2)
    require(1 < paid == max(a / half, b / half, joint / half ** 2) <= full,
            "one total charge suffices and a repair is necessary")
    rectangles = [set(product(s, t)) for s, t in product(((0,), (1,), (0, 1)), repeat=2)]
    require(all(len(r) == 1 for r in rectangles if len({x ^ y for x, y in r}) == 1),
            "Korner-Marton zero-loss singleton rectangles")
    print("PASS residual comparison: signed cuts, one nonzero total repair, full-support XOR")


def check_lossless_anchor():
    # Both sensors contain the same N and an independent noisy reading of T.
    letters = [(t, n, 2 * (t ^ (i == 0)) + n, 2 * (t ^ (j == 0)) + n)
               for t, n, i, j in product(range(2), range(2), range(3), range(3))]
    cuts = (("", ""), ("u", "x"), ("v", "y"), ("uv", "xy"))
    strict = False
    for f, g in product(range(16), repeat=2):
        law = Law("tnxyuv", ((t, n, x, y, (f >> x) & 1, (g >> y) & 1)
                             for t, n, x, y in letters))
        require(law.info("xu", "yv", "tn") == 1, "helper separator")
        budget = law.info("n", "xy", "t")
        lower, upper = [], []
        for inside, obs in cuts:
            outside = "".join(i for i in "uv" if i not in inside)
            price = 2 ** (law.n * len(inside) // 4)
            local = prod(law.info(x, u, "tn") for u, x in zip(inside, obs))
            extra = law.info("n", inside, "t" + outside)
            direct = law.cond("t", outside) * local
            product_cost = law.cond("t", "uv") * law.info(obs, inside, outside)
            require(direct * extra == product_cost, f"helper cut expansion {inside}")
            require(law.info(obs, inside, "t" + outside) == local * extra,
                    f"anchor-only cut {inside}")
            lower.append(direct / price)
            upper.append(product_cost / price)
            for i, j in ("uv", "vu"):
                increments = {i: law.info("n", i, "t"), j: law.info("n", j, "t" + i)}
                require(extra <= prod(increments[k] for k in inside)
                        <= prod(increments.values()) <= budget, "simultaneous helper repair")
        require(max(lower) <= max(upper) <= max(lower) * budget, "same-cap width")
        strict |= max(lower) < max(upper)
    require(strict, "some individual kernel has a positive penalty at quarter caps")

    block = Law("abc", ((a, b, a ^ b) for a, b in product(range(2), repeat=2)))
    require(block.cond("ab", "c") == 2 ** block.n
            and block.cond("a", "c") * block.cond("b", "c") == 4 ** block.n,
            "block equivocation differs from letter log loss")
    print("PASS fixed caps and lossless anchor: 256 kernel pairs, both orders, block/letter gap")


def check_posterior_floor():
    # A and B append independent nuisance bits to their sufficient classes X,Y.
    letters = [(t, t ^ (i == 0), t ^ (j == 0), r, s)
               for t, i, j, r, s in product(range(2), range(3), range(3), range(2), range(2))]
    attained = 0
    for f, g in product(range(16), repeat=2):
        rows = []
        for t, x, y, r, s in letters:
            a, b = 2 * x + r, 2 * y + s
            rows.append((t, x, y, a, b, (f >> a) & 1, (g >> b) & 1))
        law = Law("txyabuv", rows)
        floor = law.cond("t", "uv") == law.cond("t", "ab")
        require(floor == (law.cond("x", "u") == law.cond("y", "v") == 1),
                "posterior classes necessary and sufficient")
        if floor:
            attained += 1
            require(law.info("a", "u", "v") == law.cond("x", "y")
                    and law.info("b", "v", "u") == law.cond("y", "x")
                    and law.info("ab", "uv") == law.h("xy"), "floor class cuts")
    require(attained == 4, "two relabelings of each sufficient bit")
    erased = Law("tu", ((t, tuple(t if keep else None for keep in mask))
                         for t in range(2) for mask in product(range(2), repeat=3)))
    require(erased.cond("t", "u") == 2 ** (erased.n // 8), "three simultaneous erasures")
    print("PASS log-loss floor: 4 of 256 binary table pairs; class cuts and erasure witness")


def check_private_history():
    bits = range(2)
    for first, second, policy in product(range(16), range(4), range(16)):
        rows = []
        for m, n, i, j in product(bits, bits, range(3), range(3)):
            a, c = (first >> (2 * m)) & 1, (first >> (2 * m + 1)) & 1
            b = (second >> n) & 1
            o = b ^ (i == 0)
            d = (policy >> (2 * n + o)) & 1
            rows.append((m, n, a, b, c, d, o, d ^ (j == 0),
                         (b, a ^ (i == 0)), (d, c ^ (j == 0))))
        t = Law("mnabcdopyz", rows)
        require(t.info("m", "bdop", "n") == t.info("ac", "bd") == 1, "own-history law")
        require(t.info("mn", "yz") <= t.info("ab", "y") * t.info("cd", "z"),
                "adaptive sum cut")
        require(t.info("n", "yz", "m") <= t.info("b", "y", "a") * t.info("d", "z", "c"),
                "second-user cut")
    coupling = Law("antyc", ((a, n, t, (n, a ^ n), (n, a ^ t))
                              for a, n, t in product(bits, repeat=3)))
    require(coupling.info("a", "y") == 2 ** coupling.n and coupling.info("a", "c") == 1,
            "forwarding the first mask versus forwarding an independent one")
    row = Law("aboy", ((a, b, a ^ n, b ^ n) for a, b, n in product(bits, repeat=3)))
    require(row.info("o", "y", "a") == 1 < row.info("o", "y", "ab"),
            "averaged independence is not row independence")
    print("PASS private feedback: 1024 two-use strategies, both cuts, coupling and row traps")


def check_tapes():
    bits = range(2)
    correlated = False
    for f, g in product(range(16), repeat=2):
        rows = []
        for m, n, l, k, i, j in product(bits, repeat=6):
            a, b = (f >> (2 * m + l)) & 1, (g >> (2 * n + l)) & 1
            rows.append((m, n, l, k, a, b, m ^ n ^ (i & l), a ^ b ^ (j & k)))
        law = Law("mnlkabxy", rows)
        # Y is the input XOR through crossover 1/4; a uniform XOR maximizes H(Y).
        ordinary = law.info("mn", "x")
        charge = law.info("l", "x", "mn")
        require(ordinary > 1 and charge > 1 and ordinary * charge == 2 ** (law.n // 2),
                "shared tape allowance")
        require(law.info("a", "b", "l") == 1, "product given the shared past")
        correlated |= law.info("a", "b") > 1
        require(law.info("mn", "l", "x") <= charge
                and law.info("mn", "y", "xl") <= ordinary
                and law.info("mn", "k", "xly") <= charge, "chronological tape increments")
        informed = law.info("mn", "x", "l")
        require(law.info("mn", "xy") <= law.info("mn", "xlyk") <= informed ** 2
                and ordinary <= informed <= ordinary * charge, "informed-decoder bracket")
    require(correlated, "current inputs need not be independent unconditionally")

    # k=w=1. With P=0 the whole E,D rectangle is selectable, whatever the tape.
    book = {}
    for e, p, b in product(bits, repeat=3):
        row = Counter((e, b ^ (p & e), p ^ tape[e]) for tape in product(bits, repeat=2))
        require(max(row.values()) == 2, "uniform row-atom cap")
        book[e, p, b] = row
        if not p:
            require({y[:2] for y in row} == {(e, b)}, "masked rectangle decodes without tape")
    mass = sum(max(row[y] for row in book.values()) for y in product(bits, repeat=3))
    require(F(mass, 4 * len(book)) == F(4, len(book)), "overloaded optimal success count")
    print("PASS tapes: 256 shared-history policies; masked zero-error rectangle and atom count")


def check_two_slot():
    # Enumerate every bit allocation on the sum face. Subbooks give the interior.
    books = trials = loads = 0
    for n, w in ((1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (3, 1)):
        pairs = tuple(product(range(1 << w), repeat=2))
        tapes = tuple(product(pairs, repeat=n))
        for delay in range(1, n + 1):
            face = set()
            widths = (1,) * delay + (w,) * (n - delay)
            for allocation in product(*(range(j + 1) for j in widths)):
                a, b = n + sum(allocation), n * w - sum(allocation)
                owners = {}
                for first, second in product(range(1 << a), range(1 << b)):
                    s = [(first >> t) & 1 for t in range(n)]
                    r, u, common = [0] * n, [0] * n, [0] * n
                    left, right = first >> n, second
                    for t, j in enumerate(allocation):
                        value = left & ((1 << j) - 1)
                        left >>= j
                        if t < delay:
                            r[t] = value
                        else:
                            r[t] = s[t - delay]
                            u[t - delay] = value
                        common[t] = (right & ((1 << (w - j)) - 1)) << j
                        right >>= w - j
                    require(left == right == 0, "two-slot message lengths")
                    for tape in tapes:
                        word = []
                        for t, j in enumerate(allocation):
                            slots = (0, 1) if t < delay else tape[t - delay]
                            d = common[t] | (slots[r[t]] & ((1 << j) - 1))
                            word.append((s[t], d, u[t] ^ tape[t][s[t]]))
                        label = first, second
                        require(owners.setdefault(tuple(word), label) == label,
                                "two-slot output collision")
                        trials += 1
                require(len(owners) == 1 << (n * (1 + 2 * w)), "missing two-slot output")
                face.add((a, b))
                books += 1

            cap_a, cap_b, total = n + delay + (n - delay) * w, n * w, n * (1 + w)
            for ka, kb in product(range(total + 3), repeat=2):
                kept = max(min(ka, a) + min(kb, b) for a, b in face)
                deficit = max(0, ka - cap_a, kb - cap_b, ka + kb - total)
                require(F(1 << kept, 1 << (ka + kb)) == F(1, 1 << deficit),
                        f"two-slot success {n, w, delay, ka, kb}")
                loads += 1

    # One use, w=2. U only shifts a uniform mask; the distinguishable labels
    # are determined by (S,T_R). Repeated (S,R) or slot pairs cannot help.
    best = max(len({(s, slots[r]) for s, r in first for slots in second})
               for first in combinations(product(range(2), repeat=2), 3)
               for second in combinations(product(range(4), repeat=2), 3))
    require(best == 7, "three-by-three books do not attain the eight-output bound")
    print(f"PASS two-slot: {books} books, {trials} trajectories, {loads} loads; 3x3 optimum 7/9")


def check_cribbing():
    accepted = 0
    for table in product(range(2), repeat=6):
        first, second = table[::2], table[1::2]
        same = all((first[i] == first[j]) == (second[i] == second[j])
                   for i, j in combinations(range(3), 2))
        graph = set(zip(first, second))
        require(same == (len(set(first)) == len(graph) == len(set(second))), "relabeling")
        accepted += same
    require(accepted == 16, "constant partitions among binary-output 3 by 2 tables")

    # Check elimination of the forwarded rate at quarter-bit points. U is fair
    # given Q, hence min(R_A,H(U|Q)) is on this grid, not an approximate search.
    for mask, copy_q in product(range(256), (False, True)):
        rows = []
        for q, u, p, r in product(range(2), repeat=4):
            a, b = 2 * u + p, q if copy_q else r
            rows.append((q, u, a, b, (u ^ b, (mask >> (2 * a + b)) & 1)))
        t = Law("quaby", rows)
        h = t.cond("u", "q")
        pa, pb = t.info("a", "y", "buq"), t.info("b", "y", "aq")
        ps, total = t.info("ab", "y", "uq"), t.info("ab", "y")
        grid = [F(2 ** (i * t.n // 4)) for i in range(9)]
        for a, b in product(grid, repeat=2):
            closed = a <= h * pa and b <= pb and a * b <= min(h * ps, total)
            split = b <= pb and a * b <= total and any(
                c <= min(a, h) and a <= c * pa and a * b <= c * ps for c in grid)
            require(closed == split, f"crib rate elimination {mask, copy_q, a, b}")

    # Y=B, O=D if C=B, else 0. Joint prior C=B and a three-use forwarding code.
    trits = range(3)
    joint = Law("aboy", (((b, d), b, d, b) for b, d in product(trits, repeat=2)))
    require(joint.info("ab", "y") == joint.cond("o", "b") == 3 ** joint.n,
            "joint-input relay cuts")
    for message in product(trits, repeat=2):
        b, decoded = 0, []
        for d in message + (0,):
            c = b
            decoded.append(b)
            b = d if c == b else 0
        require(tuple(decoded[1:]) == message, "strictly causal trit forwarding")
    print("PASS cribbing: 64 partition tests, 512 region/split comparisons, ternary relay axis")


def check_ordered_crib():
    # Output the common bit on agreement and an independent fair bit otherwise.
    pairs = list(product(range(2), repeat=2))
    examples = 0
    for inputs in combinations_with_replacement(pairs, 4):
        law = Law("abey", ((a, b, a != b, a if a == b else coin)
                           for a, b in inputs for coin in range(2)))
        mismatches = sum(e for _, _, e, _ in law.rows)
        total = law.info("ab", "y")
        conditional = law.cond("b", "a")
        require(total <= 2 ** (law.n - mismatches) and conditional <= law.h("e"),
                "ordered crib mismatch bounds")
        require(min(total, conditional) < 2 ** law.n, "the second rate cannot be one")
        if min(total, law.h("b")) == 2 ** law.n:
            examples += 1
            require(conditional == 1 and mismatches == 0, "spurious unconditioned rate")
    require(examples == 1, "the fair diagonal law separates the two crib formulas")
    print("PASS ordered crib: 35 quarter-grid laws, false unit rate at the fair diagonal")


if __name__ == "__main__":
    check_arc_budgets()
    check_indegree_bound()
    check_finite_md()
    check_conditional_source()
    check_binding_losses()
    check_parity()
    check_residual()
    check_lossless_anchor()
    check_posterior_floor()
    check_private_history()
    check_tapes()
    check_two_slot()
    check_cribbing()
    check_ordered_crib()
