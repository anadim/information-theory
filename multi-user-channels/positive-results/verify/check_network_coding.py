"""Exact finite checks for cat5b_network_coding.md. Run with python3 -B -I -O.

No external data, floats, randomized sampling, or optimization-sensitive
assertions. These are finite certificates, not proofs of asymptotic theorems.
"""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial, isqrt


def check(condition, witness):
    if not condition:
        raise RuntimeError(f"certificate failed: {witness}")


def confusion(rows, observations):
    masks = [0] * len(rows)
    for i, j in combinations(range(len(rows)), 2):
        if any(a != b and x == y for a, b, x, y in
               zip(rows[i], rows[j], observations[i], observations[j])):
            masks[i] |= 1 << j
            masks[j] |= 1 << i
    return tuple(masks)


@cache
def largest_compatible(masks):
    @cache
    def size(left):
        if not left:
            return 0
        i = (left & -left).bit_length() - 1
        rest = left ^ (1 << i)
        if not rest & masks[i]:
            return 1 + size(rest)
        return max(size(rest), 1 + size(rest & ~masks[i]))

    return size((1 << len(masks)) - 1)


def index_wins(lengths, sides, lanes):
    rows = list(product(*(range(1 << u) for u in lengths)))
    views = [(b if sides & 1 else None, a if sides & 2 else None) for a, b in rows]
    masks = confusion(rows, views)
    cells = [s for s in range(1 << len(rows))
             if all(not (s >> i & 1 and s & m) for i, m in enumerate(masks))]
    return max((a | b).bit_count() for a in cells for b in (cells if lanes else [0]))


def panel_wins(lengths, sides, lanes):
    # Exhaust every first-edge map, not just prefix projections. Any
    # recoding after the raw broadcast or the bypass can be done at a sink.
    rows = list(product(*(range(1 << u) for u in lengths)))
    best = 0
    for first, second in product(*(product(range(2), repeat=1 << u) for u in lengths)):
        labels = [(first[a], second[b]) for a, b in rows]
        for panel in product(range(1 << lanes), repeat=4):
            views = [((panel[2 * x + y], y if sides & 1 else None),
                      (panel[2 * x + y], x if sides & 2 else None)) for x, y in labels]
            best = max(best, largest_compatible(confusion(rows, views)))
    return best


def check_panel():
    count = 0
    for u, v, sides, h in product(range(3), range(3), range(4), range(2)):
        lengths = (u, v)
        capped = tuple(min(x, 1) for x in lengths)
        # The overlength penalty cancels exactly in *counts*.
        actual = panel_wins(lengths, sides, h)
        expected = index_wins(capped, sides, h)
        check(actual == expected, ("panel", lengths, sides, h, actual, expected))
        count += 1
    rows = list(product(range(2), repeat=5))
    views = [[(x[i - 1], x[(i + 1) % 5]) for i in range(5)] for x in rows]
    a = largest_compatible(confusion(rows, views))
    check(a == 5, ("binary pentagon", a))
    # g=(D_1-2)/2. Test the strict integer refinement without taking logs.
    x2 = F(8, a)
    d = isqrt(x2.numerator // x2.denominator)
    upper = (1 + d * (d + 1) / x2) / (2 * d + 1)
    check(upper**2 * x2 < 1, ("strict integer bound", upper))
    print(f"panel: {count} exhaustive cases; binary pentagon A=5, strict rounded bound {upper}")


def check_rounding():
    for z, degree in [(F(39, 64), 4), (F(39, 16), 6)]:
        p = sum(z**i / factorial(i) for i in range(degree + 1))
        check(144 * (p - 1)**2 > 49 * z * p**2, ("Taylor", z))
    check(1 - F(2, 5) > F(7, 12), "z >= 1")
    count = 0
    for n in range(1, 6):
        for size in range(1, 2**n + 1):
            # Old cube 2^n, storage size 'size', and b=0, so 4^g=2^n/size.
            g4 = F(2**n, size)
            for u, v in product(range(n + 3), repeat=2):
                k = max(0, u - n) + max(0, v - n)
                slack = max(0, n - u) + max(0, n - v)
                target = max(F(1), F(4)**(u - n), F(4)**(v - n),
                             F(4)**(u + v - 2 * n) * g4)
                check(target == 4**k * max(1, g4 / 4**slack), ("loss", n, size, u, v))
                threshold = 1 if g4 <= 4**slack else F(39, 64)
                r = next(i for i in range(n + 1) if 4**i >= threshold * g4)
                check(r <= (n + 1) // 2, ("pair budget", r))
                guesses = min(max(0, u - n + x) + max(0, v - n + r - x)
                              for x in range(r + 1))
                check(guesses == k + max(0, r - slack), ("split", r, u, v))
                coverage = 1 - (1 - F(size, 2**n))**(4**r)
                check(coverage**2 * target >= F(7, 12)**2 * 4**guesses,
                      ("finite cover", n, size, u, v))
                count += 1
    print(f"rounding: both rational Taylor endpoints and {count} exact cover/split cases")


def basis(length):
    for i in range(length):
        yield [int(i == j) for j in range(length)]


def suffix(schedule, charge, observations):
    out = [0] * (len(schedule) + 1)
    for i in reversed(range(len(schedule))):
        out[i] = observations[i] if schedule[i] == charge else out[i + 1]
    return out


def check_two(schedule):
    n = 1 + 2 * len(schedule)
    pairs = list(range(1, n, 2))
    for data in basis(2 * n):
        x, y = data[:n], data[n:]
        for kind, l in zip(schedule, pairs):
            if kind == "A":
                x[l + 1] = x[l]
            if kind == "B":
                y[l] = 0
        u = x[0] + sum(x[l] + x[l + 1] for kind, l in zip(schedule, pairs) if kind == "B")
        w = [u + y[0]]
        q = [w[0] - x[0]]
        for kind, l in zip(schedule, pairs):
            r = l + 1
            if kind == "-":
                w.extend([x[l] + y[l], x[r] + y[r]])
                q.extend([w[l] - x[l], w[r] - x[r]])
            elif kind == "A":
                w.extend([y[l], x[l] + y[r]])
                q.extend([w[l], w[r] - x[r]])
            else:
                seed = u - x[0] - sum(x[j] + x[j + 1] for k, j in zip(schedule, pairs)
                                      if j < l and k == "B")
                w.extend([seed + y[l], x[l] + y[r]])
                q.extend([w[l], w[r] + x[r]])
        p = [wi - yi for wi, yi in zip(w, y)]
        fx = suffix(schedule, "B", [p[l] for l in pairs])
        fy = suffix(schedule, "B", [q[l] for l in pairs])
        a, b = [p[0] - fx[0]], [q[0] - fy[0]]
        for i, (kind, l) in enumerate(zip(schedule, pairs)):
            r = l + 1
            if kind == "B":
                a.extend([p[r], fx[i] - fx[i + 1] - p[r]])
                b.extend([0, q[r] - fy[i] + fy[i + 1]])
            else:
                a.extend([p[r] if kind == "A" else p[l], p[r]])
                b.extend(q[l:r + 1])
        check((a, b) == (x, y), ("two guards", schedule, data))


def check_three(schedule):
    n = 2 + 2 * len(schedule)
    pairs = list(range(2, n, 2))
    for data in basis(3 * n):
        a, y, z = data[:n], data[n:2 * n], data[2 * n:]
        for kind, l in zip(schedule, pairs):
            if kind == "A":
                a[l + 1] = 0
            if kind == "B":
                y[l] = 0
            if kind == "C":
                z[l] = 0

        def total(charge, start):
            return sum(a[l] + a[l + 1] for k, l in zip(schedule, pairs)
                       if k == charge and l >= start)

        u = [a[0] + total("B", 0), a[1] + total("C", 0)]
        x, t = [a[0], u[1]], a[:2]
        for kind, l in zip(schedule, pairs):
            b, d = a[l:l + 2]
            x.extend({"A": [0, b], "C": [total("C", l), d]}.get(kind, [b, d]))
            t.extend({"A": [b, b], "C": [d, b]}.get(kind, [b, d]))
        w = [xi + yi + zi for xi, yi, zi in zip(x, y, z)]
        q = [w[i] - u[i] for i in range(2)]
        second = [wi - ti for wi, ti in zip(w, t)]
        for kind, l in zip(schedule, pairs):
            r = l + 1
            if kind == "-":
                q.extend([w[l] - a[l], w[r] - a[r]])  # two raw panel letters
            elif kind == "A":
                q.extend([w[l], w[r] - t[l]])
                second[l] = w[l]
            else:
                guard = int(kind == "C")
                seed = u[guard] - t[guard] - sum(t[j] + t[j + 1]
                    for k, j in zip(schedule, pairs) if j < l and k == kind)
                if kind == "B":
                    q.extend([seed, w[r] + t[l]])
                else:
                    q.extend([w[l] - seed, w[r] - t[l]])
                    second[l:r + 1] = [w[l], w[r] + t[r]]
        aa = [wi - yi - zi for wi, yi, zi in zip(w, y, z)]
        bb = [qi - zi for qi, zi in zip(q, z)]
        cc = [si - yi for si, yi in zip(second, y)]
        ga = suffix(schedule, "C", [aa[l] for l in pairs])
        fb = suffix(schedule, "B", [q[l] for l in pairs])
        gc = suffix(schedule, "C", [cc[l] for l in pairs])
        aa[1] -= ga[0]
        bb[0] += fb[0]
        cc[1] -= gc[0]
        for i, (kind, l) in enumerate(zip(schedule, pairs)):
            if kind == "A":
                aa[l:l + 2] = [aa[l + 1], 0]
            if kind == "B":
                bb[l:l + 2] = [0, bb[l + 1] - fb[i] + fb[i + 1]]
            if kind == "C":
                aa[l] = ga[i] - ga[i + 1] - aa[l + 1]
                cc[l:l + 2] = [0, cc[l + 1] - gc[i] + gc[i + 1]]
        check((aa, bb, cc) == (a, y, z), ("three guards", schedule, data))


def check_codes():
    for a, b, r, d, i, j, k, l in product(range(2), repeat=8):
        x = a, d ^ r, b, a ^ r, b
        y = i, 0, j, k, l
        u = x[1] ^ x[0] ^ x[3]
        inner = 0, u, x[1] ^ u, x[0], x[2]
        w = [s ^ t for s, t in zip(inner, y)]
        p = [s ^ t for s, t in zip(w, y)]
        q = [s ^ (x[h] if h in (1, 3, 4) else 0) for h, s in enumerate(w)]
        check((p[3], p[4], p[2], p[1]) == (a, b, r, d), ("sharp A", x, y))
        check((q[0], q[2] ^ q[1], q[3] ^ q[1], q[4]) == (i, j, k, l), ("sharp B", x, y))
    for alphabet, test in [("-AB", check_two), ("-ABC", check_three)]:
        count = 0
        for j in range(5):
            for schedule in product(alphabet, repeat=j):
                test(schedule)
                count += 1
        print(f"padding: {len(alphabet)-1} sessions, {count} schedules, all integer basis inputs")
    for v, offset, t in product(range(1, 9), range(7), range(1, 7)):
        m = 5 * v + 6 + offset
        for ell in range(t, v * t + 1):
            c = ell + ((m * t - ell) % 2)
            d = (m * t + ell + 5) // 6
            maximum = v + 1 - ((v + 1 - m) % 2)
            check(t * (m % 2) <= c <= t * maximum and (m * t - c) % 2 == 0,
                  ("carrier parity", v, m, t, ell))
            check(d - c >= t and 3 * d - c >= (m * t - c) // 2, ("guards", v, m, t, ell))
    print("sharp five-track code: 256 tuples; panel-free carrier and guard budgets OK")


def check_variable_source():
    # (18): one old position and the third letter, both sideless, b=0,
    # one guard and one pair. The third exit is a noninjective parity map.
    for charge, width in product("AB", (1, 2)):
        winners = set()
        d_sum = inv_sum = 0
        for data in product(range(2), repeat=8 + width):
            x, y, s = list(data[:4]), list(data[4:8]), data[8:]
            label = sum(s) % 2
            if charge == "A":
                x[2] = x[1]
            else:
                y[1] = 0
            seed = x[1] ^ x[2] if charge == "B" else 0
            panel = x[0] ^ seed, x[3], label
            sent = (panel[0], panel[0] ^ x[0] if charge == "B" else 0, x[1], panel[1])
            w = tuple(i ^ j for i, j in zip(sent, y))
            p = tuple(i ^ j for i, j in zip(w, y))
            q = w[0] ^ x[0], w[1], w[2] ^ x[2], w[3] ^ x[3]
            if charge == "A":
                a, b = (p[0], p[2], 0, p[3]), q
            else:
                a = p[0] ^ p[1], p[2], p[1] ^ p[2], p[3]
                b = q[0] ^ q[1], 0, q[2] ^ q[1], q[3]
            if a + b + (panel[2],) + (0,) * (width - 1) == data:
                key = a, b, label
                check(key not in winners, ("third-exit injection", key))
                winners.add(key)
                d = 1
                for i in range(4):
                    d *= sum((w[i] if i == 1 else w[i] ^ bit) == q[i] for bit in range(2))
                d_sum += d
                inv_sum += F(1, d)
        check(len(winners) == 256 and d_sum == 512 and inv_sum == 128,
              ("two weighted counts", charge, width, len(winners), d_sum, inv_sum))
    print("variable source: both charge directions, capped/overlong, both weighted bounds tight")


def check_bridges():
    # A guard-free suffix starts with a masked old broadcast bit, not
    # an extra panel bit. The first sink can recompute it only after decoding.
    for size in range(1, 6):
        for data in basis(4 + 3 * size):
            old = data[:2]
            x = data[2:2 + 2 * size]
            y = [v for bit in data[2 + 2 * size:-2] for v in (0, bit)]
            header = sum(old) + x[-1]
            recovered = [header - x[-1] - old[1], old[1]]
            old_p = [(v + b) - b for v, b in zip(recovered, data[-2:])]
            w = [header] + [y[i] + x[i - 1] for i in range(1, len(x))]
            p = [u - v for u, v in zip(w, y)]
            q = [x[i] if i % 2 == 0 else wi for i, wi in enumerate(w)]
            check(old_p == old and p[1:] + [p[0] - sum(old_p)] == x,
                  ("masked suffix A", size, data))
            check([q[i] - q[i - 1] for i in range(1, len(x), 2)] == y[1::2],
                  ("masked suffix B", size, data))

    for charge, left, right in product("AB", range(1, 5), range(1, 5)):
        for data in basis(2 * (left + right) + 1):
            xs = data[:left + right]
            ys = data[left + right:-1]
            late = sum(xs[left:])
            x, y = (late, data[-1]) if charge == "A" else (data[-1], 0)
            panel = sum(xs[:left]) + x - late
            mid_w = panel - sum(xs[:left]) + y
            mid_p, mid_q = mid_w - y, mid_w
            p, q = [], []
            for i, (xi, yi) in enumerate(zip(xs, ys)):
                clique = range(left) if i < left else range(left, left + right)
                offset_sum = panel if i < left else x
                w = yi + offset_sum - sum(xs[j] for j in clique if j != i)
                p.append(w - yi)
                q.append(w - xi)
            a = [v - mid_p for v in p]
            d = 0 if charge == "A" else mid_q
            check(a == xs and sum(a[left:]) + mid_p == x and
                  [v - d for v in q] == ys and mid_q - d == y,
                  ("paired cliques", charge, left, right, data))
    print("guard-free path: 1-5 suffix pairs; 32 calibrated clique bridges on integer bases")


def check_shallow():
    for menus in product(range(8), repeat=3):
        exits = [[j for j in range(3) if mask >> j & 1] for mask in menus]
        for units in product(range(3), repeat=3):
            hall = True
            for subset in range(1, 8):
                used = demand = 0
                for i in range(3):
                    if subset >> i & 1:
                        used |= menus[i]
                        demand += units[i]
                if demand > 2 * used.bit_count():
                    hall = False
                    break
            choices = [combinations_with_replacement(e, d) for e, d in zip(exits, units)]
            route = any(all(sum(path.count(j) for path in paths) <= 2 for j in range(3))
                        for paths in product(*choices))
            check(hall == route, ("fractional Hall", menus, units))

    # Compare the component test to actual linear decoding over GF(4).
    times = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))
    assignments = [(0,) + tail for tail in product(range(4), repeat=3)]
    good = {}
    for directions in assignments:
        bad = [set() for _ in range(4)]
        for word in product(range(4), repeat=4):
            low = high = support = 0
            for i, x in enumerate(word):
                low ^= x
                high ^= times[directions[i]][x]
                if x:
                    support |= 1 << i
            if not low and not high:
                for i, x in enumerate(word):
                    if x:
                        bad[i].add(support ^ (1 << i))
        good[directions] = [{m for m in range(16) if all(s & m != s for s in bad[i])}
                            for i in range(4)]
    choices = [[m for m in range(16) if not (m >> i & 1)] for i in range(4)]
    for missing in product(*choices):
        group = list(range(4))
        for mask in missing:
            join = {group[i] for i in range(4) if mask >> i & 1}
            group = [min(join) if g in join else g for g in group]
        accepted = all(group[i] != group[j] for i, mask in enumerate(missing)
                       for j in range(4) if mask >> j & 1)
        linear = any(all(m in allowed[i] for i, m in enumerate(missing))
                     for allowed in good.values())
        check(accepted == linear, ("two lanes", missing))
    print("shallow: 13824 half-integral flow cases; 4096 four-position half-rate tests")


def check_gns():
    graph = {"s1": ("u0", "u1", "t2"), "s2": ("u0", "u2"),
             "u0": ("v1", "v2"), "u1": ("v0", "v1", "v2"), "u2": ("v0", "v1"),
             "v0": ("t1",), "v1": ("t2",), "v2": ("t1", "t2")}
    edges = [(x, y) for x, targets in graph.items() for y in targets]

    def paths(x, sink):
        if x == sink:
            yield frozenset()
        for y in graph.get(x, ()):
            for path in paths(y, sink):
                yield path | {(x, y)}

    def minimum_hit(family):
        return next(k for k in range(len(edges) + 1)
                    if any(all(not path.isdisjoint(cut) for path in family)
                           for cut in combinations(edges, k)))

    first, second, cross12, cross21 = [list(paths(x, y)) for x, y in
                                      (("s1", "t1"), ("s2", "t2"), ("s1", "t2"), ("s2", "t1"))]
    both = first + second
    cuts = tuple(minimum_hit(family) for family in
                 (first, second, both, both + cross12, both + cross21))
    check(cuts == (2, 2, 3, 4, 4), ("cuts", cuts))
    check(max(map(len, both + cross12 + cross21)) == 3, "depth")
    cover = {("s2", "u0"), ("s1", "u1"), ("s2", "u2"), ("u0", "v2"),
             ("v0", "t1"), ("v1", "t2"), ("v2", "t1")}
    check(all(len(path & cover) >= 2 for path in both + cross21), "fractional cut")
    pack = both + [p for p in cross21 if ("u2", "v0") in p]
    check(len(pack) == len(cover) == 7 and max(Counter(e for p in pack for e in p).values()) <= 2,
          "fractional packing")
    for a, b in [(2, 1), (1, 2)]:
        check(any(len(set().union(*pa, *pb)) == 9
                  for pa in combinations(first, a) for pb in combinations(second, b)), ("route", a, b))
    for aa, bb in product(product(range(2), repeat=5), repeat=2):
        a0, a1, a2, a3, a4 = aa
        b0, b1, b2, b3, b4 = bb
        v01, v02 = b2, (a0 ^ b0, a4, b1)
        v10, v12, v20, v21 = (a1, a2), a3, b0, (b3, b4)
        p, q = (v20, *v10), (v02[0], v12, v02[1])
        r, s, skip = (v01, *v21), (v02[0], v02[2]), a0
        check((p[0] ^ q[0], *p[1:], *q[1:]) == aa, ("width-three A", aa, bb))
        check((s[0] ^ skip, s[1], *r) == bb, ("width-three B", aa, bb))
    planes = [(-1, 0, 0), (0, -1, 0), (1, 0, 2), (0, 1, 2), (2, 1, 5), (1, 2, 5)]
    vertices = set()
    for (a, b, c), (d, e, f) in combinations(planes, 2):
        det = a * e - d * b
        if det:
            x, y = F(c * e - f * b, det), F(a * f - d * c, det)
            if all(i * x + j * y <= k for i, j, k in planes):
                vertices.add((x, y))
    check(vertices == {(0, 0), (2, 0), (2, 1), (F(5, 3), F(5, 3)), (1, 2), (0, 2)}, vertices)
    print(f"depth three: individual/routing-cover/GNS cuts {cuts}; 1024 codewords; six vertices")


def check_circuit():
    words = list(product(range(2), repeat=3))
    matrices = []
    for cols in product(range(8), repeat=3):
        table = tuple(a * cols[0] ^ b * cols[1] ^ c * cols[2] for a, b, c in words)
        if len(set(table)) == 8:
            matrices.append(table)
    check(len(matrices) == 168, "invertible matrices")
    views = [dict() for _ in range(4)]
    for x, y, t, u in product(range(8), repeat=4):
        a, d = x ^ y, t ^ u
        b = t ^ matrices[a * 8 + d][x]
        for table, side, demand in zip(views, (t, u, y, x), (x, y, t, u)):
            slot = table.setdefault((a, d, b), {})
            check(slot.setdefault(side, demand) == demand, ("cycle", a, d, b, side))
    for table in views:
        responses = {tuple(row[j] for j in range(8)) for row in table.values()}
        check(len(responses) == 512, "transcript compression")
        check(all(sum(x == y for x, y in zip(f, g)) <= 4
                  for f, g in combinations(responses, 2)), "affine response separation")

    # Three parallel points, two shares per point. The all-equal line and
    # its complementary shifts give a perfect simultaneous side-loss code.
    neighbors = [(3, 4), (5, 6), (7, 8), (4, 1), (3, 2), (6, 0), (5, 2), (8, 0), (7, 1)]
    for row in product(range(2), repeat=9):
        panel = [0] + [x ^ row[0] for x in row[1:]]
        for i, side in enumerate(neighbors):
            for j in side:
                check(row[j] ^ panel[j] ^ panel[i] == row[i], ("erasure", row, i, j))
    print("circuit: 4096 fixed-encoder inputs, 512 responses per port; 512 side-erasure inputs")


def check_arrays():
    rows = [(x,) * 4 for x in range(7)]
    for pattern in [(None, 0, 1, 3), (0, None, 2, 1), (0, 1, None, 5), (0, 6, 5, None)]:
        for j, x in product(range(3), range(7)):
            rows.append(tuple(7 + j if d is None else (x + 2**j * d) % 7 for d in pattern))
    rows.extend((x + 7, y + 7, (x + y) % 3 + 7, (x - y) % 3 + 7)
                for x, y in product(range(3), repeat=2))
    for i, j in combinations(range(4), 2):
        check(len({(r[i], r[j]) for r in rows}) == len(rows) == 100, ("order ten", i, j))

    points = set("12345678")
    blocks = dict(A=set("56"), B=set("78"), C=set("12"), D=set("34"))
    bad = [blocks[i] | blocks[j] for i, j in combinations("ABCD", 2) if i + j != "AB"]

    def rank(s):
        return min(4, len(s)) - int(s in bad)

    circuits = {frozenset(s) for k in (4, 5) for s in map(set, combinations(points, k))
                if rank(s) < k and all(rank(s - {x}) == k - 1 for x in s)}
    check(Counter(map(len, circuits)) == {4: 5, 5: 36}, "Vamos circuits")
    requests = ("1256", "25678", "35678", "4123", "51378", "6345", "72356", "8127", "8347")
    check(all(frozenset(r) in circuits for r in requests), "nine retained requests")
    for start in ("AB", "ACD", "BCD"):
        known = set().union(*(blocks[i] for i in start))
        for _ in points:
            known.update(r[0] for r in requests if set(r[1:]) <= known)
        check(known == points, ("spanning set", start))

    # Encode each exact four-atom entropy as c + d log_2(3).
    atoms = [(a, b, a & b, a | b) for a, b in product(range(2), repeat=2)
             for _ in range(1 + (a == b))]
    for mask in range(1, 16):
        s = {i for i in range(4) if mask >> i & 1}
        counts = Counter(tuple(row[i] for i in sorted(s)) for row in atoms)
        c = d = F(1)
        for k in counts.values():
            two = (k & -k).bit_length() - 1
            three = int(k % 3 == 0)
            check(2**two * 3**three == k, ("atom mass", k))
            c -= F(k * two, 6)
            d -= F(k * three, 6)
        parity = sum(min(2, len(s & p)) for p in ({0, 1, 2}, {0, 1, 3}))
        common = sum(bool(s & p) for p in ({0, 2, 3}, {1, 2, 3}))
        pair = sum(bool(s & {i, j}) for i, j in product((0, 1), (2, 3)))
        c += common - F(2, 3) * (1 + parity)
        d += F(1 + parity - common, 2)
        top = len(s) >= 3 or s == {0, 1}
        check(1 + pair + common + parity == (11 if top else 3 * (1 + len(s))),
              ("linear witness", s))
        check((c, 2 * d) == ((-1, 5) if top else (0, 1 + len(s))),
              ("four-atom witness", s, c, d))
    check(3**19 > 2**30 and 4 * 24**34 < 25**34 and 4 * 24**33 > 25**33,
          "join and clone-power margins")
    print("arrays: order-ten projections; 41 circuits, nine requests, 15 exact witness entropies")


def check_priced():
    # (39) with v=4, b=2, old clique, t=4. Each bit mask represents
    # a linear form in all the independent data bits, not a random input.
    def symbols(start, size):
        return [1 << i for i in range(start, start + size)]

    first, second = symbols(0, 169), symbols(169, 169)
    label = second[:4]
    x = [first[i:i + 4] for i in (0, 4, 8)]
    x.append([a ^ b ^ c ^ d for a, b, c, d in zip(*x, label)])
    pads = [second[i:i + 4] for i in range(4, 68, 4)]
    masks, ends = [], []
    for i, row in enumerate(x):
        state = row
        for pad in pads[4 * i:4 * i + 4]:
            w = [a ^ b for a, b in zip(state, pad)]
            masks.append(w)
            state = [a ^ b for a, b in zip(w, pad)]
        ends.append(state)
    left_w, left_end = first[12:14] + second[68:74], first[12:14] + second[74:80]
    right_w = first[14:22]
    ends += [row[i:i + 4] for row in (left_end, right_w) for i in (0, 4)]
    visits = [(h, h) for h in range(4)] + list(product(range(4, 8), range(4))) + [(4, 4), (5, 4)]
    visible, prices = {}, []
    for j, (i, h) in enumerate(visits):
        y = second[80 + 4 * j:84 + 4 * j]
        f = [a ^ b for a, b in zip(ends[i], y)]
        ends[i] = [a ^ b for a, b in zip(f, y)]
        q = [a ^ b for a, b in zip(f, ends[i])]
        prices.extend(q)
        if i == h < 4 or h == 4:
            visible[i] = [a ^ b for a, b in zip(f, q)]
    inferred = [a ^ b ^ c ^ d for a, b, c, d in zip(*(visible[i] for i in range(4)))]
    left = visible[4] + visible[5]
    aux = inferred[:2] + left_w[2:] + inferred[2:] + left[2:]
    decoded_label = aux[:2] + aux[8:10]
    answers = []
    for j, w in enumerate(masks):
        other = [visible[i] for i in range(4) if i != j // 4]
        answers.extend(a ^ b ^ c ^ d ^ e for a, b, c, d, e in zip(w, decoded_label, *other))
    panel = first[22:] + second[168:]
    a = sum(ends[:3], []) + ends[4][:2] + ends[6] + ends[7] + panel[:-1]
    b = decoded_label + answers + aux[2:8] + aux[10:] + prices + panel[-1:]
    check(len(panel) == 148 and (a, b) == (first, second), "priced two-unicast block")
    print("priced two-unicast: 169 bits each at width 4, against routing rate 42")


def check_types():
    n = 3
    words = list(product(range(2), repeat=n))
    weight = {(x, y): F(3**sum(a == b for a, b in zip(x, y)), 4**n)
              for x, y in product(words, repeat=2)}
    classes = {}
    for x, y in weight:
        counts = tuple(sum((u, v) == pair for u, v in zip(x, y))
                       for pair in product(range(2), repeat=2))
        classes.setdefault(counts, []).append((x, y))
    factors = []
    for pairs in classes.values():
        inp, out = (Counter(pair[i] for pair in pairs) for i in range(2))
        check(len(set(inp.values())) == len(set(out.values())) == 1, "type biregularity")
        k = next(iter(inp.values()))
        p = F(k, len(out))
        labels = (len(out) + k - 1) // k
        h = 1 - (1 - p)**labels
        mu = k * weight[pairs[0]]
        chance = sum(comb(labels - 1, j) * p**j * (1 - p)**(labels - 1 - j) / (j + 1)
                     for j in range(labels))
        check(chance == h / (labels * p) and min(chance, h) >= F(1, 2), ("priority", pairs))
        factors.append((labels, mu * chance, mu / h))
    for m in range(1, len(words) + 1):
        # ML decisions on each distinct codebook, no reliance on type bounds.
        optimum = max(sum(max(weight[x, y] for x in code) for y in words) / m
                      for code in combinations(words, m))
        lo = max(min(1, F(l, m)) * a for l, a, b in factors)
        hi = sum(min(1, F(l, m)) * b for l, a, b in factors)
        check(lo <= optimum <= hi, ("type sandwich", m, lo, optimum, hi))
    print(f"noisy edge: {len(classes)} supported joint types; all 8 message counts at width three")


if __name__ == "__main__":
    check_panel()
    check_rounding()
    check_codes()
    check_variable_source()
    check_bridges()
    check_shallow()
    check_gns()
    check_circuit()
    check_arrays()
    check_priced()
    check_types()
    print("PASS: exact finite network-coding certificates")
