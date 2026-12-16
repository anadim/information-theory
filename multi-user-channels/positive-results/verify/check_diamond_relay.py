#!/usr/bin/env python3
"""Finite certificates for the separate-relay and partial-DF results.

Run with python3 -B -I -O. No input files, external libraries or floats.
These finite checks are not a proof of the asymptotic theorems or a Lean run.
"""

from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import comb, isqrt, prod


def check(ok, detail):
    if not ok:
        raise ArithmeticError(detail)


def ln_unit(x):
    """Enclose ln(x) on [1,2] by the positive atanh series and its tail."""
    check(1 <= x <= 2, "logarithm range reduction")
    t = (x - 1) / (x + 1)
    lo = 2 * sum(t**i / i for i in range(1, 65, 2))
    return lo, lo + 2 * t**65 / (65 * (1 - t*t))


LN2 = ln_unit(Q(2))


def log2(x):
    x = Q(x)
    check(x > 0, "logarithm domain")
    k = x.numerator.bit_length() - x.denominator.bit_length()
    if x < Q(2)**k:
        k -= 1
    lo, hi = ln_unit(x / Q(2)**k)
    return k + lo / LN2[1], k + hi / LN2[0]


def linear(offset, *terms):
    lo = hi = Q(offset)
    for a, (l, h) in terms:
        lo += min(a*l, a*h)
        hi += max(a*l, a*h)
    return lo, hi


def binary(p):
    check(0 < p < 1, "interior entropy witness required")
    return linear(0, (-p, log2(p)), (p - 1, log2(1 - p)))


def grid(rows, expected, sizes):
    """Enumerate local binary readers and all (possibly repeated) source words."""
    words = list(product(range(2), repeat=len(sizes)))
    labels = list(product(*(range(s) for s in sizes)))
    n = len(labels)
    denom = sum(rows[0])
    check(all(len(row) == len(words) and sum(row) == denom for row in rows), "rows")
    optimum = 0
    for maps in product(*(list(product(range(s), repeat=2)) for s in sizes)):
        cells = [[0] * n for _ in rows]
        for j, y in enumerate(words):
            cell = labels.index(tuple(f[bit] for f, bit in zip(maps, y)))
            for x, row in enumerate(rows):
                cells[x][cell] += row[j]
        peak = sum(map(max, zip(*cells)))
        optimum = max(optimum, peak)
        private = max(sum(cells[x][i] for i, x in enumerate(enc))
                      for enc in product(range(len(rows)), repeat=n))
        check(peak == private, ("private success", maps))
        for m in (n, n + 1):
            # The decoder makes an ML choice *among encoded words* in each cell.
            best = max(sum(map(max, zip(*(cells[x] for x in enc))))
                       for enc in product(range(len(rows)), repeat=m))
            check(peak == best, ("diamond success", m, maps))
    check(Q(optimum, denom) == expected, ("peak sum", optimum, denom, expected))


def finite_grids():
    grid(((9, 3, 3, 1), (1, 3, 3, 9)), Q(3, 2), (2, 2))
    grid(((3, 0, 0, 1), (1, 0, 0, 3)), Q(3, 2), (2, 2))
    grid(((1, 0, 0, 1), (0, 1, 1, 0)), 2, (2, 2))
    grid(((1, 1, 1, 1), (1, 1, 1, 1)), 1, (2, 2))
    grid(((1, 0, 0, 0), (0, 0, 0, 1)), 2, (1, 2))
    parity = [[int(y.bit_count() % 2 == x) for y in range(8)] for x in range(2)]
    grid(parity, 2, (2, 2, 2))
    grid(parity, 1, (2, 1, 2))
    for row in parity:
        for omitted in (1, 2, 4):
            check(all(row[y] + row[y ^ omitted] == 1 for y in range(8)),
                  "a two-arm observer sees the uniform product")
    for k in range(2, 9):
        mask = (1 << k) - 1
        rows = [(2*x, 2*x ^ mask) for x in range(1 << (k-1))]
        for x, row in enumerate(rows):
            for i in range(k):
                check(sum((y >> i) & 1 for y in row) == 1, "nonuniform marginal")
            for y in row:
                check((y ^ ((y & 1)*mask)) >> 1 == x, "common-mask decoder")
        peaks = sum(max(row.count(y) for row in rows) for y in range(1 << k))
        check(Q(peaks, 2) == len(rows) == 2**(k-1), "sharp coupling factor")
    for matrix in product(range(8), repeat=3):
        image = {sum(((a & x).bit_count() % 2) << i for i, a in enumerate(matrix))
                 for x in range(8)}
        counts = [len({y & mask for y in image}) for mask in range(8)]
        for pipes in range(8):
            cut = min(counts[s] << (pipes & ~s).bit_count() for s in range(8))
            split = max(counts[s] for s in range(8)
                        if not (s & ~pipes) and counts[s] == 1 << s.bit_count())
            check(split == counts[pipes] == cut, ("three-arm rank", matrix, pipes))
    print("PASS full grids, zero pipes, masks for k=2..8 and 4096 deterministic three-arm tests")


def erasure_factors():
    # Each output tuple either identifies the bit or leaves the fair prior unchanged.
    for k, d in product(range(1, 9), (2, 3, 8, 32)):
        row = Counter()
        for x, flags in product(range(2), product(range(2), repeat=k)):
            received = tuple(x if flag else 2 for flag in flags)
            row[x, received] += (d - 1)**flags.count(0)
        total = sum(row.values())
        check(total == 2*d**k, "erasure experiment mass")
        ambiguity = 0
        for y in {y for _, y in row}:
            a, b = row[0, y], row[1, y]
            if a and b:
                check(a == b, "ambiguous erasure posterior is not uniform")
                ambiguity += a + b
        pooled = 1 - Q(ambiguity, total)
        one = Q(sum(w for (_, y), w in row.items() if y[0] != 2), total)
        estimate = 2*k*one / (k + 1)
        check(pooled == 1 - (1 - one)**k and one <= pooled <= k*one,
              ("best arm and pooled rates", k, d))
        check((k+1)*abs(estimate-pooled) <= (k-1)*pooled, "relative estimator")
        check(0 <= k*one - pooled <= comb(k, 2)*one**2, "rare survival limit")
    print("PASS 32 product erasure trials: best-arm rate, pooled rate and relative estimator")


def partitions(n):
    if n == 0:
        yield ()
        return
    for prefix in partitions(n - 1):
        for label in range(max(prefix, default=-1) + 2):
            yield prefix + (label,)


def power_sums():
    # At two sites (N,N xor X) has four equally likely masks. Enumerate all
    # reader partitions. For lambda=1/2, each row contributes a square root.
    scale = 1 << 56
    attained = [False] * 3
    for f, g in product(partitions(4), repeat=2):
        tables = [Counter((f[y], g[y ^ x]) for y in range(4)) for x in range(4)]
        peaks = [[max(row[a, b] for row in tables) for b in set(g)] for a in set(f)]
        for i, (power, limit) in enumerate(((2, 2), (3, 1), (4, 1))):
            lo = hi = 0
            for row in peaks:
                radicand = scale**2 * sum(x**power for x in row)
                root = isqrt(radicand)
                lo += root
                hi += root + (root**2 != radicand)
            target = limit * scale * 2**power
            check(hi <= target, ("unrestricted transform", f, g, power))
            attained[i] |= lo == target
    check(all(attained), "missing transform witnesses")
    print("PASS two-use XOR power maxima at lambda=1/2: 2, 1, 1")


def resampling():
    # For a cell C, exponentiate the negative-log prediction bound pointwise
    # in the *designated input and cell*, averaging over the unrestricted row.
    n = 3
    size = 1 << n
    den = 4**n
    for inverse_t in (1, 2, 4):
        d = inverse_t
        for normalized in (False, True):
            if normalized and d != 4:
                continue
            same, other = (7, 1) if normalized else (4*d - 1, 3)
            kernel = [[same**(n - (y ^ z).bit_count()) * other**(y ^ z).bit_count()
                       for z in range(size)] for y in range(size)]
            total = (same + other)**n
            check(all(sum(row) == total for row in kernel), "predictor normalization")
            cost = 2**(14*n*den) if normalized else Q(total, (4*d)**n)**den
            for mask in range(1, 1 << size):
                cell = [z for z in range(size) if mask >> z & 1]
                masses = [sum(row[z] for z in cell) for row in kernel]
                for x in range(size):
                    w = [3**(n - (x ^ y).bit_count()) for y in range(size)]
                    mass = Q(sum(w[z] for z in cell), den)
                    geom = Q(prod(a**b for a, b in zip(masses, w)), total**den)
                    check(geom * cost >= mass**(den*d), ("cell prediction", x, mask, d))
    for b, total in ((1, 1), (2, 11), (7, 50)):
        for distance in (Q(1, 8), Q(14*total, b), Q(16*total, b)):
            t = min(distance / (28*total), Q(1, 2*b))
            phi = (distance**2 / (56*total) if b*distance <= 14*total
                   else (b*distance - 7*total) / (2*b*b))
            check(phi == t*(distance - 14*t*total), "inverse envelope branches")
    print("PASS 8160 designated BSC cells/inputs/parameters and both inverse branches")


def list_extraction():
    good = [(a, b) for a, b in product(range(8), repeat=2) if a ^ b < 6]
    posterior = [Counter() for _ in range(8)]
    for a, _ in good:
        for old, new in product(range(2), repeat=2):
            posterior[a ^ new][a ^ old] += (3 - 2*old) * (3 - 2*new)
    lists = []
    for j, row in enumerate(posterior):
        total = sum(row.values())
        check(Q(row[j], total) == Q(5, 8) and Q(row[j ^ 1], total) == Q(3, 8),
              "old and fresh noise must be independent")
        lists.append({v for v in row if 4*row[v] >= total})
    bins = list(product(range(8), repeat=2))
    avoid = [sum(s.isdisjoint(w) for w in bins) for s in lists]
    wins = 0
    for left, right in product(bins, repeat=2):
        for a, b in zip(left, right):
            if (a, b) in good:
                check(a in lists[a] and a in lists[a ^ 1], "designated label missing")
                wins += avoid[a] * sum(b not in w for w in bins)
                break
    success = Q(wins, len(bins)**4)
    bound = (1 - Q(len(good), 64))**2 + Q(2*(max(map(len, lists)) + 1), 8)
    check(success == Q(6615, 16384) and 1 - success <= bound == Q(13, 16),
          ("list conversion", success, bound))
    print("PASS same-position list extraction: success 6615/16384, error bound 13/16")


def finite_attainment():
    for n, expected in ((1, 15), (2, 247)):
        k = 4**n
        degrees = sorted((prod(row) for row in product([5] + [1]*11, repeat=n)),
                         reverse=True)
        loads = [degrees[0]] + [0]*(k - 1)
        for size in degrees[1:]:
            loads[min(range(1, k), key=loads.__getitem__)] += size
        check(sum(degrees) == k*k and sum(a*a for a in degrees) == 36**n, "row moments")
        check(sum(min(k, a) for a in loads) == k*k - degrees[0] + k == expected,
              ("heavy row witness", loads))
    edges = list(combinations(range(4), 2))
    for t in (1, 3, 8):
        for e in edges:
            check(sum(Q(len(set(e) & set(f)), 2)**t for f in edges) == 1 + Q(4, 2**t),
                  "weak-edge overlap")
    best = [0]*6
    for f, g in product(partitions(4), partitions(6)):
        if max(f) > 1:
            continue
        rows = [Counter((f[x], g[i]) for i, e in enumerate(edges) if x in e)
                for x in range(4)]
        peak = sum(max(row[j] for row in rows) for j in product(set(f), set(g)))
        best[max(g)] = max(best[max(g)], peak)
    check(best == [6, 8, 9, 10, 10, 10], ("K4 one-use peaks", best))
    rectangles = [set(product(e, f)) for e, f in product(edges, repeat=2)]
    points = list(product(range(4), repeat=2))
    for r in range(5):
        for group in combinations(points, r):
            check(sum(not box.isdisjoint(group) for box in rectangles) <= 6*r + 6,
                  ("rectangle coverage", group))
    classes = [{p for p in points if (p[0] - p[1]) % 4 == d} for d in range(4)]
    hits = Counter(len(c & box) for c, box in product(classes, rectangles))
    check(hits == {0: 24, 1: 96, 2: 24}, ("K4 two-use classes", hits))
    check(Q(hits[1] + hits[2], 9) == Q(40, 3) > Q(best[-1], 3)**2, "strict gain")
    print("PASS heavy-row optima 15, 247; K4 peak sums and two-site witness 40/3")


def zero_error():
    for n in range(1, 6):
        for labels in range(1, 2**n + 1):
            received = set()
            for word in product(range(3), repeat=n):
                z = tuple(int(x != 0) for x in word)
                j = 0
                for x in word:
                    if x:
                        j = 2*j + x - 1
                received.add((z, j % labels))
            limit = sum(comb(n, i)*min(2**i, labels) for i in range(n+1))
            check(len(received) == limit, ("ternary conditional classes", n, labels))
    for size in range(2, 10):
        rows = [{(b, (x, u) if b == 0 else (u, x))
                 for b, u in product(range(2), range(size))} for x in range(size)]
        for left, right in combinations(rows, 2):
            check(left.isdisjoint(right), "one bit should resolve the swapped pair")
            for i in (0, 1):
                check({a[i] for a in left} & {a[i] for a in right}, "confusable marginal")
    print("PASS ternary zero-error counts through n=5 and correlated swap examples")


def entropy_power(counts):
    """For integer masses totalling N return 2^(N H); 0^0 contributes 1."""
    n = sum(counts)
    return Q(n**n, prod(a**a for a in counts))


def entropies(counts, names):
    @cache
    def h(keys):
        idx = [names.index(k) for k in keys]
        marginal = Counter()
        for record, weight in counts.items():
            marginal[tuple(record[i] for i in idx)] += weight
        return entropy_power(marginal.values())

    return h


def info(h, x, y, given=""):
    """Return 2^(N I(x;y|given)) on the common integer mass scale N."""
    return h(x + given)*h(y + given) / (h(given)*h(x + y + given))


def discarded_coin():
    for m, den in product((2, 3, 4), (2, 4)):
        size = 2**m
        count = size**2
        masses = Counter()
        for a, b in product(range(size), repeat=2):
            masses[(a, b), a, a ^ b] += den - 1
            masses[(a, b), b, a ^ b] += 1
        h = entropies(masses, "xuz")
        check(h("uz") == count**(count*den), "uniform forwarded packets")
        check(h("xuz") / h("x") == entropy_power((den-1, 1))**(count-size),
              "information loss when the coin is discarded")

        selected, fresh = Counter(), Counter()
        for u, z in product(range(size), repeat=2):
            x = u, u ^ z
            peak = max(masses[(a, a ^ z), u, z] for a in range(size))
            check(masses[x, u, z] == peak == den - (z != 0), "designated maximum")
            selected[x, u, z] += peak
            for k, weight in enumerate((den-1, 1)):
                fresh[u, (k, x[k])] += peak*weight
        win = sum(selected.values())
        check(Q(win, den*count) == 1 - Q(size-1, size*den), "grid success")
        hs, hf = entropies(selected, "xuz"), entropies(fresh, "uy")
        cross = prod(Q(den, w)**w for w in selected.values())
        check(hs("xuz") == hs("x") and cross > 1, "cross entropy is not conditional entropy")
        check(hs("uz") == Q(win, den)**win * cross, "success-law accounting")
        # The fresh scale is den*win, the distance is m/den, and XOR is known.
        b = hf("uy") / hf("y")
        check(2**(m*win) * hs("uz")**den <= count**(den*win) * b, "distance (4)")
        for d in (1, 2, 4):
            check(b <= cross**(den*d) * (1 + Q(size-1, d))**(den*win),
                  "weighted fresh prediction (11)")
    print("PASS 6 discarded-coin trials: selection, cross entropy and fresh distance")


def pdf_trials():
    # Repeat a fair bit twice. The first experiment also supplies the fresh
    # (J, Z) and (J, Y) laws for the others, which have identical marginals.
    experiments = (((9, 3, 3, 1), Q(1)), ((10, 2, 2, 2), Q(2, 3)),
                   ((12, 0, 0, 4), Q(0)))
    total = 2*16**2
    direct = Q(2**(2*total), entropy_power((3, 1))**(2*total // 4))
    ceiling = direct * 2**total
    for f in product(range(2), repeat=4):
        laws = []
        for row, rho in experiments:
            counts = Counter()
            for x, i, k in product((0, 3), range(4), range(4)):
                y = x ^ (2*(i >> 1) + (k >> 1))
                z = x ^ (2*(i & 1) + (k & 1))
                counts[x, f[y], z] += row[i]*row[k]
            check(sum(counts.values()) == total, "primitive experiment mass")
            h = entropies(counts, "xjz")
            laws.append(h)
            fresh = laws[0]
            a = h("xj") / h("x")
            b = fresh("jz") / fresh("z")
            residual = h("xjz") / h("xz")
            rate = info(h, "x", "jz")
            telescope = fresh("x") * fresh("z") / fresh("xz")
            check(h("xj") == fresh("xj") and h("xz") == fresh("xz"), "reused marginals")
            check(rate == telescope * b / residual * h("jz") / fresh("jz"), "identity (15)")
            check(telescope <= direct and b >= a >= residual >= 1, "entropy ordering")
            check(ceiling >= rate * residual and residual**rho.denominator >= a**rho.numerator,
                  ("minorization contraction", row, f))
            if rho == 1:
                for d in (1, 2, 4):
                    penalty = (1 + Q(1, 2*d))**(2*total)
                    check(b <= a**d * penalty, ("PDF fresh cost", f, d))
                    check(2**total <= (ceiling / rate)**d * penalty, ("PDF gap", f, d))
    for d in (2, 3, 8, 32):
        counts = Counter()
        for x, y, z in product(range(2), repeat=3):
            counts[x, x if y else 2, x if z else 2] += (d-1)**(2-y-z)
        h = entropies(counts, "xyz")
        check(info(h, "x", "y") == info(h, "x", "z") == 2**(2*d), "erasure PDF")
        check(info(h, "x", "yz") == 2**(2*(2*d-1)), "erasure pooled capacity")
    print("PASS 48 primitive trials: fresh identity, contraction, PDF gap; erasure ratios")


def outer_entries(h, pipe):
    first = info(h, "x", "yz", "t") / (info(h, "v", "z", "ty") * info(h, "x", "y", "tzv"))
    second = pipe * info(h, "xt", "z") / info(h, "v", "y", "xtz")
    return first, second


def regenerated_outer():
    # Two binary channels with self-interference and the same marginal rows.
    # Compare all Boolean V=f(X xor T,Y) before and after row regeneration.
    improved = False
    for noise in ((9, 3, 3, 1), (10, 2, 2, 2)):
        for mask in range(16):
            old, fresh = Counter(), Counter()
            for x, t, i in product(range(2), range(2), range(4)):
                y, z = x ^ t ^ (i >> 1), x ^ (i & 1)
                weight = (1 + (x == t))*noise[i]
                label = (mask >> (2*(x ^ t) + y)) & 1
                old[x, t, y, z, label] += 4*weight
                for flip in (0, 1):
                    label = (mask >> (2*(x ^ t) + (x ^ t ^ flip))) & 1
                    fresh[x, t, y, z, label] += (3 - 2*flip)*weight
            total = sum(old.values())
            check(sum(fresh.values()) == total, "reset mass")
            h, hf = entropies(old, "xtyzv"), entropies(fresh, "xtyzv")
            check(info(h, "v", "z", "xty") == info(hf, "v", "yz", "xt") == 1,
                  "old zero-cost and fresh PDF Markov conditions")
            tau, zeta = info(h, "v", "y", "xt"), info(h, "v", "z", "xt")
            w = info(h, "v", "y", "xtz")
            check(tau == zeta*w and w**3 >= tau**2, "row contraction")
            a, b = outer_entries(h, 1)
            a0 = info(hf, "v", "y", "t") * info(hf, "x", "z", "vt")
            b0 = info(hf, "xt", "z")
            change = (info(h, "v", "y", "t") * info(hf, "v", "z", "t")
                      / (info(hf, "v", "y", "t") * info(h, "v", "z", "t")))
            check(a*w == a0*change and b*w == b0, ("regeneration (17a)", mask))
            improved |= a > a0
            if noise[0] == 9:
                check(zeta == 1, "independent rows")
                for d in (1, 2, 4):
                    cost = tau**(d-1) * (1 + Q(1, 2*d))**total
                    check(a <= a0*cost and min(a, b) <= min(a0, b0)*cost,
                          ("product comparison (17c)", mask, d))
    check(improved, "missing nontrivial information change after reset")
    print("PASS 32 zero-cost outer trials, regeneration identity and product comparison")


def list_bound(selected, denominator, length, pipe_labels, inverse_row):
    # Two uses and four messages. Time mixing doubles the total success mass.
    total = sum(selected.values())
    check(total and total % 2 == 0, "invalid success-law count")
    scale = total // 2
    h = entropies(selected, "xtyzv")
    cross = prod(inverse_row(x, t, y, z)**weight
                 for (x, t, y, z, _), weight in selected.items())
    a = cross * h("xt") / h("xtyz")
    b = a * info(h, "v", "z", "xty")
    first, second = outer_entries(h, pipe_labels**scale)
    common = h("xt") * h("xtyzv") / (h("xtyz") * h("xtzv"))
    check(first == h("yt")*h("ztv")*common / (h("t")*h("ytv"))
          and second == h("z")*pipe_labels**scale*common, "tilted entropy expansions")
    success = Q(scale, denominator)
    charge = (1 / success)**scale
    rate = Q(4, length)**scale
    check(charge >= b >= a >= 1 and charge*min(first, second) >= rate*a,
          ("tilted list converse", length, pipe_labels))
    return success, b > a


def selected_converse():
    # Connected row without a common component: (Y, Z xor X, count/8).
    noise = ((0, 0, 2), (1, 0, 3), (1, 1, 1), (2, 1, 2))
    weights = {(y, e): w for y, e, w in noise}
    paths = []
    for x in product(range(2), repeat=2):
        for (y, e, a), (z, f, b) in product(noise, repeat=2):
            paths.append((x, (y, z), (x[0] ^ e, x[1] ^ f), a*b))
    denominator = sum(w for _, _, _, w in paths)
    y_mass = Counter()
    for y, _, weight in noise:
        y_mass[y] += weight
    mean = Q(sum(e*a for _, e, a in noise), 8)
    between = sum(Q(mass, 8)*(Q(weights.get((y, 1), 0), mass) - mean)**2
                  for y, mass in y_mass.items())
    gamma = 1 - between / (mean*(1-mean))
    rho = gamma * Q(min(y_mass.values()), 16)
    check(gamma == Q(2, 5) and rho == Q(1, 20), "connected coefficient")

    def inverse_row(x, t, y, z):
        return Q(8, weights[y, x ^ z])

    for mask in range(512):
        nominal = Counter()
        for (y, e, a), (z, f, b) in product(noise, repeat=2):
            j = (mask >> (3*y + z)) & 1
            nominal[y, e, (0, j, f)] += a*b
            nominal[z, f, (1, j, y)] += a*b
        hn = entropies(nominal, "yzv")
        check(info(hn, "v", "z", "y") == 1, "unselected Markov chain")
        ty, tz = info(hn, "y", "v"), info(hn, "z", "v")
        check(ty >= tz >= 1 and (ty/tz)**rho.denominator >= ty**rho.numerator,
              "connected contraction (17b)")
        for length in (1, 2):
            selected = Counter()
            for x, y, z, weight in paths:
                j = (mask >> (3*y[0] + y[1])) & 1
                if ((x[0] ^ z[0] ^ j), (x[1] ^ z[1])) not in ((0, 0), (1, 1))[:length]:
                    continue
                for i in range(2):
                    v = i, j, y[:i], z[i + 1:]
                    selected[x[i], 0, y[i], z[i], v] += weight
            success, broken = list_bound(selected, denominator, length, 2, inverse_row)
            if mask == sum(1 << (3*r + s) for r, s in product(range(3), repeat=2)
                           if r + s >= 2) and length == 1:
                check(success == Q(29, 64) and broken, "selection breaks conditional independence")
    print("PASS 512 connected contractions, 1024 selected list tests including p=29/64 and b>a")


def causal_lists():
    noise = (10, 2, 2, 2)

    def inverse_row(x, t, y, z):
        return Q(16, noise[2*(x ^ t ^ y) + (x ^ t ^ z)])

    for reader, decoder, length in product(product(range(2), repeat=2), range(4), (1, 2)):
        selected = Counter()
        for x, a, b in product(product(range(2), repeat=2), range(4), range(4)):
            t = (0, reader[x[0] ^ (a >> 1)])
            y = (x[0] ^ (a >> 1), x[1] ^ t[1] ^ (b >> 1))
            z = (x[0] ^ (a & 1), x[1] ^ t[1] ^ (b & 1))
            guess = (z[0] ^ ((decoder >> 1) & z[1]), z[1] ^ (decoder & z[0]))
            if x not in (guess, (1-guess[0], 1-guess[1]))[:length]:
                continue
            for i in (0, 1):
                v = (i, y[:i], z[i+1:])
                selected[x[i], t[i], y[i], z[i], v] += noise[a]*noise[b]
        list_bound(selected, 4*16**2, length, 1, inverse_row)
    print("PASS 32 strictly causal success-conditioned tests with relay self-interference")


def binary_bounds():
    check(Q(2, 3) < LN2[0] < LN2[1] < 1, "natural log of two")
    check(72 < (9 - Q(1, 4))**2 and Q(16, 3) < 8 * LN2[0], "quadratic constants")
    octal = (32, 16, 8, 4, 1, 1, 1, 1)
    check(entropy_power(octal) == 2**128, "unit octal channel")
    counts = [sum(w*octal[(i+d) % 8] for i, w in enumerate(octal)) for d in range(8)]
    check(counts == [1364, 711, 382, 213, 120, 213, 382, 711]
          and prod(w**w for w in counts) < 2**38400, "shorter equal-pipe padding bank")
    p, c = Q(1, 4), Q(1, 8)
    h, diff = binary(p), binary(2*p*(1 - p))
    direct = linear(1, (-1, h))
    deficit = linear(1, (-1, diff), (2, h))
    check(0 < log2(Q(8, 3))[0] and log2(Q(8, 3))[1] < deficit[0]
          and deficit[1] < 1 + h[0], "strict exponent/deficit/distance chain")
    check(diff[0] - h[1] > c, "destination cut is strictly smallest")
    check(Q("0.18872") < direct[0] < direct[1] < Q("0.18873"), "direct rate")

    # Expand the nonnegative polynomial certificate coefficient by coefficient.
    poly = Counter({0: Q(3, 20)})
    for factor, terms in ((1, (-Q(3, 2), 0, 1)), (15, (-Q(6, 5), 1))):
        for i, a in enumerate(terms):
            for j, b in enumerate(terms):
                poly[i + j] += factor*a*b
    check([poly[i] for i in range(5)] == [24, -36, 12, 0, 1], "binary SOS")
    root = Q(144224958, 10**8)
    check((root - Q(1, 10**8))**3 < 3 < root**3 and 9*root < 13, "cube-root bracket")
    psi_hi = h[1] - 8 + 3*log2(1 + 3*root)[1]
    upper = direct[1] + (psi_hi + 3*c)/4
    check(upper < Q("0.29524") < Q("0.31372") < direct[0] + c, "Renyi gap")

    q = Q(14431, 50000)
    law = Counter()
    for x, e, f, g in product(range(2), repeat=4):
        law[x, x ^ f, x ^ e ^ g] += (p if e else 1-p)*(p if f else 1-p)*(q if g else 1-q)/2
    w = sum(m for (_, z, v), m in law.items() if z != v)
    u = sum(m for (x, _, v), m in law.items() if x != v)
    check((w, u) == (Q(3, 8) + q/4, p + q/2), "compression law")
    price = linear(0, (1, binary(w)), (-1, binary(q)))
    rate = linear(1, (-1, h), (1, binary(w)), (-1, binary(u)))
    check(price[1] < c and rate[0] > Q("0.21312"), "strict feasible CF witness")
    print("PASS rational log bounds: PDF < 0.18873, CF > 0.21312, upper < 0.29524")


if __name__ == "__main__":
    finite_grids()
    erasure_factors()
    power_sums()
    resampling()
    list_extraction()
    finite_attainment()
    zero_error()
    discarded_coin()
    pdf_trials()
    regenerated_outer()
    selected_converse()
    causal_lists()
    binary_bounds()
    print("PASS finite certificates only; universal proofs are analytic.")
