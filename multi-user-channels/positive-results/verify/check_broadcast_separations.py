#!/usr/bin/env python3
"""Exact finite checks for four broadcast constructions. Python 3.10+, standard library.

Run with python3 -B -I -O. No packet files, precomputed covers or optimizers.
The counting, entropy and operator arguments for arbitrary lengths are analytic.
"""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, lcm, prod


def check(condition, message):
    if not condition:
        raise ArithmeticError(message)


def up(a, b):
    return -(-a // b)


# Logarithms and entropy in nats, with UNIT ticks per nat.
UNIT = 1 << 112


def series(a, b):
    check(b <= a <= 2 * b and b > 0, "log range reduction")
    v = (a - b) * UNIT // (a + b)
    square = v * v // UNIT
    term, total = v, 0
    for j in range(1, 80, 2):
        total += term // j
        term = term * square // UNIT
        if not term:
            break
    # Each floored term is low by <3 ticks, and the tail after 40 terms
    # is <1 tick. Once term=0 all further fixed-point terms are zero.
    return 2 * total


LN2 = series(2, 1)


@lru_cache(maxsize=4096)
def anchor(j):
    return series(j, 4096)


def ln(a, b=1):
    """Outward integer endpoints of UNIT * ln(a/b), a >= b > 0."""
    check(a >= b > 0, "invalid logarithm")
    e = a.bit_length() - b.bit_length()
    if (b << e) > a:
        e -= 1
    # Split the reduced ratio at a cached dyadic. The residual is < 4097/4096.
    b <<= e
    j = (a << 12) // b
    lo = e * LN2 + anchor(j) + series(a << 12, b*j)
    return lo, lo + (e + 2) * 256


def log2(a, b=1):
    lo, hi = ln(a, b)
    return Q(lo, LN2 + 256), Q(hi, LN2)


@lru_cache(maxsize=65536)
def atom(x, den):
    check(0 <= x <= den and den > 0, "invalid entropy atom")
    if x == 0 or x == den:
        return 0, 0
    lo, hi = ln(den, x)
    return x * lo // den, up(x * hi, den)


def binary(x, den):
    a, b = atom(x, den)
    c, d = atom(den - x, den)
    return a + c, b + d


def entropy(counts):
    den = sum(counts)
    check(den > 0, "empty histogram")
    terms = [atom(x, den) for x in counts]
    return Q(sum(l for l, _ in terms), LN2 + 256), Q(sum(h for _, h in terms), LN2)


def linear(*terms):
    low = high = Q(0)
    for weight, (left, right) in terms:
        a, b = weight * left, weight * right
        low += min(a, b)
        high += max(a, b)
    return low, high


def minimum(a, b):
    return min(a[0], b[0]), min(a[1], b[1])


def inside(interval, lower, upper, label):
    lo, hi = interval
    check(Q(lower) < lo <= hi < Q(upper), f"{label}: outside ({lower}, {upper})")


def binary_rows(zeros, den):
    return tuple((a, den-a) for a in zeros)


Y = (1, 22, 22)
Z = (3, 14, 24)
PAIR = binary_rows(Y, 24), binary_rows(Z, 24)
PRICE_DEN = 10**32
ALPHA = 60703404088473884682660058578547
CEILING = Q("0.760846276440824745")
GRID = 1 << 64

# (columns, row-major input words, joint counts), one array per cloud.
ONE = (
    (2, "0 2", (177453943165230076155351315730, 850680672494636941758911315226)),
    (1, "0 1", (12860811059279811974807329646267, 3545045915969341115451980328154)),
    (2, "0 2 1 2", (31161937922353167273345022189041, 5720525092522398583173411773558,
                    19297503200293181394752631974805, 26386042193922232640555361457219)),
)
TWO = (
    (3, "00 02 20 11 12 21", (
        17741756637822, 86468124441485, 86468139078705,
        2169622526157, 37447084404116, 37447113437878)),
    (1, "00 01 10 11", (
        260736012884983, 71871138870133, 71871138870133, 19811074601223)),
    (2, "00 02 01 02 10 12 11 12", (
        342283336591242, 62834359679471, 211964153183761, 289824804351930,
        94349426244902, 17320112171583, 58427314740294, 79889381336729)),
    (2, "00 20 01 21 10 20 11 21", (
        342283337385063, 62834359825196, 94349426463717, 17320112211751,
        211964153675347, 289824805024090, 58427314875798, 79889381522008)),
    (4, "00 02 20 22 01 02 21 22 10 12 20 22 11 12 21 22", (
        996284398398506, 182892024062440, 182892024062440, 33574240969170,
        616964240619527, 843593304074732, 113258662809971, 154861891961531,
        616964240619527, 113258662809971, 843593304074732, 154861891961531,
        382064473573109, 522407962100796, 522407962100796, 714303730765704)),
)


def packet(data, n, total):
    rows = []
    for c, (cols, words, counts) in enumerate(data):
        check(len(counts) % cols == 0 and min(counts) > 0, "invalid cloud masses")
        for j, (word, k) in enumerate(zip(words.split(), counts, strict=True)):
            check(len(word) == n and set(word) <= set("012"), "invalid input word")
            rows.append((c, j // cols, j % cols, tuple(map(int, word)), k))
    check(sum(row[-1] for row in rows) == total, "unnormalized joint masses")
    return rows


def prices(rows, arms, alpha, denominator):
    den = denominator * sum(r[-1] for r in rows)

    def cross(arm):
        nums = [sum(k * col[x] for _, _, _, (x,), k in rows) for col in zip(*arm)]
        logs = [ln(den, num)[1] for num in nums]
        return [dot(row, logs) for row in arm]

    return [up(alpha*a + (PRICE_DEN-alpha)*b, PRICE_DEN * denominator)
            for a, b in zip(*map(cross, arms))]


def gap(delta, minprod, den):
    """Chord error in nats. minprod/den^2 bounds p(1-p), or p for a single atom."""
    cap = up(7 * delta * UNIT, 10 * den)
    if minprod == 0:
        return cap
    return min(cap, up(delta * delta * UNIT, 8 * minprod))


def split(interval):
    a, b = interval
    m = (a + b) // 2
    check(a < m < b, "unresolved interval at grid limit")
    return (a, m), (m, b)


def curve(values, den, binary_output):
    # For two events use the curvature of the whole binary entropy, not one atom.
    lo, hi = min(values), max(values)
    return min(lo*(den-lo), hi*(den-hi)) if binary_output else lo*den


def unilateral(arm, other, weight, cost, limit, direction):
    """Certify a convex direction throughout the triangle, then check its edges."""
    def curvature(table, extreme):
        return sum(Q(dot(col, direction)**2, extreme(col))
                   for col in zip(*table) if dot(col, direction))

    check(sum(direction) == 0 and curvature(arm, min) < curvature(other, max),
          "no certified direction to the boundary")
    d = sum(arm[0])
    lin = [c - sum(atom(x, d)[0] for x in row) for c, row in zip(cost, arm)]
    den = d * GRID
    pair = len(arm[0]) == 2
    cells = 0
    for i, j in combinations(range(3), 2):
        stack = [(0, GRID)]
        while stack:
            interval = stack.pop()
            cells += 1
            check(cells <= 100000, "unilateral budget exhausted")
            values = []
            outputs = []
            for x in interval:
                y, z = [[x*a + (GRID-x)*b for a, b in zip(t[i], t[j])]
                        for t in (arm, other)]
                outputs.append(y[:1] if pair else y)
                diff = sum(atom(k, den)[1] for k in y) - sum(atom(k, den)[0] for k in z)
                values.append(up(x * lin[i] + (GRID - x) * lin[j], GRID) +
                              up(weight * diff, PRICE_DEN))
            fee = sum(gap(abs(v[1]-v[0]), curve(v, den, pair), den) for v in zip(*outputs))
            if max(values) + up(weight * fee, PRICE_DEN) > limit:
                stack.extend(split(interval))
    return cells


def bilateral(table, transpose, cost, arms, alpha, limit):
    """Cover (row mass, row-0 conditional, row-1 conditional) by dyadic boxes."""
    g = GRID
    den = sum(arms[0][0]) * g * g
    if transpose:
        table = tuple(table[i] for i in (0, 2, 1, 3))
        arms = arms[::-1]
    weight = alpha if transpose else PRICE_DEN-alpha
    y, z = (tuple(zip(*(arm[i] for i in table))) for arm in arms)
    a = tuple(cost[i] for i in table)

    def mix(first, second):
        return up(weight * first + (PRICE_DEN - weight) * second, PRICE_DEN)

    @lru_cache(maxsize=32768)
    def corner(u, s, t):
        p = ((g-u)*s, (g-u)*(g-s), u*t, u*(g-t))
        hy = hz = joint = 0
        for c in y:
            i, j = p[0]*c[0]+p[1]*c[1], p[2]*c[2]+p[3]*c[3]
            hy += atom(i+j, den)[1]
            joint += atom(i, den)[0]+atom(j, den)[0]
        for c in z:
            i, j = p[0]*c[0]+p[2]*c[2], p[1]*c[1]+p[3]*c[3]
            hz += atom(i+j, den)[1]
            joint += atom(i, den)[0]+atom(j, den)[0]
        return up(dot(a, p), g*g) + mix(hy, hz) + sum(atom(x, g*g)[1] for x in p) - joint

    def ranges(u, s, t):
        pair = len(y) == 2
        for a, b, c, d in (y[:1] if pair else y):
            row0 = [x*a + (g-x)*b for x in s]
            row1 = [x*c + (g-x)*d for x in t]
            out = [(g-m)*x + m*r for m, x, r in product(u, row0, row1)]
            yield (curve(out, den, pair),
                   (u[1]-u[0]) * max(abs(x-r) for x, r in product(row0, row1)))

    def bern(interval):
        return gap(interval[1]-interval[0], min(x*(g-x) for x in interval), g)

    whole = (0, g)
    bands = ((0, g//8), (g//8, 7*g//8), (7*g//8, g))
    if transpose:
        stack = [(u, whole, whole) for u in (bands[0], bands[2])]
    else:
        stack = [(whole, s, t) for s, t in product(bands, repeat=2)
                 if s != t or s == bands[1]]
    cells = 0
    while stack:
        box = stack.pop()
        cells += 1
        check(cells <= 500000, "bilateral budget exhausted")
        u, s, t = box
        # Along u only H(Y) needs a chord charge: H(U) cancels, -H(V|Z) is convex.
        bounds = tuple(ranges(u, s, t))
        edge = u != whole and (u[0] == 0 or u[1] == g) and all(p for p, _ in bounds)
        if edge:
            cu = sum(up(UNIT*d*d, 2*p) for p, d in bounds)
        else:
            cu = sum(gap(d, p, den) for p, d in bounds)
        cu = up(weight*cu, PRICE_DEN)
        # At fixed u the score minus H(U,V) is convex in the four masses.
        bs, bt = bern(s), bern(t)
        errors = None
        for m in u:
            if edge and m in whole:
                continue
            cs, ct = up((g-m)*bs, g), up(m*bt, g)
            if any(corner(m, i, j) + cu + cs + ct > limit for i, j in product(s, t)):
                errors = (cu, cs, ct)
                break
        if errors is not None:
            axis = errors.index(max(errors))
            for part in split(box[axis]):
                stack.append(box[:axis] + (part,) + box[axis+1:])
    corner.cache_clear()
    return cells


def global_cover(rows, arms, alpha, ceiling, denominator):
    check(0 < alpha < PRICE_DEN and LN2 + 256 < UNIT*7//10, "entropy weights")
    for arm in arms:
        check(len(arm) == 3 and all(len(r) == len(arm[0]) and min(r) >= 0 and
              sum(r) == denominator for r in arm), "malformed transition matrix")
    limit = ceiling.numerator * LN2 // ceiling.denominator
    cost = prices(rows, arms, alpha, denominator)
    left, right = arms
    direction = (10, -21, 11) if denominator == 24 else (17, -47, 30)
    unis = (unilateral(left, right, PRICE_DEN-alpha, cost, limit, (0, -1, 1)) +
            unilateral(right, left, alpha, cost, limit, direction))
    # Binary-image tables reduce by the same affine-price argument at m=2.
    reps = {min(tuple(f[i ^ mask] for i in range(4)) for mask in range(4))
            for f in product(range(3), repeat=4) if len(set(f)) == 3}
    check(len(reps) == 9, "incomplete three-symbol orbit cover")
    boxes = sum(bilateral(f, tr, cost, arms, alpha, limit)
                for f in sorted(reps) for tr in (False, True))
    print(f"3x{len(left[0])}x{len(right[0])} / {denominator}: {unis} edge intervals, "
          f"{boxes} boxes, 9 charts; M1 <= 0.{ceiling*10**18//1:018d}", flush=True)


def project(hist, *idx):
    counts = Counter()
    for row, k in hist.items():
        counts[tuple(row[i] for i in idx)] += k
    return counts


def physical(rows, n, arm, side):
    joint = Counter()
    den = sum(arm[0])
    for c, u, v, word, k in rows:
        for out in product(range(len(arm[0])), repeat=n):
            prob = prod(arm[x][j] for x, j in zip(word, out, strict=True))
            joint[c, (u, v)[side], out] += k * prob
    check(sum(joint.values()) == sum(r[-1] for r in rows) * den**n, "physical mass leak")
    return joint


def trial(rows, n, arms, repetitions=1):
    """Use physical output words. Optional cloud permutation of repeated pairs."""
    labels = {(c, u, v): k for c, u, v, _, k in rows}
    check(len(labels) == len(rows), "encoder collision")
    hc = entropy(project(labels, 0).values())
    debit = linear((1, entropy(project(labels, 0, 1).values())),
                   (1, entropy(project(labels, 0, 2).values())),
                   (-1, hc), (-1, entropy(labels.values())))
    private, clouds = [], []
    for i, arm in enumerate(arms):
        joint = physical(rows, n, arm, i)
        hco = entropy(project(joint, 0, 2).values())
        private.append(linear((1, entropy(project(joint, 0, 1).values())),
                              (1, hco), (-1, hc), (-1, entropy(joint.values()))))
        output = project(joint, 2)
        if repetitions == 1:
            ho = entropy(output.values())
        else:
            check(len(arm[0]) == 2, "count shuffle needs a binary output")
            types = Counter({0: 1})
            for _ in range(repetitions):
                nxt = Counter()
                for j, k in types.items():
                    for (word,), weight in output.items():
                        nxt[j+sum(word)] += k*weight
                types = nxt
            ho = linear((1, entropy(types.values())),
                        *((Q(k, sum(types.values())), log2(comb(n*repetitions, j)))
                          for j, k in types.items()))
        clouds.append(linear((Q(1, repetitions), ho), (1, hc), (-1, hco)))
    rates = (linear((1, private[0]), (1, minimum(*clouds))),
             linear((1, private[1]), (-1, debit)))
    check(private[0][0] > 0 and rates[1][0] > 0, "invalid private allocation")
    return linear((Q(1, n), rates[0]), (Q(1, n), rates[1])), rates


def fair(arm, den, i, j):
    a, b = arm[i], arm[j]
    return linear((1, entropy([a+b, 2*den-a-b])), (-Q(1, 2), entropy([a, den-a])),
                  (-Q(1, 2), entropy([b, den-b])))


def small_channels():
    one, two = packet(ONE, 1, PRICE_DEN), packet(TWO, 2, 10**16)
    global_cover(one, PAIR, ALPHA, CEILING, 24)
    inside(trial(one, 1, PAIR)[0], "0.760846276440824687", "0.760846276440824688",
           "one-letter trial")
    pair = trial(two, 2, PAIR)[0]
    inside(pair, "0.760868867006165757", "0.760868867006165758", "two-letter trial")
    check(pair[0] - CEILING >= Q("0.00002259056534100"), "two-use gap")
    for r, floor in ((2, "0.760869581842"), (4, "0.760869785882")):
        inside(trial(two, 2, PAIR, r)[0], floor, Q(floor)+Q("1e-12"), "shuffle")
    print("Ternary pair: gain > 0.0000225905653409; 4- and 8-use shuffled laws checked")


def positive_triple():
    flip = 1 << 30
    den = 24 * flip
    modified = tuple(24 + (flip-2)*z for z in Z)
    check(0 < min(Y) <= max(Y) < 24 and 0 < min(modified) <= max(modified) < den,
          "zero in the perturbed pair")
    arms = PAIR[0], binary_rows(modified, den)
    tau = Q(1, 2**18)
    tiny_exponent = 2097152
    check(tau*tiny_exponent-1 >= 7 > log2(24)[1] and
          min(min(arm[0])/Q(sum(arm[0])) for arm in arms) >= Q(1, 24),
          "rare-event test for the third arm")
    # Compare row minima in units of the smallest marginal, without rounding it to zero.
    minima = [Q(min(y)*min(z), 24*den) for y, z in zip(*arms)]
    check(tiny_exponent > 40 and min(minima) == minima[2] == Q(1, 12*flip),
          "smallest joint atom")
    check(fair(Y, 24, 0, 1)[0] > max(tau, fair(modified, den, 0, 1)[1]),
          "first arm covered")
    check(fair(modified, den, 1, 2)[0] > max(tau, fair(Y, 24, 1, 2)[1]),
          "second arm covered")
    delta = Q(1, 2**40)
    error = entropy([1, 2**40-1])[1]
    check(2*delta/(tau-delta) < Q(1, 64) and entropy([1, 63])[1] < Q(1, 4) and
          3*tau*(tau-delta)/8 > Q(1, 2**38), "third-arm posterior on the TV ball")
    upper = Q("0.7608463") + 2*error + tau + 2*delta
    check(CEILING < Q("0.7608463"), "pair ceiling")
    for rows, floor, left, right, gain, margin in (
            (packet(TWO, 2, 10**16), "0.760868856982331", "0.50126896", "0.25959698",
             65536, "0.000015825"),
            (mask_rows(), "0.760873517722300", "0.50039003", "0.26048057",
             50000, "0.000020485")):
        value, rates = trial(rows, 2, arms)
        inside(value, floor, Q(floor)+Q("1e-15"), "post-noise two-letter score")
        check((1-tau)*(rates[0][0]/2-2*error) > Q(left) and
              (1-tau)*(rates[1][0]/2-error) > Q(right), "scheduled private rates")
        check(Q(left)+Q(right)+Q(1, 2**38)-upper > Q(margin) > Q(1, gain),
              "seven-layer separation")
        print(f"Positive triple: ({left}, {right}, 2^-38), gain > 1/{gain}, TV radius 2^-40")


LEFT_ROWS = {
    2: ((15, 4985), (4709, 291), (4711, 289)),
    3: ((10, 4985, 5), (3414, 291, 1295), (3416, 289, 1295)),
    4: ((10, 3500, 1485, 5), (2200, 200, 91, 2509), (2202, 199, 90, 2509)),
    5: ((6, 4, 3500, 1485, 5), (1400, 800, 200, 91, 2509), (1402, 800, 199, 90, 2509)),
}
RIGHT_ROWS = {
    2: ((258, 4742), (3300, 1700), (4999, 1)),
    3: ((258, 3000, 1742), (3300, 1100, 600), (4998, 1, 1)),
    4: ((158, 100, 3000, 1742), (2100, 1200, 1100, 600), (3200, 1798, 1, 1)),
}

# Output sizes, price (10^30), two trial floors (10^18), gap floor (10^17),
# ten unary counts (10^30), then 74 two-use counts (10^16). No product-mass assumption.
INTERIOR = (
    (2, 2, 734228580734357402990863493141, 893229133934489952, 893247478643576155, 1834470908613,
     (14852296394051113295454022719, 73816067706998979088310297278,
      155964297752833387621335717163, 4012814939653352363636160718,
      135203176063275093228259955188, 215951685290217888976670984760,
      292969100192463797659787605665, 20973515184142717352889768615,
      68460014149852177267773374893, 17797032326511493145882113001),
     (58637461905000, 319484719037300, 319484685878500, 3006179508400, 135169996949800, 135169991072400,
      12116245283319, 60217865201390, 60217865201390, 299283416984402,
      264322313846000, 6804725786400, 229997657346400, 367423088414300,
      6804722733000, 183675370700, 6034571419000, 9860832072200,
      229997601222000, 6034572504300, 202588030086800, 323511771259900,
      367422930465600, 9860832049300, 323511711829300, 528636489701500,
      445755333870357, 31911407234417, 104162577022933, 27078357688214,
      11468866201801, 821050545161, 2680005304117, 696700718294,
      386418800679164, 27663533724746, 90297019531703, 23473833529683,
      617202891708969, 44185254391848, 144225854098495, 37493304954498,
      445755209212333, 11468862994467, 386418692614940, 617202719104656,
      31911398310210, 821050315550, 27663525988481, 44185242035189,
      104162547893273, 2680004554638, 90296994279626, 144225813764911,
      27078350115596, 696700523457, 23473826965091, 37493294469281,
      923448188435690, 66109206019343, 215788204303564, 56096828131881,
      66109206019343, 4732725858623, 15448172440529, 4015944602463,
      215788204303564, 15448172440529, 50424647207806, 13108514328465,
      56096828131881, 4015944602463, 13108514328465, 3407721370691)),
    (3, 2, 734253333708441132777230849013, 893240858419055596, 893258920898318859, 1806247926319,
     (14870147678288351568967598992, 73917681595765969761040872389,
      155351240930958926859790691229, 4008439423103380718018349655,
      134952102237320003649703929324, 215862241337008618683431136279,
      293523717868325894662788357521, 21033720645329747366846791764,
      68616521606841632015796110493, 17864186677057474713616162354),
     (58511598475600, 318867650080800, 318867627040700, 3000944728200, 134956410766500, 134956406739800,
      12166983979228, 60480586152517, 60480586152517, 300641581150837,
      262219286492700, 6770723979400, 228645406122900, 365811166398800,
      6770721930700, 183169875700, 6015495324000, 9840731113000,
      228645367943500, 6015496463500, 201782038442700, 322710397789100,
      365811059978200, 9840730934500, 322710357721900, 527920873510400,
      445388672408007, 31916265513599, 104117724065611, 27106860207163,
      11492109766135, 823517186965, 2686490222333, 699422846189,
      386904779736275, 27725347417977, 90446047669898, 23547464108353,
      618872411420484, 44347998558534, 144672711624488, 37665277501888,
      445388588541719, 11492107602181, 386904706882451, 618872294887362,
      31916259503795, 823517031897, 27725342197319, 44347990207845,
      104117704460336, 2686489716470, 90446030638988, 144672684382746,
      27106855102965, 699422714488, 23547459674386, 37665270409549,
      925970543800752, 66354453008278, 216462500159885, 56355618455792,
      66354453008278, 4754917382097, 15511563398073, 4038407335538,
      216462500159885, 15511563398073, 50602056716775, 13174153487567,
      56355618455792, 4038407335538, 13174153487567, 3429866914015)),
    (3, 3, 732914653307922948129738569516, 892606775787643831, 892624594485099790, 1781869745589,
     (13632850391032264468511923078, 68453432253385091083549133245,
      152721496197814443346863628822, 3945699358929353232763788211,
      133645481987058236804534657102, 213888307220854000950301968567,
      295237918665284546701394290083, 23303390481457218840080478925,
      72826016989681492547483718190, 22345406454503352024516413777),
     (55201767624200, 304676469613600, 304676518572000, 2866103397200, 130087253276700, 130087263225100,
      10810617826013, 54282404174038, 54282404174038, 272563460325411,
      253631505604900, 6541193740900, 222554375993800, 355887314854400,
      6541197716800, 177219292500, 5854471048800, 9584510312200,
      222554453324600, 5854469397900, 197775485438400, 316138082332700,
      355887530873700, 9584510067700, 316138165674000, 517558199143300,
      436371654188028, 34443201261393, 107639322365435, 33027268387941,
      11274060293087, 889871567003, 2780960217302, 853289647822,
      381865693444427, 30140997491235, 94194396181504, 28901924825992,
      611143792832857, 48238121001147, 150750176133176, 46255089843250,
      436371824488805, 11274064692963, 381865842473412, 611144031341161,
      34443214703384, 889871914289, 30141009254225, 48238139826819,
      107639364373343, 2780961302614, 94194432942321, 150750234965761,
      33027281277343, 853289980831, 28901936105415, 46255107895014,
      937390806744387, 73989086842391, 231225172994573, 70947453762419,
      73989086842391, 5840024173892, 18250807754623, 5599945380204,
      231225172994573, 18250807754623, 57036062485035, 17500531423724,
      70947453762419, 5599945380204, 17500531423724, 5369736036619)),
    (4, 3, 733015631466012152866807388302, 892728459960805789, 892743878603080647, 1541864227478,
     (13709542189359557998672644166, 68968159707227353685555167200,
      147529836306218466616390844625, 3910562675937856847875807936,
      131468572913607348241318064365, 213107984924333221272394462526,
      299947126434350452967533694578, 23860273373490801438762467707,
      74351947519157745917498246529, 23145993956317195013998600368),
     (53894652534400, 298137632108800, 298137539851900, 2808520779400, 127700548159700, 127700532985500,
      11170796875341, 56196574058720, 56196574058720, 282706325357019,
      236277650241000, 6259115449000, 211149032593500, 342157398160500,
      6259108025900, 173101304000, 5692595608200, 9413179647400,
      211148884677900, 5692598864600, 190794190657000, 309067558238500,
      342156987659600, 9413180312500, 309067402128600, 511068626659700,
      432753792152128, 34424813155943, 107272530413302, 33394274440295,
      11470973396514, 912496026731, 2843465187048, 885179611704,
      385640795798768, 30677056056888, 95593995352884, 29758709926569,
      625116186142047, 49726907768219, 154955996471539, 48238286655521,
      432753479260872, 11470965102728, 385640516971326, 625115734168217,
      34424788265987, 912495366975, 30677033876649, 49726871814485,
      107272452852719, 2843463131156, 95593926236158, 154955884434678,
      33394250295442, 885178971698, 29758688410316, 48238251778095,
      959112305088100, 76295719406699, 237748127880454, 74011736271317,
      76295719406699, 6069192073655, 18912450979939, 5887505178906,
      237748127880454, 18912450979939, 58933841230896, 18346289215913,
      74011736271317, 5887505178906, 18346289215913, 5711257249892)),
    (4, 4, 733072405772608063048267546474, 892743023493724918, 892758361256076537, 1533776235155,
     (13707536125313131077567088816, 68911665382701310501518669184,
      147684276762058407791036569763, 3910079376831310812047580962,
      131522600645771613651322461905, 213092795718665832007370124769,
      299774227123359218511920542087, 23877284305253380845647999290,
      74325639433371092298879997250, 23193895126674702502688965974),
     (53854963661100, 297723656227700, 297723720348000, 2803267161700, 127477880939100, 127477889340700,
      11183032365203, 56220270168881, 56220270168881, 282635216875235,
      236777210710000, 6265222655100, 211461635679400, 342503507298700,
      6265227167900, 173040753400, 5694068257900, 9410433301200,
      211461722052200, 5694066054000, 190946328285700, 309169631872800,
      342503757805600, 9410432703900, 309169730596400, 510956492666300,
      432977505233560, 34487044097980, 107351890272766, 33499994128795,
      11463484474879, 913076753002, 2842241716061, 886943681744,
      385595059663563, 30712990088035, 95603947166711, 29833956911580,
      624740758436759, 49761158086935, 154897426628318, 48336949348813,
      432977693986559, 11463489472291, 385595227760572, 624741030787378,
      34487059132324, 913077151051, 30713003477111, 49761179779904,
      107351937071944, 2842242955113, 95603988844469, 154897494154583,
      33500008732843, 886944068399, 29833969917449, 48336970420910,
      957998521981149, 76305435903746, 237524931365005, 74121506253427,
      76305435903746, 6077795961960, 18919072430647, 5903844019314,
      237524931365005, 18919072430647, 58891628458129, 18377591699314,
      74121506253427, 5903844019314, 18377591699314, 5734870736455)),
    (5, 4, 733078226084803181429642910895, 892745832387714753, 892761124332503766, 1529194478894,
     (13710153573272963091557315488, 68927552829468009347899513753,
      147557946992705223887124806898, 3908976521451023443626802022,
      131469623303575191009034651122, 213072588476886125833333953834,
      299888465218432887930857840501, 23890822287149557063316727208,
      74361366872016793722345789173, 23212503925042224670902600001),
     (53832287250300, 297612749484400, 297612688829200, 2802318208200, 127439479584400, 127439469176000,
      11191161887247, 56263367006342, 56263367006342, 282863075235968,
      236364491665400, 6258046206300, 211189249511000, 342171258558700,
      6258038387500, 172924897800, 5689893121800, 9405929378300,
      211189136555100, 5689895624200, 190781364584100, 309001221980800,
      342170912528300, 9405928989100, 309001096719800, 510807914783500,
      432866431004971, 34484604033302, 107335036908124, 33505502525425,
      11467120207402, 913536073556, 2843426245444, 887598569786,
      385670767212558, 30724728789127, 95632239111351, 29852379254316,
      625055937675389, 49795514194430, 154991002615445, 48381698829572,
      432866172004560, 11467113346188, 385670536451103, 625055563680702,
      34484583399855, 913535526953, 30724710405356, 49795484399884,
      107334972685499, 2843424544114, 95632181890953, 154990909878447,
      33505482477811, 887598038702, 29852361392505, 48381669880966,
      958559443570694, 76364301979190, 237687669647705, 74196134319684,
      76364301979190, 6083615007794, 18935552827162, 5910886429506,
      237687669647705, 18935552827162, 58937845411139, 18397926577845,
      74196134319684, 5910886429506, 18397926577845, 5743062034294)),
)


def interior_trials(first, second):
    one = packet(((2, "0 2", first[:2]), (2, "0 2 1 2", first[2:6]),
                  (2, "0 0 1 2", first[6:])), 1, 10**30)
    check(min(second) > 0 and sum(second) == 10**16, "two-use companion counts")
    two = packet(((3, "00 02 20 11 12 21", second[:6]),), 2, sum(second[:6]))
    cells = [[r for r in one if r[0] == i] for i in range(3)]
    order = ((0, 0), (1, 1), (1, 2), (2, 1), (2, 2))
    pairs = ((c, x, y) for c, (i, j) in enumerate(order, 1) for x, y in product(cells[i], cells[j]))
    for (c, x, y), k in zip(pairs, second[6:], strict=True):
        two.append((c, (x[1], y[1]), (x[2], y[2]), x[3]+y[3], k))
    return one, two


def interior_channels():
    def rank_three(cols):
        return any(a[0]*(b[1]*c[2]-b[2]*c[1]) + a[1]*(b[2]*c[0]-b[0]*c[2]) +
                   a[2]*(b[0]*c[1]-b[1]*c[0]) for a, b, c in combinations(cols, 3))

    check(len({p[:2] for p in INTERIOR}) == 6, "missing interior example")
    for ny, nz, alpha, lower, score, gain, first, second in INTERIOR:
        arms = LEFT_ROWS[ny], RIGHT_ROWS[nz]
        for arm in arms:
            columns = tuple(zip(*arm))
            check(min(map(min, arm)) > 0 and len(set(arm)) == 3, "nonpositive or repeated rows")
            check(all(any(a[i]*b[j] != a[j]*b[i] for i, j in combinations(range(3), 2))
                      for a, b in combinations(columns, 2)), "proportional columns")
            check(len(columns) == 2 or rank_three(columns), "deficient marginal")
        check(rank_three((*zip(*arms[0]), *zip(*arms[1]))), "nontrivial common left kernel")
        one, two = interior_trials(first, second)
        for n, rows, floor in ((1, one, lower), (2, two, score)):
            inside(trial(rows, n, arms)[0], Q(floor, 10**18), Q(floor+1, 10**18), "interior trial")
        ceiling = Q(lower+57, 10**18)
        global_cover(one, arms, 100*alpha, ceiling, 5000)
        check(Q(score, 10**18)-ceiling >= Q(gain, 10**17), "companion separation")
        print(f"  R2/2 > 0.{score:018d}; gain > 0.{gain:017d}")


# Cloud weights and within-cloud (row mask, pin mask, weight) lists.
MASK_LAW = (
    (37411488569885, (
        (0, 0, 66103404237190), (0, 1, 322911594013266), (0, 2, 322911594013266),
        (3, 0, 8095393826509), (3, 1, 139989006954884), (3, 2, 139989006954884))),
    (686593237507537, (
        (0, 0, 141160222439543), (0, 1, 25631215486846), (0, 2, 25631215486846),
        (0, 3, 4851103851136), (1, 0, 88273914779947), (2, 0, 88273914779947),
        (1, 1, 119811115510518), (2, 2, 119811115510518), (1, 2, 16172249746717),
        (2, 1, 16172249746717), (1, 3, 22603093024190), (2, 3, 22603093024190),
        (3, 0, 55093550995172), (3, 1, 74731707467748), (3, 2, 74731707467748),
        (3, 3, 104448530682217))),
    (230672470747342, (
        (0, 0, 297584878843968), (0, 1, 53740416635847), (1, 0, 185889848013472),
        (1, 1, 251577483471903), (2, 0, 80277343290831), (2, 1, 14512204170709),
        (3, 0, 49450095456892), (3, 1, 66967730116378))),
    (45322803175236, (
        (0, 0, 620917589416167), (1, 0, 167307300103006),
        (2, 0, 167307300103006), (3, 0, 44467810377822))),
)

# Site weights and within-tile orbit masses (|u|, |v|, |u & v|, mass), both at 10^25.
TILE_DEN = 10**25
TILES = (
    (1613048726251695095980785, 1,
     ((0, 0, 0, 7896921194384298837568786), (1, 0, 0, 2103078805615701162431214))),
    (7986359557874413601007016, 1,
     ((0, 0, 0, 3747877012529521923884431), (0, 1, 0, 690719748494056196286348),
      (1, 0, 0, 2345904005455347188324322), (1, 1, 1, 3215499233521074691504899))),
    (400591715873891303012199, 2,
     ((0, 0, 0, 665642853415828881003380), (0, 1, 0, 6448022761968833844032603),
      (2, 0, 0, 81748766654943974503836), (2, 1, 1, 2804585617960393300460181))),
)


def mask_word(u, v, n):
    check(0 <= min(u, v) and max(u, v) < 2**n, "out-of-range mask")
    return tuple(2 if v >> i & 1 else u >> i & 1 for i in range(n))


def mask_rows():
    normalizers = [sum(k for _, _, k in atoms) for _, atoms in MASK_LAW]
    check(normalizers == [10**15-1, 10**15, 10**15, 10**15+1], "mask normalizers")
    scale = lcm(*normalizers)
    rows = [(c, u, v, mask_word(u, v, 2), w*k*(scale//normalizers[c]))
            for c, (w, atoms) in enumerate(MASK_LAW) for u, v, k in atoms]
    check(sum(r[-1] for r in rows) == 10**15*scale and min(r[-1] for r in rows) > 0,
          "mask weights")
    # The third conditional is asymmetric: the fair swap belongs in the cloud.
    return [(2*c+j, u, v, word if not j else word[::-1], k)
            for c, u, v, word, k in rows for j in (0, 1)]


def lottery(matrix, rhs):
    n = len(rhs)
    check(len(matrix) == n and all(len(row) == n for row in matrix), "lottery dimensions")
    rows = [list(map(Q, row)) + [b] for row, b in zip(matrix, rhs)]
    for j in range(n):
        k = next((i for i in range(j, n) if rows[i][j]), None)
        check(k is not None, "singular lottery")
        rows[k], rows[j] = rows[j], rows[k]
        rows[j] = [x / rows[j][j] for x in rows[j]]
        for i, row in enumerate(rows):
            if i != j:
                rows[i] = [x - row[j]*y for x, y in zip(row, rows[j])]
    weights = [r[-1] for r in rows]
    check(min(weights) > 0 and sum(weights) == 1 and
          all(dot(r, weights) == b for r, b in zip(matrix, rhs)), "infeasible lottery")
    return weights


def shuffled_headers(counts, means, bills, endpoints):
    n = 48
    states = ((8, 0), (12, 0), (17, 0), (5, 1), (8, 1), (13, 2), (4, 4), (0, 6), (0, 7))

    def state(arm, i, k):
        check(min(i, n-i-2*k, k) >= 0, "schedule counts")
        hist = [1]
        for tile, copies in zip(arm, (i, n-i-2*k, k), strict=True):
            for _ in range(copies):
                new = [0]*(len(hist)+len(tile)-1)
                for a, x in enumerate(hist):
                    for b, y in enumerate(tile):
                        new[a+b] += x*y
                hist = new
        check(len(hist) == n+1 and min(hist) > 0, "header count polynomial")
        total = sum(hist)
        return [Q(x, total) for x in hist]

    def moment(hist, j):
        return sum(comb(i, j)*x for i, x in enumerate(hist))

    laws = [[state(arm, i, k) for i, k in states] for arm in counts]
    matrix, rhs = [[1]*len(states)], [Q(1)]
    for arm, p in zip(laws, means):
        for j in range(1, 5):
            matrix.append([moment(hist, j) for hist in arm])
            rhs.append(comb(n, j)*p**j)
    weights = lottery(matrix, rhs)
    for t, col in zip((0, 2), zip(*states)):
        w, h, _ = TILES[t]
        check(h*dot(weights, col) == Q(n*w, TILE_DEN), "wrong physical site shares")

    for arm, p, bill, limit in zip(laws, means, bills, endpoints, strict=True):
        hist = [dot(weights, col) for col in zip(*arm)]
        total = lcm(*(x.denominator for x in hist))
        root = linear((1, entropy([int(x*total) for x in hist])),
                      *((x, log2(comb(n, j))) for j, x in enumerate(hist)))
        rate = linear((Q(1, n), root), *bill)
        check(rate[0] > Q("0.76087665821858") and rate[1] < limit[0], "48-site rate")

        # Center the factorial moments before introducing the Bernoulli variance.
        f = [moment(hist, j) for j in range(n+1)]
        c = [sum(comb(n-i, j-i)*(-p)**(j-i)*f[i] for i in range(j+1)) for j in range(n+1)]
        check(c[0] == 1 and not any(c[1:5]) and c[5], "moment order")
        v = p*(1-p)
        eta = sum(abs(c[j])/(v**(j//2)*(2*v)**(j % 2)) for j in range(5, n+1))
        chi = sum(c[j]**2/(v**j*comb(n, j)) for j in range(5, n+1))
        z, m = Q(3, 4), 2048
        check(eta < z and chi < Q(1, 10**8), "header spectrum")
        parts = Q(1, 10**8*m**3) + z**4/((1-z)**2 * comb(m, 2)**3) + 4*z**(2*m-2)
        debit = Q(9, 2*n*m)*parts
        check(3*LN2 > 2*UNIT and debit < Q(8, 10**23) and
              limit[0]-debit > Q("0.7608766583604186121890"), "98304-site rate")
    print("Shuffled laws: 48 uses > 0.76087665821858; 98304 uses > 0.7608766583604186121890")


def mask_bounds():
    pair, _ = trial(mask_rows(), 2, PAIR)
    inside(pair, "0.76087352777627", "0.76087352777628", "four-cloud trial")
    check(pair[0] - CEILING > Q("0.00002725133544"), "improved gap")

    means, bills, counts = [Q(0), Q(0)], [[], []], [[], []]
    check(sum(w for w, _, _ in TILES) == TILE_DEN and min(w for w, _, _ in TILES) > 0,
          "site weights")
    for w, n, cells in TILES:
        share = Q(w, TILE_DEN)
        rows = []
        for a, b, overlap, k in cells:
            orbit = [(u, v) for u, v in product(range(2**n), repeat=2)
                     if (u.bit_count(), v.bit_count(), (u & v).bit_count()) == (a, b, overlap)]
            check(orbit and k > 0 and 2*k % len(orbit) == 0, "orbit weights")
            rows.extend((0, u, v, mask_word(u, v, n), 2*k//len(orbit)) for u, v in orbit)
        check(sum(k for *_, k in rows) == 2*TILE_DEN and
              len({(u, v) for _, u, v, _, _ in rows}) == len(rows), "tile normalization")
        terms = [(1, entropy([k for *_, k in rows]))]
        for i, arm in enumerate(PAIR):
            joint = physical(rows, n, arm, i)
            out = project(joint, 2)
            counts[i].append([sum(k for (word,), k in out.items() if word.count(0) == j)
                              for j in range(n+1)])
            means[i] += share * Q(sum(word.count(0)*k for (word,), k in out.items()),
                                  n*sum(out.values()))
            terms.append((-1, entropy(joint.values())))
            bills[1-i].append((share/n, entropy(out.values())))
        for bill in bills:
            bill.append((share/n, linear(*terms)))
    endpoints = [linear((1, entropy([p.numerator, p.denominator-p.numerator])), *bill)
                 for p, bill in zip(means, bills)]
    inside(minimum(*endpoints), "0.7608766583604186121891", "0.7608766583604186121897",
           "shuffled tile limit")
    print("Four-mask two-use score > 0.76087352777627; tile limit > 0.7608766583604186121891")
    shuffled_headers(counts, means, bills, endpoints)


COMPARISON = ((7375, 1333, 14202, 77090), (60818, 9067, 21112, 9003),
              (97353, 0, 2647, 0))
PLANE_DEN = 10**8
PLANES = (
    ((232,232,57953868), (409117120,187141118,194979), (30283629,62661421,8912190),
     (319,19564269,17752410), (104289286,50336182,6235778), (32524957,39228386,10035281),
     (279,4822149,34296773), (11181610,39800627,12774199), (9915993,29352638,13793662),
     (324,10806125,25297394), (4703804,26492969,15085896), (354,14775230,21373760),
     (9742550,33415649,13336513), (7395049,31813433,14009358), (6809661,29556301,14289302),
     (338,12680433,23313788), (6040909,28975355,14523446), (345,13549796,22477007),
     (5366976,27671210,14800214), (2201137,22548391,16329980), (7260663,30707008,14093884),
     (340,12965634,23033972), (342,13255398,22755044)),
    ((1903,108311201,54364010), (137051515,1947,1947), (7577566,57165119,393),
     (43006080,13458844,598), (17692004,32190950,456), (1860099,79919944,17484003),
     (4741353,59638922,8917763), (9093113,46655269,139), (4186587,68369249,6550026),
     (2180287,72784555,19345291), (28592806,21739059,500), (3230343,67773105,11205863),
     (5994873,56639262,3207120), (81031662,3409946,992), (596087,88661429,33001762),
     (3418937,65551047,12750271), (22874413,26548796,472), (4480980,61554983,7301943),
     (6634138,53179143,3766265), (4181408,62133579,9368886), (2698887,69749659,14904610),
     (4035913,62592539,11120473), (35423591,17282748,542), (25831451,23912264,485),
     (3578787,65183678,10802134), (2753631,69130148,16287877), (3839090,63559058,10952183),
     (3699035,64142387,12309536), (5454802,57256949,5599941), (3213908,66568824,14216318),
     (24531136,25028392,479), (3126856,67262142,13118209), (3534612,64937142,12928047),
     (3608364,64598007,12182723), (3580413,64901350,11428139), (3802989,63661613,11634926),
     (27184342,22816035,492), (4200018,61916910,9910649), (3668886,64288482,12265510),
     (3866141,63361012,11707219), (25392312,24282062,483), (3739530,63984674,11569390)),
)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def fork_cover(arm, weight, payment, planes):
    """Check both posterior inequalities on every closed triangle, in nats."""
    g = 1 << 40
    den = g*PLANE_DEN

    def h(row):
        atoms = [atom(x, sum(row)) for x in row]
        return tuple(map(sum, zip(*atoms)))

    def info(table):
        left, right = zip(*(h(row) for row in table))
        columns = tuple(zip(*table))

        def at(p):
            out = tuple(dot(p, col) for col in columns)
            lo, hi = h(out)
            return lo-up(dot(p, right), g), hi-dot(p, left)//g, out
        return at

    compare = info(COMPARISON)
    native = info([(y, 24-y) for y in arm])

    @lru_cache(maxsize=32768)
    def evaluate(p):
        a, b, k = compare(p)
        c, d, w = native(p)
        vals = [dot(p, v) for v in planes]
        leaf = b-c-min(vals)*LN2//den
        offset = dot(p, payment)
        cuts = [v-offset for v in vals]
        parents = [up(v*(LN2+256 if v >= 0 else LN2), den) - (100-weight)*(a-d)//100
                   for v in cuts]
        return leaf, parents, k, w[0]

    def fee(xs):
        lo, delta = min(xs), max(xs)-min(xs)
        d = 100000*g
        cap = up(3*delta*UNIT, 8*d)
        return min(cap, up(delta*delta*UNIT, 8*lo*d)) if lo else cap

    def mid(x, y):
        check(all((u+v) % 2 == 0 for u, v in zip(x, y)), "fork grid exhausted")
        return tuple((u+v)//2 for u, v in zip(x, y))

    stack = [((g, 0, 0), (0, g, 0), (0, 0, g))]
    visits = 0
    while stack:
        p, q, r = stack.pop()
        visits += 1
        check(visits <= 100000, "posterior cover budget exhausted")
        leaf, parents, k, w = zip(*(evaluate(x) for x in (p, q, r)))
        leaf_gap = sum(fee(col) for col in zip(*k))
        native_gap = gap(max(w)-min(w), min(x*(24*g-x) for x in w), 24*g)
        # A single plane must pay for all three vertices in the parent test.
        if (max(leaf)+leaf_gap <= LN2//200000 and
                min(map(max, zip(*parents)))+up((100-weight)*native_gap, 100) <= LN2//400000):
            continue
        a, b, c = mid(p, q), mid(q, r), mid(r, p)
        stack.extend(((p, a, c), (q, b, a), (r, c, b), (a, b, c)))
    evaluate.cache_clear()
    return visits


def all_code_bound():
    check(all(min(row) >= 0 and sum(row) == 100000 for row in COMPARISON), "comparison rows")
    charges = [Q(0)]*3
    counts = []
    for arm, weight, ref, payment, planes in (
            (Y, 72, 51909948, (4400805, 20968404, 10439480), PLANES[0]),
            (Z, 28, 53455187, (1030296, 17992616, 3415159), PLANES[1])):
        check(min(map(min, planes)) >= 0, "negative plane coefficient")
        counts.append(fork_cover(arm, weight, payment, planes))
        a, b = (ln(PLANE_DEN, v)[1] for v in (ref, PLANE_DEN-ref))
        for x, y in enumerate(arm):
            kl = Q(y*a+(24-y)*b-24*binary(y, 24)[0], 24*LN2)
            charges[x] += Q(weight, 100)*kl+Q(payment[x], PLANE_DEN)+Q(3, 400000)
    check(max(charges) <= Q("0.781297377"), "all-code ceiling")
    print(f"All-code ceiling <= 0.781297377; posterior triangles {counts}")


TRIT = range(3)
D = 17**3
N = D**7
TAIL = 18**8


def entry(x, a, y, b):
    u, v = 3*(x == b)-1, 3*(a == y)-1
    return 9+3*(u+v)-u*v


def color(h, residue):
    t = 17-h
    return 0 if residue < t else 1 if residue < D-324*t else 2


def paired_probability(inputs, left, right):
    """One transition of the large rational table, on its stated alphabets."""
    x, ell, a, y, r, b, ca, cb, e = inputs
    s, fa, va, active, read = left
    t, fb, vb = right
    if (s != (x, ell) or t != (y, r) or va != (ca+fa*a) % D or vb != (cb+fb*b) % D):
        return Q(0)
    base = Q(1, 2*D**2)
    if not active:
        return base if read is None else Q(0)
    if read is None:
        return Q(0)
    residue = (dot(ell[:6], r[:6])+ell[6]+r[6]) % D
    p = Q(1+color(entry(x, a, y, b), residue), 4)
    return base * (1-p if read == e else p/TAIL)


def gram_checks():
    def l(i, j):
        return Q(2+3*(i == j), 9)

    def center(i, j):
        return Q(3*(i == j)-1, 3)

    def inner(i, j):
        return Q(8+3*(i == j), 11)

    labels = list(product(TRIT, repeat=2))
    for i, j in labels:
        check(Q(27, 11)*sum(l(i, k)*l(k, j) for k in TRIT) == inner(i, j), "Gram root")
        check(sum(entry(i, j, y, b)**2 for y, b in labels) == 33**2, "squared row mass")
        check(sum(entry(x, a, i, j)**2 for x, a in labels) == 33**2, "squared column mass")
    for (x, a), (y, b) in product(labels, repeat=2):
        rhs = Q(27, 11)*(l(x, b)*l(a, y)-Q(2, 9)*center(x, b)*center(a, y))
        check(rhs == Q(entry(x, a, y, b), 33), "reflected cross Gram")
    for f, g in product(product(TRIT, repeat=3), repeat=2):
        cols = [[entry(x, f[x], y, g[y]) for x in TRIT] for y in TRIT]
        gram = [[dot(u, v) for v in cols] for u in cols]
        v = [1]*3
        for _ in range(2):
            v = [dot(row, v) for row in gram]
        check(all(0 < 10000*dot(row, v) < (99*33)**2*w for row, w in zip(gram, v)),
              "one-site selection has insufficient spectral gap")

    # The local inversion is affine in beta, so vertices suffice.
    for f in product(TRIT, repeat=3):
        for z0 in TRIT:
            beta = [int(i == z0) for i in TRIT]
            m = [l(z, z0) for z in TRIT]
            v = [sum((m[z] for z in TRIT if f[z] == w), Q(0)) for w in TRIT]
            gamma = [[Q(beta[z], 3)+Q(4, 9)*(v[w]-Q(1, 3))-m[z]*center(f[z], w)
                      for w in TRIT] for z in TRIT]
            for z, w in labels:
                a = m[z]*l(w, f[z])
                b = sum(l(z, k)*gamma[k][w] for k in TRIT)
                check(a+b == 2*(m[z]+Q(2, 9)+v[w]/3)/3-Q(2, 9), "local reflection")
                check(9*gamma[z][f[z]] == beta[z]+4*v[f[z]]-Q(8, 3), "self-reading test")
    check(2-Q(5, 12) < Q(7, 4), "two-image obstruction")
    for f, g in product(permutations(TRIT), repeat=2):
        for (x, a), (y, b) in product(labels, repeat=2):
            check(entry(x, f[a], y, g.index(b)) == entry(a, g[x], b, f.index(y)),
                  "permuted paired sites")


def paired_channel():
    gram_checks()
    c = Q(11, 102)
    sigma = Q(1, 18)
    base = Q(1, 2*D**2)
    for a, b in permutations(TRIT, 2):
        check(len({(a-b)*s % D for s in range(D)}) == D, "affine slope collision count")
    for h, (x, a, y, b) in ((2, (0, 1, 0, 1)), (14, (0, 0, 0, 1)), (17, (0, 0, 0, 0))):
        check(entry(x, a, y, b) == h, "header type")
        sizes = Counter(color(h, z) for z in range(D))
        check([sizes[j] for j in TRIT] == [17-h, D-325*(17-h), 324*(17-h)], "color partition")
        tilted = [Q(sizes[j], D)*sigma**j for j in TRIT]
        check(sum(tilted) == c*h/33 and dot(tilted, TRIT) == sum(tilted), "tilt or mean")
        check(sum(w*Q(j+1, 4) for j, w in enumerate(tilted)) == sum(tilted)/2, "noise mixing")
        ell = (1, 0, 0, 0, 0, 0, 0)
        for z in {0, 17-h, D-1, (D-324*(17-h)) % D}:
            r = (z, 0, 0, 0, 0, 0, 0)
            inputs = (x, ell, a, y, r, b, 2, 3, 4)
            def at(active, read):
                return paired_probability(inputs, ((x, ell), 5, 2+5*a, active, read),
                                          ((y, r), 7, 3+7*b))
            check(at(0, None) == base and at(1, 4)+TAIL*at(1, 5) == base and
                  at(1, 5)*TAIL == base*Q(1+color(h, z), 4), "transition probabilities")
    for j in TRIT:
        p = Q(j+1, 4)
        check(1-p-p/TAIL >= 0 and Q(1, TAIL**(j+1)) == sigma**(8*(j+1)), "noise weight")
    rho = Q(8, 11)
    check(rho**24 < Q(1, 972) and Q(48, 49) < 1-Q(2, D) < 1, "answer smoothing")
    check(Q(3, D)/(1-rho) < 1 and Q(99, 100)+Q(3, D) < Q(124, 125), "tag budget")
    check(5*125**100 > 11*124**100 and 11**D > 10**D*3**400, "strict unary deficit")
    radicand = Q(121*17**94*(1+TAIL), 2592)
    check(D**4*(1+TAIL)*(3*N)**2*(N*c*sigma)**2/2 == radicand, "capacity identity")
    cap = linear((Q(1, 2), log2(radicand.numerator, radicand.denominator)))
    inside(cap, "206.57996", "206.57997", "paired capacity")
    inside(linear((1, log2(125, 124)), (-Q(4, D), log2(3))), "0.01029", "0.01030", "unary gap")
    print("Paired table: 729 unary selections, tilted rows, Gram and reflection identities; "
          "206.57996 < C < 206.57997, C-M1 > 1/100")


def padding(x):
    v = (x & -x).bit_length()-1
    p = x >> v
    f = 2*(p-1).bit_length()+2
    h = (-2**(f+1)) % p
    b, c = 3*p**2-3*h, h*p**2
    d, rem = divmod(2**(f+2)-6*p*p+2*h, p)
    check(rem == 0 and b >= 2 and d >= 4, "private-link group counts")
    sizes = (3, b, c, d)
    weights = (Q(p), Q(1, p), Q(1, p**3), Q(1))
    total = dot(sizes, weights)
    check(total == Q(2**(f+2), p), "private-link radius")
    patterns = ((3, 0, 1, 0), (2, 2, 0, 0), (0, 0, 0, 4))
    probs = (4*c/(p**3*total), 2*b/(p*total), d/total)
    check(min(probs) >= 0 and sum(probs) == 1, "private-link prior")
    for pattern, prob in zip(patterns, probs):
        check(not prob or all(k <= n for k, n in zip(pattern, sizes)), "private-link row")
        check(prod(w**k for w, k in zip(weights, pattern)) == 1, "constant divergence")
    for n, w, multiplicity in zip(sizes, weights, zip(*patterns)):
        check(dot(probs, multiplicity)/4 == n*w/total, "output center")
    return v+f


def palette_size(m, floor, padded=None):
    keys = 4*(1+256*m)
    t = (10**6*keys)**2
    q, delta = t**4, t**3
    s, mean = q//5, q//25
    check(q % 25 == 0 and s-mean-delta >= Q(q, 10) and 2*(s-mean-delta) > Q(q, 4),
          "dictionary separation")
    check(q*delta <= 7*delta*(s-mean+delta), "dictionary multiplicity")
    check(2*(keys*q)**2*(q+1) <= 4*t**14 and 7+32*t.bit_length() < t*t//16,
          "intersection tail budget")
    check(2*((keys*q).bit_length()+keys*(q+1).bit_length()) < Q(t, 448)-Q(t, 500),
          "paste union bound")
    check(2*s-mean-delta >= Q(7*q, 20), "two-row high-set union")
    questions, answers = 16*q**8, (16*m)**4*q**8
    d = 11+(answers-1).bit_length()
    r = 5+(questions*answers-1).bit_length()
    base = 2**44
    modulus = 2*50**4*32**8*(base-1)**2
    check(1025*(answers-1) < 2**d and 32*questions*answers <= 2**r, "operator margins")
    factors = ((1+base**8, 1), (5, 16), (q, 32), (modulus, 4*(2*r+1)))
    cap = linear(*((Q(e, 2), log2(x)) for x, e in factors),
                 (Q(4*d-217, 2), (1, 1)))
    check(floor < cap[0] <= cap[1] < floor+1, "unextended capacity")
    if padded is not None:
        check(4*d-196+sum(e*padding(x) for x, e in factors) == 2*padded, "integer capacity")


def palette_checks():
    for a, b in product((Q(3, 4), Q(2)), repeat=2):
        level = (a*b-2*(a-1)*(b-1))*Q(4, 5)
        check(level == (Q(7, 20) if a == b == Q(3, 4) else Q(8, 5)), "marker reflection")
    check(Q(7, 20)*Q(8, 5)+Q(13, 20)*Q(3, 4) == Q(419, 400) > 1, "no self wire")
    for a, b, y in product((-1, 1), repeat=3):
        root = 5 if a != b else 7 if y == a else 1
        z = 2 if a != b else Q(50, 7)
        check(Q(root**2, 50) == Q(7)**(y*(a+b)//2)/z, "signed coin")
    base, den = 2**44, 2*50**4*32**8
    modulus = den*(base-1)**2
    check(Q(7, 8)**512 < Q(1, 3*base**2), "extended smoothing")
    for i, j in product(range(9), repeat=2):
        if i+j > 8:
            continue
        for lows, multiplier in product(range(9), (1, 2)):
            z = multiplier*5**i*7**j*7**lows*32**(8-lows)
            first = den-z
            last = base**2*first
            middle = modulus-first-last
            check(2*den < z*base and min(first, middle, last) >= 0, "marker colors")
            check(first*base**2+middle*base+last == base*z*(base-1)**2, "tag tilt")
    for args in ((2, 2426908), (3, 2473748), (5, 2532753), (26, 2723760),
                 (16, 2667795, 4590924), (18, 2681179, 4613948)):
        palette_size(*args)
    carries = [(p, b, a, w, c, r) for p, b in ((2, 1), (1, 3))
               for a, w in product(range(1, 7), repeat=2)
               for c, r in product(range(1-p, b), repeat=2) if p*a+c == b*w+r]
    check(len(carries) == 26, "carry tile count")
    right, upper = (1, 0, 2), (0, 2, 1)
    check(all(right[upper[i]] != upper[right[i]] for i in TRIT), "forbidden component")
    # Five evaluations suffice for degree <= 4 identities, not for positivity.
    for i in range(5):
        t = Q(i, 4)
        psi = (-t, (1-t)**2)
        values = [Q(0), Q(-1)]+[a*b for a, b in product(psi, repeat=2)]
        total = sum(values)
        check(total == (sum(psi))**2-1, "type total")
        for k, v in enumerate(values+[Q(0)]):
            good = 20+total+sum(2+(w if j == k else -w) for j, w in enumerate(values))
            check(good/64 == Q(1, 2)+v/32, "clean-arm probability")
        imbalance = sum(psi[int(x != 0)]*psi[int(y != 0)] for x, y in product(TRIT, repeat=2))
        check(imbalance == ((2*t-1)*(t-2))**2, "nine-site polynomial")
    for n in range(1, 50):
        check(any((n-9*j) % 2 == 0 for j in range(n//9+1)) == (n % 2 == 0 or n >= 9),
              "nine-site and two-cycle length test")
    print("Palette printers: marker and padding algebra; integer answers 4590924, 4613948; "
          "half-parameter exception checked")


def seven_cuts():
    root = 7
    pairs = {3, 5, 6}
    singles = {1, 2, 4}
    labels = pairs | singles | {root}
    incident = {i: {a for a in labels if i & a} for i in singles}
    # Coefficients of formal joint entropies. Labels 8 and 9 are the two observations.
    def conditional(sign, variables, given=frozenset()):
        terms[frozenset(variables | given)] += sign
        if given:
            terms[frozenset(given)] -= sign

    def information(sign, variables, output, given=frozenset()):
        conditional(sign, variables, given)
        conditional(-sign, variables, given | output)

    cloud = incident[1] & incident[2]
    a, b = incident[1]-cloud, incident[2]-cloud
    for i, j in ((1, 2), (2, 1)):
        first, second = incident[i], incident[j]-incident[i]
        check(first | second == labels-{4} and not first & second, "six-label projection")
        check(first & incident[j] == {3, 7} and second == {j, j | 4}, "projected cloud")
        terms = Counter()
        conditional(1, {root})
        conditional(1, pairs, {root})
        conditional(1, {1, 2}, pairs | {root})
        for receiver, cut in ((i, first), (j, second)):
            check(all(b in cut for a in cut for b in incident[receiver] if a & b == b),
                  "invalid packing downset")
            conditional(-1, cut, (incident[receiver]-cut) | {7+receiver})
        information(-1, cloud, {7+i})
        information(-1, a, {8}, cloud)
        information(-1, b, {9}, cloud)
        information(1, a, b, cloud)
        check(not any(terms.values()), "packing/covering does not give the pair endpoint")
    for i in singles:
        check(incident[i]-{i} <= pairs | {root}, "singleton ancestors")
    print("Seven layers: both disjoint packing orders and projected entropy identities checked")


def flagged_row(bits):
    a, b, *payload = bits
    raw = (a, b, a ^ b)
    return [tuple((f, w if f else None, j, c ^ (j & w))
                  for w, c, j in zip(raw, payload, masks))
            for f in range(2) for masks in product(range(2), repeat=3)]


def slow_channel():
    alphabets = [set() for _ in TRIT]
    for bits in product(range(2), repeat=5):
        row = flagged_row(bits)
        check(len(row) == len(set(row)) == 16, "flagged row normalization")
        for out in row:
            for i in TRIT:
                alphabets[i].add(out[i])
            if out[0][0]:
                check(out[0][1] ^ out[1][1] ^ out[2][1] == 0, "pooled raw cut")
        for i, raw in enumerate((bits[0], bits[1], bits[0] ^ bits[1])):
            displayed = {out[i][2]: out[i][3] for out in row}
            check(displayed[0] ^ displayed[1] == raw, "complementary masks")
    check(all(len(a) == 12 for a in alphabets), "output alphabet")

    for n in range(1, 130):
        moment = Q(sum(abs(2*j-n)*comb(n, j) for j in range(n+1)), 2**n)
        check(moment == Q(n*comb(n-1, (n-1)//2), 2**(n-1)), "binomial moment")
        check(Q(n, 2) <= moment**2 <= n, "square-root constants")
        k = n//2
        short = Q(sum((k-j)*comb(n, j) for j in range(k)), 2**n)
        check(short <= moment/4, "short prefixes")
        if n > 5:
            continue
        # Compute rank by counting distinct codewords on each erasure pattern.
        best = -1
        for generator in product(range(2**n), repeat=k):
            words = {0}
            for vector in generator:
                words |= {v ^ vector for v in words}
            rank_sum = sum(len({w & mask for w in words}).bit_length()-1
                           for mask in range(2**n))
            best = max(best, rank_sum)
        missing = k-Q(best, 2**n)
        check(missing <= 1+short and 4*n-(3*n+2*k-3*missing) <= 3*moment/4+3+(n % 2),
              "linear trial or odd-length correction")
    print("Full seven-layer example: 32 rows, 12 letters per arm; "
          "linear trials through n=5, binomial controls through n=129")


if __name__ == "__main__":
    seven_cuts()
    small_channels()
    positive_triple()
    mask_bounds()
    all_code_bound()
    paired_channel()
    palette_checks()
    slow_channel()
    interior_channels()
    print("PASS: finite certificates only; arbitrary-length arguments are analytic.")
