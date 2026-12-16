"""Exact finite checks for the two- and three-receiver broadcast bounds.

Run with python3 -B -I -O. No stored certificates, external solvers, or floats.
The channel constructions, coding arguments and limits are mathematical proofs.
"""

from fractions import Fraction as Q
from functools import cache
from itertools import combinations, permutations
from math import comb, factorial, lcm


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


QUARTER = Q(1, 4)
THREE_QUARTERS = Q(3, 4)
OBJECTIVE = (1, 1, 1) + (0,) * 9


@cache
def exp_cost(t, scale):
    """Upper bound t/(1-exp(-t/scale)) by a positive Taylor sum."""
    if not t or not scale:
        return t + scale
    x = Q(t, scale)
    lower_exp = sum(x**i / factorial(i) for i in range(11))
    return t * lower_exp / (lower_exp - 1)


@cache
def upper_debit(price, gamma):
    if not price or not gamma:
        return gamma
    bound = exp_cost(gamma, price) - price
    return Q(-(-100000 * bound // 1), 100000)


def balanced_margin(low, high):
    """Certify the coefficient of each cut surplus after normalizing (7)."""
    if max(high) >= THREE_QUARTERS:
        return None
    q_hi = [1 / (THREE_QUARTERS - x) for x in high]
    slack = []
    for i in range(3):
        others = [j for j in range(3) if j != i]
        gamma = Q(1, 2) + max(0, QUARTER - min(low[j] for j in others))
        cost = upper_debit(low[i], gamma) * q_hi[i]
        credit = min(low[i], QUARTER) * sum(
            1 / (THREE_QUARTERS - low[j]) for j in others
        )
        if cost > credit:
            return None
        slack.append(credit - cost)
    return min(slack) / sum(q_hi)


def price_rows(low):
    """Integer rows A x <= b; x = (R[3], e[3], a0,b0,a1,b1,a2,b2) >= 0."""
    rows = []

    def add(*terms, rhs=1):
        row = [0] * len(OBJECTIVE) + [rhs]
        for column, coefficient in terms:
            row[column] += coefficient
        scale = lcm(*(z.denominator for z in row))
        rows.append(tuple(z.numerator * (scale // z.denominator) for z in row))

    for i in range(3):
        j, k = (u for u in range(3) if u != i)
        a, b = 6 + 2 * i, 7 + 2 * i
        add((i, 1), (i + 3, 1))
        # Grouped trial; then both directed root/satellite trials.
        add((i, sum(low)), (j, low[j]), (k, low[k]),
            (i + 3, low[i]), (j + 3, -low[k]), (k + 3, -low[j]))
        for u, residual in ((j, a), (k, b)):
            add((i, low[i]), (u, 1), (i + 3, low[i] + low[u] - 1), (u + 3, low[u]))
            add((residual, 1), (u, -1), (u + 3, -1), rhs=0)
            add((residual, -1), (u, 1), (i + 3, -1), rhs=0)

        for step in range(9):
            v = Q(step, 8)
            c, d, beta = v**2, (1 - v)**2, 2 * v * (1 - v)
            pair = ((j, c + beta), (k, d + beta))
            add(*pair, (j + 3, c), (k + 3, d))
            # Full disclosure at i uses the same two residuals for every v.
            add((i, low[i]), (j, low[j] + beta), (k, low[k] + beta),
                (i + 3, -beta), (j + 3, low[j]), (k + 3, low[k]),
                (a, c - low[j]), (b, d - low[k]))
            tj, tk = min(c, low[j]), min(d, low[k])
            gamma = beta + max(c - tj, d - tk)
            add(*pair, (i, low[i]), (i + 3, -upper_debit(low[i], gamma)),
                (j + 3, tj), (k + 3, tk))
            # The pair-only row already implies B_i - low[i] R_i <= 1.
    return rows


def checked_maximum(rows):
    """Propose a basis by fraction-free simplex, then check both witnesses."""
    n = len(OBJECTIVE)
    basic = list(range(n, n + len(rows)))
    free = list(range(n))
    table = list(rows) + [tuple(-x for x in OBJECTIVE) + (0,)]
    scale = 1
    # Dictionary: scale * basic = last column - remaining columns * free.
    while True:
        eligible = [j for j in range(n) if table[-1][j] < 0]
        if not eligible:
            break
        enter = min(eligible, key=free.__getitem__)
        leave = None
        for r, row in enumerate(table[:-1]):
            if row[enter] <= 0:
                continue
            if leave is None:
                leave = r
                continue
            other = table[leave]
            cmp = row[-1] * other[enter] - other[-1] * row[enter]
            if cmp < 0 or (cmp == 0 and basic[r] < basic[leave]):
                leave = r
        require(leave is not None, "unbounded price relaxation")
        pivot_row = table[leave]
        pivot = pivot_row[enter]
        for r, row in enumerate(table):
            if r == leave:
                continue
            a = row[enter]
            if not a and scale == pivot:
                continue
            new = [(pivot * x - a * y) // scale for x, y in zip(row, pivot_row)]
            new[enter] = -a
            table[r] = new
        table[leave] = list(pivot_row)
        table[leave][enter] = scale
        scale = pivot
        basic[leave], free[enter] = free[enter], basic[leave]

    # Neither correct pivoting nor exact intermediate divisions are trusted.
    point = [0] * n
    for r, label in enumerate(basic):
        if label < n:
            point[label] = table[r][-1]
    value = table[-1][-1]
    require(scale > 0 and min(point) >= 0, "negative primal component")
    require(sum(a * x for a, x in zip(OBJECTIVE, point)) == value, "primal objective")
    for row in rows:
        require(sum(a * x for a, x in zip(row, point)) <= scale * row[-1], "primal row")
    combined = [0] * (n + 1)
    for j, label in enumerate(free):
        if label >= n:
            weight = table[-1][j]
            require(weight >= 0, "negative dual weight")
            combined = [x + weight * y for x, y in zip(combined, rows[label - n])]
    require(all(x >= scale * c for x, c in zip(combined, OBJECTIVE)), "dual coefficient")
    require(combined[-1] == value, "nonzero duality gap")
    return Q(value, scale)


@cache
def ceiling(low):
    return checked_maximum(price_rows(low))


def check_price_simplex():
    def mid(u, v):
        return tuple((a + b) / 2 for a, b in zip(u, v))

    vertex = (Q(1), Q(0), Q(0))
    edge = (Q(1, 2), Q(1, 2), Q(0))
    center = (Q(1, 3),) * 3
    require(upper_debit(center[0], Q(1, 2)) < Q(1, 2), "equal-price surplus")
    stack = [(vertex, edge, center, 0)]
    margins = []
    linear = 0
    worst = area = Q(0)
    while stack:
        a, b, c, depth = stack.pop()
        columns = tuple(zip(a, b, c))
        lo = tuple(map(min, columns))
        hi = tuple(map(max, columns))
        if (margin := balanced_margin(lo, hi)) is not None:
            margins.append(margin)
        elif (bound := ceiling(lo)) < Q(18, 11):
            linear += 1
            worst = max(worst, bound)
        else:
            require(depth < 13, f"unpaid closed triangle: {a}, {b}, {c}")
            ab, bc, ca = mid(a, b), mid(b, c), mid(c, a)
            for child in ((a, ab, ca), (b, bc, ab), (c, ca, bc), (ab, bc, ca)):
                stack.append((*child, depth + 1))
            continue
        area += abs((b[0] - a[0]) * (c[1] - a[1]) - (c[0] - a[0]) * (b[1] - a[1]))
    require(area == Q(1, 6), "incomplete projected double area")
    require((len(margins), linear, worst) == (10, 903, Q(1021666149004, 624359202573)),
            "price certificate differs from the stated receipt")
    bonus = Q(1, 2**18)
    require(min(margins) == Q(8242, 6409375) > bonus, "balanced surplus coefficient")
    require(1 - Q(11, 18) * worst > 3 * bonus, "LP surplus coefficient")
    print(f"K=3: {len(margins)} analytic + {linear} primal/dual leaves; max LP {worst} < 18/11")
    print(f"K=3: certified surplus coefficient {bonus} on every closed price triangle")


def graph(m):
    """Compute logarithmic sizes only; powers of two m >= 64 suffice."""
    require(m >= 64 and m & (m - 1) == 0, "invalid scale")
    h, n, kappa = m**2, m**4, 2 * m
    dim = n * h
    log_h = h.bit_length() - 1
    log_list = h + h * (3 * h + 1) + 2 * log_h
    log_local = 1 + 3 * log_list
    require(1 + 6 * (h + 3 + 2 * log_h) <= log_local <= 10 * h**2, "book sizes")
    require(1 + 2 * kappa * log_local - dim <= -4, "sparse graph union bound")
    require(dim % m == 0 and 2 * dim - dim // m >= 4, "edge count")
    require(dim > 3 * (dim // m + 1) + 1 + 3 * n, "net endpoint packing")
    return h, n, (4 * kappa - 1).bit_length()


def losses(q, h, n, ell, m):
    pairs = comb(q, 2)
    missing = pairs * (h // m + Q(1, n)) + q * (3 + Q(1, n))
    delta = pairs * ell + 2 * (q - 1) + 3 * q
    return missing, delta


def check_thinning(m, h, n, delta):
    """One asymmetric channel for a whole prefix; compare (14) and (15)."""
    horizon = 17
    p = Q(1, horizon * m)
    small = Q(1, 4)
    theta = 1 / (1 + small)
    total = h * (1 + small)
    gap = Q(h, m) + 3 * (1 + small) + Q(3, 4 * n)
    erosion = gap / (h * small)
    ray = p * total * (1 - erosion)
    upper = total - theta * small * (h - delta)
    loss = theta * (1 - theta)
    prefix = (1 - loss + loss * (Q(delta, h) + Q(1, m))) / (1 - erosion)
    require(ray > 0 and prefix < Q(21, 25) + Q(1, 1000), "4:1 trimmed ray")
    for k in range(1, horizon + 1):
        c = p * (1 - p)**(k - 1)
        multi = sum((j * comb(k, j) * p**j * (1 - p)**(k - j)
                     for j in range(2, k + 1)), Q(0))
        require(k * c <= 1 and multi == k * (p - c), "thinning pattern accounting")
        require(1 - c / p <= (k - 1) * p < Q(1, m), "multiple-hit fraction")
        require((c * upper + multi * total / k) / ray <= prefix, "asymmetric prefix bound")


def check_two():
    # Identities of degree at most two in the share, including both axes.
    for theta in (Q(0), Q(1, 2), Q(2, 3), Q(1)):
        t = 1 - theta
        target = THREE_QUARTERS + (theta - Q(1, 2))**2
        require(t + (1 - t) * theta == t * (1 - theta) + 1 - t == target,
                "directional mixing")
        require(theta**2 + t**2 + theta * t == target == 1 - theta * t, "cloud price")
    # The supporting direction 4:1 loses most at the corner 1:2, not on the ray 4:1.
    x, y = Q(1), Q(2)
    debit = x * y / (x + y)
    support = (4 * x + y - debit) / (4 * x + y)
    require(support == 1 - Q(1, (2 + 1)**2) == Q(8, 9)
            and 1 - Q(4, 5) * Q(1, 5) == Q(21, 25) < support, "weights versus shares")
    graph(64)
    m = 2**16
    h, n, ell = graph(m)
    gap, delta = losses(2, h, n, ell, m)
    lower = 2 * h - gap
    # The published-form receipt pays all of delta; pricing the private score
    # first also gives the sharper (3*h + delta)/2 on this balanced example.
    upper = Q(3 * h, 2) + delta
    require(2 * n * h - n * h // m - 1 == 2**97 - 2**80 - 1, "input log")
    require(n * h + 2 * h == 2**96 + 2**33, "affine output log")
    require(lower == Q(158455115992028596115655884797, 18446744073709551616),
            "repetition receipt")
    require(upper == 6442450971 and lower / upper > Q("1.33332315428"),
            "finite balanced inverse ratio")
    priced = Q(3 * h + delta, 2)
    require(priced == Q(12884901915, 2) < upper and lower / priced > Q("1.33332315708"),
            "sharper half-price bound")
    require((h + delta) / lower < Q(1, 2) + Q(1, 10**5), "two-user private-only witness")
    check_thinning(m, h, n, delta)
    # The Bernoulli bound on multiple hits is independent of the horizon.
    require(Q(m - 1, h) < Q(1, m), "unit-scale prefix")
    require((upper + Q(2 * h - upper, m)) / lower < Q("0.75002"), "finite horizon")
    erosion = 8 * gap / h
    require((QUARTER * (Q(delta, h) + Q(1, m)) + erosion) / (1 - erosion) < Q(1, 1000),
            "all rational retentions with smaller one at least 1/8")
    print(f"K=2: ray identities; balanced C >= {lower}, M_1 <= {upper}; "
          "C/M_1 > 1.33332315428; horizon < 0.75002")
    print(f"K=2: half-priced affine bound M_1 <= {priced}; C/M_1 > 1.33332315708")
    print("K=2: 4:1 rate shares give 21/25; 4:1 support weights give 8/9")


def check_three():
    m = 2**20
    h, n, ell = graph(m)
    gap2, delta2 = losses(2, h, n, ell, m)
    gap3, delta3 = losses(3, h, n, ell, m)
    require((h + delta3) / (3 * h - gap3) < Q(1, 3) + Q(1, 10**6), "private witness")
    require((h + delta2 + 1) / (2 * h - gap2) < Q(1, 2) + Q(1, 10**6), "root witness")
    layers = [frozenset(s) for size in (1, 2, 3) for s in combinations(range(3), size)]
    incident = [{s for s in layers if i in s and len(s) < 3} for i in range(3)]
    require(sum(map(len, layers)) == 12, "number of nested decoder credits")
    prices = (Q(1, 2), Q(1, 6), Q(1, 3))
    for s in layers:
        hits = sum(s in row for row in incident)
        require(hits == (len(s) if len(s) < 3 else 0) and hits <= 2, "innovation incidence")
        require(len(s) * sum(prices[len(s) - 1:]) == 1, "load coefficient")
    require(sum((d + 1) * w for d, w in enumerate(prices)) / 3 == Q(11, 18),
            "harmonic factor")
    orders = tuple(permutations(range(3)))
    credits = {(s, i): 0 for s in layers for i in s}
    for order in orders:
        for pos, i in enumerate(order):
            credits[frozenset(order[pos:]), i] += 1
    for (s, _), count in credits.items():
        require(count * len(s) * comb(3, len(s)) == len(orders), "suffix credit")
    rates = {s: Q(min(credits[s, i] for i in s), len(orders)) for s in layers}
    for d in range(1, 4):
        require(sum(len(s) * rate for s, rate in rates.items() if len(s) <= d) == d,
                "nested load at independent equal-capacity arms")
    require(sum(rates.values()) == Q(11, 6), "nested optimum in units of one cut")
    heavy = Q(3 * (n * h // m + 1) + 1, n * h - h)
    require(0 < heavy < Q(4, m) and h * (1 - heavy) > 3, "hash suffix payload")
    p = Q(1, h**3)
    require(3 * p * h <= Q(2, h)**2, "Pinsker relaxation")
    tag = 3 * ell
    pair_overhead = 3 * (6 + 3 + tag) + 2 * tag + 4
    loads = (h + delta3, 2 * h + pair_overhead, 3 * h)
    ratio = sum(w * z for w, z in zip(prices, loads)) / (3 * h - gap3)
    require(Q(11, 18) < ratio < Q("0.611111695"), "finite seven-layer witness")
    print("K=3: private and root witnesses within 10^-6; seven-layer upper < 0.611111695")

    # For every k <= h: h*(1-c/p) <= h^2*p and delta*h <= 2*sqrt(k) <= 2*m.
    extra = h * h * p
    require(3 * h * p * h <= Q(2 * m, h)**2, "block Pinsker relaxation")
    private = h + delta3 + 3 * extra
    two_private = h + delta2 + 2 * extra
    two_root = Q(3 * h + delta2, 2) + 2 * extra
    root = two_private + 1
    pairs = 2 * h + 3 * (4 * m + 2 + 3 + tag) + 2 * tag + 4 + 3 * extra
    total = sum(w * z for w, z in zip(prices, (private, pairs, 3 * h)))
    for score, capacity, target in (
        (two_private, 2 * h - gap2, Q(1, 2)),
        (two_root, 2 * h - gap2, THREE_QUARTERS),
        (private, 3 * h - gap3, Q(1, 3)),
        (root, 2 * h - gap2, Q(1, 2)),
        (total, 3 * h - gap3, Q(11, 18)),
    ):
        require(score / capacity < target + Q(2, 10**6), "fixed-prefix witness")
    print(f"K=2,3: all five hierarchy rows within 2*10^-6 for all k <= {h}")
    print("K=3: independent pipes give nested 11/18 but simultaneous satellites give 1")


def check_comparators():
    factors = [1 - Q(min(a, b)**2, (a + b)**2) for a, b in combinations((16, 4, 1), 2)]
    require(2 / sum(1 / f for f in factors) == Q(576, 889) > Q(11, 18),
            "three-user support direction 256:16:1")
    for alpha, multiplier, error in (
        (THREE_QUARTERS, Q(8, 7), Q(1, 7)),
        (Q(11, 18), Q(36, 29), Q(7, 29)),
    ):
        require(1 - alpha * multiplier == multiplier - 1 == error,
                "equal relative errors at the two endpoints")
    print("K=3: weights 256:16:1 give >= 576/889; unweighted estimator errors checked")


def ln_bounds(x):
    require(1 <= x <= 2, "log range reduction")
    z = Q(x - 1, x + 1)
    lo = 2 * sum(z**j / j for j in range(1, 40, 2))
    return lo, lo + 2 * z**41 / (41 * (1 - z**2))


LN2_LO, LN2_HI = ln_bounds(2)


def log2_bounds(x):
    require(x >= 1, "expected log argument at least one")
    e = x.numerator.bit_length() - x.denominator.bit_length()
    if x < 2**e:
        e -= 1
    lo, hi = ln_bounds(Q(x, 2**e))
    return e + lo / LN2_HI, e + hi / LN2_LO


def sampling_bill(size, alpha, left, right, beta):
    """Bracket the first stationary point of the scalar column charge."""
    a_lo, a_hi = log2_bounds(3)

    def derivative(x):
        lo, hi = log2_bounds(1 / x)
        fixed = 4 * x - 6 * x**2
        return (alpha * (lo - 1 / LN2_LO) + fixed - a_hi * (1 - 3 * x**2),
                alpha * (hi - 1 / LN2_HI) + fixed - a_lo * (1 - 3 * x**2))

    require(0 < alpha <= Q(1, 2) and 0 < left < right < Q(1, 3), "sampling range")
    require(-alpha / LN2_HI + 4 * right - 6 * (2 - a_hi) * right**2 < 0,
            "stationary bracket must lie in the concave part")
    slope_lo, slope_hi = derivative(left)
    require(slope_lo > 0 > derivative(right)[1], "column maximum not bracketed")
    upper = left * (alpha * log2_bounds(1 / left)[1] - a_lo * (1 - left**2)
                    + 2 * left - 2 * left**2)
    require(size * (upper + slope_hi * (right - left)) <= beta, "column charge")


def price_intervals(alpha, beta, target, c):
    """Bound the reflected, weighted trial on closed intervals, not a price grid."""
    def cost(lo, hi):
        return (hi * exp_cost(3 * hi, 1)
                + (1 - lo) * exp_cost(2 - (2 - alpha) * lo, c) - lo)

    require(THREE_QUARTERS < target < Q(49, 64), "price band")
    stack = [(Q(3, 8), Q(1, 2), 0)]
    width = leaves = 0
    while stack:
        lo, hi, depth = stack.pop()
        u = hi * (1 - hi)
        k = max(0, cost(lo, hi), cost(1 - hi, 1 - lo))
        if u < 1 - target or (
            1 - u * (1 - alpha) - (1 + 2 * u * beta) * target
            > k * (1 - (1 - target) / u)
        ):
            leaves += 1
            width += hi - lo
        else:
            require(depth < 16, f"unpaid price interval: {lo}, {hi}")
            mid = (lo + hi) / 2
            stack.extend(((lo, mid, depth + 1), (mid, hi, depth + 1)))
    require(width == Q(1, 8), "price band incomplete")
    return leaves


def check_fixed_input():
    c_lo, c_hi = ln_bounds(Q(3, 2))
    c = Q("0.810930217")
    require(Q(4, 5) < 2 * c_lo < 2 * c_hi < c < Q(5, 6), "sampling debit")
    a = log2_bounds(3)[0]
    min_j = (16 * 2 - 1).bit_length()
    max_alpha = Q(4, 3 * min_j)
    require(min_j == 5 and Q(1, 24 * min_j) < Q(1, 64), "binary input endpoint")
    require(a - Q(1, 4) > 4 * max_alpha and a - Q(2, 3) > 3 * max_alpha,
            "nonpositive column charge on both large-bias intervals")
    require(a - Q(1, 8) > Q(4, 3), "small-bias exponent")
    require(16 * Q(8, 3) * LN2_LO > 28, "uniform reference bound")
    w, gamma = Q(5, 8), Q(27, 20)
    require(2 * w + (1 - w) * max_alpha == gamma, "disclosure exponent")
    require(1 + w / 2 + 3 * w**2 / 4 < Q(13, 8), "first slack")
    require(Q(5, 6) + gamma / 2 + gamma**2 / (12 * Q(4, 5)) - (1 - w) < Q(13, 8),
            "second slack")
    require(Q(8, 45) * (QUARTER - Q(49, 128 * 28)) == Q(1, 24) + Q(1, 2880),
            "uniform fixed-input improvement")
    require(24 * 5 < 333 - 24, "log2 comparison from log2(a) >= 1")
    rows = (
        (3, 84, ".4734", ".0475275", ".0475276", ".0840941", ".764312"),
        (4, 87, ".4124", ".0316402", ".0316403", ".0673961", ".762944"),
        (5, 39, ".3752", ".0233607", ".0233608", ".0578214", ".762056"),
        (8, 33, ".3155", ".0126314", ".0126315", ".0434564", ".760549"),
        (65536, 12, ".0811", ".000000481492", ".000000481493", ".003692", ".753285"),
    )
    for size, expected, *params in rows:
        alpha, left, right, beta, target = map(Q, params)
        sampling_bill(size, alpha, left, right, beta)
        leaves = price_intervals(alpha, beta, target, c)
        require(leaves == expected, f"coverage receipt for effective size {size}")
        print(f"K=2: effective size <= {size}, floor {target}, {leaves} price leaves")


if __name__ == "__main__":
    check_two()
    check_three()
    check_price_simplex()
    check_comparators()
    check_fixed_input()
