#!/usr/bin/env python3
"""Exact finite checks for the two-use IC proof. Run with python3 -B -I -O.

The distribution-free entropy inequalities and the limits are proved in
the accompanying text, not inferred from tests on selected input laws.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations, product
from math import prod


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def check_chain_rules():
    # Check the linear cancellations on independent formal unit columns.
    # w is selector width; joint = negative read entropy + recovery entropy.
    for column in range(12):
        f, h, w, x, xk, s, sr, neg, rec, rp, rm, other = (
            int(i == column) for i in range(12)
        )
        budget = f + h + 2 * w
        joint = neg + rec
        j = (x + s + w - sr) + (sr + neg + h - joint)
        e = (xk + s + w - sr) + (sr + 2 * h - joint)
        require(budget - j == f - x + w - s + rec, "private/J cancellation")
        require(budget - e == f - xk + w - s + joint - h, "E cancellation")
        lower = xk - (f - rp)
        upper = joint + rm - h + other
        price = f - xk + joint - h
        require(upper - lower == price + other - (rp - rm), "pivot cancellation")


def read13(label, table, s):
    # Bit i of the integer is x_i; the prefix of the selector is its MSB.
    if label == 0:
        return (table >> (3 * (s >> 1))) & 7
    return (table & 3) | (((table >> (2 + s)) & 1) << 2)


def channel(read, first, second, ones=1):
    label, x, copy, t = first
    s, r, u = second
    a = read(label, x, s)
    d = read(1 - label, copy, r)
    return (x, s, t ^ (r * ones)), (s, r, d, u ^ (a * ones))


def check_swap(read, s0, s1, x0, x1, t0, t1, u0, u1, ones=1):
    y0, z0 = channel(read, (0, x0, x1, t0), (s0, s1, u0), ones)
    y1, z1 = channel(read, (1, x1, x0, t1), (s1, s0, u1), ones)
    decoded1 = y0[0], y1[0], y0[2] ^ (y1[1] * ones), y1[2] ^ (y0[1] * ones)
    decoded2 = z0[0], z1[0], z0[3] ^ (z1[2] * ones), z1[3] ^ (z0[2] * ones)
    require(decoded1 == (x0, x1, t0, t1), "receiver 1 two-slot inverse")
    require(decoded2 == (s0, s1, u0, u1), "receiver 2 two-slot inverse")
    return y0[:2], z0[:3]


def check_code13():
    # Each byte is an independent lane. XOR cannot carry across the 1024
    # choices of (T0,T1,U0,U1); all the other fields are scalar per call.
    pads = list(product(range(4), range(4), range(8), range(8)))
    ones = int.from_bytes(b"\x01" * len(pads), "little")
    t0, t1, u0, u1 = (int.from_bytes(v, "little") for v in zip(*pads))
    pairs = 0
    prefixes1, prefixes2 = set(), set()
    for x0, x1, s0, s1 in product(range(64), range(64), range(4), range(4)):
        a, b = check_swap(read13, s0, s1, x0, x1, t0, t1, u0, u1, ones)
        prefixes1.add(a)
        prefixes2.add(b)
        pairs += len(pads)
    # The final output fields range freely by varying T and U.
    shape = (2 * 64**2 * 4, 4**2 * 8, len(prefixes1) * 4, len(prefixes2) * 8)
    require(shape == (1 << 15, 1 << 7, 1 << 10, 1 << 10), "13-bit alphabet sizes")
    require(pairs == (1 << 16) * (1 << 10) == 1 << 26, "two-use message product")

    count = 0
    for x, t, s in product(range(64), range(4), range(4)):
        copy = read13(1, x, 0) | (read13(1, x, 2) << 3)
        for u in range(4 if s & 1 else 8):
            y, z = channel(read13, (1, x, copy, t), (s, s, u))
            require((y[0], y[2] ^ y[1]) == (x, t), "one-slot receiver 1")
            mask = 3 if z[0] & 1 else 7
            require((z[0], (z[3] ^ z[2]) & mask) == (s, u), "one-slot receiver 2")
            count += 1
    require(count == 256 * 24 == (1 << 11) * 3, "one-use private code size")

    def second_output(x, s):
        return channel(read13, (0, x, 0, 0), (s, 0, 0))[1]

    require(second_output(0, 0) == second_output(8, 0), "prefix 0 collision")
    require(second_output(0, 2) != second_output(8, 2), "prefix 1 separation")
    print(f"13-bit channel: {pairs} two-use pairs decoded (16 + 10 bits); "
          f"{count} one-use pairs decoded")


def check_count13(extra):
    for size in range(5, 9):
        for payloads in combinations(range(8), size):
            for shift in range(1, 8):
                require(any((u ^ shift) in payloads for u in payloads), "large translates")

    # For each triple, bound the X projection by a negative image size
    # times the size of a positive fiber, using the best two coordinates.
    projection = 0
    for positive in combinations(range(4), 3):
        for negative in product(range(4), repeat=3):
            bound = 0
            for label in range(2):
                drop = max(extra[label, positive[i], positive[j]]
                           - extra[1 - label, negative[i], negative[j]]
                           for i, j in combinations(range(3), 2))
                bound += 1 << (6 - drop)
            projection = max(projection, bound)
    require(projection == 48, "large-selector projection bound")
    for d in range(1, 5):
        for x_count, second in ((64, 24 * d), (projection, 32 * d)):
            require(x_count * (4 // d) * second <= 6144, "one-use product converse")


def check_partition13(extra):
    triples = 0
    for r in product(range(4), repeat=4):
        for s in (0, 1):
            require(extra[0, s, s + 2] - extra[1, r[s], r[s + 2]] >= 2,
                    "label-zero prefix pair")
        for prefix in (0, 1):
            group = [s for s in range(4) if r[s] >> 1 == prefix]
            for s, t in combinations(group, 2):
                require(extra[1, s, t] - extra[0, r[s], r[t]] == 1,
                        "label-one within-group pair")
            if len(group) == 3:
                triples += 1
                positive = Counter(tuple(read13(1, x, s) for s in group) for x in range(64))
                negative = {tuple(read13(0, x, r[s]) for s in group) for x in range(64)}
                require(len(positive) == 32 and set(positive.values()) == {2}
                        and len(negative) == 8, "three-pivot charge")
    require(triples == 128, "all 3+1 maps")
    for j in (1, 2):
        endpoint = F(1, 1 << j)
        require((1 + endpoint)**3 <= 8 * endpoint, "pair convex endpoints")
    # 2^(-1/3) >= 3/4 handles both the chord and the large-price triple.
    require(F(3, 4)**3 <= F(1, 2), "triple plus singleton")
    base = 1 / (F(1, 4) + F(1, 2))
    require(base == F(4, 3) and base**8 > 2**3, "label divergence gap")
    print("13-bit converse: N1^0=6144; all 256 price maps, "
          "HK improvement >= log2(4/3)/3 > 1/8 bit/use")


def check_prices13():
    selectors = range(4)
    extra = {}
    for label, s, t in product(range(2), selectors, selectors):
        fibers = Counter((read13(label, x, s), read13(label, x, t)) for x in range(64))
        d = len(fibers).bit_length() - 1 - 3
        expected = 3 * ((s >> 1) != (t >> 1)) if label == 0 else int(s != t)
        require(d == expected and len(fibers) == 1 << (3 + d), "joint read size")
        require(set(fibers.values()) == {1 << (3 - d)}, "positive fiber sizes")
        for first in range(8):
            choices = {b for a, b in fibers if a == first}
            require(len(choices) == 1 << d, "negative conditional read sizes")
        extra[label, s, t] = d

    check_count13(extra)
    check_partition13(extra)

    # No restriction on the minimizing map r(s), including off support.
    # Each permutation charges each p and each b exactly once.
    perms = list(permutations(selectors))
    worst = []
    for label in range(2):
        def score(r, pi):
            return sum(extra[label, s, t] - extra[1 - label, r[s], r[t]]
                       for s, t in enumerate(pi))

        worst.append(min(max(score(r, pi) for pi in perms)
                         for r in product(selectors, repeat=4)))
    require(worst == [8, 3], "permutation certificate for the two labels")
    require(3**5 < 2**8, "log2(3/2) < 3/5 and log2(3) < 8/5")
    intercept = min(F(worst[1 - x], 4) - x - F(3, 5) for x in (0, 1))
    slope = max(worst)
    mu = F(1, 256)
    require(1 - mu >= mu > 0, "common HK weights")
    vertex = mu * slope / 2
    gap = mu * intercept - vertex**2
    require(intercept == F(3, 20) and gap == F(7, 20480), "completed square")
    print(f"Coarser certificate: 256 maps x 24 permutations per label, worst {worst}; "
          f"gap >= {gap} bit/use")


def remainder(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a


def check_field(h, modulus):
    require(modulus.bit_length() == h + 1, "field degree")
    # A reducible binary polynomial has a factor of degree at most h/2.
    for divisor in range(2, 1 << (h // 2 + 1)):
        require(remainder(modulus, divisor) != 0, f"factor {divisor} of {modulus}")


def multiply(a, b, modulus):
    value = 0
    while b:
        if b & 1:
            value ^= a
        a <<= 1
        b >>= 1
    return remainder(value, modulus)


def rank(columns):
    pivots = {}
    for column in columns:
        while column:
            bit = column.bit_length() - 1
            if bit not in pivots:
                pivots[bit] = column
                break
            column ^= pivots[bit]
    return len(pivots)


def check_read_ranks(t, h, modulus):
    check_field(h, modulus)
    k = (t - 1) * h // (2 * t)
    require(h % (2 * t) == 0 and 0 < 2 * k <= h, "balanced widths")
    selectors = range(1 << (2 * k))
    matrices = {}
    for label, s in product(range(2), selectors):
        point = s if label else s >> k
        columns = []
        power = 1
        for j in range(t):
            bits = h // 2 if label and j else h
            columns.extend(multiply(1 << i, power, modulus) & ((1 << bits) - 1)
                           for i in range(h))
            power = multiply(power, point, modulus)
        matrices[label, s] = columns
    for indices in combinations_with_replacement(selectors, t):
        for label in range(2):
            columns = zip(*(matrices[label, s] for s in indices))
            joint = rank(sum(v << (i * h) for i, v in enumerate(col)) for col in columns)
            expected = (h + (len(set(indices)) - 1) * (h // 2) if label
                        else h * len({s >> k for s in indices}))
            require(joint == expected, f"read rank: {t=}, {h=}, {label=}, {indices=}")
    budget = (t + 1) * h + 4 * k
    require(F((t - 1) * h, 2 * t) == k, "rank and selector charges balance")
    require(F(budget, budget - k) == F(16, 15), "balanced t=2,3 ratio")


def linear_read(k, h, modulus):
    def read(label, table, s):
        x, y = table & ((1 << h) - 1), table >> h
        point = s if label else s >> k
        value = multiply(y, point, modulus)
        return x ^ (value & ((1 << (h // 2)) - 1) if label else value)

    return read


def affine_inputs(*widths):
    payloads = [(0,) * len(widths)]
    for j, width in enumerate(widths):
        for bit in range(width):
            vector = [0] * len(widths)
            vector[j] = 1 << bit
            payloads.append(tuple(vector))
    return payloads


def check_linear_code():
    # G=1. At fixed selectors the encoder, channel and decoder are affine
    # over F_2, so zero and the unit vectors suffice for all 84 payload bits.
    k, h, modulus = 3, 12, 0x1053
    check_field(h, modulus)
    read = linear_read(k, h, modulus)
    widths = (2 * h, 2 * h, 2 * k, 2 * k, h, h)
    payloads = affine_inputs(*widths)
    selectors = range(1 << (2 * k))
    for s0, s1 in product(selectors, repeat=2):
        for payload in payloads:
            check_swap(read, s0, s1, *payload)
    bits = sum(widths) + 4 * k
    require(bits == 96 and F(h, 4) - F(3, 2) == F(3, 2), "G=1 code and gap")
    print(f"Linear G=1: {len(selectors)**2} selector pairs x {len(payloads)} "
          f"affine tests, covering 2^{bits} message pairs")


def check_calibrated():
    k, h, modulus = 2, 8, 0x11B
    check_read_ranks(2, h, modulus)
    read = linear_read(k, h, modulus)
    m = 1 << k
    selectors = range(m * m)

    def cost(s):
        return k - int(s >> k == m - 1)

    # T_* and V are the low bits of t and u.
    def table(first, second):
        label, x, copy, t = first
        s, r, flag, u = second
        if flag:
            d = read(1 - label, copy, r)
            z = u ^ ((read(label, x, s) << 1) | label)
        else:
            d, z = 0, (u >> cost(s)) << cost(s)
        return (x, s, t ^ ((r << 1) | flag)), (s, r, flag, d, z)

    widths = (2 * h, 2 * h, 2 * k + 1, 2 * k + 1, h + 1, h + 1)
    payloads = affine_inputs(*widths)
    for s0, s1 in product(selectors, repeat=2):
        for x0, x1, t0, t1, u0, u1 in payloads:
            y0, z0 = table((0, x0, x1, t0), (s0, s1, 1, u0))
            y1, z1 = table((1, x1, x0, t1), (s1, s0, 1, u1))
            require((y0[0], y0[2] ^ ((y1[1] << 1) | 1)) == (x0, t0)
                    and (y1[0], y1[2] ^ ((y0[1] << 1) | 1)) == (x1, t1),
                    "calibrated first inverse")
            require((z0[0], z0[4] ^ (z1[3] << 1)) == (s0, u0)
                    and (z1[0], z1[4] ^ ((z0[3] << 1) | 1)) == (s1, u1),
                    "calibrated second inverse")

    active = 1 << (h + 1)
    idle = [len({table((0, 0, 0, 0), (s, s, 0, u))[1] for u in range(active)})
            for s in selectors]
    # The partition sum is monotone in the good set. Try all maximum sizes.
    upper = max(sum(active if s in good else idle[s] for s in selectors)
                for good in combinations(selectors, m))
    count = 0
    for s in selectors:
        flag = int(s >> k == 0)
        drop = 0 if flag else cost(s)
        count += 1 << (h + 1 - drop)
        for x, t, v in affine_inputs(2 * h, 2 * k + 1, h + 1 - drop):
            u = v << drop
            y, z = table((0, x, read(0, x, 0), t), (s, s, flag, u))
            decoded_t = y[2] ^ ((y[1] << 1) | int(y[1] >> k == 0))
            require((y[0], decoded_t) == (x, t), "calibrated private first inverse")
            require((z[0], z[4] ^ (z[3] << 1)) == (s, u), "calibrated private second inverse")
    require(count == upper == 2 * m * active, "sharp selector partition")
    one = count << (2 * h + 2 * k + 1)
    two = 1 << (sum(widths) + 4 * k)
    require(one == 1 << 33 and two == one**2 * 4, "calibrated product counts")
    print("Calibrated G=1: 1820 good sets, affine inverses, H1=33 and H2=34")


def check_differences(k, h, modulus):
    check_field(h, modulus)
    # All differences of distinct field points for zero-extended selectors.
    for d in range(1, 1 << (2 * k)):
        cols = [multiply(1 << i, d, modulus) for i in range(h)]
        require(rank(cols) == h, "full multiplication rank")
        require(rank(x & ((1 << (h // 2)) - 1) for x in cols) == h // 2,
                "projected multiplication rank")


def check_one_sided():
    k, h, modulus = 4, 32, 0x10000008D
    check_differences(k, h, modulus)
    read = linear_read(k, h, modulus)
    # Only the matching negative read enters the other slot's decoder.
    payloads = affine_inputs(2 * h, h)
    for label, s in product(range(2), range(1 << (2 * k))):
        for x, u in payloads:
            y, z = channel(read, (label, x, 0, 0), (s, 0, u))
            _, other = channel(read, (1 - label, 0, x, 0), (0, s, 0))
            require((y[0], z[0], z[3] ^ other[2]) == (x, s, u), "Z projected outputs")
    gap = min(k, F(h, 8)) - 1 - F(2 * k, 4) - F(3, 4)
    require(gap == F(1, 4), "hidden-address charge")
    print(f"One-sided k=4: projected decoder, two-use rate {3*h+2*k}, gap >= {gap}")


def check_families():
    check_read_ranks(2, 4, 0x13)
    check_read_ranks(3, 6, 0x43)
    h, k, modulus = 20, 5, 0x100009
    check_differences(k, h, modulus)
    widths = 1 + 4 * h + 2 * k, h + 4 * k, 2 * h + 4 * k, 2 * h + 4 * k
    require(sum(widths) == 251 and 2**sum(widths) < 10**80, "h=20 shape")
    budget = 3 * h + 4 * k
    gap = min(k, F(h, 4)) - F(3, 2)
    require((budget, gap) == (80, F(7, 2)), "h=20 bound")

    # Check the two affine endpoints in the good-mass variable in (8).
    # G=1 and the increment certify affine identities for all integer G>=1.
    for g, constant in ((1, 1), (1, 0)):
        loss = F(3, 2) * constant
        linear_k = g + 2 * constant
        for k, h in ((8 * g, 256 * g), (linear_k, 4 * linear_k)):
            for good in (0, 1):
                bound = good * k + (1 - good) * F(h, 4) - loss
                require(bound >= k - loss >= g + F(constant, 2), "arbitrary gain inequality")
        h = 4 * linear_k
        rates = 2 * h + 2 * linear_k, h + 2 * linear_k
        require(rates == (10 * linear_k, 6 * linear_k), "linear family rates")
        require(sum(rates) - linear_k + loss == 15 * linear_k + loss, "HK row bound")
        k = g + constant
        hk1 = 10 * k + constant + 4 * k + constant + k + constant
        hk2 = 16 * k + 2 * constant
        require(hk1 == 15 * k + 3 * constant and hk2 - hk1 == g, "calibrated gain")
        k = 2 * g + 4 * constant
        require(F(k, 2) - F(7 * constant, 4) == g + F(constant, 4), "Z gain")
    print(f"Linear reads: ranks at h=4,6,20; h=20 sum {budget}, gap >= {gap}; "
          "coordinate and linear-width gain coefficients OK")


def check_replacement():
    beta = F(1, 64)
    pair_error = lost = 0
    for flags in product((0, 1), repeat=2):
        mass = prod(beta if f else 1 - beta for f in flags)
        pair_error += mass * any(flags)
        # In units of k, X,S need their own slot and T,U need both.
        lost += mass * (10 * sum(flags) + 12 * any(flags)) / 2
    require(pair_error == F(127, 4096) and lost == 10 * beta + 6 * pair_error,
            "missing fields for each replacement pattern")

    entropy = {64: F(1, 8), 32: F(1, 4), 16: F(3, 8)}
    for d, bound in entropy.items():
        exponent = d * bound
        require(exponent.denominator == 1
                and ((d - 1)**(d - 1) << exponent.numerator) > d**d,
                "binary entropy bound")
    require(1 - lost > F(21, 32) and F(3, 2) + 2 * entropy[64] == F(7, 4),
            "private two-slot information margin")

    direct, masked = F(1, 32), F(1, 16)
    # A uniform replacement matches a direct field with positive probability.
    require(2 * beta == direct and 2 * pair_error < masked, "outer distances")
    require(1 - 10 * direct - 6 * masked == F(5, 16)
            and F(3, 2) + 2 * (entropy[32] + entropy[16]) == F(11, 4),
            "fieldwise outer packing margin")
    print("Full support: replacement flags, entropy and outer-distance margins OK")


def check_tagged_hk(table):
    # Exact attaining law at m=1. A marginal with counts n_i summing to D
    # has 2^(D H) = D^D / prod(n_i^n_i), so no logarithms are approximated.
    firsts = [((0, w, v, t), (0, v), 1)
              for w, v, t in product(range(8), range(4), range(2))]
    firsts += [((1, x), (1, x & 3), 4) for x in range(16)]
    law = Counter()
    for first, public, weight in firsts:
        for s, u in product(range(2), range(4)):
            y, z = table(first, (s, u))
            law[public, first, s, (s, u), y, z] += weight * (4 if s == 0 else 1)
    total = sum(law.values())

    def mass(columns, tag):
        counts = Counter()
        for row, weight in law.items():
            if tag is None or row[0][0] == tag:
                counts[tuple(row[i] for i in columns)] += weight
        return prod(n**n for n in counts.values())

    def information(inputs, output, given, tag=None):
        return F(mass(given, tag) * mass(given + inputs + (output,), tag),
                 mass(given + inputs, tag) * mass(given + (output,), tag))

    unit = 1 << total
    u1, v1 = unit**3, unit**2
    u2 = 1 << (4 * total // 5)
    v2 = F(5**(total // 2), u2)
    for own, x, other, y, u, v, w in ((0, 1, 2, 4, u1, v1, v2), (2, 3, 0, 5, u2, v2, v1)):
        a = information((x,), y, (own, other))
        d = information((x,), y, (other,))
        e = information((x, other), y, (own,))
        g = information((x, other), y, ())
        require((a, e) == (u, u * w), "tagged a,e packing equalities")
        slack = 1 if own == 0 else v2
        require((d, g) == (u * v * slack, u * v * w * slack) and slack >= 1,
                "tagged d,g packing and slack")
    require((u1 * v1 * u2 * v2)**2 == (4 * 2**8 * 5)**total, "tagged HK sum")

    # Tag 1 has half the mass: the product is 2^(total * (J_1 + E_1)/2).
    j = information((1, 2), 4, (), 1) * information((3,), 5, (0, 2), 1)
    e = information((1, 2), 4, (0,), 1) * information((3, 0), 5, (2,), 1)
    require(j * e == 40**total > 32**total, "tag-one half-weight counterexample")


def check_tagged_graphs():
    # Both mixed patterns are present. Enumerate all selector multiplicity
    # profiles at m=1, not a restricted sample of payload distributions.
    n = 2
    edges = list(product(range(n), repeat=2))
    best = 0
    for profile in product(range(n**2 + 1), repeat=len(edges)):
        size = sum(profile)
        if not size:
            continue
        r = {edge: count for edge, count in zip(edges, profile) if count}
        first = 0
        for j in (0, 1):
            degree = max(Counter(edge[j] for edge in r).values())
            heavy = Counter(edge[1 - j] for edge in r if 2 * r[edge] > n**2)
            power = 6 if max(heavy.values(), default=0) >= 2 else 8
            first += n**power // degree
        both = min(n**8, n**10 // size)
        for a, b in combinations(r, 2):
            if a[0] != b[0] and a[1] != b[1]:
                both = min(both, (n**4 // r[a]) * (n**4 // r[b]))
        best = max(best, (first + both) * size)
    require(best == 2 * n**11 + n**7, "tagged two-slot product upper bound")


def check_tagged_code(m, modulus):
    n, h = 1 << m, 2 * m
    check_field(h, modulus)
    for diff in range(1, n):
        require(rank(multiply(diff, 1 << i, modulus) for i in range(h)) == h,
                "two distinct evaluations determine a tagged table")

    def table(first, second):
        s, u = second
        data = first[2] if first[0] == 0 else first[1]
        read = (data & ((1 << h) - 1)) ^ multiply(data >> h, s, modulus)
        if first[0] == 0:
            return (0, first[1], first[3] ^ s), (0, s, read)
        return (1, data, s), (1, s, u ^ read)

    def inputs(*widths):
        if m == 1:
            return product(*(range(1 << w) for w in widths))
        return affine_inputs(*widths)

    one = two = 0
    for s in range(n):
        for tag in (0, 1):
            for (x,) in inputs((3 + tag) * m):
                first = (1, x) if tag else (0, x, 0, 0)
                y, z = table(first, (s, 0))
                require((y[0], y[1], z[1]) == (tag, x, s), "tagged one-use inverse")
                one += 1
        for w, t, x, u in inputs(3 * m, m, 4 * m, 2 * m):
            a = table((0, w, x, t), (s, u))
            b = table((1, x), (s, u))
            for mixed in ((a, b), (b, a)):
                ys, zs = zip(*mixed)
                i = ys[0][0]
                require((ys[i][1], ys[i][2] ^ ys[1 - i][2], ys[1 - i][1]) == (w, t, x),
                        "mixed-tag first inverse")
                require((zs[0][1], zs[0][2] ^ zs[1][2]) == (s, u), "mixed-tag second inverse")
                two += 1
        for x, u in inputs(4 * m, 2 * m):
            _, z = table((1, 0), (s, u))
            y, _ = table((1, x), (s, u))
            require((y[1], z[1], z[2]) == (x, s, u), "11 inverse")
            two += 1
    product1 = n**5 + n**4
    product2 = 2 * n**11 + n**7
    if m == 1:
        require((one, two) == (product1, product2), "exhaustive tagged code sizes")
        check_tagged_hk(table)
        print(f"Tagged m=1: {one} one-use and {two} two-use pairs; "
              "624 nonempty edge profiles and all 8 HK inequalities")

    # Square the exponentials to check both branch ceilings at the common
    # weight: 2^(4m*mu) = N^2 + N - 1. The visible tag adds one bit.
    scale = n**2 + n - 1
    kappa = F(scale, n**2)
    branch0 = n**8 * scale
    branch1 = n**12 * max(F(1, n**2), kappa**2 / scale)
    hk_squared = 4 * branch0
    require(branch0 == branch1 and product1**2 < hk_squared, "HK versus one-use product")
    require((product2 > hk_squared) == (m >= 2), "strict tagged two-use gain")
    require(2 * n**11 < product2 < 4 * n**11, "tagged half-bit bracket")
    if m == 4:
        require(17**8 < 2 * 16**8 and product2**15 > hk_squared**16, "ratio > 16/15")


def check_one_read():
    check_tagged_graphs()
    for m, modulus in ((1, 0x7), (2, 0x13), (4, 0x11B)):
        check_tagged_code(m, modulus)
    for cut1, cut2 in ((4, 6), (7, 5)):
        require(F(cut1 + 3 * cut2, 4) == F(11, 2), "tag pattern upper bound")
    print("Tagged m=2,4: affine inverses and exact HK endpoints; "
          "code/H1 > 16/15 at m=4, limiting ratio 11/10")


if __name__ == "__main__":
    check_chain_rules()
    check_code13()
    check_prices13()
    check_linear_code()
    check_families()
    check_calibrated()
    check_one_sided()
    check_replacement()
    check_one_read()
    print("PASS: exact finite replay; the all-law and all-length proofs are analytic.")
