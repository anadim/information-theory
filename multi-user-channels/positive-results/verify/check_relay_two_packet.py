"""Exact finite checks for the two-packet relay. Run with python3 -B -I -O."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import accumulate, combinations, product
from math import comb, factorial, prod


def check(test, label):
    if not test:
        raise ArithmeticError(label)


BITS = (0, 1)
PACKETS = range(4)
PAIRS = tuple(product(PACKETS, repeat=2))


def channel(w, t, x):
    s, r, u = w
    return s, t[r], u ^ x[s]


def check_rows():
    inputs = tuple(product(BITS, BITS, PACKETS))
    outputs = tuple(product(BITS, PACKETS, PACKETS))
    initial, noisy_y = Counter(), Counter()
    for t in PAIRS:
        peaks = Counter()
        given_xt = {x: Counter() for x in PAIRS}
        for w in inputs:
            row = Counter(channel(w, t, x) for x in PAIRS)
            sd = (w[0], t[w[1]])
            check(row == {sd + (z,): 4 for z in PACKETS}, "masked packet law")
            peaks |= row
            noisy_row = Counter()
            for x in PAIRS:
                # Joint masses in units of 2^(-15) after a 1/64 destination reset.
                clean = channel(w, t, x)
                weights = {y: 1 + 2016 * (y == clean) for y in outputs}
                check(min(weights.values()) == 1 and sum(weights.values()) == 2**11,
                      "full support and state marginal")
                noisy_row.update(weights)
                projection = Counter()
                for (s, _, z), mass in weights.items():
                    projection[s, z] += mass
                check(sorted(projection.values()) == [4] * 7 + [4 * 505], "source cut noise")
                given_xt[x].update(projection)
            check(all(noisy_row[y] == 16 * (505 if y[:2] == sd else 1) for y in outputs),
                  "destination cut noise")
            noisy_y.update(noisy_row)
        check(all(len(c) == 8 and set(c.values()) == {2**12} for c in given_xt.values()),
              "uniform source-cut projection")
        initial[Fraction(sum(peaks.values()), len(PAIRS))] += 1
    check(len(noisy_y) == 32 and set(noisy_y.values()) == {2**18}, "uniform noisy output")
    check(initial == {2: 4, 4: 12}, "one-use optimum for every initial pair")


def check_two_use_peaks():
    """All 256 source words, not just the structured zero-error code."""
    inputs = tuple(product(BITS, BITS, PACKETS))
    policies = (
        (lambda x: (0, 1), 16),
        (lambda x: x, 32),
        (lambda x: (x[0], x[0]), 20),
        (lambda x: (x[0] ^ x[1],) * 2, 8),
    )
    for forward, expected in policies:
        peaks = Counter()
        for u, v in product(inputs, repeat=2):
            row = Counter((channel(u, (0, 1), x), channel(v, forward(x), y))
                          for x, y in product(PAIRS, repeat=2))
            check(max(row.values()) <= 16, "two-use likelihood ceiling")
            peaks |= row
        check(len(peaks) <= 2**9, "two-use output support")
        check(Fraction(sum(peaks.values()), len(PAIRS)**2) == expected, "two-use peak sum")


def delayed(n, delay, size=4):
    """All messages and full independent tapes, including the unused final ones."""
    tags = ((0, 1),) * delay
    length = n - delay
    pairs = tuple(product(range(size), repeat=2))
    tapes = tuple(product(pairs, repeat=n))
    # A fixed masked letter forces one packet, regardless of the relay policy.
    fiber = max(max(Counter(x[s] for x in pairs).values()) for s in BITS)
    output_limit = (2 * size)**n * max(len(set(t)) for t in pairs)**delay * size**length
    target = Fraction(output_limit * fiber**n, len(tapes))
    check(target == 2**(n + delay) * size**length, "likelihood ceiling")
    peaks = Counter()
    first_row = None
    messages = product(product(BITS, repeat=n), product(BITS, repeat=delay),
                       product(range(size), repeat=length))
    for k, (s, r0, payload) in enumerate(messages, 1):
        r = r0 + s[:length]
        u = payload + (0,) * delay
        row, joint = Counter(), Counter()
        for tape in tapes:
            relay = tags + tape[:length]
            if size == 4:
                y = tuple(channel(w, t, x) for w, t, x in zip(zip(s, r, u), relay, tape))
            else:
                y = tuple((a, t[b], (m + x[a]) % size)
                          for a, b, m, t, x in zip(s, r, u, relay, tape))
            row[y] += 1
            joint[y, relay] += 1
        check(len(row) == size**n and set(row.values()) == {fiber**n}, "output fibers")
        check(set(joint.values()) == {size**delay}, "uniform relay-word posterior")
        for y, count in row.items():
            a, d, z = zip(*y)
            decoded = tuple((v ^ b) if size == 4 else (v - b) % size
                            for v, b in zip(z, d[delay:]))
            check((a, d[:delay], decoded) == (s, r0, payload), "delayed decoder")
            check(y not in peaks, "zero-error supports overlap")
            peaks[y] = count
        if k == 1:
            first_row = row
        check(sum(peaks.values()) == k * len(tapes), "restricted-code success")
    check(k == target and len(peaks) == output_limit, "startup count or output saturation")
    peaks |= first_row  # Any number of repetitions adds no likelihood peak.
    peak_sum = Fraction(sum(peaks.values()), len(tapes))
    check(peak_sum == target, "overloaded-code peak sum")
    for error in (Fraction(0), Fraction(1, 8), Fraction(1, 3), Fraction(1, 2)):
        limit = target // (1 - error)
        check(peak_sum / limit >= 1 - error > peak_sum / (limit + 1), "fixed-error threshold")
    return k


def check_rigidity():
    # A used second slot may depend only on the previously selected packet.
    projections = [{tuple(f[x[a]] for x in PAIRS) for f in product(PACKETS, repeat=4)}
                   for a in BITS]
    masks = {}
    for slot in projections[0] | projections[1]:
        image = sum(1 << v for v in set(slot))
        masks[slot] = tuple(image if slot in p else 0 for p in projections)
    valid = 0
    for (a, b), (c, d) in product(masks.values(), repeat=2):
        if (a | c) == (b | d) == 15:
            check({(a, b), (c, d)} == {(15, 0), (0, 15)}, "non-permutation slot")
            valid += 1
    check(valid == 2 * factorial(4)**2, "two-use relay map count")
    return valid


def information_powers(rows):
    """Return 2^(N I(left;right|given)) as a rational for a weight-N law."""
    total = sum(mass for _, mass in rows)

    @lru_cache(None)
    def volume(fields):
        counts = Counter()
        for point, mass in rows:
            counts[tuple(point[f] for f in fields)] += mass
        return prod(c**c for c in counts.values())

    def info(left, right, given=""):
        return Fraction(volume(left + right + given) * volume(given),
                        volume(left + given) * volume(right + given))

    return total, info


def trial(width, diagonal=False, side_info=False):
    rows = []
    for w, t, x in product(product(BITS, BITS, PACKETS), PAIRS, PAIRS):
        s, r, u = w
        if side_info:
            if u or (s and r) or t[1] != (t[0] ^ 1):
                continue
            v = x[0] % 2, (x[0] ^ x[1]) // 2
            weight = 1
        else:
            if not diagonal and t[0] == t[1]:
                continue
            v = x[0] % (2**width)
            weight = 1 if s else 2**width
            if diagonal and t[0] != t[1]:
                weight *= 5
        rows.append((dict(w=w, t=t, x=x, y=channel(w, t, x), v=v), weight))
    n, info = information_powers(rows)
    a = info("w", "yv", "t")
    penalty = info("x", "v", "wty")
    b = info("wt", "y") / penalty
    cost, link, side = info("x", "v", "t"), info("t", "y"), info("v", "y", "t")
    check(info("w", "x", "t") == 1, "DF term")
    check(b * cost == a * link * side, "CF chain rule")
    check(info("x", "v", "ty") * side == cost, "conditional compression cost")
    if side_info:
        check(n % 3 == 0, "side-information denominator")
        check((cost, link, side) == (4**n, 2**(4*n//3), 2**(2*n//3)), "side information")
        check(cost > link and a == b == 3**n, "Wyner-Ziv budget")
    else:
        check(not diagonal or n % 16 == 0, "diagonal denominator")
        loss = n // 16 if diagonal else 0
        check((cost, link, side) == (2**(width*n), 2**(n + loss), 1), "CF budget")
        check(a * 2**loss == (4, 6, 10)[width]**n, "first CF entry")
        check(b == (8, 6, 5)[width]**n, "second CF entry")
        if not diagonal:
            check(info("t", "y", "w") == 4**n and penalty**(1 + 2**width) == 2**(width*n),
                  "relay-only cut and description penalty")
        if width == 0 and not diagonal:
            check(info("w", "xy", "t") == 16**n and info("wt", "y") == 8**n,
                  "simultaneous cut-set witness")
            check(info("x", "x", "wty") == 4**n, "unselected state is not recoverable")
            check(info("w", "y", "t") == 4**n, "direct transmission")
            check(info("x", "x", "t") > link * info("x", "y", "t"), "copy is infeasible")
        if width == 2 and not diagonal:
            # Retention 1/2 turns this infeasible full-packet mode into a feasible one.
            erased = [(dict(point, v=None), mass) for point, mass in rows]
            total, thin = information_powers(rows + erased)
            first = thin("w", "yv", "t")
            second = thin("wt", "y") / thin("x", "v", "wty")
            check(thin("x", "v", "ty") == thin("t", "y") == 2**total, "erasure budget")
            check(first == second and second > b**2, "erasure balances and improves CF")


def shifted_description(q):
    pairs = tuple(product(range(q), repeat=2))
    rows = []
    for w, t, x, shift in product(product(BITS, BITS, range(q)), pairs, pairs, BITS):
        if t[0] == t[1]:
            continue
        s, r, u = w
        y = (s, t[r], (u + x[s]) % q)
        v = (x[0] + shift) % q
        rows.append((dict(w=w, t=t, x=x, y=y, v=v), 2 if s else q))
    n, info = information_powers(rows)
    check(info("x", "v", "t") == info("t", "y") == Fraction(q, 2)**n, "shift budget")
    check(info("v", "y", "t") == 1 and info("w", "yv", "t") == (q + 2)**n, "shift rate")


def relaxed_endpoints():
    for fair in BITS:
        rows = []
        for w, t, x in product(product(BITS, BITS, PACKETS), PAIRS, PAIRS):
            group = t[0] ^ t[1]
            if not group or (not fair and group != w[0] + 1):
                continue
            v = x[group - 1] if group != 3 else 0
            point = dict(w=w, s=w[0], t=t, x=x, y=channel(w, t, x), v=v)
            rows.append((point, 2 if group == 3 else 1))
        n, info = information_powers(rows)
        check(info("s", "t") == 2**((1 - fair)*n), "relaxed selector correlation")
        check(info("x", "v", "t") == info("t", "y") == 2**((2 - fair)*n), "relaxed cost")
        check(info("w", "yv", "t")**2 == 2**((6 - fair)*n), "relaxed objective")


def check_tables():
    # Upper bounds on scale * j^(24/23) for the indicator test of the list bound.
    scale = 1024
    upper = [next(u for u in range(5*scale + 1) if u**23 >= scale**23 * j**24)
             for j in range(5)]
    scores = Counter()
    for m in range(1, 17):
        rhs = 2**11 * scale**138 * m**140
        for ones in combinations(range(16), m):
            rows, cols = [0] * 4, [0] * 4
            for cell in ones:
                rows[cell // 4] += 1
                cols[cell % 4] += 1
            lhs = sum(sum(upper[k] for k in counts)**23 for counts in (rows, cols))
            check(lhs**6 <= rhs, "one-site list inequality on indicators")
            if m == 8:
                row_factor, col_factor = (prod(k**k * (4-k)**(4-k) for k in counts)
                                          for counts in (rows, cols))
                scores[row_factor**2 * col_factor] += 1
    top, second = sorted(scores, reverse=True)[:2]
    check(sum(scores.values()) == comb(16, 8), "balanced maps")
    check((top, scores[top]) == (2**80, 6), "optimal balanced maps")
    check((second, scores[second]) == (2**40 * 3**18, 288), "runner-up balanced maps")


def grouped_size(k):
    return 40**(k//2) * 6**(k % 2)


def check_grouping():
    options = []
    for a, b in product(range(3), repeat=2):
        cost = a + b
        factor = 2 * (2**a + 2**b)
        bound = 16 * Fraction(5, 2)**cost * Fraction(9, 10)**(cost % 2)
        check(factor**2 <= bound, "local parity bound")
        check((factor**2 == bound) == (min(a, b) == 0), "local equality")
        options.append((cost, factor))
    # Independently optimize over the whole integer grid, not just the vertices.
    best = {0: 1}
    for k in range(1, 65):
        updated = {}
        for spent, value in best.items():
            for cost, factor in options:
                key = spent + cost
                updated[key] = max(updated.get(key, 0), factor * value)
        best = updated
        check(best[k] == grouped_size(k), f"group size {k}")
        check(all(v <= best[k] * 2**max(c - k, 0) for c, v in best.items()),
              f"unadjusted compression budgets at group size {k}")
        check((best[k]**2 == 40**k) == (k % 2 == 0), "pooled equality")
    check(4 < 6 and 32 < 6**2 < 40 < 8**2 and 256**2 > 40**3, "strict gaps")


def joint_decoder(n, lanes=1):
    if lanes == 1:
        widths = (2, 0) * ((n - 1) // 2) + (1,) * ((n - 1) % 2) + (0,)
        expected = 4 * grouped_size(n - 1)
    else:
        group = (2, 0) * (lanes // 2) + (1,) * (lanes % 2)
        widths = group * (n - 1) + (0,) * lanes
        expected = 4**lanes * grouped_size(lanes)**(n - 1)
    offsets = tuple(accumulate(widths, initial=lanes))
    check(offsets[-1] == len(widths) == n * lanes, "relay-word length")
    for i, w in enumerate(widths):
        if w:
            check(offsets[i] // lanes == i // lanes + 1, "strictly causal forwarding")
            if lanes > 1:
                check((offsets[i+1] - 1) // lanes == i // lanes + 1, "next vector use")
    symbols = [tuple((s, r, u) for s, r in product(BITS, repeat=2)
                     for u in range(1 if s else 2**w)) for w in widths]
    # X_1 is ignored: when S=1 the decoder does not read Z; T uses only X_0.
    count = 0
    for message in product(*symbols):
        count += 1
        for x0 in product(PACKETS, repeat=len(widths)):
            sent = [0] * lanes
            for i, w in enumerate(widths):
                sent.extend(x0[i] >> j & 1 for j in range(w))
            relay = tuple((2*b, 2*b + 1) for b in sent)
            y = [channel(m, t, (v, 0)) for m, t, v in zip(message, relay, x0)]
            recovered = tuple((d & 2, (d & 2) + 1) for _, d, _ in y)
            check(recovered == relay, "relay-word reconstruction")
            for i, (s, d, z) in enumerate(y):
                width = widths[i] if s == 0 else 0
                pad = sum((y[offsets[i]+j][1] >> 1) << j for j in range(width))
                u = (z ^ pad) % (2**width)
                check((s, d % 2, u) == message[i], "joint message reconstruction")
    check(count == expected, "joint count")
    return count


def main():
    check_rows()
    check_two_use_peaks()
    counts = [delayed(n, 1) for n in range(1, 4)]
    check(counts == [4, 32, 256], "three-bit channel startup")
    for case in ((3, 2, 4), (3, 3, 4), (2, 1, 3), (2, 1, 2)):
        delayed(*case)
    maps = check_rigidity()
    print(f"PASS: N=2^(3n-1) {counts}; MAP peaks, average success, thresholds, delays; {maps} second maps")
    for width in range(3):
        trial(width)
    trial(1, diagonal=True)
    trial(2, side_info=True)
    for q in (2, 3):
        shifted_description(q)
    relaxed_endpoints()
    check_grouping()
    print("PASS: DF=0; CF=log2(6); erasure, budgets; grouped ceiling log2(40)/2, grid k=1..64")
    check_tables()
    print("PASS: 12870 balanced bits; list inequality on 65535 nonempty indicators")
    both = [joint_decoder(n) for n in range(1, 5)]
    vector_count = joint_decoder(2, lanes=2)
    check(64**64 < 2**8 * 63**63 and 505**505 > 2**4520, "reset entropies")
    check(40**3 < 2**16 and Fraction(179, 64) - Fraction(8, 3) > Fraction(1, 8),
          "noisy achievable-rate gap")
    check((Fraction(181, 64) - 2) / 64 > Fraction(1, 128), "noisy cut gap")
    print(f"PASS: joint counts {both}; two 2-lane uses {vector_count}; positive reset margins")


if __name__ == "__main__":
    main()
