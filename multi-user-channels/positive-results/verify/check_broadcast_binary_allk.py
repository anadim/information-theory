#!/usr/bin/env python3
"""Exact binary-input broadcast certificates. Python 3.9+, no external files.

Information intervals use 2^-104 bits. Separate 2^-80 checks use
repeated squaring, with adaptive precision for the rate selector.
The data at the end are zlib-compressed JSON (integers and lists only):
prior lists, nine [vertices, dual panels] charts, five superposition trees.
Other channel examples and their rate witnesses are listed directly.
No previous numerical verdicts, code or channel library are loaded.
"""

from base64 import b64decode
from bisect import bisect_right
from fractions import Fraction as F
from functools import lru_cache
from hashlib import sha256
import json
from math import ceil, floor, lcm, prod
from zlib import decompress


Q = 1 << 104
TERMS = 36
PRIMARY = F(1397, 1000)
REFLECTED = F(107, 100)
GENERAL = F(1396232, 10**6)
SPLICED = F(2787, 2000)
EVEN = F(1049, 1000)
BALANCED = F(1288, 1000)
DEFICIT = F(493, 2500)
HALF = F(1, 2)
STEPS = 20
SLACK = F(2, 2**STEPS) + F(2, 2**(STEPS+2))


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def up(a, b):
    return -(-a // b)


def unit_ln(n, d):
    """ln(n/d) for 1 <= n/d <= 2, via the positive atanh series."""
    a, b = n - d, n + d
    check(0 <= 3*a <= b and b > 0, "log reduction")
    power, square = a*Q // b, a*a*Q // (b*b)
    total = 0
    for odd in range(1, 2*TERMS, 2):
        total += power // odd
        power = power*square // Q
    # Power loss < 2 ticks by induction; each divided term loses < 3.
    return 2*total, 2*total + 6*TERMS + 1


check(18*Q < 8*3**(2*TERMS + 1), "log tail exceeds one tick")
LN_LO, LN_HI = unit_ln(2, 1)


def log2(n, d):
    check(n > 0 and d > 0, "nonpositive log argument")
    e = n.bit_length() - d.bit_length()
    n <<= max(0, -e)
    d <<= max(0, e)
    if n < d:
        n *= 2
        e -= 1
    lo, hi = unit_ln(n, d)
    return e*Q + lo*Q // LN_HI, e*Q + up(hi*Q, LN_LO)


@lru_cache(maxsize=32768)
def xlog(n, d):
    if not n:
        return 0, 0
    lo, hi = log2(n, d)
    return n*lo, n*hi


@lru_cache(maxsize=65536)
def column(p, i, d, normalized, scale=1000):
    """j_z(p/scale), optionally divided by z^2, where z=i/d."""
    if i == 0:
        if not normalized:
            return 0, 0
        v = 2*p*(scale-p)*Q*Q
        return v // (scale**2*LN_HI), up(v, scale**2*LN_LO)
    a, b = xlog(d-i, d)
    c, e = xlog(d+i, d)
    den = scale*d
    g, h = xlog(den + (2*p-scale)*i, den)
    lo = (scale-p)*a + p*c - h
    hi = (scale-p)*b + p*e - g
    if normalized:
        lo, hi, den = lo*d*d, hi*d*d, den*i*i
    return lo // den, up(hi, den)


PRICE = 39*20*10**6


def dominates(value, i, d, panel, normalized):
    """Test P(1-cz) >= k(1-c^2) on c in [panel,panel+1]/50."""
    if panel is None or value < 0:
        return value >= 0
    # P=value/(PRICE*Q). After clearing denominators: a*c^2-b*c+h.
    a = PRICE*Q*(d*d if normalized else i*i)
    b = value*i*d
    h = value*d*d - a
    if 50*b <= 2*a*panel:
        j = panel
    elif 50*b >= 2*a*(panel+1):
        j = panel+1
    else:
        return 4*a*h >= b*b
    return a*j*j - 50*b*j + 2500*h >= 0


def prove_columns(terms, panel=None, bias=0, slope=0, normalized=True):
    """Lower a signed sum by one line on every accepted dyadic interval."""
    pending = [(-1, 1), (0, 1)]
    leaves = 0
    while pending:
        i, d = pending.pop()
        left = bias*Q + slope*i*Q // d
        right = bias*Q + slope*(i+1)*Q // d
        for p, w in terms:
            a = column(p, i, d, normalized)[1]
            b = column(p, i+1, d, normalized)[1]
            if w > 0:
                twice_mid = 2*column(p, 2*i+1, 2*d, normalized)[0]
                a, b = twice_mid-b, twice_mid-a
            left += w*a
            right += w*b
        if (dominates(left, i, d, panel, normalized)
                and dominates(right, i+1, d, panel, normalized)):
            leaves += 1
        else:
            check(d < 2**32, ("unproved tilt interval", panel, terms, i, d))
            pending.extend(((2*i, 2*d), (2*i+1, 2*d)))
    return leaves


def channel(rows):
    check(bool(rows) and all(min(a, b) >= 0 for a, b in rows), "invalid column")
    check(all(sum(row) == 1 for row in zip(*rows)), "invalid row sum")
    return rows


def even_profile(rows):
    masses = {}
    for a, b in channel(rows):
        if a != b:
            z = F(b-a, a+b)
            masses[z] = masses.get(z, 0) + a+b
    return all(masses.get(-z) == m for z, m in masses.items())


def curvature(rows, c):
    # The canceled form includes both one-sided limits at pure columns.
    return 1 - sum(2*a*b / ((1+c)*a + (1-c)*b) for a, b in rows if a*b)


def amplify(rows, ratio):
    live = [((a+b)/2, (b-a)/2) for a, b in rows if a != b]
    budget = 1 / ratio
    if sum(m for m, _ in live) > budget:
        flux = sum(abs(d) for _, d in live)
        check(flux <= budget, "not enough removable common mass")
        for m, d in sorted(live, key=lambda md: md[0]/abs(md[1])):
            level = budget/flux
            if m >= level*abs(d):
                break
            budget -= m
            flux -= abs(d)
        check(level >= 1, "clipping below a pure column")
        live = [(min(m, level*abs(d)), d) for m, d in live]
    made = [(ratio*(m-d), ratio*(m+d)) for m, d in live]
    blank = 1 - sum(a for a, _ in made)
    return channel(made + [(blank, blank)])


def profile(rows):
    den = lcm(*(x.denominator for pair in rows for x in pair))
    active = [(int(a*den), int(b*den)) for a, b in rows if a != b]
    x = [sum(xlog(a, den)[i] for a, _ in active) for i in (0, 1)]
    y = [sum(xlog(b, den)[i] for _, b in active) for i in (0, 1)]

    def at(p):
        j, k = p.numerator, p.denominator
        lo, hi = [(k-j)*x[i] + j*y[i] for i in (0, 1)]
        for a, b in active:
            v, w = xlog((k-j)*a + j*b, k*den)
            lo -= w
            hi -= v
        return lo // (k*den), up(hi, k*den)
    return at


def support(xs, ys, target):
    """An affine minorant evaluated at target. Reprice ALL points at its slope."""
    hull = []
    for i in range(len(xs)):
        while len(hull) >= 2:
            a, b = hull[-2:]
            if (ys[b]-ys[a])*(xs[i]-xs[b]) < (ys[i]-ys[b])*(xs[b]-xs[a]):
                break
            hull.pop()
        hull.append(i)
    for a, b in zip(hull, hull[1:]):
        if xs[a] <= target <= xs[b] and xs[a] < xs[b]:
            dx, dy = xs[b]-xs[a], ys[b]-ys[a]
            val = min(y*dx + (target-x)*dy for x, y in zip(xs, ys))
            return F(val, dx), F(dy, dx)
    raise ArithmeticError("target outside hull")


def path_bound(vertices, n=144):
    check(len(vertices) % 2 == 1, "missing center")
    for v, w in zip(vertices, reversed(vertices)):
        check(sorted((b, a) for a, b in v) == sorted(w), "invalid reflection")
    d = 2*n*n
    xs = [i*i for i in range(n+1)]
    xs += [d-x for x in xs[-2::-1]]
    vals, mids = [], []
    for v in vertices[:len(vertices)//2+1]:
        f = profile(v)
        vals.append([f(F(x, d)) for x in xs])
        mids.append([f(F(a+b, 2*d))[1] for a, b in zip(xs, xs[1:])])
    vals += [row[::-1] for row in vals[-2::-1]]
    mids += [row[::-1] for row in mids[-2::-1]]
    total = F(vals[0][n][1])
    for before, after, mid in zip(vals, vals[1:], mids[1:]):
        roof = [r[1]-l[0] for l, r in zip(before, after)]
        for j, m in enumerate(mid):
            roof[j] = max(roof[j], 2*m - after[j+1][0] - before[j][0])
            roof[j+1] = max(roof[j+1], 2*m - after[j][0] - before[j+1][0])
        total -= support(xs, [-y for y in roof], n*n)[0]
    return total / Q


def all_receivers(priors, charts):
    # (reference strength, top strength) in hundredths; ceiling in millionths.
    bands = [(8, 8, 1387901), (13, 13, 1396232), (19, 23, 1385957),
             (27, 27, 1378022), (37, 37, 1358031), (48, 48, 1331824),
             (58, 58, 1339370), (68, 68, 1301525), (75, 75, 1249187)]
    coarse = (1389, 1397, 1387, 1379, 1359, 1333, 1340, 1302, 1250)
    check(len(charts) == len(bands), "missing chart")
    for spec in priors:
        check(all(0 <= p <= 1000 and w >= 0 for p, w in spec)
              and sum(w for _, w in spec) == 20, "invalid prior mixture")
    leaves = prove_columns([(370, 39), (200, -100), (800, 100)])
    proved = set()
    low = 0
    for (ref, top, cap), (vertices, panels), rounded in zip(bands, charts, coarse):
        check(low < ref <= top and len(vertices) == 11 and len(panels) == 50,
              "incomplete strength chart")
        rows = [channel([(F(a, 10**9), F(b, 10**9)) for a, b in v]) for v in vertices]
        for v, w in zip(rows, reversed(rows)):
            check(sorted((b, a) for a, b in v) == sorted(w), "reference reflection")
        g = [[curvature(v, F(j, 50))*F(100, ref) for v in rows] for j in range(-50, 1)]
        for r, panel in enumerate(panels):
            check(len(panel) == 10, "missing tag edge")
            for s, (mode, a, ix, b, z, d) in enumerate(panel):
                check(a >= 4000*abs(b) and d >= 0 and 0 <= ix < len(priors),
                      "invalid dual")
                check((mode == 0 and z == d == 0) or (mode == 2 and low > 0),
                      "invalid normalization")
                for k in (s, s+1):
                    price = F(a + 10000*d + 2000*b*(k-5), 10**6)
                    check(min(g[r][k], g[r+1][k]) >= price,
                          ("curvature corner", low, r, s, k))
                key = (r, mode, a, ix, b, z, d*low)
                if key not in proved:
                    terms = [(p, 39*a*w) for p, w in priors[ix]]
                    if b:
                        terms.extend(((200, 20*10**6*b), (800, -20*10**6*b)))
                    leaves += prove_columns(terms, r-50, d*low*PRICE//10000,
                                            z*PRICE//100, mode == 0)
                    proved.add(key)
        path = [amplify(v, F(top, ref)) for v in rows]
        bill = path_bound(path, 384 if top == 13 else 144)*F(100, top)
        check(bill <= F(cap, 10**6) <= GENERAL and bill < F(rounded, 1000),
              ("path ceiling", low, bill))
        print(f"L in [{low},{top}]/100, L>0: C/L <= {ceil(bill*10**6)}/1000000")

        if top == 8:
            extended = [amplify(v, F(117, 80)) for v in rows]
            extra = path_bound(extended, 384)*F(1000, 117)
            check(extra <= F(1393250, 10**6) < SPLICED, "low-band extension")
            path_crosscheck(extended, F(117, 1000), F(1393250, 10**6))
        elif top == 13:
            path_crosscheck(path, F(13, 100), GENERAL)
        elif top == 23:
            supplement = F(max(item[-1] for panel in panels for item in panel), 100)
            check(supplement <= F(1, 10) and low == 13, "large erasure supplement")
            debit = supplement*(F(10*low, 117)-1)
            extra = path_bound(rows, 384)*F(100, 19)
            check(extra <= F(1382348, 10**6) and debit <= F(1, 90)
                  and F(1382348, 10**6)+debit < SPLICED,
                  "supplemented path")
            check(F(low, ref) + F(low, 100)*supplement < 1, "insufficient blank mass")
            path_crosscheck(rows, F(19, 100), F(1382348, 10**6))
        else:
            check(bill < SPLICED, "uncovered strength in spliced path")
        if low >= 27:
            center = F(profile(path[5])(HALF)[1], Q)
            central = (7*center + 13*path_bound(path[4:7]))*F(5, top)
            check(central < BALANCED, ("central subpath", low, central))
        low = top
    check(low == 75 and F(100, low) < SPLICED < GENERAL and F(5, 4) < BALANCED,
          "missing high-strength tail")
    print(f"Full 4500 rectangles: {len(proved)} distinct dual tests; "
          f"{leaves} tilt intervals including the tag test")
    # Add a capacity-.68 receiver to apply the next band to the .58-.68 interval.
    gaps = [F(top*(r-1000), 100000) for (_, top, _), r in zip(bands, coarse)]
    gaps[7] = min(gaps[7], F(68*coarse[8], 100000)*F(coarse[7]-1000, coarse[7]))
    check(max(*gaps, F(3, 16)) <= DEFICIT, "absolute unicast deficit")
    print(f"Bandwise unicast deficit <= {DEFICIT} bit/use")


def cubic_nonnegative(a, b, c, d, depth=6):
    """Bernstein coefficients on [0,1]; subdivide at 1/2 with a common scale."""
    if min(a, b, c, d) >= 0:
        return True
    if min(a, d) < 0 or not depth:
        return False
    mid = a+3*(b+c)+d
    return (cubic_nonnegative(8*a, 4*(a+b), 2*(a+2*b+c), mid, depth-1)
            and cubic_nonnegative(mid, 2*(b+2*c+d), 4*(c+d), 8*d, depth-1))


def skew_comparisons():
    """Both the fair derivative and the distinct signed information moment."""
    base, extra = 10002, 3869
    check(F(27, 100)*(base+F(25, 4)*extra) < 10000, "balanced mass")
    check(base + extra*F(column(500, 2, 5, True)[1], Q) < 10000*BALANCED,
          "balanced fair cost")
    check(2*Q < F(28854, 10000)*LN_LO, "unnormalized slope cap")
    # The two row divergences at the fair prior coincide iff these products do.
    example = [(6, 0), (4, 12), (32, 16), (2, 16)]
    rows = channel([(F(a, 44), F(b, 44)) for a, b in example])
    products = [prod(F(2*v[j], sum(v))**v[j] for v in example if v[j]) for j in (0, 1)]
    check(products[0] == products[1] and not even_profile(rows)
          and moment_lower(rows) > 0, "fair maximizer need not have an even profile")

    def interval(p, i, d):
        a, b = column(p, i, d, True)
        c, e = column(p, i+1, d, True)
        return min(a, c, 2*column(p, 2*i+1, 2*d, True)[0]-max(b, e)), max(b, e)

    def weak(z, t, d, phi):
        # (1-c*z/d)[(B+V(1-c^2))*phi+c*t] - Q*(1-c^2).
        a = ((base+extra)*phi-10000*Q)*d
        b = 10000*t*d-(base+extra)*phi*z
        c = 10000*(Q*d-z*t)-extra*phi*d
        e = z*extra*phi
        return cubic_nonnegative(3*a, 3*a+b, 3*a+2*b+c, 3*(a+b+c+e))

    pending = [(0, 1)]
    leaves = 0
    while pending:
        i, d = pending.pop()
        phi = column(500, i, d, True)[0]
        hi = up((i+1)*column(500, i+1, d, True)[1], d)
        lo = 0
        if i:
            v = xlog(d+i, d)[1] - xlog(d-i, d)[0]
            lo = max(0, d*(2*i*Q*Q-v*LN_HI)//(2*i*i*(Q-LN_LO)))
        check(0 <= lo <= hi, "skew interval")
        a, b = interval(200, i, d)
        c, e = interval(800, i, d)
        if (39*(130*phi+934*lo) >= 100000*(b-c)
                and 39*(130*phi-934*hi) >= 100000*(e-a)
                and 1000*phi-500*e >= 742*hi and 500*a >= 458*hi
                and weak(i+1, lo, d, phi) and weak(-i, -hi, d, phi)):
            leaves += 1
        else:
            check(d < 2**32, ("skew tilt interval", i, d))
            pending.extend(((2*i, 2*d), (2*i+1, 2*d)))
    check(F(742+458, 1000)*F(92, 100) == F(1104, 1000)
          and PRIMARY/F(1104, 1000) < F(1266, 1000), "opposing skews")
    print(f"Balanced: {leaves} signed tilt-pair intervals, C/L < 1.288; "
          "opposing scaled derivatives or signed moments >= .92: C/menu < 1.266")


def moment_lower(rows):
    """Lower Q ticks for the signed fair-information moment before division by L."""
    total = 0
    for a, b in rows:
        if a != b:
            z = (b-a)/(a+b)
            phi = column(500, z.numerator, z.denominator, False)
            total += (b-a)*phi[int(b < a)]/2
    return total


def ordered_spectra():
    """Quantile-order hypothesis only. Bound the cost of arbitrary refinements."""
    def shape(z, p):
        i, d = z.numerator, z.denominator
        a, b = column(p.numerator, i, d, True, p.denominator)
        c, e = column(500, i, d, True)
        return F(a, e), F(b, c)

    def price(band, p):
        a, b = shape(band[0], p)
        c, e = shape(band[1], p)
        return (c-b)/(1-p), (e-a)/(1-p)

    def peak(band):
        lo, hi = F(0), HALF
        for _ in range(50):
            p, q = (2*lo+hi)/3, (lo+2*hi)/3
            a, b = price(band, p)
            c, e = price(band, q)
            if b < c:
                lo = p
            else:
                check(e < a, ("unresolved peak comparison", band, p, q))
                hi = q
        check(0 < lo < hi < HALF, "unbracketed spectral peak")
        return (lo+hi)/2, price(band, lo)[1]*(1-lo)*hi/(lo*(1-hi))

    k = 24
    half = [1-F(j, 2**(i+2)) for i in range(k) for j in (4, 3)]
    half.extend((1-F(1, 2**k), F(1)))
    knots = [-z for z in half[:0:-1]]+half
    bands = list(zip(knots, knots[1:]))
    check(knots[0] == -1 and knots[-1] == 1 and all(u < v for u, v in bands),
          "spectral partition")
    peaks = [peak(band) for band in bands]
    width = F(1, 2**k)
    check(knots[1]+1 == 1-knots[-2] == width
          and (k+1)*LN_HI + Q <= 2*(k+1)*(1-width)**2*Q, "spectral end bands")
    bill = F(8*(k+1), 2**k)
    for i in range(1, len(bands)-1):
        m = peaks[i][0]
        ratios = []
        for j in (i-1, i+1):
            lower = price(bands[j], m)[0]
            check(lower > 0, "nonpositive spectral increment")
            ratios.append(peaks[j][1]/lower)
        bill += F(ceil(price(bands[i], m)[1]*max(ratios)*10**14), 10**14)
    check(1+bill/2 < F(1283, 1000) < F(12865, 10000), "spectral variation")
    print(f"Ordered spectra only: {len(bands)} bands; variation <= "
          f"{ceil(bill*10**6)}/1000000; C/s < 1.283")


def costs(i, m, n, u, normalized):
    """Upper Q*H_e(t) at t=(j/n)^2, b=(i/m)^2, e <= u/Q."""
    n2, m2, b = n*n, m*m, i*i
    check(0 < i < m and 0 < u*m2 < b*Q, "invalid BSC anchor")
    out = []
    for j in range(n+1):
        t = j*j
        f = n2 if normalized else t
        if t*m2 <= b*n2:
            out.append(up(f*m2*u, n2*b))
        else:
            out.append(up(f*(m2-b)*u*Q, (n2-t)*b*Q + (t*m2-b*n2)*u))
    return out


def symmetric_core():
    """The 107/100 bound without either refined proof: monotone rectangles."""
    n = 1024
    lo, hi = column(500, 1, 2, False)
    for j, v in enumerate(costs(1, 2, n, hi, True)[1:]):
        check(1000*v <= 1069*column(500, j, n, True)[0], ("weak rectangle", j))
    reach = 1000*lo // 1069
    prices = [column(500, j, n, False)[0] for j in range(n)]
    slabs = 0
    for i in range(249, 500):
        lo, hi = column(500, i, 500, False)
        if 100*hi > 107*reach:
            continue
        limit, slope = support(costs(i, 500, n, hi, False)[1:], prices, lo)
        check(slope > 0, "nonpositive rectangle price")
        if floor(limit) > reach:
            reach = floor(limit)
            slabs += 1
        if 107*reach >= 100*Q:
            break
    check(107*reach >= 100*Q, "107/100 strength gap")
    print(f"Even profiles, 107/100: weak rectangles + {slabs} extensions; "
          f"reach >= {10**6*reach//Q}/1000000")


def phi_minorant(n, normalized):
    lo, hi = zip(*(column(500, j, n, normalized) for j in range(n+1)))
    nodes = list(lo)
    for j in range(n):
        twice_mid = 2*column(500, 2*j+1, 2*n, normalized)[0]
        nodes[j] = min(nodes[j], twice_mid-hi[j+1])
        nodes[j+1] = min(nodes[j+1], twice_mid-hi[j])
    return nodes


def symmetric():
    n, m = 512, 16384
    num, den = EVEN.numerator, EVEN.denominator
    lower, upper = zip(*(column(500, j, m, False) for j in range(m+1)))
    i = 261*m//512
    for j, (v, w) in enumerate(zip(costs(i, m, n, upper[i], True), phi_minorant(n, True))):
        check(den*v <= num*w, ("weak normalized node", j))
    reach = den*lower[i] // num
    minorant = phi_minorant(n, False)
    slabs = 0
    while num*reach < den*Q:
        i = bisect_right(upper, num*reach // den) - 1
        check(0 < i < m and den*upper[i] <= num*reach, "strength gap")
        limit, slope = support(costs(i, m, n, upper[i], False), minorant, lower[i])
        check(slope > 0 and floor(limit) > reach, ("nonextending slab", i))
        reach = floor(limit)
        slabs += 1
    check(EVEN*reach >= Q, "symmetric entropy tail")
    print(f"Even profiles: normalized weak band + {slabs} overlapping slabs "
          f"of {n} tiles; reach >= {10**6*reach//Q}/1000000")


T = 1 << 80


def log_ticks(a, b, bits=80):
    """Lower bound on 2**bits * log2(a/b); two more ticks suffice above."""
    check(min(a, b) > 0, "invalid likelihood ratio")
    places = bits+4
    k = a.bit_length() - b.bit_length()
    v = (a << (places + max(-k, 0))) // (b << max(k, 0))
    if v < 1 << places:
        k -= 1
        v = (a << (places + max(-k, 0))) // (b << max(k, 0))
    check(1 << places <= v < 2 << places, "binary log normalization")
    for _ in range(bits):
        v = v*v >> places
        bit = v >= 2 << places
        v >>= bit
        k = 2*k + bit
    return k


def path_crosscheck(vertices, top, limit):
    """Direct likelihood ratios, second-derivative error, all midpoint chords."""
    n = 1024
    d = 2*n*n
    xs = [j*j for j in range(n+1)]
    xs += [d-x for x in xs[-2::-1]]

    def info(columns, den, x):
        total = 0
        for a, b in columns:
            u, v = (d-x)*a, x*b
            if u:
                total += u*log_ticks(d*a, u+v)
            if v:
                total += v*log_ticks(d*b, u+v)
        return total // (den*d), up(total, den*d) + 2

    vals = []
    for v in vertices[:6]:
        den = lcm(*(x.denominator for pair in v for x in pair))
        pairs = [(int(a*den), int(b*den)) for a, b in v if a != b]
        vals.append([info(pairs, den, x) for x in xs])
    vals += [row[::-1] for row in vals[-2::-1]]
    total = vals[0][n][1]
    for f, g in zip(vals, vals[1:]):
        h = [v[1]-u[0] for u, v in zip(f, g)]
        left = [(n*n-x, y) for x, y in zip(xs[:n], h[:n])]
        right = [(x-n*n, y) for x, y in zip(xs[n+1:], h[n+1:])]
        chords = max((a*v+b*u)//(a+b)+1 for a, u in left for b, v in right)
        total += max(h[n], chords) + up(9*g[n][1], 4*n*n)
    bill = F(total, T)/top
    check(bill < limit, ("second path bound", top))
    print(f"Independent physical path at {top}: bill/top <= {ceil(bill*10**6)}/1000000")


def even_crosscheck():
    """Monotone weak tiles and midpoint tangents with consecutive anchors."""
    m, first = 16384, 8352

    def phi(i, d):
        if i == d:
            return T, T
        v = (d-i)*log_ticks(d-i, d) + (d+i)*log_ticks(d+i, d)
        return v // (2*d), up(v, 2*d) + 2

    def ratio(i, e, j, n):
        # H_e(t)/t at t=(j/n)^2 in uncanceled rational form.
        if i*n >= j*m:
            return e*m*m, T*i*i
        a, c = T*i*i-e*m*m, e*(m*m-i*i)
        return c*n*n, c*n*n + a*(n*n-j*j)

    anchors = [phi(i, m) for i in range(first, m+1)]
    for i, (lo, hi) in enumerate(anchors[:-1], first):
        check(0 < lo <= hi and hi*m*m < T*i*i, "second BSC anchor")
    n = 8192
    for j in range(n):
        x, y = ratio(first, anchors[0][1], j+1, n)
        lower = (phi(j, n)[0]*n*n // (j*j) if j else
                 log_ticks(2**30+1, 2**30)*2**29)
        check(1000*T*x <= 1049*y*lower, ("second weak tile", j))

    n = 256
    heights = [T]*(n+1)
    for j in range(n):
        v = phi(2*j+1, 2*n)[0]
        deriv = log_ticks(2*n+2*j+1, 2*n-2*j-1)
        heights[j] = min(heights[j], v-up(deriv+2, 4*n))
        heights[j+1] = min(heights[j+1], v+deriv//(4*n))
    unit = 2**40
    for i, (lo, hi) in enumerate(anchors[:-1], first):
        target = up(1000*anchors[i-first+1][1], 1049)
        least, most = 1, 100*unit
        for j, y in enumerate(heights):
            x, den = ratio(i, hi, j, n)
            gap = up(T*j*j*x, n*n*den)-lo
            budget = (y-target)*unit
            if gap > 0:
                most = min(most, budget//gap)
            elif gap < 0:
                least = max(least, up(-budget, -gap))
            else:
                check(budget >= 0, ("parallel price", i, j))
        check(least <= most, ("consecutive anchor gap", i))
    check(EVEN == F(1049, 1000), "second symmetric factor")
    print(f"Independent even profiles: 8192 weak tiles, {m-first} consecutive "
          f"anchors x {n} tangent tiles; reach >= 1000/1049")


def divergences(rows, test, lower_bits=None):
    """Upper Q ticks for certificates, or lower 2**lower_bits ticks for selection."""
    check(len(rows) == len(test) and min(test) > 0 and sum(test) == 1,
          "invalid output test law")

    def logarithm(x):
        if lower_bits is None:
            return log2(x.numerator, x.denominator)[1]
        return log_ticks(x.numerator, x.denominator, lower_bits)
    return [sum(p*logarithm(p/q) for p, q in zip(row, test) if p) for row in zip(*rows)]


def select_rate(marginals):
    """Return (zero-based receiver, input bias, achievable rate) on rational columns."""
    rows = [channel([(F(a), F(b)) for a, b in v if a or b]) for v in marginals]
    check(rows, "empty receiver list")
    beta = max(sum((a-b)**2/(4*(a+b)) for a, b in v) for v in rows)
    if not beta:
        return 0, HALF, F(0)
    delta = beta / 2**(STEPS+2)
    bits = 2 + delta.denominator.bit_length() - delta.numerator.bit_length()
    check(F(2, 1 << bits) <= delta, "insufficient rate precision")
    best = F(0)
    choice = None
    for i, v in enumerate(rows):
        lo, hi = F(0), F(1)
        for _ in range(STEPS):
            p = (lo+hi)/2
            left, right = divergences(v, [(1-p)*a+p*b for a, b in v], bits)
            rate = ((1-p)*left+p*right)/(1 << bits) - delta
            if rate > best:
                best, choice = rate, (i, p, rate)
            if abs(left-right) <= 2:
                break
            if left < right:
                lo = p
            else:
                hi = p
    check(choice is not None, "no positive unicast rate")
    return choice


def primary_estimate(x):
    """Midpoint from a unicast value within 10^-4 bit/use, not a rate."""
    x = min(F(1), max(F(0), F(x)))
    return (x+min(1, PRIMARY*x))/2


def estimates(rate, even=False):
    """Additional additive and factor estimates, not rates. Input is from select_rate."""
    check(0 <= rate <= 1, "invalid unicast rate")
    if not rate:
        return F(0), F(0)
    midpoint = (rate+min(F(1), rate+DEFICIT))/2
    return midpoint, (F(207, 200) if even else F(591, 500))*rate


def rate_guarantees():
    check(GENERAL < PRIMARY and 1/PRIMARY > F(7158, 10000), "original general ratio")
    check(EVEN < REFLECTED and 1/REFLECTED > F(9345, 10000), "original even ratio")
    for factor, fraction, price in ((PRIMARY, 7158, F(591, 500)),
                                    (REFLECTED, 9345, F(207, 200))):
        check((1-SLACK)/factor > F(fraction, 10000), "primary achievable fraction")
        check(price**2*(1-SLACK) > factor, "two-sided factor estimate")
    check((1-SLACK)/GENERAL > F(7162, 10000) and (1-SLACK)/SPLICED > F(7176, 10000)
          and (1-SLACK)/EVEN > F(9532, 10000), "strengthened achievable fraction")
    check(SPLICED < F(1394, 1000)*(1-SLACK) and EVEN < F(105, 100)*(1-SLACK),
          "returned rate factors")
    width = primary_estimate(1/PRIMARY)-1/PRIMARY
    check(width == F(397, 2794) and SLACK < F(1, 10000) and width+(1+PRIMARY)/20000 < F(1, 7),
          "primary midpoint")
    check(DEFICIT/2+SLACK < F(987, 10000), "additive estimate")

    null = [(0, 0), (1, 1)]
    erasure = [(F(1, 4), 0), (F(1, 4), 0), (0, HALF), (HALF, HALF)]
    check(select_rate([null])[2] == 0 and estimates(0) == (0, 0), "null menu")
    i, p, r = select_rate([null, erasure])
    check(i == 1 and p == HALF and (1-SLACK)/2 <= r < HALF and even_profile(erasure),
          "split erasure channel")
    check(primary_estimate(HALF) == F(2397, 4000) and min(estimates(r, True)) > HALF,
          "estimator is not a coding rate")
    t = F(1, 2**120)
    weak = [((1-t)/2, (1+t)/2), ((1+t)/2, (1-t)/2)]
    i, p, r = select_rate([weak, null])
    check(i == 0 and p == HALF and (1-SLACK)*(t*t*Q/(2*LN_LO)+t**4) <= r
          < t*t*Q/(2*LN_HI), "sub-Q104 strength")
    print("Rate selector: positive-signal slack <= 5/2097152; additive estimate "
          "error < .0987; factors 1.182 and 1.035 (even)")


def unicast_upper(rows, test):
    best = max(divergences(rows, test))
    lo, hi = F(0), F(1)
    for _ in range(48):
        p = (lo+hi)/2
        left, right = divergences(rows, [(1-p)*a + p*b for a, b in rows])
        # Bisection only proposes test laws; every maximum is already an upper bound.
        best = min(best, max(left, right))
        if left < right:
            lo = p
        else:
            hi = p
    return best


def three_receivers():
    t = F(87, 65536)
    rows = [channel([(a, b), (1-a, 1-b)]) for a, b in
            [(F(0), t), (t, F(0)), (F(31, 64), F(33, 64))]]
    fs = list(map(profile, rows))
    check([even_profile(v) for v in rows] == [False, False, True], "list vs arm symmetry")
    i, p0, rate = select_rate(rows[:2])
    check(rate*Q < fs[i](p0)[0] and rate*Q >= (1-SLACK)*unicast_upper(rows[i], [t/2, 1-t/2]),
          "off-center unicast selection")

    def layer(decoders, w, x, y, side):
        p = w*x + (1-w)*y
        return min(fs[u](p)[side] - w*fs[u](x)[1-side] - (1-w)*fs[u](y)[1-side]
                   for u in decoders)

    p = F(1, 5)
    check(fs[0](p)[0] > fs[0](1-p)[1], "unexpected even click profile")
    pair = max(layer((i, j), HALF, p, 1-p, 1) + HALF*(fs[i](p)[1]+fs[j](1-p)[1])
               for i in range(3) for j in range(3) if i != j)
    w, a, b = F(17, 20), F(2, 15), F(23, 30)
    v = w*a + (1-w)*b
    score = layer(range(3), HALF, v, 1-v, 0)
    check(score > 0, "root")
    for i, x, y in [(0, a, b), (1, 1-a, 1-b)]:
        cloud = layer((i, 2), w, x, y, 0)
        l, r = fs[i](x)[0], fs[2](y)[0]
        check(min(cloud, l, r) > 0, "inactive layer")
        score += HALF*(cloud + w*l + (1-w)*r)
    cap = max(max(divergences(v, [(1-q)*a+q*b for a, b in v]))
              for v, q in zip(rows, (F(46, 125), F(79, 125), HALF)))
    fair = [t/2, 1-t/2]
    d0 = divergences(rows[0], fair, 104)[0]
    d1 = divergences(rows[0], fair)[1]
    check(d0-d1 > F(92, 100)*2*(F(Q, LN_LO)-1)*cap
          and moment_lower(rows[0]) > F(92, 100)*cap, "opposing click skews")
    check(score > Q*F(80659, 10**8) and pair < Q*F(80138, 10**8), "tree values")
    check(score > F(57, 50)*cap and score > F(503, 500)*max(pair, cap), "tree gain")
    bill = path_bound([rows[1], rows[2], rows[0]])
    check(bill*Q < F(1061, 1000)*score, "three-receiver path")
    print(f"Three receivers (10^-12 bits): tree >= {floor(score*10**12/Q)}, "
          f"fixed pairs <= {ceil(pair*10**12/Q)}, C <= {ceil(bill*10**12)}")


def mixed_width_tree():
    """Five receivers; convert the 10^-10 columns to the packed tree scale."""
    columns = [
        [(215929, 2), (1973966, 2189893), (292997, 3981957), (1131189180, 1127500220),
         (8905, 0), (0, 8905), (8866319023, 8866319023)],
        [(472879, 468368), (1738494, 1743005), (85, 2868002), (1896983948, 1894116031),
         (8100804594, 8100804594)],
        [(345, 363), (9228, 9210), (73425820, 99792375), (1860599508, 1834232952),
         (154, 0), (0, 154), (8065964945, 8065964946)],
        [(23955, 24064), (1107523, 1107413), (2867054, 26), (2214104075, 2216971103),
         (91, 0), (0, 91), (7781897302, 7781897303)],
        [(568, 448240), (40545175, 40097503), (5072588, 763713), (9754378400, 9758687274),
         (3270, 0), (0, 3270), (199999999, 200000000)],
    ]
    matrices = [[[x*10**8 for x in row] for row in zip(*v)] for v in columns]
    tests = [[(a+b)*5*10**7 for a, b in v] for v in columns]
    return ([(0, 1), (5, 2), (3, 4), (6, 7)],
            [766133000, 85961000, 753921000, 894918000, 207948000],
            [110932000, 914480000, 845684000, 502531000],
            [48846296049, 356287704504, 47364284572, 411958820065, 72757691953,
             159469662139, 86919191839, 205093636523, 366524485884], matrices, tests)


def binary_output_tree(merge_twins):
    d = 10**18
    if merge_twins:
        pair = (486596*10**12, 513404*10**12)
        x, y, w = 133000000, 767000000, 853000000
        rates = [1612611*10**6, 544839*500000]*2+[522627*10**6]*2+[1140066*10**6]
    else:
        pair = (23*d//31250, 92*d//31250)
        x, y, w = 98800000, 717100000, 837400000
        rates = [1349285469100, 310783469990]*2+[642655728650]*2+[1364893363700]
    clicks = [(0, d//1024), pair, (d//1024, 0), pair if merge_twins else pair[::-1]]
    matrices = [[[a, d-a], [b, d-b]] for a, b in clicks]
    tests = [[(a+b)//2, d-(a+b)//2] for a, b in clicks]
    return ([(0, 1), (2, 3), (4, 5)], [x, y, 10**9-x, 10**9-y],
            [w, w, 500000000], rates, matrices, tests)


def hard_gates(k, edges):
    """Enumerate monotone truth tables; synthesize read-once AND/OR trees."""
    size = 1 << k
    read = {1 << i: {sum(1 << x for x in range(size) if x >> i & 1)}
            for i in range(k)}
    for mask in range(1, size):
        if mask not in read:
            read[mask] = {z for sub in range(1, mask) if sub & mask == sub
                          for f in read[sub] for g in read[mask ^ sub] for z in (f | g, f & g)}
    simple = {0, (1 << size)-1}.union(*read.values())
    monotone = {f for f in range(1 << size)
                if all((f >> x & 1) <= (f >> y & 1) for pairs in edges for x, y in pairs)}
    check(simple <= monotone and (len(simple), len(monotone)) == {3: (19, 20), 4: (102, 168)}[k],
          "Boolean classification")
    return sorted(monotone-simple)


def independent_bound(rows, cap, rate, target):
    """Cover a full cube of independent Bernoulli biases for every remaining gate."""
    k, n = len(rows), 512
    threshold = ceil(rate*Q/target)-1
    check(cap <= threshold, "read-once gate")
    d = 2*n*n
    xs = [i*i for i in range(n+1)]
    xs += [d-x for x in xs[-2::-1]]
    values, lines = [], []
    for v in rows:
        f = profile(v)
        values.append([f(F(x, d))[0] for x in xs])
        prices = []
        for a, b in zip(xs, xs[1:]):
            p = F(a+b, 2*d)
            law = [(1-p)*r+p*s for r, s in v]
            prices.append(tuple(map(ceil, divergences(v, law))))
        lines.append(prices)

    @lru_cache(maxsize=131072)
    def lower(i, x, den):
        check(0 <= x <= den, "conditional bias")
        if x == 0 or x == den:
            return 0
        num = d*x
        j = bisect_right(xs, num//den)-1
        a, b = values[i][j:j+2]
        return a+(b-a)*(num-xs[j]*den)//((xs[j+1]-xs[j])*den)

    size = 1 << k
    edges = [[(x, x | (1 << i)) for x in range(size) if not x >> i & 1] for i in range(k)]
    gates = hard_gates(k, edges)
    leaves = depth = 0
    for gate in gates:
        # [a_i/h_i, (a_i+1)/h_i], and the output-one numerators at its corners.
        stack = [((0,)*k, (1,)*k, [gate >> x & 1 for x in range(size)])]
        volume = 0
        while stack:
            starts, scales, means = stack.pop()
            den = prod(scales)
            level = den.bit_length()-1
            check(level <= 96, ("unresolved bias box", gate, starts, scales))
            depth = max(depth, level)
            totals = [0]*size
            errors = [[0]*size for _ in range(k)]
            for i, (a, h, pairs) in enumerate(zip(starts, scales, edges)):
                for x, y in pairs:
                    r, s = means[x], means[y]
                    if r == s:
                        continue
                    check(0 <= r < s <= den, "nonmonotone output means")
                    u = lower(i, r-a*(s-r), den)
                    v = lower(i, r+(h-a)*(s-r), den)
                    j = bisect_right(xs, (r+s)*d//(2*den))-1
                    left, right = lines[i][j]
                    charge = (v-u)*(den//h)
                    for t, value, bias in ((x, r, a), (y, s, a+1)):
                        line = den*left+value*(right-left)
                        totals[t] += line-den*u-bias*charge
                        errors[i][t] = line-den*lower(i, value, den)
            worst = max(totals)
            if worst <= threshold*den:
                volume += 1 << (96-level)
                leaves += 1
                continue
            corner = totals.index(worst)
            axis = max(range(k), key=lambda i: errors[i][corner])
            low = [2*x for x in means]
            high = low[:]
            for x, y in edges[axis]:
                low[y] = high[x] = means[x]+means[y]
            # Only the split coordinate changes scale. Keep the other widths intact.
            child = scales[:axis]+(2*scales[axis],)+scales[axis+1:]
            for bit, table in enumerate((low, high)):
                start = starts[:axis]+(2*starts[axis]+bit,)+starts[axis+1:]
                stack.append((start, child, table))
        check(volume == 1 << 96, ("incomplete cube", gate))
    print(f"K={k}: {len(gates)} complete bias cubes, {leaves} leaves, depth <= {depth}; "
          f"R/J1 > {target}")


def tree_examples(trees):
    trees = trees + [mixed_width_tree(), binary_output_tree(False), binary_output_tree(True)]
    targets = [(4, 11528323104, 11528), (5, 11528444681, 0), (6, 11551656395, 0),
               (8, 11562846039, 0), (12, 11568890983, 0), (5, 11531659954, 0),
               (4, 11514524271, 11514), (3, 11486405587, 11486)]
    check(len(trees) == len(targets), "missing tree")
    for (count, target, independent), (merges, ps, ws, rates, matrices, tests) in zip(targets, trees):
        k = 4 if count == 3 else count
        check(len(merges) == len(ws) == k-1 and len(rates) == 2*k-1
              and len(ps) == len(matrices) == len(tests) == k, "tree shape")
        check(min(rates) > 0 and all(0 < x < 10**9 for x in ps+ws), "tree support")
        parent = {}
        p = [F(x, 10**9) for x in ps]
        weights = [F(x, 10**9) for x in ws]
        for node, (a, b) in enumerate(merges, k):
            check(0 <= a < node and 0 <= b < node and a != b
                  and a not in parent and b not in parent, "not a binary tree")
            parent[a] = parent[b] = node
            w = weights[node-k]
            p.append(w*p[a] + (1-w)*p[b])
        mass = {2*k-2: F(1)}
        for node in range(2*k-2, k-1, -1):
            a, b = merges[node-k]
            w = weights[node-k]
            mass[a], mass[b] = mass[node]*w, mass[node]*(1-w)
        cap = cuts = 0
        rows = []
        for i, (matrix, test) in enumerate(zip(matrices, tests)):
            check(len(matrix) == 2 and len(matrix[0]) == len(matrix[1]) == len(test),
                  "tree channel")
            v = channel([(F(a, 10**18), F(b, 10**18)) for a, b in zip(*matrix)])
            rows.append(v)
            cap = max(cap, unicast_upper(v, [F(x, 10**18) for x in test]))
            f = profile(v)
            node = i
            credit = mass[i]*f(p[i])[0]
            charge = 0
            while True:
                charge += rates[node]
                check(credit*10**16 > Q*charge, ("suffix cut", k, i, node))
                cuts += 1
                if node not in parent:
                    break
                node = parent[node]
                a, b = merges[node-k]
                w = weights[node-k]
                credit += mass[node]*(f(p[node])[0] - w*f(p[a])[1] - (1-w)*f(p[b])[1])
        ratio = F(sum(rates)*Q, 10**16) / cap
        check(ratio > F(target, 10**10), ("tree ratio", k, ratio))
        if count == 3:
            check(rows[1] == rows[3], "distinct twin channels")
            rows.pop()
        kind = "virtual tree" if count == 3 else "tree"
        print(f"K={count}, up to {max(map(len, tests))} outputs: {cuts} strict {kind} cuts; "
              f"R/L > {target}/10000000000")
        if independent:
            independent_bound(rows, cap, F(sum(rates), 10**16), F(independent, 10000))


def main():
    raw = decompress(b64decode(DATA))
    check(sha256(raw).hexdigest() == DIGEST, "data digest mismatch")
    priors, charts, trees = json.loads(raw)
    all_receivers(priors, charts)
    symmetric_core()
    symmetric()
    even_crosscheck()
    rate_guarantees()
    three_receivers()
    skew_comparisons()
    ordered_spectra()
    tree_examples(trees)
    print("PASS: C/L < 1.397, even profiles C/L <= 1.07; "
          "rate floors > 71.58%, > 93.45%; original midpoint error < 1/7 bit")
    print("Separate refinements: C/L < 1.3935, even profiles C/L <= 1.049; "
          "rate floors > 71.76%, > 95.32%")


DIGEST = "7d15d5b1a27b977e193c529252fa0ac4ee68c52c744decb35e6b8b9f9ef64ff1"
DATA = b"""
eNrsfQuOHbfO9IYUQO/HWj78+9/GzypK3XqdxL7xOHaQ4AKe25o5p0ukSEpikf/3f//3f9kl4+3/+3/m//4vtffH8v7o3x+n
37XPjzG+P75Pw/QJ+f2F8P7C+zS/T1N6f/d9nfi+Q6jvn71P4/s0Tl88vdn76vl9yfR+cZxe8n2HME1JncBb44r8lIo1oQMb
j+z8KPQnMqSYq/6WjulMy2iUn3LwJj+/Ffov9T/EZ+T+hfLbzzfa8fn2/Xw7/nR62dj/Vr4Az+Q/l3xwqURv8PshWFeTrUbm
X545fBe+PNtW8XOs2VobSzbZhdZa8vjE4GvOyZdonp/48S7U6KuV5/xs62PxwaQif4kPyzWEluXjc8vyDfKkykhtxfiUfYwV
T1yU75AnzbcWHf7KxZYrfieIDjR54p0oZG6mtZAiv6n6GIqTeYwyE7Xgg1wI0cXgjI9OPizgBeRJgGRzsU3UEB8uAGX+XbSi
B07B11hKCpzNVouADtVk67xMRMav+CIf2QpUaPyk6H2U1WGTzqyP8naiUNk1Z/HWrrjgrIsmeZ9aKPydaGtMxcgry6cTWxAx
JBFnK9Xn7InEB5nnKB/lbGkQQClOZCR/KNBKq4lylt9Lsgis8aHJi2WVZYjyC5bYknMizWy9SRUzL7+GP2s+uSDQzPOTwnE2
xdxEOpZvX4p1OZgSvMxQo+7E7AWkcbLe5BVVdSvUpRnvfQ2iGHiWQ7TWOUrZO4d5F2nJtzl5V29TKJkTZL1tglFQFfkKK6Ki
FuVcY3SioQKp5EJUMs0ZegVUmEVnRaHFeCVRp8TlGGSmsOLHD8TUZLyKnFRCMpvRyeIQCYpGUd2jKIqotLwWBBm5PkWnQ7LN
hFKDjx6/10QcUdRbXsplJ9qimmtlATXjQhFZ1kKcsmRiCcUU70UTVBFys1AbI1L1otmUnQ0WuuF9sCkpRpG+iNY6RSPqBw2X
KRSV9BW/0qJMnmgK/yE+wSazL9NKkVUZyfJC8hWiDyqeJvMagU+WjiCDLokmVflII2uzetcSX8dVkVAMovjiB2zGiho/mmeU
APWPzPgYTGz/cDO+DrOj72DGSxHheF0gFHPF/8zzExDKFIhC6z9qxPukqAR1tkyfPeqkTqkZkwyAferNEAbXSpeRGWLjO6gw
zRAvFVWFboYa8GtVOcxQF7yp6pAZSkV8Q93w2UNu5pHlVYJDsY1Oiqq8GYtAzYiuDfOsF76SLiMzFhae9eVmxgLk7+myNGOh
4hP78jVjQWPOdJWbsezVMg6LQKfS15p51t/HVTdMkMqsGyczzBXeYFgxMwwb7T6tnRnmj5NMm2iGkaRe0XKaYUppEGhfzTC4
/CwYYdNtsoIZ1hp/McyheUzknxnG7iB0kannMOpI8FXqW0z3NbTy6oDMcEn0O+qozHBdQEd3Zrp3owDp8Uz3gHiiXtF0L9mF
LJ7TdE+q5gXe1XRvS1nBAZvujxX98NRc1923mcff/ZmX09ig66cGDWaEEfrZI8LgxPeowTyRxKf4gfEJopck7yWfb/6owegk
46kskSqmR56m6alvzos+yNMyPRWFlQgwmD+am58G2IooT/3y1EsAkOTp/G1eZCXhhDytf/k0iho7U8wf8gvTY9F+F0zF48jH
AEh8TZYl8c1vF+U9FN/yHq0hgN1Rc+6aPM0zEugLkbi/fCpvIHMBJHn9XLHa4j7+aPN0Rnm3DtDOABucmPh1eR4WhLn5LJ8j
r13q+jldhMurSDAeCCYuL2jlt2QCV+SyajPCNXlD+9eP8dFO8axKIytY1HRDLytT5bhIN4kA4E5e9A9KaKpYGUG5zFZKKkiJ
gmbVESOpeMJfPxY9kykFnlqXx7KKxIXK47aouxdH5tqOvnlsAQAzrgtJpbmAFyhiIN2r24+2ejFo0Nay/Pr1qThaifeJZlHB
KuZT9lDy2H/D44D9CEEua1qeRoJcpkQspPy1AFrXrziDLssZurgMiWDdq/YPyOiqwllmKtWCCFUeL+oDe06UZZVCwL70AP/h
ccyil+5Yw8VLPODjBh4+U+H4v3wqRg4hdH6wPyAzNlYA6ZeZghTcDv361ImzrcSyIpeILcDc1mVNFonKFMoyexKJBNkKbMDF
G8uzvOGWKFJe1ufNeknAIo8J0e+mNSVCtKtplRjKbcADYh1xbvJ4WXrwbwCzmC4XoQrxAI5YOm3AJVxR27rivj6NJWJPtS3o
LObTwXV01I/FCcHRM+bFrBYJ7whveQuJCBzM6oLu/lR8ASbohHd9jFg80KouFhsxgJqbFWEOThGWBaGX34IEO/BHgtgfEGJZ
rNPtqZeln3Uh+kWVoi20Kyt0Ea08rrvNEtk2LsQVpLxfVO2dZzVISCoroG02S/ymOHno6aLUEsIGNaod/CNIsUSWeJapkiiv
QZALyii+PlNPF6lL2ChYwg5S9i+Oero604AN9GbHBItVjVwQJodJ3cMTiUxTphjjEgLgfMC9uAfAEnJRgc1vJ/oE/7XBDiJc
BgB5NeyIWSHcvMglN8QFB8KMrRWcxmqqS8Kes20yDxJ0OkpxkTk2uE2lOL+1BOpJrU2NG8hEVf8jL7pQJN4myMX1uCD/n1Jc
sPtYVYqrlllRL2B0y1OcJ6XdfosYPeW1xlr3x7K/Ff0tm3Blk4el+wIfCGWnmRXhEviJsivC5UVa1Dhu1Wm4Yi7GRall+y3C
4mJcgFfZiXHVLdL98Dg5KA4xzp9dEJkS4/zRFWtOMS4+w+UsO1VgTHb9EE+jmt0q28TtxqrWosGJyNc4y+FcddPf6ByWQNxd
lGyMNLopqy9PsEJtU+uaZF+lWOYPaRHOpD7C7QhlESAEEYRhmaYkW3wiXGQbcYrQdp2WHbU6/lW4RRY09HQ1WNVb6umynpNE
KxrwLEpdfJF3Rvy2rNBSY6DXWCTbsGcl7rJ4jVBkX4a5/8Mv01RpfkWyyxKQqMkT4SpZHLoQYfyWxzXK5nX3xJnxZd6EWGKC
JUub9tYiYQkhTsBF111QNS1LHC7hotOl6OI6I41qmlbRVlGytom2yC7Jq0V1i8Rb94uLbDPOkxRi2T5Ew7dFf0vlZ+/BZcvQ
sbKqr/w3vEZZ3GIKPCbGUpxnxGN/CIizgtSA0xOBmObVVcUBami+IscuQSHGRTAFcSsgLh+N+SPEZeU2Cb6citHPrycqomKc
PtoFWaP1BrE2wSNPwvwRsmLUNywQ5Qtl/9Y29W1iOC0hrsjF3neIs2nCUaFViLNwm3O4LdvXaGsekeQWP4vEJYo7IEpELL9Z
d4RiQILDd7lJyWQThHNOQIx10XaceLVVfR3OclVRV+QBG2tCXHQs2qGoccXi1WfkZX21gjO2tgrXBY9bnm0vIPFvygpxiW5k
lTc+cfNbN1n7RSHOn+FirIy4Z9nKe+BUiBAX5LKTYjgwqy+DL68Iw7qMXDwR+sBNrt0Qyg430Csu2ptlo6EI04yw+GwZmPvp
C2V3H3HYJp8R5k+W3426FJdFXnDHCMe/IBRDBoVctVdmmnuHuIrWeWxaFWFahFVTRzgrU7K4bSyrg3ESu8lnnAihpwDnp/eQ
SBvH1EQ4v0eoLtFlpHkBeIlEsyJc5z9HOsUFoVjNfkI1G1+xE2ILFeFiPgruovMm2dxyqgfAJhJUgEt0Kh5K4gFYmkmEAbsd
3fTOnpJTVwhwVrDo4VUJcJl+CT54jjqvTjzFtUvcdDf6WPQUYNHdZBF05U2wpaakOmoXgPAK7nWrHaF498J9VZjeA5Pv1NK4
unx0UIRxlop8XetKupi2Jm6YCMvy1DVV0kWySeIrz8BmkSzuSXQftciwyrqyjHdm3fXiJmWJ18f+DIjiVXmKE6ePloAaARYh
To+9w50CIc4znWtgWsMmW3HMGrotupslSIvcRi1CLBaXDnQX82fIvtQ2CnGaPG/FDFJLZ/MjAMUtqBCX4FTivMjD5jgpQpSH
uBsuSyTgJSJJ9BZhfudSmr0ALF6U+gAoMRd2+3WToYT1RfeJC+6K5am4/TzRInKq6SJCWW4CpB5amkLk+86OjxdI1NJZgLJF
0WP9sLxELViFYcOHz1UBpuUpkmPcrrqyP4mqozNsL7ucVlVHZwkCYWWkM69OAExdhMtBeMUJD74tTWCSDdxj44DhXZy4CKMh
na2Pl226xJhEOFtdXJc2IozL0xR1AzUL1mseBUW1rIkQNCJfBCibY90Fz6Gtl01w4/Zp09AcMs+65+lPvvJksixhjjgmcSzE
N3+dx/Ey8c064B0ucnd8HgFNPfGJ32xdgovSWQkZVFTxrx8XWRQaeOe2Qay0pLMuJdk1RkrQzSKULZgqqWuLbmSEBmE1Pl6e
y844rqqL63Mswk13PW5E+2qzCxZZAhThLFjRXN09zdY1SCAiv1svGtp4azAvipSb2FHg83b2Hzl5HmO4ZeYkqtJFODsbH1ro
VnRRL+wJ1MjMIoyOGTtbtOtztYgMNuP64XHw2OveEXp82by+k1iDwqNDP2GRd26OfmJG0gK8GAHObyFzkU6ACWkbKsB5ksSI
Jj3EWHDnGnEdvYm11SYx1nYeBnj9rC3X1YpGHFbKx0yfkS1WPfHNttUl3M/AjM6WJ+CoAvjm3/W5NNxNr4c/XqLiprHMoreF
iSB+M66+ZWS8ud1L3B+HJCFRgwC3JZhi4KfOv5xlS4zwsJg5HBXr5WlFF8uDdAvFN4ukRqRFyhvHWSJV9l3+xFdDLl1B0wKk
6K33rFsSSSIpi4FMWODxM/JjWx8/Hysd4/zbGZlCFGBYvD+3oW3xHJFZPcC32J3WqqUNjcvUS6jW8c1TbxF3qvzmj/ZRXKkK
ap7RiHQgKui8eIoNId7wIauG+OKMr9KzlSVEjVnMMBR0cR3YIWcFGBe9bRrGLEEujpp6GLMoOY/p3LZRCRI4ecZps+uQ6AGX
4347xpUAEOd09ViAYry4Uhd8IpZCF7HEpwVZKsA3r2xxX00V1M1fJ9bBUYBhfWPnuwWdfzngXkEFOH80jiH1mn/R0BJSVC8/
z5Fs2mS75N691QBoc+H16GyPsnxl49HM7NZkeyBe0PDWaPo68WpdQ2d/EmQDqgCXp0WCbQKc9yMh2Ywtfdo0NIkZ5k3NbHfw
ESNMs7P5y83dAMpeqfIXV4CCWwHmOXizyLhty/Yfh/Cxh2nz5Ev0HYDPL8u1yn5J8c2Ps8x9UQEui6pgj04BzhraZOuud/vz
woSdLPUGsGD/CIB5BpgQvQFgnQEmHM7zsmdWDaTKUILz5MNfEuDytCLxiADDgqT4egLEjekJMMpeSX6trCswitIJjLpbmJJE
gO6A54uG2bMDS1B+WNCwKIZFBouHsCaJFNxhyfvOZ1kI3aOKbz7pkXlozSm6eTkgb4ib+VlpY0AC5gVcbF1463lMaDkewvMt
JYZosxkQsywyAbr5JXBvT+HNGlSQ0Eh0i5DikN28kRQY8CVE5xYhIdF3RycGQCyw365PYhWH1m7wxF3yyxZ42JdRN5ethcPN
AODN3+d5E4fsmtkgVpyZA98MGpk8ajyXqEH8e9O1N5ucyGhCVbPMcpL1mw58yWInf8MH3xoPfEwXBr55X4GLeIpvfg2RtKP4
ls0GFqRu4ueH2cqrAd98dhedaKceh84mR4DEfli44KvWwZXs+ETYNVzwiZcqre34bKie7n1WDfkM2aIKvrjEbAHHQTiRnt1A
Ra4wncP8sDGpvq67ZBykRVXPxReVKGtE8S0WPNWo4fW8KcdVe7rBy7KV8Ru81Hyw9A3Ltklg07vHOMMrsXL7sOw0KlI/1dy8
NsSXqovPL6tMdr1dO5f1FNxw7XGeYok7woEulWrLDV0MnnZ3QVdli8wd/GySkXrLzUMsCzreXvDgdEYCUxYXcyrTi4OkutrT
iMRfNZzzFaxIrvZMmsUAIDc7HehKZsx3ohMdsLtfT0gXV3TzhlA0k0eEiwUISOYHuuAWJC1CNdvqkLtlme1pxJmrHmLPQVxC
olC3LDMOnBa5A50ocbALuk5YgmLW6GrnK4kZ9EgrS4XMHxFWREY89uJRtMj3zxM5NBIebLMWRy0yD6K24kGZ2yx2RWYTtnf8
xG/zHtnMI1MdlyOYcdEdfLOsEXAaJPhIpLBgoUeEM7ix1Uxv2Ed4Bgn35aUy+QO4txI1weUVE7ZzxVVTYjZ4s/L1TOqHy2bW
UozIrlYUHq9bFIcvrjFfMkmAIQaUZCkfcI4bMPnjJ8VhXRPngmQO/m2IIEKBSkDSk2yEgsy4PPFOgv3C1+TVh4QdNstKxIc3
XPYm6HyAFyYbo8j+AoGMeBKJSDstQDRe9h2kPMSIPCEJKsDWSQ2hDIko4ruaTK55fuqp5OLzSXbi38LvYdsmAWkiowbvFBDS
4RQi2MysdGwkcAosogmkOAXOLKyE/IqoLYUlEApoDjCEYK0wd766hi2deHrZ31em+KeGM9eKhHrBgEdFNm2RDlSWZ0n6JrIN
qLZKIFOYRU6agWyfJB7GmZy8kiU/QfZNOASR3bnSnlJjroFMSJQgopCMkmqWFWDN+EFnIskEVqTgK+1M5hb32EWcUVSJyW+D
g4Q7vxSV1odwxSIIEYualHIiob/shcSxyr7KI/7iN+LmWvY8ss59Fr3E7wkyidqQo12brA6na8XKLk+UqUZ5GdnRkgNhs8Uh
UsS+IpCUg4NSJMeAApQ7yww5RAHHb+QMiphlGclakW1jG2sDqxDfqP92vqBIJA++UsTaQUKPmMuq+o0/Jj/PgeXAdSjowWNA
LCRi99QKCfNk2sUrySYcR8xFiSGy9BD3x1IRi1I99UczBjG1/U/M+BCuK/1oM76M76+vYMZLkfzBNzX9zccuXDEpQ3OQmuxL
akLqB7KT+786E2P+OBN9Zk2fab65Tr8ZAgHCLiYzBEcmTZenGSImPVIFb4YqkIKhCmKGypAcpIpkhmoRtiqcGSrIdUm9NF1P
h/dVDSbPsIvdPKrwQQHGclF72xeS6SsLE9GXmxkLkJPe16UZS1XJd1i/ZixoZeZwmZux8NVA0xyYYSBIBVOzYYYhIS+L1sUM
c8PlRhtkhlGiIGmpTLdcnTrbbRrZUH3dm8cWfLQAw4gO5p7aVzNMrpo+7oa6XQZotdVmGG/6Q1p0M0w8HtHsm+4F1LEM/6Ac
MzXU5jHef2Kyh0vqFFd1Vma4L6Xdqlczw9FhOjmzpvtCaiT9oxkOkx6IXtQMt0reElyt6Z6X2s2kGrhlxTH8NX+5+0Xz+Mo/
8ZAaIOhkj8jBjGCCtCoE2z3a0O8acQi+a8QS5okvPkUVDGJgwGTznHxPpfzDJaVr/7rEJs93iMgpAsEHL9zf2TMLDHqPONDb
PkDtwEWVGKhM7k/agf5WDCfPXCscv19hJtmbMONQ5LGi/N1ITlBOWeCuKtC0Aa0+c0eGfdkK9LfjOQEO7j4UadhEGjIu7qi5
YYP6+7GdPO9kW1byzIkVVFNdpX7X39+O9AQ8EnEI0ABTFWYN/vfwnjw5u8kzS8hFu4P8j/n0H/PpP+bTf8ynL2c+eUbglvcQ
bnMe/xbuEzA22e7hdf0WDPx72E+eid6Joc0eBvxb+E/AyKNzozSIBeO/hAEFjNAR5kJvcvzXcKBwZ4RMSijevhX597CggLLV
3BibbxvofxETCqfmXqaFRUJS2mD+a+hQgCmuFavem+3c519EiQLMhotTwtyk+a+hRQFlyYmHLBvIfw8zCu8lasnr3bIq7L+G
HAWMQX4df11WQf57+FEAmatjAl+dBIlphkmS96aeOPsu1d+QI4UXE7PGYKimFWat2DBpDv0E8zfkSeHIL/QEsrYKM8kkwnfp
NmVC+fuRpYAy4ygaKFdZpohLHWTB+02YvyNnCrvLhDu+EcraF2guekkSVnH+fswpz/TwwCc7SImr8Ca6WZlA/o70KR6HyMqP
ymGccWZGf4IzbsL87ThUAFNb4DF6WoWZkUcBM7uD/A2JVIBT4JI3mP8iLhVPtmrlSkrr8vvX0Kl4riWLtSlfbMH4L2FU8VgL
8/psuSaMJ6sKW8eIM1TDjIAp4P2leVVAibPFOLZcM8iDWqV3uNaVHtpOKH9lchVAFmt5elc2bT35VQCJ0r+8TN9R/ksoVp76
4BwPPNyqr/+xrP5jWf3HsvqPZfUfy+o/ltV/LKv/WFb/sax+CMsKDUJkmxy170jwDtkm8mVKWsFRi0S5DftfiTpEB3wnKIk+
kp9SI/pGIEWjgOqQ2TlHVkJA9hh23/0n7QfiER6PDhri5JsYKyMz33P50QIFi9Bi5bIzBtJWcdElgZQnVQFSyg5hS5N4hG1s
bOG9jzgt0mN4WYFtQs+KZ7431ndDDqUyIOQLRVNwSi7DmmBekUnkDIpSScBPzoDSFgLS6LUxD5PEI4FHZAg36FdK6G/h2OjK
gSpQkLH2/KShfhMAjoValFsjmweHk5Nsa1IaFg4gkL9RxfFpMx3cnCMpsWDHx+5PLYp8cJaAM0d5UcsuIzgWQTMznBzInGim
fw2IuZvSwDxacSAnA81vbOTHY+5tA+mn/6AvKt8owVTp6iAzLAFwFrFnJavJ6uUdG3Jh+KgVCcqQt9Ma6j8yg172NA2pmthI
k2mBvHxBUuW7soSzkb+FCE/0vGFbSL6ChGuoIClvFHCNpPQ4iWjgrvGZiQyChBYv2MpDZLLASXXCViLjYEK0RCaIdAuZ0Aj7
bcRmWBgIcohSzZXHsBnNb8ZJKHaJrfeBgjChz/BIrZKFFT2iLZys9h86aRCbOvyuzrJMZCWzKkH4bILSkC0JIy9wgqO65lxx
bQFzJRPtq/JvohUpS1SCkxhPRBJ6NonbZTJ8wGEyxSHrCyQvmd0WrFJ3RP1KkQWa0Umn6qrBGkMZNXCe0qAnpRKx4JShZoEt
gMnTgJeMRTTikV2u/tPJEhKGyRt1vgRzy7j0gte+Y8iMZP8gXA9TrLLYZauHtlfIHlH+JI4Q4URFzDWSIIPOORmUDeTMtkia
kKgBLgdkYrzDUuAE4j4fHYq86KDVtl/jRzMGOYH6J2Z8iJKV+NFmfFknNeEVzHgpdonim5rx6lQnp6dwHSB7hgF0z6/rejNm
h9S3Qfh6fmJjH49+TfpP5/t1Keh+twvIdIlRZVSMZgiWTcdU3GYoAEmIqhZmKAqtJbXHDHVSI0IlM0PtOFmqjGaopxJsqLRm
qHGn2XQNJzexa4p5tOeuM2M1dSqtLjTTVx4+qC9HMxYo0PRla8ZC7iaZ69uMJa/EusDTmG4YOBO0FmaYD9pJ2hQzjAzNHS2P
GaaIgqd9MsNgKcjIa7hu1jiDtHVmGD+SKLEhU+Oo8zSsJjlw3W6Yx5Z8tCDDSPeeSmq+zTDo2vBQ7bwZpl/7tsEfmOEg8Ei9
hhluhA6KvsUMZ6MvOvyQtuxSZ2AeB/HRLQzHp16BDtF0Nh84t+oyzXCipOWpazXD2ZKX132wGW6ZCuJBplLOFl24UYeuaw4+
3nSfz7XPOMD0uIBOg7GC6bEDebwIJ0yPLrQV4og7OM3dXZvHhf+Z42ago4t1REDmiYqoHqD59bip913sEZU2S9OgyDyB0qfw
aPDFeD1RB8HIv/ctApQ0FV5cLFlwvwJlTExV0Q2tY5PW57XFLuTyEG+8nckoolV6kP1H2LCKKoCs6W9g/2HamGfyEA6tB8Nm
RnsbGXBFlUp4eEYz3Cgannpy/Ir2V6CPee28k1SKKyPQI507dMBpA1xt5QkguUaLKqOGb8+KX/H+EiwyfcUQfedA2gVxaaB3
EHHcRByR9kYSgN8k7GQzWplAvSP+JchkVMLIA+h8IA6RdGrSjzYRgzfF3e7Cbv048MsQyrzOvHxm4I3CotMBPjR1Ce+ACyhJ
SnNdU1WsB0urZ5WvzLp/nltGjU7gbxPVijdKNFw73rRptPxZVArkhdX7K1LMaKwse6e6A+l1ZCANKfJU6WT2/rJsM1VIhC0X
sV5HBliJ4VK9sXt/Q94ZhZfR9rzOtmtkPeDuOnTOkreTWH8r7hk8j+xgvF2d8GBrB69lck8K829HQCNbW/YbwxdtUAuqZZA/
MEdRvyEJDTgbmlpfCw0U2aWxrWzY1Pa3o6Ex0k8sWJQvQCubOvdkwRno78ZE04gXqTm3egpi42oeuYILzN+LjOZ5lSs7ZPWi
B8yaNAJOWwAsG0TEot27zvr8y1LSABXd0HsthR1qk+0rV2jadjcl0UWdUH9hYhrz5gtP3y9lIxpu3l3Pqpu3u+KjkUPcw4gJ
6u9KTpMQWat5rzJFAoTl/m1LXf492WkSicGW9MSzGWdxrOLT44iJI/Jb0tO8GPtMh1tWeXqJXpRSufEKfkt+mphj2XfUzviZ
YUpEl+lcNpbIb8lQc9nWGnZCtxb3qZmHgjvM35CjhqTBxDyPsB4weIluAxLu/9iITb8lS01UuTpm1cVNmBImOUZ4/wqaGmha
lSmrcRVncJEZt8i+mnkVMAhIW1OfOvOGf2mimmMEWQeBYsIp9o2kH7vBxHE4TeqG89emquHyDfyjjb/OY0MJ8eFTNnkmXBcR
aFhSmn99shpy8Kn5O9KGjETjFiIpo4cMclK/4EjTFAQmXp9T8IsQ1gqqftrBGpmAVg2rd6ASP6XKEN+nBSgyCZLKelHqX4i0
Vq0E4TuX3WtxZMW66W+ryEgEpg1s9RLm9tz7GesvQlyT+ElvUstGg0ZKLoIivwmVF94jiphwQh01M98v2vvrkNdqlpgLV/IL
rx1YE9KgjVvos6wR6FhrQ2OJ+ToPySqKdRXqr0JiE1uamXi9I0X2RNoItAyBEwPPcEC9DvxSZLYqO2BeYR5EfpC6jD+wio9Q
8swfblHh+8AvxWprVs/f/EnnL5nUrrCpcCGdX+OnGaoP/V5tg/rLUNvE71ue629IEw53dtqwnhInIl1lChffw4fludWst57q
7f45dluDjbGX0gUBSWLAuUlU9AvvEjagHx6jFLFeS6xAfzbBjedj4vcZE+71C0SvQQvZoQaLHAhgWmT34bH32SkRhcRO90/R
3NjzwCa+xFGowSJ30+0s8YCbxp2zSJ3GPhTauxnlnJn1r3y+yVaXvglfZ+DrGG8s4eQyMwZA7FrAeuY0+QMsKjuVHkLNUm3e
k52yzUGQXbS6lA3t5flX0t+owbLM7A1rs5YGI++CbeQghh3sh+diOUHsjJ128z4uWGiu7Vi/igzHQ15ZyIVftilxQXaHKPGO
NQAVMK2R4afnXuJFp6TGRa6wqarFftbir6PGAay4pv5ta1rDhR7HXJ/UQFcxa6wfEOvWTrBakeaqKVgb1Mvzr6XJAWvNnqe9
ztkN60GVI59a1mXrYdRyYGE722rV4IzTZNIdFw2WfXlRDd6gfhljjrapaC2HA+rJmlOx8uAr7Fg/PEc1ZvU4bhErqKGaQ+cW
Df4y9hxLzNXEU323VZ29MOhUqoG5+yasKhxQvZZErA1qyElPVjasl+dfyqXT+6fCSgUH1pNPxyOnhg2x1mCZpVp5hLZPAXaV
th9/zkgLAgyV6jwDQaLOpBdQERfJ7h8h1vFFxJwwMWXD+eE51LTazoycwbse6S4grY1aBlf+mU/zqu9HaAv47ybYSQCYLJZ8
b+eDu3qH8LUyBVGz2j2uRk0RN5YLk9blvQpOh0yMYtQsOVNiIyIzW4vESK33CotMcGHPJFkpzaOLj4WYi1dqEUorecSD4yfN
6M8ttGarEr3YA6Eh6VF23bI/czH2Dl8O0rPapiW1gi028hhQNiWRsldSwJHy+EE/HFXLcDHKD8fX8kjaaVcaK2JwenBPPgNu
S3mnh2qKNiuPziL/A4QGiWJ0Qph3i2YyETVeSFhqTeIz3Ab56MgDk6HMdKdUOtkP3WHQkwiPJMZRzpdY+NKQ8ojERFTF43dm
dK1B167UUMhHyRxiH7FQxVViZp5bJYk6qxLPEs8wJWTNYP4U0hSKR/Iw7kL6D8p+LDiSRJUvTnlBExvYTPG4bK5kkSWMjLSS
O62N9Qc86EoIcEjS8pgqVD4TKQAjRSzhTIgRhCjrslJ8wCMQgCI8cVultxbCMafJiFk4DYzJRI6yOcEyJQkLDbDQggCLs6FQ
BUVfA/MsW8pI4mvaQE2MAFtGFYnICklQWebckY4vcdToDyW7YJkBEjpgUGSORProSNTAa8JTCcYKbp/GD50rKnFtHS3CUJ4B
7Z9MAJmLPEOZNwsiEXIiCuSA18cGOjENAAVuyDBJIE6IXaUtdkpbxZkxg+aCHCm2KRPh4GID2Yy4YnakfKJZlnx6M/L3OSdO
ZEHhQeSgVGTGdp6UKEeVIE45kxCHLDi2KHJiQslIAqXM6D9q7AtKDqAcmq6uFkm1zOAyk1iJNC1kx8oHW/KMBBG6STn5FNu0
wV5s6DYEL5WQi0kWbQ4g0CB/mUfjbBglWzDUEEZYIMsvkes0fjRjkPOif2LGh2jrLH60GV9GOHwDM16JtC6+pxkvzqUOMKZj
05kaqLXt3ODMLU3SkC0NqfLfzrTs86sOQWfeqCDwNl04ZoiL66RL0QzBkjlFaZshfm3mSKUwQ02Un0PlMUOdtOUXlcwMtSMR
irpohnJ2rlHXW7K+ugaYRyuuuvCskWEZuHxMX0/sQaaLzIxlh4/pi9GM5UmKVV+1ZixkSoar24zlTh2hDTDDKFBYtBRmmA5l
X8KemGFg6IJodcwwQzSBtE1mGCsioAUzw6Rpy7CEWwS1ejpTwx5yMXd7YB4b8dEyPPZ3tEyjaTbdVitFmAbcDJOu1lUtvRnG
n4LuPsEMN6EPyY/ovoRNGOlfTPc3XIr0QWY4Ja5geiozXBetMP2ZGQ5OKdTweqZ7QW0vKNpOH6n+fPhOGtTuU8zjZz56l+Gq
O3G7e3HzeHb98OH1VZTqxs3j2j87dAYZXTs1+DA9GqHwNEQxI2jBS/ZQxozgRgn1GvOYEQapHowIica6hy7mCWc+BTGdMOd5
R8lAD0Egqu2k0cXLWxYoJFPDP6FdQ2VqPQwvW8rpV3DmSA2BNXvZcTNp5ONISz50ukYCKBkc6T7oOUnSFnbHC2SHMlnkzW0J
bB9Gvoo752m/LeWoOb8zNJlkVNjLB2iZf+4jMZLtCjoh4UZ7j2yg0ZOkDqrRjNkinU/TDXfMX8Sg40wjSUtvjDfcH0fAGkPp
D3vDHcTCcKefN/0WwfUEabuzJy8DX8mjw6Ji3UVeM7qFEmmrWM+mPKtNxWXPDPfSmXTchT2ofaRFOVHjyoarekd9HfhKLh1V
zKGSIAW3wf44gqSV5B562QbbsdroCRtJDuw7uGcbg+Tz5NTu1uxLKHU62eMmaMf9cUTClKj39LhaW2BLKJB5dKsGzc46zkOb
E/Z14At5dVBxtlrTm/SF40y6cnqok3MCpqzE3nYwbaKOov4svYnZWDBLXKV5CGkT6E8k11GzCsq4aOrLijd6uIx6wi0R9VQf
p7XgRZCRHvs94UU44Ua+/GKufibFjnJEgY0r4o8jAR1E/euyFsi5OOYq6Gp+ISMSimnk+K2QfwWiHaVSyR4813HgTkFHDsTI
tveP2Z6EHKliNx7pP0640yQ9kI0G4WxCi0bFOY8V7CdWhICVLXF6jPUEVmZOGaM72F+Cd+fJLoHxqdr4drna5JZlrOAFr0xo
5lUGrXSZI5HgYzRb69+PAz+bfkf1S2jbiyCkLSTZVFEMhxOR7QZXtoE2DAM9w41Ve6f9saX0gvThNKf10PKfy8SjiFFcRmn+
C+SMnOz6WKwVc24ttWGkF8wSj/mH1DQHcbeBn87JI+8Kx0A3wNjHvgZrXcPWOdbE5BqeARdU/3yoTXMfwF+YmpdTRYR/hSpe
M5LwvEMFA0fN1d5E7tfm5omxyulaa8XjBIfSO7CiJlh4CE7pdyHnJdqKxy6HZYfoZSqfyIpWe6QjgzL+sJyWOghRC7DsFMVf
gqFHt4tdrJIR1xIcSC7N/FzKdoILtpei8nsxkkQ6+Qn3l+Dp0e2ikNW1jI4HcRgJ3gde1zIvSy94Q0saUGyAfw3CnuaLtWDv
gHE43x4Blzeukl1Hyu1hQC0CTpph9ceWaPdh5KeT92iJZJcYRhfvFTE2/uUxzRPihDa1PLZzm4wzhPPwZxYK4y/A4gNeXwpr
0t0AlxZYoJihZLLvGq4oqsjQeYGLw7z2smgWKuM/z+ZjmZFSemGSA21kHDAiyQltAK8ndW7UBNYnXEn5lYXLWQD17iHSLEzH
n0jrI3uPHRHvcKPTsyr1RxNcFCX0nSE1wxUDgdK7J+v4lyD3sQlSiqMgyQHXg2tzgxvEkXjtvDLDRYX99BBqZmNVUVTyMVYz
9+8nkvzAhxIPUtoHuBKm+tf9TnBTpf03m6WCOYp5Z+dqbSkU4z2Zjj+V6kfqYmArq7syR7yMO+GKnZJYNXizOSOQ60PZebq6
enFxdqE8/lzKn9duJTHeSrqhXqrn5MAv/xHfcEPcTWEcskUb3trQ79MOwLxB8CvgjwNfR/0j7Q0lcO+IRcYkXPMGcUaM/IY4
2FNzPr5lQklYOcpK3kUlx43syUN/mdXQWRkLMfCLKICsrJPAVrlCllVTH/87QxbXjN3mARmJou3CVg7oW71TOz8OfB0RkNQw
ZCDe8SJjMdzwIg8kDirVkgCLcyS/s5Zj8Z0LuFFcg1JD4gH3q+iAAAy+qb3bLS8rXLNm06bUJaO8QPBHfYEMve48mxkzeKHp
RgCNDQeUJwH0a1iBpHTmPO4XjpBSnH943PAMuBXe6B2FBlA12XayzYK3Is/bn3ivA1/JDWTdKNQ0/wBZYvf6uOIZcs1skrZD
Rm6Kpnvvdqv6GA7eJ513tCORf5uMBnZb0C+eG7P+TZIguYA2+TcNYDnsCMEF9gnZMafYQrzVH0Ckl2+8ZhRUuBBDQTFVouA+
FcH25PcF8d/mCpIq1+J0i7QiRuPiZ/8/I8Y+2Q7O1Yw49EOrDbJHkn248UPR+9t2asMCuZLXtnDsvAYs3o3M8IV79420QVLJ
ahg7pgMzy0DcMKOA+0O9mgkq1evR+87qFlfd2znumB0PSU7QNeOImnJeEsglzsk30N9MIQRo5EP56yGAmLzM040dswToDgfD
O91X5jXixPUgd/s8mnRuwBqosSuL7s+et4x9XE+NnwB/M5OQjAYHwdSLkMGj46WUOuUptM6Bl1YH4A/PkbCoZyEbcT/Zp0DB
Ast2usMO93z+fWxCEulire5+UIsC8iwxewDWNgoHxzkkUeuHnrMgDkF7I286HaMSPzaWHSobhAvTEEZNT6ZXyN9MKSQVSWYo
fECcmVw2ohA7bSaCRXLBznXGiUt42DtLxYKIA6CDMGqbK23j1BGZr8luvMJPz7+HWEiamcWpRL3hFTOOReB7FDKLuGYe1u6A
PzwXS4rL5ZM4K4oSLtxCUO46C23l9lhk1nSnNZOqq8WOqnFPO3F7LvRCsghFZdtTInrFXHgqaw/IyLWG9zjIz4X58Z22M2PO
paYbd1Q2+cWpDV+FHHjnfUxGQZFYE9IGOiBpU0t+r6AvPEOaLvskau2gZUdadKLzptgBLaMvRGg0wCar8BB06Q5qA40UxTL8
02zd48juWEFXtIfZ2Fp/8jzgSFVBp5n41NA1L400rVXSFamzN9DeKs19B12RpU5J78UbbHzd9bqzju3kHXraqZV3yI/hQWl3
1TO7HCt3I28xSighqhqvmLE9zE9K3q7e3UvtoNGmhfWedmylaXLpxh/99FxCmt42fJWzh1k9eYk11uZPwtqn54El3CnnZS4k
LGq+fsCM6oBPGs+q3TiICf4AXSub8BzkShBELlza6RBgwXx/LBORy3BTs5hLbeqmFshoS1oVWib9tA/IjJKkeU19cGhyEG+Y
E1rXXljhFvc83Wkv/SFQ06rvjWbIKFS0kxLR88YfpEQxhDwGUy81yzjxud0mQrQ92MeATYDRa7ZmTb59c7U6NTE5tmBB3XCS
LTLYGIVZ/D5WMnaQZSlLzJmGvXsiiwaEIAlAoskknhRyEpDE18B+QQICOwk5kAYQAMt32KxNyBJ6KNXe661lNKuKsi1kawKS
niQoyCFqnQn+xFeFeQZ7szMQgswkQkExKhIHgVDNDxevEpO26sPjFEnCiug/pSQsLChmFY8flDghf59RE4sfjoZDhRzXqLSw
groxgS1Km7bKkq0Gj4sljkeRDHIi5PuQghYFUtZmRxIksC8hmi5kUjEjuMCR5enBw0js48XNY0PEgwgndvInOk55kUuJuG8j
BwKWtOArcB6jbdxwduiQzw0ajVIi6YQbbt6oAIILvHIJLlBNQYx3VfkllEsy4wedBoe7tzbmWMy5Q64RuCxWOVGYUKhStFUJ
ZCJC1GkwGanRSSlqsiKKLL3mXWcMoUlw9sxPEiubdFHh8q9EJQnIJqZqtyckVch3Vit/GpR7FnG3XmSvIa4E3aX4ariUkxlD
M6msfMec2LENvZdQWoYN20QdIxveguQU1dN7vr029ZM4RyBCt2XxyGe70lmYbJXY/1X2i7xNlOXb+0CFJLon60Sgy9IIShMt
FofmbN1GzmSq6EjANoVZpp7EHZSP8Yi6mnxzKpmMNPkTy46KOOQm/0heNoFvJ9NRUYGPClFTwS0nsitFul2Mmac5YsZ974Mn
3hmJZqL1spfRFlS4lsE1QsVFSe0tqiQmlB324PXK6oN5FVNB9WULQfGTYjr1n85eTalYXLVoo1ALVlvuPFLGbRE9wuUJ1zcK
obM5dEYPdCVzJRzbSjSdmqx+7UOII/ZGsl+QZaatAUPzeB2HIEGpzbI9ypY22AYouhJh5X1LziaJabL80/6TGUMUp/6BGR9B
xpV+sBlfpaxDvoAZrwTZ6Hua8eJ8OaIxAx7FRcwjeI3KC5S/wgx1nlufOS6QwXl8ftK3DDyK1H91voeMBoca0jNdmiRdqYhN
lzl7B6oimKEatF+qMGaoEH6vK5YZqqZt7qiApmskdEC11Ay1VUlTmc1Qb7YApM6bsQgoaq4MM5aKcs/GKuIMdVUzj/pdle5Z
r72ZoC5l09e2zicXvOkWgJxYNQtmGAog7ubDDINCppuaGTMMTyef0h6ZYaLUFtJwmWHKtCUjKdfD4NEG0QqaYRZJjaStNMN4
qs1G1YNuX9UpDsvLmeumyDzm6YNReuz8sNd0Aab7BMxDdxSmew4oQ3cnZjgYXQ3qd8xwRbQt3UOZ4bRIpacnM8O1KUER/s4M
B0jL4LV0VHeTlBt9p+m+VO26uFejzlYnYXhhvnl3VuZxYB/d1nD6Wl1hxAPmiRH44U/8wHXTAwLzBAmfQwOGKxoXaBRjelRD
oBrqmB77UM00IDIjRCJNVwMnM0KpXtyBEZYZQddQBI3HWMmgh0XmCZU+BUiDCIk7Pbav58Vtm0k0ufF+UxlCExESlN2XH5e+
ngiJjMRwoTuigah9NyPT4SfINb0FHyLYtNCGxEbqVTX21DNiV3FQ5U/EnjV5Loi/hgWJCzKEUQcJsmWesDEwj3YGjJahvo5b
zLjefZTqH97njDdZtsneqa4fBr6aAWlL7ZnnOwNSDF3PZd7EjGZV8SWHLahzbXpXnTYpVxzJP0SphVWL26yfTIB07PCXOoNk
YQXEXJ/mNwvHV/zH23ht5fhaSq6fqs2oxcCzatWF7noZ+HICpBa5tCdsmTz79DZaSL62FveB2Ywcnycdf7FhrfJsbiMCoqmq
npD/VPojXMdd2Nrn6aL7vN9xd25zRNSRx9nDYsgStMCd/MfrwBfzH1Oo+cZ/ROqAczdCNzJQnH+5YhvoxBrEB2jkE6Ub6fM6
8KUUyGibvxICZUPRtXujQOI4396p3BJSVv/kgS5U7opqbm6lfCqrume9pm/iRv4QFiQTFFVmG+iPI4iGi79zmkNCT9kbcT8j
F3KwEFa2JVP9wkmB/SoiJIWtpQ+TkuIWYUvgig3ygdujnHHVHOeD1Fyj03vTncuNYvOU9s7+/IlcSE5zrPkOOLHU1kXQ6Nyr
XREOgq9sjyKVeMcr5sH1pkL7ekZBSCb+po159A9QIpEhGO4UX/Fl4c5qDih40i6EfYkGUG3Lnc2eUSGJeaP/NCnS4SLpStWX
TQ40o14YvuLGkgs3qr5In/uCkxUZWs93/gVYkbL1K/lCEpStMWrhXHncPpWY8o2qL3qR3q52E2YJcXJQzbb/NC1SZFluiBMP
fO6IRXlzuZH1fUEK0YUHeh346cxImteI5m4XwAU5KnfiOuya5gDvXG7QdrQV/ZZMZ/Ws9aEWLU1XfyZDUtOLa2wXzDiIKG2/
ABrbZxwr3sj6KAtWdkKoTka/wjxYsb8MUVJM8hx/rYAjaYyXegzieOvOCqUuibNuL+0o/XpMySzrK7g7Y18WeH4N10yDFSuk
/YJ3Zmi02lril6VKFhw22itjH3Xq1Ddt7HUkPZcw+vUsa7gxsfpCHLyP/CNkSfnNOTt0xVxkHbQLgV2WPQ80T3ZoDqxSsBIH
J9n/AlzJktqcG7oiTiHbG2IP78GQa6eHoj6j3duUfhz4J8iSpUhcnT8AjkhtvxD3PVJPuYHayaG18ZB4pQlS9gnBp7+wRn82
XxLbz3JNogMF5S2CNePNXGIHOVSCLXR/38mheqyI0svxhPuz+ZK+gXh9zRmMwPUY6Zn8y/MLf3BhUcCjXeih4P2lcKWH/nzG
ZCyt1jtgicP0kC+lFXBF8lwn3cw8E5uVvr8lOoOR0QkZO3H0JxMmUYDB5nvdDTFLLYULnV3iL88ad5t40Ugw3Pihn0csrhm4
SdyIo19HmqwSlI2TziOXCtxId4MclJpwcERzyP1g3h86nTQPduMQ3ge+mDfZLGuo3EGXlF+exgw6W6sHI5uga8wxXoiitqHE
xYU3eR/4Ut4kLirTp3Vsp/pXM2CZo1jNhRmLi929tStxNXQ3iCfey/MvZk2ihJ2Ld8dUBLO/8fhRnpmsyZ0ay7vRG1EUPSDa
jTd5HfhS3iQKgPfG7zviYHFFcOO2I+s/3Kixubl644myfLs7iZNMdDc/lTdZSkM+whXwQi9Lc4qzYzr2QRSNenN9EEUtIst4
wL09/1LOZEnBtvQhdd9bW54s9vxGWhHVNsqFFhuZ/3tyRFOIMd44k6yXPpgna0/Y4tRKr/zBH0GaRJvXUa5hx4xq3i1dCP1o
LGmjOXmxSbxZvPJE2XHy5EyiGX0yF8pkiLmdBMIfQZmUzV4t9Y4YByUv4lnKyLr5xIytZ9tbMCBLvDMjr8/F8YV0tiL8AYTJ
Kvvnpx7WjrcmdPn1J94aQquDkDLnkad8pYhKTOXt4J2srNhm/SCeLIhjqu1CmCx+hJj/M2FSIk+f3YdNscQSrNB+oXv7SCe9
Y67Fa93gs99v6aHYyjxyeB5vJFFseU6+5PX59/MlUxl05f04byOXzYxv38BkP0iist9natpBEhUV6MWUVmhIdUudjrLJP/ob
kzLiovBvMiajRFz5A+SWY3A3knsNuic8eLHWtnDhiKLKsL11D70/Bw+936VtiC/Pv580ieTWdD+l3uhlExUYfZ7qw0WZ219Z
TSzYSZMeSnaSJgFa94obWxauF58RNhpw9X7jTOpuHcmCPu3ksg+kyRJruN9FbNyyNFfY4fHEQRP1DRu0G03UsWzxTpp0aO9m
4k6X1e5SB5USt7Q3KqUEYs1eKIQfSJMZyZtXwLipK7c6BigThovdgzQZ0UPu0hPYF/C+dpKoawV9iXaaoDyO/saZZLr2hTNZ
WFzT2W/iTCKHhqFwvip1i2/BtxmxzBKv0XbEEiRryZkdMsoupUtzUStvFS+cSUR86daxsT2mawH96Xktg3I0U+nQd+fJ7jpR
k0EfLhR3lH1LF6qoLCq9ZdlZkxIEaWbMxppEhTF3YU1+eh5bifXCIMx1tC7cKKTe9gokK+ygd5FX2AnNWW7E/ty0qM6O+sNz
KObrvxbQ3l66NYrhqfnCmhSNae3CIPzwPPKI8kKnsxGN9q5pApZlzq5U96oVwneqaEZtkhtVNCZc5J+tR+Gzw0mbtBWNY0/a
pMSW1g9HNS9qh1j34BAGdAsPF0od+1eFO2iZpvd8YAZdiq7qgxR8fy7bvhjthSrqtG7rzo/88BjMkHChTX54LtY2Js3lTKuc
a/S9dtYB2aPw0Q1yQ5+dCzsWLcTyrePoh+fy5c3vtEmc2ZaTNpnSwxNdFFuprgdtUnwF0tFDOADb6kJ8E3MX2iR8Z6ioGmW1
5WCoUQk2LYXGbmFB7HvxPJ3ktakjYQs9W7N8nwRq8gtVuSXB8vBZBA7iNTkgSOQHmwr9phI7RKI5l0xmkpWQrHIaikePT20p
hZoA6GwF31EtCSoOZFN5CBPZf1K+RETh99DZjgiIwQpiL3GPQx0SaApKPqHKVato5eb0NxvzbGSoilUhLS2wFAKsZ0Kh9/ok
i8smm12gkG3tkamIDoZo4UW2HvujgVKKf/StJGBrDpQyfauILyvoTCcv45URWQSdhFEe76zkQHRkQ1O4glsDp0wqZLQhyCto
3d08X0LeQPsjojtcYLcuhF+y3zegePXWU6hnhE4qUWA27VCHo7WMWlmo41g5OV42L6zNKRKSSePn436iMfXAosirMg0t+OFV
e8fl5PS2C518KsoKKI9UNovKVeEPSnWNOSCTx3euYYGPraFz2VA6xkVl3QUb2KJXdETpk6iKXAxyUlxvmZgd3z5HZKvyT9Cz
C8QbwVzJGcN5jss0gCD3KME3F/BTrMnFAjYxyN9xW5LRdT5XBV5IATApx+YSuT7YVeJcB4wilFUkLS9jvfA9knJd0NYMuZHy
HHtyKhh/DXON7vWcflwEooeZl6kTf0I9CMjTCihg2JL+Ycolx17+PZF+xsK4wSEhqdMdHXMTOSvNQpOQQyp+Aj2zSXesskmW
hcl/lPpTcdsVevtJUILE5FeS4MAHl4gro9gcX8mRkSNuPnuVRE0IXNCaNWkfUbQelmjZg/uIKxx8ClI8BJ9pooKJjOmIs9YC
Ro6FJ6GB4LTDkKAIQWS/1AbzJDtndG/LYmS0O6FIVkxLQv5L/7XGcskG2c5OuWaliv5ntLbLeFc2/BT9Rx4W2u5l7ccaUP0T
9VitbDYzzQ1K44Bq6i23OSQMygwl0NxF0tn3VrTImkhFO0kmJASi4kVGE+ikJlCeZfI9+a+ya1H5KiNnR2dTPgKZWOC3Ndvt
YQ5I2I1YHFH1JyERUZa+zI62NJRZRXgUmXsH7h5/TRY0TQ34RUo8F9Wu6EmR0fbEasNM/mTGEOeOv2/GByg1kB9rxhexyR2/
3YzXUUYc3tGMlyZxjUjMgKZzNVDTpgxSqJ9IoRL0iDsz+k/vwtfnV62kzrxRQWjLSwrHdGlxwasITZdp78EKQZsuebowVQfT
9YN9YFVpTNcikpxVtcxQNmqsqqDpOkmzo4pquubq1FGdzVBwzjC13oxloHxbXm+OxcLP5woyY0mpYsGo9VVHNmtgJhcWJQyQ
LFLD9aqcurGOSQnvmmge7fygk4/F6M1ZYUrQdlWpwmpojBoeQlZjZLp1oulSk2W6DaMs1LCZbum0DzHNn+n2kJZCjaTpVpPi
UVNqum2lzVODa4YJphqrYTbDVONZN+BmmHR1IzT0Zph+lm+gPzDDQfQXCTi+626E0oAGmu5ptP0sT0jgiOgjQHxWN0UOOEqq
wIMpCXN4Ng5122see3y1wo8XVdvQHazpHpdWSN2w6X5ZnRydtenem3ZAXbrpPp5OSR2/6ZEAgywND8wIGMjP1zDCjMBCqaAM
N8wIQNiTU8MSMwIVbbqL6MWMcEbDthHpUK96NGCeCOFjXPBEVToTPeAyPQKj0+5xmRmhGuOHHsGZEdTxC3qsZ0b4p282IkPt
6arRmnkiuHvcxiCUr9RjU6OhKt9Rw1fT41n+jga5ZoS9NHMaDJsRHvMNe9RsRiCtNRA0vjYj5O5q1aNx1VkNgM0TFH8KhTtp
FgkkIM3JSq0LCamJjls2ldxqAuP2iJUJSVkIG5lB96PZviPfw5sFD1bMWL9UBeP8ZQKFYMehMA4enhcSA4/M336X+efPdc8m
JkOcViTmhVoILnJ76nEvlFSmeriDTiuGT4/bTgLxNxJnAbkk1xN2V8gfB8Bz7EkYC2Z2SczPRnUBjVY2vPTeMDesb+ZSLafL
aD2rRcsPBvHl+fcxZzlxPuv+1bGB/dSb1ru3H+w0oPfDg2D1XltWdIh48501C2MI2hfHk822Eewk4mGC3R9hEbRs2HFRGOKB
+j7wfdRZfAwipa7ddtPu0K8bo53QfRyoMPdZidUH7FQieS5tFTVCujzyXqejCom3cO4RLizpv82c5dzVftENruhiMXAY9pDD
Fy1gbB0OYRet+NlzvfVqc6CuowuQ3amzaC8yWu8tqpx6Mv/eIPk68H3kWQD3zun9H+lFaemNGgfxaCkDgHAvP11hJs0U39Ly
WNgLbvDRNNfMbkRp3Da1h2i1FBuwVVNsNuD3ge+iz+JT2K/naYU7ffynAYQu9ga7oF/Vc2my4k7MgWIe9opb3LyryljZqgHI
0vBavTzty/hvEWjJVI39iG3D9mlAtCDnXr1tRc3SzPat/zzXfGBJFMtLX7eJW+KtFh9W5TTrsfQqFz+aQ0uRsnVa66TBhQGG
7dtDrvuWEdlEkkzhLrgbwkGquV/FTXZUfdiV8/dE5ur8XBItMqjbVdwfR3xCWZ3Hlq+wIzYAhL2JuyJEG8n+rzUXfbM+3Lrn
fhWL1haWTm8ni1bUuJWLmcPLoxDwUPA8e6+G3FwqeDiKmgR7oUs3nGKnh2v4lwM/hEdLv2LDWNk7fTjGfl+w0aVzlr3Hwx5e
knas7KbcrXqNraAq+ZMl/mFAgliUrfIX9vjfpNKqFqMREF3zThL/NILdZPtQ8MKGUmu5lbCJYAA+vMOFQBxSeWk6C3/8i/i0
KlO2uwk3aX8YCTISntrfK26U8Iq3Ujayf+wNGjdxXwf+CUYtDqxyX70bU7xkX/y9xgd2UfZWxgYLKbUrUzxbbx9H/k9yatnt
qF4LAsgu38cPkINW+fVHERscKjKTxW2hOCsDv6y7OXa5jnwtrRbnTb1e8M6Q944djG6FTcCaaulSuke8ACvEMdMozPvrgpTz
EC888uvIVzJrNQ55qnFtsCWiCOVN1Fp5TCx8eNbu8bFal3p65Sxs2Uq/XdBX1KzHfZH1V9Frp0SDSzkEFGWr95ou2P/6cind
gyZqubN7ZlmnhEPBC7c62IZSIvHkVn8Vx5YJq8x3v5DlW8j5E2aPCoCXyj24gvCD3rOAziwUFi6oK3hxF9BfxbJlap8N7sqW
xzXOG4muHqsi3+UxZnOpj4Z9cU+XnlFXqPjD01tqJRSbfibRtveA6EdLG2jsF9U2XNx0QiB81u5BoXbFvKm3bHHDRMlbe7Qy
Z+8f59om3LG0D4AbqqNeivaI+ST7kdFVmOsTltp7vh9U+oD7471Dq4aKYHnHU/xfRrcFycbXa90e2Y7mty/4DBlO0XaOzwxZ
Xr+Ul6y3QM79fOiAzIqwwZ6Yv4xzK+oWS/iAGemRl7I9KGcKxtyBObFC1631cI56uH+w6W8DX8y6RSjkrmJmWn+wlyI2HuWo
AhvCbaqNex5vbr2HSebyF761OLdaBv9hZeR+FfdWvlKc1V3MrrqaL2VsAigrI5N6gYwb8JewN2/Zk9dU6oN1LUG/HiHspOuv
I9+iwLFrd8zogxYulWxQSJbtaL1eT71t03GqPMgPS/ETJgvFC2I3SF1xyU+8D/wo8i0uxFO8gw41JH8pZSN/4tjfMa66jaYb
JHttPGTZZ9i3xd+CGZp64+RW510d2eIzpe/vk29xf9o+iBlb6FvxHrDY3EilnhGnoD2m9ubLFfdiN+Z1xQnihZR7e/6j2LdI
cIgfZIw8kXyp3iOOouHgYXA1HsSgHuZB3JsJ9kkW5qCrLYgRCz3WK/3FwI9h3+ZmQ22fEDu9iDkgF5Y47008Z8zoWZSfDo8z
EbPiCs+HC9u8INMl7kxk23BfP1LjF2ruD+DgpuRbeuutpflqoyU/sY6nAiBgDvrBB5lR18IaSAfDXqRT3ZV/bXWVHKg/D4j2
1TL4PRN783u4uLmybdtlfyH+OUzM47nqScN56jBhdvJVJE0Nuz0TU2VmBx1gJZ1HdHg9ubjYwTy58QvmyAyOo8nnd7JxGy8i
7A118fZt9DiL2vFiPigJYnFXvkGRdwZyZdtqf86GzF8MN2pywOXCRsf99Pz7+bg5da7QiRml98NDg5lBRxSz7+SIGbMYFFTU
NjuJz5HbebCx0Wfw2rQ1tORu/TyZS3ijp34PJRcbq/gBMjLcorkitqzMtRPNkaB0I12z3YRS1xa6vevttTc+bkQCmSrwAlgr
+/tD9rfnn1uYiutsYB+HK+TEToPhxJxyp6dumh2i10DMHex65HBdeMgfBzCt1Rz81GRrbjeqrqXe2W06Atqx6f1zmUkwsthk
dYbr8aeT8BN59O5SF6Q2dDU6+eax2VpP/jUamWot62NCGlIaLr1bk2NJB7sDzzH0k8C1p6vs9qoCTAszRPy69zfgso2t8QNw
pwnjJ+6C246zHTNWtYs3DnYOVTtrb7zjT8/RQiWenU5ly98JYGFrIThOg5c2eKLlpbeE21AX+xSqP1CjdXC5lb3Rm4GTbZ+K
97dWvdgYuVvf2k/PMykjBzFVNo8uP13SZmGLI00bf3PQZytX8cJvc8youZdsRzYiC99fYLPDy0m4L7iIO5nYDrlV7WAloyJc
7iVuNtC+XVi6soS91l7fWLoBnWHONo/o1xJUkVfQ8jkgYj05J/PddK2W56MHaHQ9Zarnzj+XPbNzT9PDxZCn3uh1Y13bXOpB
Tc48xz2Zuh6lwYa5Tn/5HKn0Np1MRicbCzA8rhfytVSo32PIJ9ShkKm/E9BRP8PXCx8bMY1eVW385PtjVEHXA/6t1yu2ctre
dKG5hVy6N1pRa13pg8oIc/Wkkx2oud8aMfhcRMNr2+4DdJO3vfQwdq1FrSiw2ayGc00o8g669FbFe9vT0kmLK+gPz4Ps/WK+
gUYeenpSyRbMCZ1Db+VwJJZjjk3etLuCC3FjZePCzZ70ZMfk8YOpKxuD2LdaW4NbMtFPBmfgKXUIO+jsai/pvIF2JNU8iYML
6oDMmAtq7EcgioOeLDPLvuM7J9vGmuPZyRYJ/COtbgFd2aDvpC03sPrO5pc+2U5PXVmc4l57geu0LmqcbJTnnH/NnsOde7vU
xAnorBTGvmNG1zzqzqLx4A67spHqTlBGZ7hSD1buh8e4LA/uwl398Bz1tHpXmR11cNPOY0WNKyB3Q43MkRsrG6lK/sbKRqRc
ToYy8ghZ8mdR74pcnZOuiyu1Nqz6bEkqCDl9N7LUuUi+G7K0qje6bLknDu+YB19XPDVsk3YuRFNqQ+KgD2ILqsih4ZDNK1dA
YnZ2HgNTpKWgzC/QDSSgkI9oTvm3ojvJI5sMFdKUz4kKMijpIfIV0Sg7paE9uawI0TWE/OwSVwpaa6HtXotse4eCxkVeWUI4
CeO0k2FtcHkGnkcedm5Dkz2IvBjaoymTB6X5UN1Uol4rxpRblVrwMz4DzdZ44OslHgHZjFQl2X3m4tQk8CfOEvqwNbRaU3qJ
6EktiOGRPCLKXZXSlMSrWnbUzE7JRIIsOzgdh8ORoIQ6rEiQxNj0utaq9KRkPfgRNefUW5r2k16B1TlI8mXIihMJyTa1k7OQ
cex75vH7rmKxynhX7NdBe/Kl4fy2adtax6Il6PdUcfWkDJmiFbtQXqEkNoiU7ywBgVFoIgRyTAP8iThewapU3oglqLQ1iQVg
nRwKE0nkW0i9qSg4mY3+o7yYogcATTeKspVQ4hRS07X7rcwP7LEoT+jdSG0puJ8NIeFAkEy3IDNDSqwovlN2IQqLldx7bIKH
5TtDyykjF2nKsmWqOLwvKvKYcKaKNByRqyg9yTTyL16QARqS7EmEhJKKoRaABWWsyGHSBts4lrCdeS5OBgdrTclkKLWVceYv
ym9zaNpEVf4sJNP/VWJzg9tNVVchXiqAxMp7fu2OGgtCQiSXiM6ocGSrJfs20Fp9b14KImMqsjRQ9Tz1ZoLQm8bSbnCwJIOC
yInJBKWPSGoMuD4wSVZdVUaRLDJZq2ALJvATldsVC2rTlhTl78kUQwEtdpjEeaXS8UVsSJU0ocrL2KBqAvii261TzjMPBnEj
F2rR3o+yd2Tlcv7TWcYYw8POA1XeNYSiiwI9NRo+R15ebA/Xtbx/Qd/KFHzv4Yg1KPCyAaHUa6dS8ZXZonMukuOiErJkKpH/
iFaGnZOoP5kxRBohf9+MDyCLkJ9qxteQH8rvNuNlyBnjG5rxytouFDjMANYZmR2ziq4zX93cDhWN/XAoqP8q93XMrjIy+8Sb
Lgm8ZBeP6fIioVSFaLpUSeRWUZsue5pyVQjTNUT7dlJtTNcjOgvqlhnKRgNLDTRDJcmRpZ6aobjK8YQ2m6He2qwzsJlrXwTK
Yxvrg16oK415FOmqPs9KHGuKi9TooiVTXBey6Su7i4Tr3QwTwIfdMphhLNhyVk2IGUblqSkAj6a2hxbCo2tuysq9pKUyw3QR
P+2ZGQZOlw994DCDtHWO1+5qKZWPOGyo9kRW42Ieg/PBzDzGWp09rTgkRKvQbbzpRp8+obsCM7wDX6Y7DTP8COeouxczPI66
2+GMuMC6TzDDTVydw+P0tLNv94emO0j6z+42zfCk6rnVwZrhc3tHXLpiM7wznUB32mb48edN6eIpge5izfC6n3wtowmdyx5l
mB520GFoLGJ6cMISAxqxmB7C0KZqXGN6oEMbptGP6eGQRhKMkUwPmrS1MiMp00Mr1gLQeMv0AEz7/TIqMyNO67U8EL2ZEc9x
MWiUZ0bcR/tnEA/qAhxhoraD1ZDJjCjqU+w0mq+KPWx6dNrzuN9LSMuzALPmdzfsop5sqInwVhprRf89FqlIFYsUIXtgccyR
Go8+N3beEY2v/a6Bp7FbdZrR3HO430tIZGn1jeOMWUzGmx00g8Yx1Z06++08UtSK6yfFK2jRo5G7rHvf8bUfB7LNb4mnvDZ1
AzluyuJ+6h1ZFjnRHdSEWRwIb242urBYttQozRPx9/BILZ+2Thd9MVtfY+rFme0MDeKs80HAnw08nRqpT29C80vUcqiDqmc+
bxZVK+K4XwLhhPo+8N08UvENsb0s6Ql2y64nrcaZGVxgnvROj3TR51WvAwN2Yo2FN6H5kTWCgtSPwGYusdjdOqhHC2rsPv0N
9fcQSSUO6yl0K5G0IfW6PF11X9TiM8eV9Yr6OjBQI7XdTQnNb/XJRPts1qTfhszI+uT2zmxib3tXjr9FIy2oEKIHbCvspM3u
D2GLRJnQdsK+DfSjkYiSHVCxsqU0F5SF6et6UnGUh/MPuW6ickYwnP42hRSx19NfdsLM066HMzkxg1E/zT227D2kRtHe+jBn
F560xMJaM7isNAVZo7Bxeqw9QUa+gTvbLYvbxmqMF8TfTh8tEafNoZMD5yIAMhf56S/8Dsgupdn3BnICfBsYiGvy9JNrsQfc
ljKQ3GailRz1juKQ8nXgu9mjpbrULuzRphXF2HA0zN3BJYgJKW60948DHTUa1uPIYq/3gKRpdILSFT3rtmzy7EM0nAWdfbvS
h7+dOqos61DePsIL/fo+4GsucaO96xsFhslX1FF2CQmot+oH2HuxbXhe1bth7/YQjFY6/GXge8ijrDMxmAgbto8DqPyfehrX
AlriVNuuXHiJpns1k7bxrWqQ+HTUSl76OQY05x1J6rOKo9LF3ySPDt5WeduqboyuDyMtxLzR3j+PDPAos+WOsg+oygKboot7
lndmDZyTPyqrslfO/QL+aOSdyqnjjsVU/XZu/3lkgG4gul2qPkRsSoG6bmsbFX1fZV6KqlwGfhh9FK35BoFwZceiyNdUzWXi
h6GCkn1s2oI7e3ZpOas+gI7lntU9xeE8/RtEupktfB34EQxSbTBXnb3BlmjX5rLVOPg8MmDLvkczI7eiDziBoXOuW49t67RH
z8YiZqmLasTcnrD/HolUc6VxlXBBbSVa9MuWa/JFs9teUVeU3mZG0Vb0IaCAlh9reyaNZ5ycj63mwhq/jvwIHimzRxG6X7nQ
EVXiNnyfR55STbT1zh9lH9DpjU3E696SGFfoTzg+L/DEEOvnUknl/fXY7hA4KR7+nnwggQbSr85iFyggVpn1bu3eS75W/9Az
Ftig1fxkLinqVpS8gfs88tZrauVW7EICdfSh8CfsmlDesbfGW1CH1MxBKL4//1FkUi+byhS31KHPI0+5puY0TyscNi3hslYj
uGV1J6jH3ob4z0YkymIGxwX5j2CU+lBKTFfkt5GBvFkmsPmj6EXU0h2OsczafltzwQ8eLRZ+Vntuv2Xkh9FKUy7j8GFDfht5
izalrBZ9q3shnj1x89H3KuWlRyc79bZciNOfRlzOLTxObuGc/l12KY8GUvH1Cv028uRgoGLrpeIHrg8Y0vT9yoM8yYh9mWdz
X9uPIx6EolfdfyDFlAkasbh2BX4befKM5MPCpeQH0qjRP+MAjmZyDzEtzIUDamp3mul95EfQTJkNw5j6gvs6MnBnXENdCn/g
/guJTmPDUsb+w+ee7up0v/ngjol1wk7aZeD5xYWEGuDFH3LaPB/fTjftqWDWX5HfRgZyMa0t3up/pCSbL9LH3WLaZReS+y7E
2Q07cvmvPX4Dbluv4DMLbaUT/DezTmmaXZ5y3Wfst5Ena7S4Fi9FQDz65tThy2d1R3kk36uDLMij0/yyA/mfjHhmlrdzHXw7
+5SZ6zbXq0e/jjwp4WRL3CqB4NiU4dtu3RF1GWc2oSPfvV1Jt4n1+128UJBJrv9bHFTNr2s53wJX2S6C/3jPmpXA1YVLNRAc
kqNI/AW5w25POyou0AsKjV7It58HbPXlbxFR6Y7d3Hl9wn0deRLDM85ywqUkSLGRzZvHjnVyaw+nacZdfQ3lysDNZHid5MxP
z4t31T/Lf2kteqOeBpklp91ANolHb+fm7BtyX0q51UJBC3bqutskXgLoeZqiOSPHUaC/MnEz6E03Xur3DdyZqdrNFWd3l205
mnnV+gE6EoHtrThI9ajT7E/ouXJ5hA17E2PSS7Z1Bud0BmTTjZxanOuUxV3qt4HPPNQIR9iu0FMMtd4TxcG+z5cqIdx8s+bo
2Lm+0CV+9iMNfhK72KUa85WYW9j1xV3AfxpAp9Kn/+AKfiepqthZx9w+t8Tv1qsip/KeOh0bOrmd9UJwNBWp2H4Te3XOPc26
Zuyo1xxu/FwLek05qaq2ImHkRlXlyc6NzRnQH62TfpZKVjmnLSN+tFL0zX7AHkpGEaATOxocIDTbsaMmdRmtoSeN7/zQp+jC
awUQzlwa5n4cYAGHvbeokp9dUVLnwm1DZSdc47TjoPk68iTMoxnGpWIK7raZ+DC274/UcSL6LvapQmfG/Qt2ZSt0FibNl765
7Ht/Ya1+eq5FPHzbgKPjxdRLdAJ+HXmAOy62cEHu2G7qRI5ExdFP1s+FphsIgp2vO5sACST1jGqjEKDsTL7wNT89j9jSnzzO
hE1I3PLjP488m/QoceSlkoigblG9fdi0XXZZYbTenH2brWibFw/gsq+2tz66roVaLw1WPcO+g8f56XkKaBV/u0m6jjznMslV
ewPegmUNyrF3nyxc0FwHb1eRu9LbM2667iNq8J8EVh/y26bO/vVzZuhtTTh7c9RRsm65PZT/59w4nD+Ai+mz4VZUpAaXuF/b
gYPQFAf5ZQaOrjpzIYrJ5oPB7c/+wp6tZ93BYkW3unxpuCpKVeJJ50w4Cn7JqjP028iAXhK2DWd1EVlSSFZ1z7FFmVyU7lV9
Wu0b2+g9rPwXeGNLuJO9G7BjuvBYPz1HSZtLS84knq6TlneZVy34fwMe0RElT8cT5YkOUt+oxt2lSZgxmsMvum7JMxic/Qc4
KIPubLAbAklvB5NV4iFnz9abn54jITiGN4pZigvQn3XYlRAG7Ox9mIt0licgLBmm55gPic9rfToULqpeCtvprrErzshHtXX8
79UD9gs8utFWNmY9CY64ok8nqzOJdrhedneFna1mXKdbBkyT+K085PwZt2VGkz9wY+K59sPmzQbrwni74o68gYo77uhjUqe1
Ac/sMLu3YP30POPgLG4dLz6PDOAlJt+mM4kHt2zTGktHpX2zEvxLcZtDNFYsN3FUJZjXfRrU5Rc1T6cPPiuCFHejdiKMvVE7
S2j1rcdZ07tObyOPlju9JTxQe8fa5Adq75WKenCXcaSstSZcWmGnqGZtwy3bqnQyXetzTRi2xX19HmpCA+ARn8ywbyMDdpRt
gr/B/jQgquk1cNkPF5N7HfuMGtRf08nLb+35iDKnrYN+5kLsQz+IXLmdEjqnciM6tubK66Nn1LeRx5LrjepNxe8DPnvmXpjz
GL3vSVfUuF9Drc6HzP0AD6nvTdKMOzfuvQ6CZ5Io9bHk0/dmH3lkc2QxOl6Avi0hVtw+N5eeCH3R8k8jPuF0+tJYGmV7XTvY
vIIQhWSU1/qiPp5hXafOR18xI3M8DvM+y7pKNP1inmQdwf2x4wCiQ+6k1lJR/MJ1EqRnk0BxTmi2gSLTSnf0CcVsCvjXqRPz
kL0i9j/Jau5snNTQjS2glViEZ2KTRFT1ACdG/syTeJF6jYwiNpFkNtyUobErCL8+kc1VEg5N5QsLdvVseFZDSFwSCBpkb5DI
MIs1Iwtc9q0gi5DWh6MhbQwG/ofVjmIFzIkS4GaqtpjEFXlstbNtUG+KqQClIL9IKUEoxwwPN37ihDV2EGRBg97L0aGAEY4T
tGsh8m1R4gRUEnmWtNeoGG8WOi2oFhn7L2ITEMmUkjiWzDrcnbMYSGqIk4lcdveOVa9yRuM40oW8TDobXcQiH6lsSoeSYLHq
eJEdfhDVk7mWYJXku4a0fHnCfzoWsK2w3bGkukiMiBq3KLPVO7+KRCrZJbI9azjj4YtXdINETgryIi25oeDhFd5syrrLaIxG
gqdIPzZtqwm9Sl7ms0osFQu79zWWGTX6T6cJIdkbly3anU7mHTtjXIJI+NK5rJU530mmh9xD1LaPFQo/Zke2MqjhBFl23iVy
YFtEszvMsgRgaIAh85WtNiFt8qigDaLs0XPT9nYyT5m1IGVBiGZqN1L8jcx8wyVSYXs6sfcFXRYFRVNJoKiVACranRU5b2Ig
CupBOTJfJbhGwqD+o7DlOzJpgdTXIuuACfq4eFYaYSuZMR2STtmJ0CG3tsHq1Gj7uzVwAwWpOOtEJYvYOgVwBpUXQXqjjaj3
mOXFStCGnKJD7NopKgZlV7ooWltCWOLdSZjFyi+yciVcrFAqEpkstF8E7NA7SVmZMpUF9YXIYsR0iTXJldrJyY9sUqD/9J7N
FQ3jsy4pWcZIp29KWgWJEFUJZOeWyRcVt4XeX7ghRZkap98iSizyFMOIkx9t6yoTgG0xGgtqD2D0RsL5S0BlLtIn+09mDKmu
4PfN+ABSRPmpZnyNmix8txkvo2ucZ0Xjlcknq4Zoer/GjpIa28mqeeKqsiSh7aUJO6t3zKXa5j7NRqedglNRmC4bTq8KzHQJ
autJitV0OdNyqvBN1wayplVFTNcZPqIemaFYVChqmxnqR4o8ddIMJSV7E4pruh4raXBoOL69a4MZ+nFVi2cV6ZrQ9WW42tjt
UReg6SuSCtrXqekrVwmpup5NX+F0JbrsTbcD1CraBqOmQlulIoOPhoSMWZgW0y0NQdP6mGGOWD+ANsoMo9WLKHR7pgRXWgAz
bMLVFDw2szuYbk9Nt7BK+le7a4YpVruoFtoMo60FIWjKTbftfKXH6qu20BabYZ2vRvnxLKqG3ekYdUJ0E90zme6r1FqoBzPd
p3WuPj2dGc5POarqE81wk/oOdJ5muFOCoY813ed2LN0bk5aprs4M53f1ecPvazfuHhEYjRC0p62GDaYHEtShHl6YHnCQGtvD
ENMDE3xaj1ZMD19oIDWmMT3IYd0BBj5G4yBt6s7YyPRgid5UIyjTQypGARpnmRF5cUY0HjMjQgPiHreZEcmp8RlBnsYsGuWY
Efh8CndGa9Mmk9I32iuRy4rusBHimmXYQKVvI7tk6iQqWp5eHldI/wslVfbyaP0Y3q35IC79mIG39mAoZUoLf89oWmRyxYZZ
oGU3WjQs3VNjdi9l73/qbFpRlK93+dTzuIFAzGDQk68N2ncNPOVEE777zQl/UwjE1I/D+DYTpLTev8r53c6IU2z2ITWF/7G3
qdhOlOzwJ+pPA7hhdjOh5U+eD8xNsNmpC+B7fRYLEyfXhEpU8lNq5oY5+xL83yakol5RqKqScWHVWuaR6QHSghlFbMN8Ivtn
A0/N7wLz8qZFv7cJniVwDpK5d421rFS9F4KzS3+bkVoLJ5tHJgvsCp89Lldn+nFJvKDG3V8/kY1/MjBgS0Blw5QW/TZlQD2H
C89c7B4rde2wS3SaP5d20vX3EFIz6IKK2s9Ec9SRKPlZpAu47xh4OpGg/9eUFj2drAX2roibiuOS6MbDlbABCc7xAvs7KKnw
UFPv3hc1Un/eRLCJWv1dA09rIYds5bcN4HuGJl4fBnxNokT01vKTAjejDpaH8ifob2elioO2N1ZqRZJZukD7voGBGSFcuNSO
wLahjkLBswGvrEMSjv7N0Kb2A2ipLvQciw026I7+yZmYOLcSuLl0I5rfBgbsilYFt/IRnu2P3UE0D9H7wXWYUEvM6vzfp6WC
s/R2552bUyONVUW3cq4lxi0vQ3OaDsC2N841SGul5kv9CLHgkbdteXPWAUl9w4RPfU4LKjAZ/7dIqTjl9TfuKcrwxKfAwjTX
WD7lwrq+DgzM2ljtLB+BXRvZK3mzZKX1GigbZtmx9Hz3A/R3cVJtcCFdmKeIslK74UZru3C5c7oODNxoGdIu9SM8ywNBqGux
AdnsdnaHX3vaFvb6eMh66fsZqUytrv02uS0dHC12hPU2GzmVKRFqAn0bGKAzyuzcykfYkFgsd+PYi5+z8cn3nBv5uubeVP4F
9I8gpJIW3Jl6KyG7ut7dYkN9G+jxqGyjwZa+UOxROT52mt6EWmYjvl1XlmXN9f5FdNRcSH2/sNDxJ7d0EeslBnf31IGQe5+O
o65ATCwFvIG2ShVQSYdpgxlR1vCLuKgS8mVd0pvaS+xawy1N5DoyIDfsPV6SzlTT3yJhcpsK2YO7+PYTmjBXMoTcQVBtJfGk
7pyL7+Gh2mxTv1ncUEtcXvyVWn8beW7YgmNrz41aL2rPJpHbbDSRf321e0btsej8DTUOdEZ7uBn2t7NQmZqSR4XYg3mMq8sr
8NvIUyLFVy0icfDrLQrTvOSdAV3rR/Y+cUuPV7R9u/FyK3rz3Qmq38xE1T4n6AFwge6YZ3eDfh15aqWgx4NC36TeWiN5Z4eO
fks0XTt25CgoBfHAjt5ZX0RHRVJuTresx+vIkzKRZSt6VhZoIWgqRV7ZWrL8emPAVdXR/yMe7VyBOUt883ZC/MFMVDHf4CPc
QN9GnrQgMbTXugJ6hO6O2ciyHUtPFt+M2zM57MLAvQ78KB6q6AVX6pncex0Z5TN8Qd3Us7JAi80yjClL3kCr3AUPSuKMGjXL
4wX0dzz/bgaqa8jFv4K+jTyFUkgGOIsK4HamMSl9Q51YJ3fo+JwOUplFdKHe3kd+FAEV93ZXJb+OPBWBcK90VhWQbT7ubf2I
TMtLJvfB9UTO2ZwFnp7daLfIu3VXYipKtKVr/9PvYaBia5zDFfht5CkLhD51Z12BVpsv9g1OX+ItbiF7IucCvOCOJV5wixX0
NwqmBGpek6r+Fv8UU+TbFfdtZJSRQOkzXd1baQEww1HXdGOZN3SmiSNl81X05mus/krJ9Za9cK/QbyPfyz712cWZZzm3qr2M
DImjEGq41FTAdpFNQDfgDUVzOwsxzBUyceEben7+nPzpU/pAPfXouDZabv3v1FOxjyyUcQF+GxkiRyMaO50fvnVRPG83DpK5
80yWNavAcSc5cnRX3Fnic3OhnX4cEMz2ISAttMwr8dQ3Vsa94b6NDNwxt3KrKmCRZGgv5HqnrQnCBjywy/mj6fOtofedpHJw
caENO/H048BH6qnMVK5vI/I6c0UvIwN5QWdhLSWxiVzCUcsKX20z7B7ud3AT5mXeUHYvntiTQ+nxC+dWfGlrO8f0zwYc6oKV
0Xdp5vSFUF7uVV0oFufIUw8K9+eXmgoSSLLT38kyj60+3KQJemQfxhHPLdgb7nI6C2EF71Lfn2wczE8DOBnwbrRLnVl9sZYp
hXkmWVxGnipBbOJ9FlawmQcKB8W+tdRvOBcj3sDWerh4E5HDO2bpxKfP+TsnxfYWNTvyDwNoUNiLla7IW3NTeZi60A3Okacs
VMM5zqWwgu2Fw0+euRhGtv/dmLeyUX97q61ib72T98Yx/Tgg+yYfdvIpN+UJzWoPCibXgr9hv44M7NYXHy6FFUCKs23aw8zU
2/BwlMJcdpoFZJV6P4k91+geNt6c/Zx5X3aSTz8OgDRf7MnBdJ4pUisz5fPIgA4ua7vUVQBEz0pJB/anQ5Vf13uxuCqKG/Rg
YwpTZ+SXho24+kY+lSWYw4V8ivAunhxMmRBf/HOIOmU7X0cefc+x3QpKwKCUcCPZi9srD1th1veI2qZ+592CbewXFvZUkAC3
ycP+zRxFFK45yZYfnydkeL1ObIJ+G5nVvV0qSrDvVL2R7JFVVB8u4gQ9oBFuPJC35O3TS3NGjsKn7mwiKk49p9F+bqEocvPj
Dh6yB4XfX0R+G3mMu8Qt7lJXARwO9je/MOwLT2L8KnGxStkdpNsWQ+xVPt2m6y2hpObBPf30XEKDUOpJwXRgZrYbY+c68uB2
UTNSTl0PgfefB3Bbk3/p9dMaT6C4uY172rC5e/quzZwWtH6pg902c3lstLc+oq54p33mNuSgG/obfeU68lR5zEWJgBvPGlXY
WY/6qCsAgZfBrZ9wI1H04Nw2AVHLS7mdaOeoS3XyTtGM3p28UzFt6Hly0C+dTF5tG0Xl88hALfsM3antqCsKzUxbuBd1aJrP
scGu7P4S4sa4hdpmN/h4k7hBcs5vU82XlB1sT1vbusmiQ/HJv/SY1vYY7plkcxt5ItcUmrtUUkBzjqjdsY+CAk4TXza+rdaZ
P2DH+BLQJqpSEuvlR1A35xKxvtTRVBM9S1o86Zcee+yXZDmjvo0827RCS3+gRk8clpnfGfVWdBlS2kinshUsmrG0kU6TBx9h
J53isXMv9/K1ECVPxLR3Mlou6dpsk41FLqK+jTyg0VjpVkGBLW3qrZAA6jtpfYwdN9JgT64t1mQw8UDte4EIt2h4RNGeYc+W
NrMoROfs0Vg1os32OGOaYd9GBuxQWBMpnsJ2wWlpoHiUzEBBSH+gzmg+OTXCfqOZ8vi2tDzNbzfR95rV+vwy06bNjC8vGy9N
6RnFx5druLAlLyNPZWaLripn8QRvvVXd31FnEDpGF9VlYTP97mCcootv3BmnYuZiL+k4ky9loxR7NLaiRk+ypyP4jFp0371c
+YUzeBl5jhorm5OeqEUDc7iVD7BI9zB+pxeDBhLrhWcr3w0Wwso4zcik7z5tLqcElkg3k0sludILiW+YkdT6chBnzAVNzkYq
0wKZFEp3KRzg0S83XgoHoPJlfBj0br4MZ5fBg2SLzljtaRH8rupm9Zps1m6QPtzwZsvWpYXBq+dV+KTeoB+NbLZVvc+Rgboi
6pm33q8tKLxnOgsHgDUSx6qeYWdUawGVaYWd0TysO7Q5jbPa0dLHzPeMNdqxqpd9S2Jlf3vgRrJwv+9Oq4LngJJsdYHdCadI
Do+oHjwofqhLEAxqJaAykbaWaxEhWmKVZjb6Qq9b3sfgKrtG7SMWeIFHHopj7z70u4OzF+BBOUzg/2Atg+1MCgo8FTSN9ZdI
Aqmhsc6fKHVFYR08kycwxxKhWdQMYSPEQoKRIckErdpIA/GNTV2iTJ7oR+0Xrdair4820vQZyZ9G4ssQEklyBfmYFZk//Qdl
Y2YUvfEx9e6ytUFlxXshBVq5KR4VjxAGIY9Z+R7o5EaacMSBUfP6VrLLBi0kZpS0aLGTMXFQ27vTiqgLEtrQmcgXN7BkHCPr
v/pOaK1e0I3bKh8sI+iuOSv1S7x7wt4KyUlW2UPoc4jyZJBwrEnJeNYhxEDbPRSUIIcIZs6blIMsbXrHUFxB01bWp+mcNKQZ
NdZa5bWlV05VwhmFL9qijlVrsBmV9SSrn+yZhCQ37Cv5rwJBgqAPnfeDXFLvyJ+yykKKbF6dQQRC6+mq5DotI2N5r1yUV4um
cRlp6ZhrtosUe9GYqYL+c047wKHiisDWDnAQITrO4P7Rkj3GWl485+k/KAm0NQ/qhBLe0FGs8grQads58RkWN5gkglXtjhsS
KwPidDopl0jkCpQSKtnqtU8jgnwEyPLJjgu0iSbSHYoIKiGgVboR0ynfrg0+ZdppTYLHiQlhoEMK9nSIbbQhY0Ks6Y0oA4h8
2hm34r5YphH9vNg7M4LOlg1K1zbtJwy9R9ZNU7KuhFsJgTT6EcXIZqVZ7Bb2Y/1fnR1cghVUKVVVlKgOtVI8CFZFO/WiiKDs
iNBxT1mzBXX42UgZVa74fsWzRjgqB/QGtqBf8UgqYwtFMlSUeWYlDPltbdqYkeCOdrgFSdZK3EMiU39Oqhd/14w/1qaK+EQz
voLS4Pea8SLanJA1uMbrquzBnxyQOEuAaQZs5RaOGSHjsjNKw8sojSICkYvp/yrXdsy8cm27UIwKiVR5FZzpkqQwVLymy1v5
nVQC07WCpERVFdN1h72nqU9G1YsKC4Uzqn5qhaCRZqio1hqA3pqhyMpXg3aboe6DbS4KqytCO3Cj13ZfMzo7YzWpJlC1zFC2
Dzr2rFvOzljSRpc4+/zqsjfdDmivS7UOptsLrTdAI2K6VVHSPCyN6ZZHyYvDJtH6qXEww1x8tBKP9eutWrtlNN1W6opXC2q6
TWVjXzW0pltecoDVHJtun7lW1WibbsXVyNC0m27rtdEoi6GrN1Aow09Q7dQSm2GbP5jkxx91IN1Xme69WIyi+zTTvRxNU/d9
ZrhDdgFVJ2m619R3Gv6UHH11c2Y4vg/+7vHc/Z26Vzfdz9Plde9vejzAZz1KMD1uUOKuRhOmxxdKUGbQYXoUol/RULwHUQpU
TuMW0+OYUekBNf16tKO6whDI9JiIGqeBkhmhE+nGGlCZEWL15q09+qJj1pDEjCDlHpsMGigbI7u3y9vDTBOBafHWJfcex/C1
34nUiceRkMwwmggMouSdA8rsqaDpTbDa8dlJV1bdvHE6f8zAc6ZmsfN+2rw9rDQXWYpzhVwALvW62+/OrYqoc34SNhfIt/aj
EQLS99kwy0LvmXJKgXkQ/JCB99y4Mo2grmJGe2PsS9eUp4Kk0zSOiSbQUTv3XEHfGpAm3H0pF45FCB7UqPDTZl7EwPBjBp6O
KWj39KZjP2d/Yj/rwXCuKJhuh3K/aVDoChkP4is+JtleSvxkPt9ooLGm0Y5VCUEPZVncbpzZMf/TwNMwJTqSnNsq6sKcFbvT
fX3V3fjaDwuHo/YhTc2YrwOfOaBIjfBvp9mJ7ptc8HPTvr8aaLhx+v+tnVmW5DqORDfkH5yHxdT+t9F2QQ0URc9Kz+p3+qM6
lKEQSBAEQZjZA2Ax2SyHjekNZu+0v9c3xlmRcZRBF/du3AqejcgnlOtXBKgWmpFevmyG7CDkHdDzpwcX/2rmTnLqwL6hMba9
LSBn07Lth3tPGLyitXtLIz2M/nv8p+ZZaeMBcX5Aeo0C/b63nUz75cFFLq09dDTcr2h2LXWjnX42OFmyPgX1q2XV1RQGyfA/
4z+1mtuhGGDIv3uelcdq3cf8Mu2nB5dURGlHP+6KZvcmCRM2Nmt6Yn0Z3cvRyJJWWPcP+E94C3I5gvrDbP3jvPXinx5cKhG1
H6puYSWoIF/jWuDZ1VR0lojlrBPOdsfUb42v2e6fEKAFiZoNApSMcAY3TqjeXx5cGhHGGPRG8Tsy9PySEC85FdM8e95+gjSJ
F8D5XwGgg/z+jfTl1Fh2gN6fHpwzrXQ45w2AX0dhZyQhz1YeumlG2+lisjbqQwNmkWjVL+RxRfYajB0CtCOHWo+7goeqsI6s
KW50wn97cNotvxwN5wuE3zUt4f4SEC8VNt57M7vMTufetJq9ffAdAZpcygc9pZvQf4qHxgyXX0BmOk7bTTuS//jgtFoxfHSb
rxB+YyhmWT87G0D1pnrWx2doDZcPl3blbHYd3Zgvq/dQT+6//c7u3kyb7WW3aZq7Hcx59+AkbGC7zjsYf6JF5EYOnWY32xLC
Jy6AoszUhbci7/7BFxDo6IFC6+Ntt/JaKhEb8356cMw3PFPW8FNXJbftzyvtme3ex+uZO1PiuNqL40zFI/v26NC/x4HqRxDQ
bwDcPz04Te6KOOGtnE77eTEkydNkB8zoJBudbC4t+LFfL+jQghTD/wgC7T346HaW/fTgvPcKHYJRv4J6ARBaO9EyFhVEvpv2
8MvmCHHuBhGLuri/AHP/CgHtgxltys3PDyrWcBJf3eXbB6fVxVkb9Yrr5QhjGIbnVV/lDtASkbSsaWb0Kp9MAMj9g1/Bn8DS
etsZTfv0rqV+++A0Wi+DynO1WXuZUUYvNu9/TJd52uJdlf4fKeFq8t+DPjnsgKHbWfbTg9NkWWFdA08gc4Uiz90ELLfJ0duG
ld3q20cT/dptm/px673ose4ffEF9Up7LrbiNcb89OMHsLkIh/5KLr5lGeWscfNr95eetdn+cO5YO62aEmxswKBIG7dYlnOCB
G9TnK7uczPvpwXWHLycsLzg7HA4xTvnJtVb2P4dU8IS5P1tOGwSTG9Tn9udfUJ+2JSbi4wsS8tuDc7K1iAxptyDZ6ci0tvkn
rrlW5TqNcLwY3aPRvR+N0vNcm+TYhfuarN4++IL5tOpKjTswyG8PTrMhwkgbGHtVPsVF7Wr3/sdy8XIcPVYhp5Sjv3BfD8Hh
fOuQzVZvAJ+Q3jjv706yybifHtx8JOmQefBLYSwYBm9B+CqfdgOc/TK7+luZ6KHoU0JPtwDjDP2tUJ6smE8rZ/SzxT/PrfSN
26G4AYL89uBiJaFu8saytwwo607argAJ1+Mb9NzgnwmXoz9NL0cpfMV8fn8C4YvRpi2may+MN0HgbWEpsaY7/ewEq+8PLnaS
4EufaBGvw3mjkhhXiHNFYuN09rthuXVu3gYZ38P0Jmdw+ZRseWq/WEK0oj4P5s0+ihfLpHdYkTeW15onerjJ8t2Di6EEnucN
pp1arbVvPzHOaLyFMevPTE3RMIWtAC3QnLADeGqdx3J2Dv/Vk67zdrvVmW7buTaraQOP2T44bXfwAb9x7UrMGZOwmr7/cUfv
xJ/90g/D8ynS9bb825Oo+OOuGDARiyW53KWxORmeqTvfSXj+44NL8CKXo5L2dHduC/JLQ7xxSd+Ok8r0F3S0Cf2CwD35Sv3l
7DP8L8IwecG9Hrq7JRw9tk+7C9ReG+zPbw8uipIcjoJxXBiWSnRvCfHmexwas4vl3HZPasv37RMZT7shcA8ZZiqnO8xnir2f
7YaT5c9j9PTHf3pwCbvUPmR0Vk7baJXvxfDaugl+WWifV1k8Ck4PT29tbE8bvCcUgGWjQpoyIgFxhTxybRDv89gdwjoZWt7I
2WwfXNJF3dXwxrR3hTzjl3vCm2VxG7qLz8Ho3lg8XjBXbXTlRELldbJj2eqM5tBLeEM97QifLimu2246NKwL9w0J2j45aQwc
XSsD270y5VHaWpHdzXp4DnaDaXB9pqEsvQy37pML+fYQWjfizb6Z8O2DHoPRPh1MuDOMl4aKsEMFbZ/cMl3Rah2r3UimtTes
OyvJNfbII6b3m2Yut9PRp96PGMJN3jN1JLtwJq3xgQADyJMGxm3G9hWUDuJl9jzfyJxvQUHbJxcdT7Bm+ReWn7zGhw2i++vP
W7SulMXu1J2/kW+T3UZ8cymPTurDpYWXzmZ1wXBN7m02JOx1hwraPrncPOWc3ih+auxpI5ee4eWIN4nHNdscXo5L79nNgUZ8
XvhOjQbl+KNj/jHZSvLiS0yztBqPXQ+vnK1OHhbtDSxo++S0OqbmN/D9XtOoGy9YZh0q2mhNavkRzcPRF7sAPLUj5b4BeJJ4
BvdJK8rR0StTTnTE5OPVSDk3ZmckFHawoO2T0+wCxf8Guw+n/4FlfthdXIFK6Y7n53SHgOYomkZPu+uB2l2wQi4Bc3yhO2V1
ifnEgN3X+trz8nHCWsxmTaQdLGj75CJfqt5vYPtdET7NTO5XbmJq88bR4R7BHIY/v0G7OuhhL2T39PNmOJu82p2CO2CcccJT
gL8960bxubZTRBTnTNqfIHua2bfAICQqjvrDQmdcgRMNzP7D8oKMxJjv5/JGVj0PANA03VBSpg26U6fwmk7EyWQ2+hIjgZsh
f6WPbjf3Nlvef/JQLGbLcULfYoNyhstuA9h3jqbF6axybdGcGMZ0P/fu5O2qdNWR7XDClDe8EzB9fcE7gTYfNYmH1S0gYTka
PBYnr+2UDl2s3j25nLxkn99gfeiV7L53sbpEbxxR8dq/+o1VNjzjYrSHtuFAvvm5yU9HkhM9N3XBRWi/Ql+NZv8fAW0xmsbv
8sT/fH1wRfFBzfOeaRC1+Y3aVo5txF9xxLl5pqsbNB0LtpOL4/rCdkKz8MZ29miXQpfk4OXejVLt4PBeJppLtR0aCurb7r4Y
HWrYgvR1dKnGjblYXbSGfL38e5ppBd9ysTXMVpdDOHoJ1hRrj4rbjANtR3Vg3N+dZldtEjeP9yNRqdz/TCnMTTeULACWeUCu
/KxT7PRv/LJB8dtbBb6UXIx269zUTrNzdSMzXc2uiCQv0E4ov/ob2hlyi+0ENU/+XVmENqOL0fLierDDLkbr5OwOB19tBsK5
A+hT3fHtLf9eMK1eDv5Y1DDnxLQiO30tgxX36eAmePSU1NQx1+X8QnYWeWPslzjDw70DPJY2m4vJuyfX8aOP/tmXzbG36N4w
9QKqfgCUF5tjZDLeJvc2TpYPk5XJuQu4PO3UjWunF8QR5gSY5uLb6lhC73Pycnt3g0SjbY12Fhd3vl2SPViMLnbFfW/g/U7b
60Y9FdhESIuGqDagdrn2zE6Cx8fzgvQyuYQSj9ZJv/i2yfyN6XyYnJDIeLCNcKt/4jr1dvtnBvr6WD216RSBSnVBeqWicWrC
nFrfXIFUJU4lDzlDGp5TgR/8/l/Z3VgmpMGaMt6MtB0Ve6VcJTZau7480AbHT6E6KfP/A4DOpJFD9gbc0pSZqJ1TjC5eZ+UU
yS18Zxattw+NNK4fO9Ab2NtRf2ErKyBRlGz0+T8/4FD0LkH/VEcrj+P3OjUn7aVQC3KqXH/PZO+UFmTAN8gSU/l0+mjFlI4u
YbANO5siF9rw5DQd3bzEVggbpAv246Ecahkj4gHyF6B7MVtrUaHqx5UcStbR+Ya2mP+Y/Hko8k2lMrbl715rPj5bl97WRXA4
VpA5/uN8Vo9huUa6PEe6PkfaP0Y6ow1the7lnQaJmuys8WGnzn/uYWdzDztT5BLtYWciSTAnnmaCz5tnorrXTIDWK2X3qmvM
Iv9XfDUActMOHFDs0+6D9CYaVTBG11SwvLGBVf6ajjW9zJYDiDNoKU23yp1R3avjA5POYOTSjICtOmdVErhHMl8b+KoGJWwr
pHTrBBtW+PpUaJ778angg+T+fnxq12FcPw71/lSECgOMOcsk+elTtRYbilv3p0bigcHK7VM75srx7k+tHe2+9p6j0o/IMwKP
XkGc+Ji85cccIyijrFagYhMafB+eTgJkJ6wUFYymQ/9GQaq2IcurgYDXA0EgU1/JIIQCHDr1k7WrRMARA3CKkmI0LXN9e1Ow
SBBTJ6VEBb0u7mYDop8uZHha08B/KfXxvF0ZENxUdIFELQrF6WinFDSte7frTe3SKMQ3PwIVN2OZuwe93Npgg4P9AU7eGrtl
YQiGajXQSKGliMil5sdEBfi7Gs6hpdjh3itMYTta1hUR2O2KiYxbA7Ez3Uyuq7RTcOEKdI528c0rB7a0kgLLwtqNmJJP7TBz
UdH0+L2Wnw7vAXyRLe5ENVwTCiDkGUZb7oeApUITayuTIemVzYRATUl4RB3E6RrY29Ro7lpfYmsvgU7Ud1XwfNmQLShLaKI8
oqOaUM0ufdDokXgTsUDNURlbNj3VPECGrLNGIRSoXwUfp5ODtgGEXmGKsrXN3FJCAEMBFZVO2pv3WagHIsjRl8qWMyXT6EjX
tckCPpWvVoJCjTkZX00OrgKzDRDdHtALeUTS6c+H7k2oASlbnWerOZMDgqncUn+xoQ2weQkfwrJANBKZywAOlbttDarWm/68
4TKbyb7Ij+Unkb4rZ6GCCbS+BVgQAD85pEv1DZm4y4iH4gzZVTPTFOmpC/Al7t53gnADerWZziVt6VQlSjP+blPBwHMznMHm
ubahyLe0yBRs3Ms3TzfiIkV/BMSzuVElI2gFIRl5kzfQqlaE8iECmsaeEEfoybYRTT41KBZ0cJNze/RMwbpqBbJUFS+VPkVa
8/lLATpHUBDa7ZOzXBjinK17IQ+REQZAnhHdT00rJyFruNUP0exTCHVc1gBKVcBi5FLZe4ZmIaA+mmgvjTq9NXjUNcdGOJ6b
viwhV5Hoz5FnQ96XjZn3PTHxEWjLFGiVcjG8H1tm+hMEKNZgsM8NljzpU/VXP3hziSjXV+IDCYcsZoRMkZibILY+tHBRLjRa
pc3P5qRQk8f9cAWvHi2TRCzQxJBitbIVDKl/8488mZVcJLpRTSUgA2z38xM/P9GgKiuQJbZGbHj0SD9gs1CsoSzSNfrB0O70
KAemExpzQwzIV5AypmxUSf4V3ap22A4Krpagr8zGqKAQjQS0xhLtakSRChj+UMkaAneoyDBrdIwNt9JC69lQI4jfsnun4Zxb
o8FQbp709dGiBprQspV2YW3T/Lgjdgw9EzLXQLFT4LgF5nza48mtuwGqG2AIFr8J2fLSCIEUCr09jWitH1WyDCVQdsH8eo1F
AAdy2UFTnYu1XGhAtRoKBU3NglINUtEI3T6JCE2AVDMyeo0dBa+BXKcwUDQUZRw8vOUfHlnvEeIUrBvHHbL+ajnG5kW2f3yf
hPCYBPaoaRI0jNn292kSUBo3henJW0yD/PYW9/QWa02evEVJU2i7l54ze01CrM9J6MskyPfhB3ocQ4w15+EfKT/8gxb62T96
nf1DsRUXeb3Tvu0xI3WZkf6aETDW64wYuP7pIO3PDgKL++Yt44uI4DpraAPxfJBygsJFP38ArKhG0FNAVRBwNgs6gxhPB7s0
DrOuL5+O0UtwSifuubrNAQj/zL+xgrXy6IiIiVIjW12aU9S7E8XA5suyLIyAxVIVZwSvHdYqk6wONRPFOoB6GqeU5aNoTOCH
5SPqIEyZfrNCBpcC1hvlh3EHmPWUQx263cN6fZdisKdb6rRerkHHIH39qw8+rNcRxFLgy3p9wGk9B5JE/L2tr9CMVBhyH76T
3W08WgsAhg7jucVQzuJO4znFltt4JbTdmJ1esx8eG1qzDa1fhQuoIT5D+PtjcY0rwf8cFDMhQ03dGVnAVx+YvbXZe0NfclXs
GZZIO3aFXIRsjlqHcgpDFX10aEKuuw+OH9iI9dc0A1Bj8K2ojhvp+R8fPrbBUmmGcmEcbeVi1hqlTF1pB3s54sEsPLb+8x8r
0fnv/xjxRjhUSjW0of0eZFCg5aOVP+L236DedP8b/zHS/Qi1ytgpFb8qBO5MIlc4/Ll2RAGTM68kvdptETGn06pTa4PrsFg8
i8YEBfN0IEhZjwol/x5hMoG3J5KMNKRejdi/UtaGrDG7EQ5er7MDjFIeRVgdylw05iUdB8gnbTg+Cur6uogSt06xliZmLNK/
zyRi02aGhnqySMUrM6tL6ZeJJCj5oSDm8IfzAMOBorEgSt+9xdiPKJ4xx7QPD4luYxVRbLAmqsDySahROhBiEKNQN9ARSyFF
UzbYtNCL1Pd3mAQ/gKq8HbC6Udk3oqnppUYOJXADQLqieLx73WBLgcEGPXT4bZnIxhEgINnDJJDdJe1gBIk0ZA/ZIbTO2Ti9
kYPBE07pQXNpnJIRoGOGAClbA7vnVFxRoy3VNCA2bzGC
r39yBsZhcYaxw/zRQ9vioYBKNm85Xeqc/+4f82+Xl9P8y5XcEB97
/BcPLzodE3TO5JjUSW/H1CdPjlm5iogtvV85Zu+f3MGt7gBilij6g4e2uHuHkQLN7pD/qzu4lzsMVriHY+Y/Omasu3cc+UoB
cazTCvxTyqhQzuyDYV3pm06YAVGzal6VuQBWJqgBt/LGGmLKMY9yh6DzViA3i8CC8EPtn9xWGF+CMkDTa2AeG2Oq5FWTZK48
h4ZgaYFGTwOKSiP0QJz0MtXcZLh+DbQWBdxJQJrRdK5w7CjQW9F6EyOKUXdTtqcn0CicuRxBDBEOIiQ/lC8ZHsv2p47F7HD9
vTAt5tgQshnquDmGUKvSm+oOQ0hBjPQhXUPI8FbbUJchzMYJdQ9h5ArkHsJmfI3jhB29rYFpCAuFGkjMnkvBDgpjCL2lXqEd
Q+jtIN+PISTAt2sIk06RVDPfTlzOIcRgb7yPNoTNlJpYnTaEyrpDuYcQDuHU7OS9OKJ/JCr0p9mYWqqi7cTSrWwpSxmpSv0Y
0ZS2J8vvjtYjvsLI1ZSu/GfQGCpOIndOfz5VL3haNLGJ9R6MPRhmcnDnStYz644yvU4zHw5B2WTXFUaDkgblO4UMBVKA2uBU
RQCquaS38RQCHQeC2G4kKFgm+7uZ0l/kTk4rBiEO6kgUcQr9Z2ShwMN+/oX50kjHdE5MdKl0akCaKLin5AmdDTfrf5IUktB+
6C9L444xw1SbOdx8/h9e4RlDjZPR/gWuvOTQdhc3WMnQseEYoxTXM3GK4tXZQXP7mzap52+m+zfz/ZsVPj8FiMREjhsuryTF
QaZVrG5KfVgriHImwnRI0SqO6YsbvGSjpJRosTcGPL3I+BRdo8xFjfJDZuqs3qORKWhXR6tuJQqXeA3FGjve7d5lkZ5lxTLl
YobSbjMybUDACo1asFCbGf1AieOSQb9PC38Dou6vhYyMA4dOOyUECBFh+Q/WiQFkUYEjWYwem23igh6GcYAs7v2WUX/gnoKQ
R2ejdZpxi8DtMdQCDX/W4Y6PqpaRFGT8uL3y1h/fjXIQPwikGnTOwI7htZBMuhVJNfJGaGU4ADtjtItUuHYvszyCikAg8nLw
AGOn40Zm9dLlyq1SouZADl8tN01t4Kblk3mwfPZgF2PcpigUF45poXMQSVYLSajQ6g9n84G8e4closhT0y2umJyt/coVWK8c
3IwfgoSCA55F6srEVUP6cKOibDaPOxZlJg2NDe4YaJtW2InsMZyfKYSzrUKhyDRUiuHvtxxsfRl6JoTaqvUr2eWcQzgOzj7o
BO2Chiq8bfOVjK9wWuROMVuMYLThhTQeikDVFlgdw2JtZwFDcpUPFc6gu7eMxOXXxUFIXRaHHxS382pt62rNj9Vaxie9XnKu
sGM5WFv+tRwaLE7zcqCY7nxo6yVjORbVsU7tSHivUwboXqd0vU7rVL5IhPLvV9qnTauj/93qiHTzLKtjcKM+lmt9Ltf0WK7M
7e4ddoD4++VR7Eg0Lw+93PL0eZXGP6zSQjV584pRk/q+OvK6OiB4X1dHZI091mn78zotfvcOm6ffVkd+r46Rjv/1OkXWffOO
EXroK5DXKyHlkt/2ZX0dlSv5jV3OFfRluX4gzQSFwz13+LKdsTyckh/lu8AHWR7KWUapFxpEDj+Z3MbKmfCQ6n1gP2F9asvW
YayzhCsPhS15fB7K1zKst4BLcS3LpQ+wtc6YVNMolae2L3tIoy7JyAbk6aLJMZEIgbXXKSgQRJIJGJD+cL/uuN5O+w0AXjJl
mWS01W69LaRQYoPOKZhcdQzeLq1Rj7D8OLXu91GcNg4oYaMp0HPcM9k2fY+V5NB5DxDNN3j84YzKFOWcL3kfiW16Tc8I9RSb
XnJh68H0dvLVV3f8/ZjeAi9ttFLMJoje09tMLOKc3m6SqWN6M4rtNU3TS4VNdoblGO5HU49NL/EtGEmrTS/EjsqTx/QqSsvV
r+mVu6KqGPZxy6Y3gJzTgSEc08u9pAm92fRSknPX9JKn6/Re3pEjTNNr21Q+ppc0XMnqOb2BOu81vRp7TsWv6TUS4zG91nTk
4LAe05s46tH/PKY3GU3gMb0KuujkbqbXW5fY/wHaP9Hk
"""


if __name__ == "__main__":
    main()
