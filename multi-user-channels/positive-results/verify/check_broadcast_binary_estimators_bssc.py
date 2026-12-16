#!/usr/bin/env python3
"""Independent cross-check of binary-input broadcast constants (estimators, thresholds, half-BSSC).

Run:  python3 -B -I -O check_broadcast_binary_estimators_bssc.py
Standard library only (decimal, fractions, math). No file or network I/O.

Scope and honesty label
-----------------------
* The two capacity-ratio thresholds (k for "M1 = C = UV", c_* for "sum = stronger
  unicast") are recomputed from closed forms derived here, independently of the
  primary interval-arithmetic readers.  The computation is 60-digit decimal
  arithmetic with golden-section search: a high-precision NUMERICAL confirmation,
  not an interval proof.  Rigorous enclosures remain those of the primary readers.
* The half-BSSC one-letter Marton value is recomputed from the symmetric-cloud
  formula M1 = y(1/2) + max_p d(p)/2 (its optimality is the classical binary-input
  satellite evaluation; this script checks the value, not that optimality).
* Rational bookkeeping (estimator radius, half-BSSC upper constant, region-estimator radius) is
  checked exactly with fractions.
"""
import math
from decimal import Decimal as Dm, getcontext
from fractions import Fraction as Fr

getcontext().prec = 60
ONE, TWO = Dm(1), Dm(2)
E = ONE.exp()
FAILS = []


def check(name, cond, detail=""):
    print(("PASS  " if cond else "FAIL  ") + name + (("  ::  " + detail) if detail else ""))
    if not cond:
        FAILS.append(name)


def golden(f, a, b, maximize, iters=170):
    g = (Dm(5).sqrt() - 1) / 2
    sgn = 1 if maximize else -1
    c, d = b - g * (b - a), a + g * (b - a)
    fc, fd = sgn * f(c), sgn * f(d)
    for _ in range(iters):
        if fc > fd:
            b, d, fd = d, c, fc
            c = b - g * (b - a)
            fc = sgn * f(c)
        else:
            a, c, fc = c, d, fd
            d = a + g * (b - a)
            fd = sgn * f(d)
    x = (a + b) / 2
    return x, f(x)


def simpson(f, a, b, n=4000):
    h = (b - a) / n
    s = f(a) + f(b)
    for i in range(1, n):
        s += (4 if i % 2 else 2) * f(a + i * h)
    return s * h / 3


# ---------------------------------------------------------------------------
# A. Region threshold k:  F(x) = -ln(1-x)/x - 1,  q0 = r - (1-r)/F(r),
#    p0 = r exp(-q0),  D0(r) = int_0^1 F(r exp(-u q0)) du,  k = min_{[.70,.76]} D0.
#    Independent closed form: with S(x) = sum_{j>=1} x^j/(j(j+1))
#    = 1 + (1-x) ln(1-x)/x  one has S'(x) = F(x)/x, hence
#    int_0^1 F(r e^{-uq}) du = (S(r) - S(r e^{-q}))/q.
# ---------------------------------------------------------------------------
def Fk(x):
    return -(ONE - x).ln() / x - ONE


def Sk(x):
    return ONE + (ONE - x) * (ONE - x).ln() / x


def q0(r):
    return r - (ONE - r) / Fk(r)


def D0(r):
    q = q0(r)
    return (Sk(r) - Sk(r * (-q).exp())) / q


print("== A. full-region threshold k (M1 = C = UV for C_min <= k C_max)")
r_t = 0.73
q_t = float(q0(Dm("0.73")))
quad = simpson(lambda u: -math.log(1 - r_t * math.exp(-u * q_t)) / (r_t * math.exp(-u * q_t)) - 1, 0.0, 1.0)
check("A0 closed form (S(r)-S(p))/q equals direct quadrature at r=.73",
      abs(quad - float(D0(Dm("0.73")))) < 1e-12, f"quad={quad:.15f}")
grid = [Dm("0.70") + Dm(i) / Dm(10000) for i in range(0, 601)]
vals = [D0(r) for r in grid]
imin = min(range(len(vals)), key=lambda i: vals[i])
check("A1 coarse scan on [.70,.76]: unique interior minimum",
      0 < imin < len(vals) - 1 and all(vals[i] > vals[i + 1] for i in range(imin))
      and all(vals[i] < vals[i + 1] for i in range(imin, len(vals) - 1)),
      f"grid argmin ~ {grid[imin]}")
check("A2 q0>0 and F(r)>k_+ on the scan", all(q0(r) > 0 and Fk(r) > Dm("0.54701551219137672") for r in grid))
r_star, k_val = golden(D0, grid[imin - 1], grid[imin + 1], maximize=False)
check("A3 .54701551219137671 < k < .54701551219137672",
      Dm("0.54701551219137671") < k_val < Dm("0.54701551219137672"), f"k = {k_val:.30f}")
check("A4 argmin r* matches primary bracket (.72972108101247761116,.72972108101247761119)",
      Dm("0.72972108101247761116") < r_star < Dm("0.72972108101247761119"), f"r* = {r_star:.24f}")

# ---------------------------------------------------------------------------
# B. Sum-unicast threshold c_* = 1/K_*,  K_* = max_s D_s(0,b0)/C_s,  b0 = 1 - 1/e.
#    Kernel k_s(u) = 2/(1+(2u-1)s).  With a=1-s, b=1+s, w=a+2su, phi(w)=w ln w:
#    k_s = phi''(w(u)) / (2 s^2) * (2s)^2, so (independent closed forms)
#      i_s(r)   = [r phi(b) + (1-r) phi(a) - phi(a+2sr)] / (2 s^2)     (Jensen gap)
#      D_s(0,p) = [phi(a) - phi(w_p) + 2sp(ln w_p + 1)] / (2 s^2)     (Bregman)
#      argmax:  ln w* = (phi(b)-phi(a))/(2s) - 1,  r* = (w*-a)/(2s).
# ---------------------------------------------------------------------------
def phi(w):
    return w * w.ln() if w > 0 else Dm(0)


def i_s(s, r):
    a, b = ONE - s, ONE + s
    return (r * phi(b) + (ONE - r) * phi(a) - phi(a + 2 * s * r)) / (2 * s * s)


def C_s(s):
    a, b = ONE - s, ONE + s
    w = ((phi(b) - phi(a)) / (2 * s) - ONE).exp()
    r = (w - a) / (2 * s)
    return i_s(s, r), r


def D_s0(s, p):
    a = ONE - s
    w = a + 2 * s * p
    return (phi(a) - phi(w) + 2 * s * p * (w.ln() + ONE)) / (2 * s * s)


B0 = ONE - ONE / E


def K(s):
    return D_s0(s, B0) / C_s(s)[0]


print("== B. sum-unicast threshold c_* (C_Sigma = max(C_Y,C_Z) for C_min <= c_* C_max)")
sf, rf, pf = 0.9, 0.4, float(B0)
ks = lambda u: 2.0 / (1.0 + (2.0 * u - 1.0) * sf)
q_i = simpson(lambda u: (min(rf, u) - rf * u) * ks(u), 0.0, rf) + simpson(lambda u: (min(rf, u) - rf * u) * ks(u), rf, 1.0)
q_d = simpson(lambda u: u * ks(u), 0.0, pf)
check("B0 closed forms of i_s and D_s(0,p) equal Green/Bregman quadrature at s=.9",
      abs(q_i - float(i_s(Dm("0.9"), Dm("0.4")))) < 1e-11 and abs(q_d - float(D_s0(Dm("0.9"), B0))) < 1e-11)
check("B1 endpoint s->1 gives e-1", abs(K(ONE - Dm("1e-30")) - (E - ONE)) < Dm("1e-20"))
check("B2 endpoint s->-1 gives 1", abs(K(-ONE + Dm("1e-30")) - ONE) < Dm("1e-20"))
check("B3 s->0 gives 4 b0^2", abs(K(Dm("1e-18")) - 4 * B0 * B0) < Dm("1e-15"))
sgrid = [Dm(-999 + 2 * i) / Dm(1000) for i in range(0, 1000) if i != 499 and -999 + 2 * i != 0]
kv = [K(s) for s in sgrid]
jmax = max(range(len(kv)), key=lambda j: kv[j])
check("B4 coarse scan on (-1,1): interior maximum above e-1", kv[jmax] > E - ONE and 0 < jmax < len(kv) - 1,
      f"grid argmax ~ {sgrid[jmax]}")
s_star, K_star = golden(K, sgrid[jmax - 1], sgrid[jmax + 1], maximize=True)
c_star = ONE / K_star
check("B5 1.72961425322758 < K_* < 1.72961425322759",
      Dm("1.72961425322758") < K_star < Dm("1.72961425322759"), f"K_* = {K_star:.30f}")
check("B6 .57816359811670 < c_* < .57816359811671",
      Dm("0.57816359811670") < c_star < Dm("0.57816359811671"), f"c_* = {c_star:.30f}")
# The primary prints "s_0 near .892460054197561755"; the true maximizer is .8924600541975715556...
# (K is larger there by ~4e-29) and the primary's printed prior r = .403359127810385526 equals the
# maximizing prior at the TRUE s0, so the printed s0 carries a digit typo (...561... for ...571...).
# Immaterial: the primary certificate only needs a point near the optimizer.
s_typo = Dm("0.892460054197561755")
check("B7 maximizer s0 = .89246005419757156 (primary's printed s0 has a 1e-14 digit typo; immaterial)",
      abs(s_star - Dm("0.8924600541975715556")) < Dm("1e-18") and K(s_star) > K(s_typo)
      and abs(C_s(s_star)[1] - Dm("0.403359127810385526")) < Dm("1e-17") and abs(s_star - s_typo) < Dm("2e-14"),
      f"s0 = {s_star:.21f}, r = {C_s(s_star)[1]:.21f}")
check("B8 c_* < 1/(e-1) (soft clicks beat exclusive clicks)", c_star < ONE / (E - ONE), f"1/(e-1) = {ONE / (E - ONE):.15f}")
check("B9 consistency k < c_* (region equality forces sum-unicast)", k_val < c_star)

# ---------------------------------------------------------------------------
# C. Half-BSSC (each receiver sees its click w.p. 1/2), bits per use.
#    y(p) = h(p/2) - p, d(p) = y(p) - y(1-p);  stationary q = (1 - sqrt(7/15))/2
#    solves 15q^2 - 15q + 2 = 0;  symmetric-cloud Marton value M1 = y(1/2) + d(q)/2.
# ---------------------------------------------------------------------------
LN2 = TWO.ln()


def h2(x):
    return -(x * x.ln() + (ONE - x) * (ONE - x).ln()) / LN2


def y(p):
    return h2(p / 2) - p


def d(p):
    return y(p) - y(ONE - p)


print("== C. half-BSSC enclosure (bits/use)")
q = (ONE - (Dm(7) / Dm(15)).sqrt()) / 2
check("C0 q solves 15q^2-15q+2=0 (d'(q)=0)", abs(15 * q * q - 15 * q + 2) < Dm("1e-55"))
M1 = y(Dm("0.5")) + d(q) / 2
check("C1 M1 = 0.361642884421954615663...", abs(M1 - Dm("0.361642884421954615663")) < Dm("1e-21"), f"M1 = {M1:.27f}")
pg = [Dm(i) / Dm(20000) for i in range(1, 10000)]
check("C2 q maximizes d on (0,1/2] (scan)", max(d(p) for p in pg) <= d(q) + Dm("1e-40"))
UB_new = Fr(745122693, 2032000000)
UB_old = Fr(36716589821703698, 10 ** 17)
UB_oldest = Fr(369295390012412, 10 ** 15)
check("C3 745122693/2032000000 < 0.366695 < B_* = 0.36716589821703698 < 0.369295390012412",
      UB_new < Fr(366695, 10 ** 6) < UB_old < UB_oldest, f"UB_new = {float(UB_new):.12f}")
w_new = Dm(UB_new.numerator) / Dm(UB_new.denominator) - M1
w_old = Dm(UB_old.numerator) / Dm(UB_old.denominator) - M1
check("C4 enclosure widths: new < 0.00506 < old 0.005524", w_new < Dm("0.00506") < w_old < Dm("0.005524"),
      f"new width = {w_new:.10f} ({100 * w_new / M1:.4f}% of M1), old width = {w_old:.10f}")

# ---------------------------------------------------------------------------
# D. Estimator bookkeeping (exact rationals).
# ---------------------------------------------------------------------------
print("== D. estimator vs achievable-rate bookkeeping")
gap = Fr(999, 100000)
check("D0 sum midpoint radius (0.00999 + 2^-20)/2 < 0.005", (gap + Fr(1, 2 ** 20)) / 2 < Fr(1, 200),
      f"radius <= {float((gap + Fr(1, 2 ** 20)) / 2):.9f}")
cross = gap * Fr(9751, 249)
check("D1 97.51% ratio alone gives gap < 0.00999 only when M1 < 0.00999*9751/249",
      Fr(10000, 9751) - 1 == Fr(249, 9751) and Fr(39, 100) < cross < Fr(392, 1000),
      f"crossover M1 = {float(cross):.6f}; above it the computer-assisted high-height covers are needed")
check("D2 midpoint is NOT an achievable rate: on any channel with C_Sigma = M1 the worst-case midpoint exceeds C_Sigma",
      Fr(0) + gap / 2 > 0, "midpoint - C_Sigma = +0.004995 when the enclosure is [M1, M1+0.00999] and C_Sigma = M1")
check("D3 region-estimator radius 699/200000 = 0.003495 exactly", Fr(699, 200000) == Fr(3495, 10 ** 6))
check("D4 region radius does not imply sum radius: 2*0.003495 = 0.00699 > 0.005",
      2 * Fr(699, 200000) > Fr(1, 200))

print()
if FAILS:
    print("check_broadcast_binary_estimators_bssc: FAIL (" + ", ".join(FAILS) + ")")
    raise SystemExit(1)
print("check_broadcast_binary_estimators_bssc: ALL PASS")
