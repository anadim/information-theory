#!/usr/bin/env python3
"""Binary-input broadcast: exact numerical lemmas and reproducible cell proofs.

python3 -B -I -O check_broadcast_binary_k2_k3.py           # numerical lemmas and receipt audit
python3 -B -I -O check_broadcast_binary_k2_k3.py --full    # regenerate both continuum proofs

All kernels and tables needed for the two commands are contained in this file.
Requires a 64-bit Linux host, Python 3.9+, g++ (C++17, UBSan) and libmpfr.so.6.
No downloaded data, optimization library, precomputed hull or saved tree.
Set TMPDIR to an executable temporary filesystem for the native readers.
The floating searches propose witnesses only. The readers rebuild the covers
using integer arithmetic. Counts describe a particular run, not acceptance.

--two and --sectors FIRST END split the long replay into independent jobs.
--higher tests the restricted 38-sector claim at 186/200, not the global target.
--original DIR replays the historical 32-sector pair proof and three-receiver
streams from DIR. Only this optional mode needs the original sources.
"""

import argparse
import ctypes
from fractions import Fraction as F
from functools import lru_cache
import hashlib
from itertools import permutations, product
import json
import math
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


def check(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def ceil_div(a, b):
    check(b > 0, "nonpositive denominator")
    return -(-a // b)


Q = 4096
S = RATE = 1 << 20
ONE = 1 << 80
RNDD, RNDU = 3, 2
PAIR_RESERVE = F(1, 1 << 14)
TRIPLE_RESERVE = F(1, 1 << 20)


def common_credit(lam):
    """Check coefficient recovery and signed savings, not just the final decimal."""
    folded = 3 * (1 + lam) / (2 + lam)
    # A sum of minima minus a linear function is concave in the strengths.
    # Its lower bound at these three vertices extends over the whole triangle.
    for r in ((1, 0, 0), (1, 1, 0), (1, 1, 1)):
        for order in permutations(range(3)):
            i, j, k = order
            check(min(r[i], r[j]) + min(r[j], r[k]) >= 2 * r[2], "ordinary signs")
            weights = [F(0)] * 3
            refund = F(0)
            for c in order:
                a, b = (h for h in order if h != c)
                weights[a] += 1
                weights[b] += 1
                weights[c] += lam
                refund += min(r[a], r[b]) + min(r[b], lam * r[c])
            check(weights == [2 + lam] * 3, "discounted rates and positive heights")
            check(refund >= (2 + lam) * folded * r[2], "discounted signs")
            root = F(r[j] + r[k], 2)
            check(root + 2 * r[i] + root == sum(r) + r[i], "pivot positive heights")
            check(sum(F(3, 2) * min(r[i], r[h]) for h in (j, k)) >= 3 * r[2],
                  "pivot inner and outer signs")
    return min(2, folded, 3)


def transfers():
    two = F(9751, 10000)
    check(two * 100 == F("97.51") and F(387, 400) < two < F(49, 50),
          "two-receiver fraction")
    check(1 - max(F(3, 2 * 100 * 101), F(3, 2 * 116**2)) >= two + PAIR_RESERVE,
          "null second receiver: nodal unicast slack")
    lam, threshold = F(7, 8), F(37, 200)
    common = common_credit(lam)
    weak = threshold / (2 + threshold)
    check((common, weak) == (F(45, 23), F(37, 437)), "common strength")
    # Sufficient to test the vertices of the high-strength polygon because
    # both sides of the lower bound on t/(1+s+t) are affine after clearing.
    for s, t in [(1, 1), (1, threshold), (threshold, threshold)]:
        check(t >= weak * (1 + s + t), "strength normalization")
    reserve = F(3, 2) - F(147, 100) + (F(147, 100) - F(130, 100)) * common * weak
    ratio = F(185, 200) * (1 + F(17, 12 * Q) * reserve)
    check(ratio == F(304655958747, 329351168000), "signed interpolation transfer")
    check(925018607 < 10**9 * ratio < 925018608, "strict decimal floor")
    check(F(185, 200) < ratio < F(93, 100), "coalition comparison")
    high = F(186, 200) * (1 + F(3, 200 * Q))
    check(high == F(76185879, 81920000) and 9300034 < 10**7 * high < 9300035,
          "higher-price sectors: individual rebate only")
    for floor, bound in ((two, F("1.0127")), (ratio, F("1.039741"))):
        check(floor * bound**2 > 1, "geometric midpoint must round up")
    beta = F(19, 20)
    check(two > beta, "two-receiver premise")
    mix = (threshold - F(17, 100)) / F(2, 100)
    debit = ((1 - mix) * 24251 + mix * 29747) / 10**6
    check(mix == F(3, 4) and debit == F(28373, 10**6), "weak-message interpolation")
    check(1 / (1 / beta + debit) == F(19000000, 20539087) > ratio,
          "replacement must beat the signed target")
    check(1 / (1 / beta + F(7 * 19261 + 13 * 24251, 20 * 10**6)) > F(93, 100),
          "restricted 0.163 strip")
    # Separate consequence of substituting the newer K=2 lemma, not an
    # assumption of the original K=3 transfer.
    cutoff = F(21, 100)
    credit = F(3, 100) + F(17, 100) * common * cutoff / (2 + cutoff)
    combined = F(37, 40) * (1 + F(17, 12 * Q) * credit)
    check(1 / (1 / two + F(35757, 10**6)) == F(9751000000, 10348666507) > F(93, 100),
          "combined weak strip")
    check(ratio + TRIPLE_RESERVE < combined == F(9063002703, 9797632000) < F(93, 100)
          and 925019709 < 10**9 * combined < 925019710, "combined transfer")
    check(5 * F(1, 1 << 25) < F(1, 1 << 22)
          and 2 * F(1, 1 << 22) < min(PAIR_RESERVE, TRIPLE_RESERVE), "rate selection reserve")
    print(f"Transfers: K=2 {two}; K=3 {ratio} > 92.5018607%; "
          f"weak strip >= {1 / (1 / beta + debit)}; combined {combined}", flush=True)


def roots(start, end):
    return sum((1 + (i < 192)) * (1 + (0 < (i // 8) % 8 < 7)) * (1 + (0 < i % 8 < 7))
               for i in range(start, end))


# BEGIN HISTORICAL INDEX
INDEX = r"""[
  [0,3,"vertical",122236,61123,67332],
  [3,4,"weighted",145794,72899,77979],
  [4,7,"pivot",1139432,569722,622456],
  [7,8,"vertical",2440672,1220337,1392320],
  [8,32,"pivot",5930116,2965142,3656978],
  [32,40,"routed",1561806,780931,877396],
  [40,48,"routed",2133692,1066874,1346605],
  [48,49,"routed",730394,365199,468040],
  [49,56,"routed",2846980,1423516,1699584],
  [56,64,"routed",3534480,1767254,1945660],
  [64,72,"routed",568556,284292,345918],
  [72,80,"routed",881474,440765,596770],
  [80,88,"routed",913290,456673,631730],
  [88,96,"routed",800676,400366,526973],
  [96,104,"routed",531340,265698,332675],
  [104,112,"routed",526110,263083,351240],
  [112,120,"routed",1792312,896184,1100133],
  [120,128,"routed",2780582,1390305,1514246],
  [128,136,"routed",186640,93334,128496],
  [136,144,"routed",487806,243931,348631],
  [144,152,"routed",955092,477574,605732],
  [152,160,"routed",715994,358025,437475],
  [160,168,"routed",522658,261357,308224],
  [168,176,"routed",182574,91315,117478],
  [176,184,"routed",323784,161920,195864],
  [184,192,"routed",420522,210275,228974],
  [192,200,"routed",76552,38283,55115],
  [200,208,"routed",284338,142183,180399],
  [208,216,"routed",437078,218553,251845],
  [216,224,"routed",297376,148702,169267],
  [224,232,"routed",321862,160945,180501],
  [232,240,"routed",84988,42508,50522],
  [240,248,"routed",30728,15378,18388],
  [248,256,"routed",16254,8134,9434]
]
"""
# END HISTORICAL INDEX


def receipts():
    check(hashlib.sha256(INDEX.encode()).hexdigest() ==
          "0d5818d246f2a754bc35ad1ed255921c5c2acc6da3a78fa708e6465858e769a0",
          "changed historical index")
    records = json.loads(INDEX)
    end = nodes = leaves = witnesses = 0
    for a, b, family, n, l, w in records:
        check(a == end and a < b <= 256, "sector gap or overlap")
        check(family in ("vertical", "weighted", "pivot", "routed"), "unknown price")
        check(n == 2 * l - roots(a, b) and 0 < l <= n and l <= w <= 8 * n,
              f"bad forest counts [{a},{b})")
        end = b
        nodes += n
        leaves += l
        witnesses += w
    check((len(records), end, roots(0, end), nodes, leaves, witnesses) ==
          (34, 256, 1372, 34724188, 17362780, 20840380), "index totals")
    print(f"Historical index only: {len(records)} ranges, {end} sectors, {nodes} nodes, "
          f"{leaves} leaves, {witnesses} grouped witnesses", flush=True)
    return records


# BEGIN NUMERIC KERNELS
# Two independent prior grids and logarithmic reductions.
class Qlog:
    def __init__(self):
        def entry(i):
            w = F(i-1024, i+1024)
            s = sum(2*w**j/j for j in range(1, 65, 2))
            return int(ONE*s), math.ceil(ONE*(s+2*w**65/(65*(1-w*w))))
        self.tab = [entry(i) for i in range(1024, 2049)]
        check(2*ONE*2048**2 < 11*2048**11*(2048**2-1), "tail")

    def __call__(self, n):
        e = n.bit_length()-1
        x = n*1024
        i = x >> e
        a, b = x-(i << e), x+(i << e)
        u, v = a*a, b*b
        r = ONE*2*a*(315*v**4+u*(105*v**3+u*(63*v*v+u*(45*v+35*u))))//(315*b**9)
        l, h = self.tab[i-1024]
        c, d = self.tab[-1]
        return l+e*c+r, h+e*d+r+2

    def close(self):
        pass


class Num(ctypes.Structure):
    _fields_ = [("prec", ctypes.c_long), ("sign", ctypes.c_int),
                ("exp", ctypes.c_long), ("words", ctypes.c_void_p)]


class Mlog:
    def __init__(self):
        self.lib = lib = ctypes.CDLL("libmpfr.so.6")
        P, I = ctypes.POINTER(Num), ctypes.c_int
        for name, ret, args in [
            ("init2", None, (P, ctypes.c_long)), ("clear", None, (P,)),
            ("set_ui", I, (P, ctypes.c_ulong, I)), ("log", I, (P, P, I)),
            ("get_str", ctypes.c_void_p, (ctypes.c_char_p, ctypes.POINTER(ctypes.c_long),
                                         I, ctypes.c_size_t, P, I))]:
            f = getattr(lib, "mpfr_"+name)
            f.argtypes, f.restype = args, ret
        self.x = Num()
        self.ptr = ctypes.byref(self.x)
        self.buf = ctypes.create_string_buffer(264)
        self.ex = ctypes.c_long()
        lib.mpfr_init2(self.ptr, 256)
        check(self.x.prec == 256 and ctypes.sizeof(ctypes.c_ulong) == 8, "MPFR ABI")

    def __call__(self, n):
        if n == 1:
            return 0, 0
        check(1 < n < 2**64, "log domain")
        out = []
        lib, x = self.lib, self.ptr
        for r in (RNDD, RNDU):
            check(lib.mpfr_set_ui(x, n, r) == 0, "integer load")
            lib.mpfr_log(x, x, r)
            lib.mpfr_get_str(self.buf, ctypes.byref(self.ex), 2, 256, x, r)
            out.append((int.__floordiv__ if r == RNDD else ceil_div)(
                int(self.buf.value, 2), 1 << (176-self.ex.value)))
        return tuple(out)

    def close(self):
        self.lib.mpfr_clear(self.ptr)


def make(log):
    n,m,f=100,160,6
    unit=2**34
    grid=[i*(i+1) for i in range(n+1)]
    den=2*n*(n+1)
    grid += [den-i for i in reversed(grid[:-1])]
    ld,hd=log(2)
    check(2**64>den*(m*f)**2*2 and 0<ld<hd<=7*ONE//10, "logarithm constants")
    check(3*sum(math.factorial(4)//math.factorial(k) for k in range(5))>8*math.factorial(4)
           and 8*ld>5*ONE and 24*(log(3)[1]-ld)<11*ONE
           and all(2*(j+1)<=3*j for j in range(2,n)), "triangular sag")
    # All endpoints are Q80; the prior denominator cancels in the chord difference.
    def profile(j,div):
        if not j:
            return (0,0),[(4*ONE*i*(den-i)//den**2,ceil_div(4*ONE*i*(den-i),den**2)) for i in grid]
        def raw(t):
            if not t:
                return (0,0)
            a,b=log(t)
            return t*a,t*b
        a,b=raw(den*(div-j)),raw(den*(div+j))
        out=[]
        for i in grid:
            c=raw(div*den+j*(2*i-den))
            out.append((max(0,(den-i)*a[0]+i*b[0]-den*c[1]),(den-i)*a[1]+i*b[1]-den*c[0]))
        l,h=out[n]
        check(l>0,"positive column")
        return (l*ONE//(den**2*div*hd),ceil_div(h*ONE,den**2*div*ld)),[(x*ONE//h,ceil_div(y*ONE,l)) for x,y in out]
    def signed(k,r):
        return profile(k*(2*r-k),r*r)
    coarse=[signed(k,m) for k in range(m+1)]
    stream=[]
    for (l,h),values in coarse:
        c=[min(2*unit,max(0,(x+y)*unit//(2*ONE))) for x,y in values]
        c[0]=c[-1]=0
        c[n]=unit
        stream.append([l*unit//ONE,min(unit,ceil_div(h*unit,ONE))]+c)
    check(all((a[1]-a[0])<=2 for a in stream),"coarse fair data")
    pin=min(range(n),key=lambda i:abs(grid[i]*50-9*den))
    fee=ceil_div(27*ONE,4*(m*f)**2)
    worst=0
    for i in range(m*f+1):
        j=min(i//f,m-1)
        a,b=stream[j][2:],stream[j+1][2:]
        def contrast(v):
            return v[pin]-v[-1-pin]
        _,col=signed(i,m*f)
        num=contrast([unit*(l+h)//(2*ONE) for l,h in col])-contrast(a)
        d=contrast(b)-contrast(a)
        check(d>0,"common weight")
        num=(0 if i==j*f else d if i==(j+1)*f else min(d,max(0,num)))
        for (l,h),x,y in zip(col,a,b):
            center=ONE*((d-num)*x+num*y)//(d*unit)
            worst=max(worst,center+1-l,h-center)
    check((worst+fee)*1000000<=35*ONE,"all angular intervals")
    for j in range(257):
        def term(i):
            if not i:
                return 0,0
            a,b=log(i)
            return i*a,i*b
        x,y=term(den*(256-j)),term(den*(256+j))
        row=[]
        for p in grid:
            c,d=term(den*256+(2*p-den)*j)
            l=((den-p)*x[0]+p*y[0]-den*d)
            h=((den-p)*x[1]+p*y[1]-den*c)
            divisor=(ld+hd)*256*den**2
            v=max(0,min(2*unit,((l+h)*unit+divisor//2)//divisor))
            check((v-1)*hd*256*den**2<=l*unit and h*unit<=(v+1)*ld*256*den**2,"physical knots")
            row.append(v)
        stream.append(row)
    print(type(log).__name__,"Q80 angular + prior + raw-port enclosures passed",flush=True)
    return stream


class Series:
    def __init__(self):
        # Bounds for -ln(1-j/4096).
        unit = 2**120
        def tab(j):
            u = v = unit
            a = b = 0
            for i in range(1, 113):
                u = u*j//4096
                v = ceil_div(v*j, 4096)
                a += u//i
                b += ceil_div(v, i)
            return a, b+ceil_div(2*unit, 113*2**113)
        self.table = [tab(j) for j in range(2049)]
        check(2*ONE < 9*2048**9, "remainder")

    def __call__(self, n):
        e = (n-1).bit_length()
        near = ceil_div(4096*n, 2**e)
        d = near << e
        a = d-4096*n
        u = v = ONE
        x = y = 0
        for j in range(1, 9):
            u = u*a//d
            v = ceil_div(v*a, d)
            x += u//j
            y += ceil_div(v, j)
        lo, hi = self.table[4096-near]
        l2, h2 = self.table[-1]
        return e*ONE-ceil_div((hi+((y+1)<<40))*ONE, l2), e*ONE-((lo+(x<<40))*ONE//h2)

    def close(self):
        pass


class Directed:
    def __init__(self):
        self.api = dll = ctypes.CDLL("libmpfr.so.6")
        p, i, l = ctypes.c_void_p, ctypes.c_int, ctypes.c_long
        self.reg = (l*8)()
        for name, ret, args in (
            ("init2", None, [p, l]), ("set_ui", i, [p, ctypes.c_ulong, i]),
            ("log2", i, [p, p, i]), ("get_prec", l, [p]), ("clear", None, [p]),
            ("get_str", p, [p, ctypes.POINTER(l), i, ctypes.c_size_t, p, i])
        ):
            f = getattr(dll, "mpfr_"+name)
            f.restype, f.argtypes = ret, args
        dll.mpfr_init2(self.reg, 256)
        check(dll.mpfr_get_prec(self.reg) == 256 and ctypes.sizeof(l) == 8, "MPFR")
        self.buf = ctypes.create_string_buffer(72)
        self.exp = l()

    def __call__(self, n):
        check(0 < n < 2**64, "positive integer")
        if n & (n-1) == 0:
            return ((n.bit_length()-1)*ONE,)*2
        def end(mode):
            x = self.reg
            check(self.api.mpfr_set_ui(x, n, mode) == 0, "integer inexact")
            self.api.mpfr_log2(x, x, mode)
            self.api.mpfr_get_str(self.buf, ctypes.byref(self.exp), 16, 64, x, mode)
            a = int(self.buf.value, 16)
            b = 16**(44-self.exp.value)
            return a//b if mode == RNDD else ceil_div(a, b)
        return end(RNDD), end(RNDU)

    def close(self):
        self.api.mpfr_clear(self.reg)


def build(log):
    n,m,step=116,144,9
    den=2*n*n
    p=[i*i for i in range(n+1)]+[den-i*i for i in reversed(range(n))]
    base=1<<33
    lg,ug=log(den)
    e2=F(2,3)+F(2,81)
    check(F(69,100)<e2 and e2+F(2*9,5*3**5*8)<F(7,10),"log constant")
    for i in (1,2):
        for a in (i*i,(i+1)**2):
            b=i*i+(i+1)**2
            t=log(2*a)[1]-log(b)[0]
            u=F(t,ONE)*F(69 if t<0 else 70,100)
            check(2*(a*u-a)+b<=F(3,2),"endpoint tangent")
    check(F(49,36)<F(3,2) and F(8,3)<sum(F(1,j) for j in [1,1,2,6,24]),"square sag")

    def mass(x):
        if not x:
            return 0,0
        l,h=log(x)
        return x*l,x*h
    def differences(a,b):
        la,ha=mass(a)
        lb,hb=mass(b)
        out=[]
        for y in p:
            x=den-y
            d=x*a+y*b
            l,h=mass(d)
            out.append((max(0,x*la+y*lb+d*lg-h),x*ha+y*hb+d*ug-l))
        return out
    def unit(j,k):
        if j==k:
            return (0,0),[(4*ONE*x*(den-x)//den**2,ceil_div(4*ONE*x*(den-x),den**2)) for x in p]
        r=differences(j*j,2*k*k-j*j)
        a,b=r[n]
        check(0<a<=b,"nonzero direction")
        lim=k*k*den
        return (a//lim,ceil_div(b,lim)),[(ONE*l//b,ceil_div(ONE*h,a)) for l,h in r]

    coarse=[]
    for j in range(m+1):
        (a,b),items=unit(j,m)
        u=[((l+h)*base+ONE)//(2*ONE) for l,h in items]
        coarse.append([a*base//ONE,ceil_div(b*base,ONE)]+u)
    radius=(35*ONE//10**6)-ceil_div(27*ONE,4*(m*step)**2)
    check(radius>0,"fine sag")
    # An interval of common weights, computed without assigning a projection moment.
    q=1<<42
    for k in range(m*step+1):
        j=min(m-1,k//step)
        _,items=unit(k,m*step)
        lo,hi=(q if k==(j+1)*step else 0),(0 if k==j*step else q)
        for (l,h),f,g in zip(items,coarse[j][2:],coarse[j+1][2:]):
            a=(h-radius)*base-f*ONE
            b=(l+radius)*base-f*ONE
            d=(g-f)*ONE
            if d<0:
                a,b,d=-b,-a,-d
            if d:
                lo=max(lo,ceil_div(q*a,d))
                hi=min(hi,q*b//d)
            else:
                check(a<=0<=b,"flat ordinate")
        check(lo<=hi,("common mixture",j,k))
    table=[]
    for j in range(257):
        row=differences(256-j,256+j)
        q=256*den*ONE
        table.append([v for l,h in row for v in (l*base//q,ceil_div(h*base,q))])
    print(type(log).__name__,"unit odds, slope fees and physical likelihoods enclosed",flush=True)
    return coarse+table


def nodal_roof(grid, values):
    hull = []
    for j, value in enumerate(values):
        while len(hull) >= 2:
            u, v = hull[-2:]
            if (values[v] - values[u]) * (grid[j] - grid[v]) > (value - values[v]) * (grid[v] - grid[u]):
                break
            hull.pop()
        hull.append(j)
    out = values[:]
    for u, v in zip(hull, hull[1:]):
        slope = F(values[v] - values[u], grid[v] - grid[u])
        for j in range(u + 1, v):
            out[j] = values[u] + (grid[j] - grid[u]) * slope
    return out


def comparison_control(engine):
    """One binary pair: a limitation of the equal-share bound, not of coding."""
    log = lru_cache(maxsize=8192)(engine)
    ld, hd = log(2)
    check(69 * ONE < 100 * ld <= 100 * hd < 70 * ONE, "log conversion")

    def term(n):
        if not n:
            return 0, 0
        l, h = log(n)
        return n * l, n * h

    def kernel(t, p):
        v, d = t.numerator, t.denominator
        i, u = p.numerator, p.denominator
        a, b, c = term(u * (d - v)), term(u * (d + v)), term(u * d + v * (2 * i - u))
        lo = max(0, (u - i) * a[0] + i * b[0] - u * c[1])
        hi = (u - i) * a[1] + i * b[1] - u * c[0]
        check(lo <= hi, "raw column")
        return F(lo, hd * d * u * u), F(hi, ld * d * u * u)

    eps, q, r = F(1, 10**6), F(".533196"), F(".958498")
    check(r + eps < 1 - eps, "strictly asymmetric tube")
    tilts = F(".68152"), F(".969368")
    rare = F(1, 10**8), F(39770211, 10**16)
    fair = [kernel(t, F(1, 2)) for t in tilts]
    m = [rare[0] * x for x in fair[0]]
    check(0 < m[0] <= m[1] <= F(1, 2 * 10**7), "weak scale")
    for i, (a, t) in enumerate(zip(rare, tilts)):
        other = a * t / (1 - a)
        check(0 < t < 1 and 0 < other < 1 and a * (1 + t) < 1, "positive binary rows")
        diff = max(abs(a * fair[i][j] / m[1 - j] - (1, r)[i]) for j in (0, 1))
        check(2 * (diff + (1 - a) * other**2 / m[0]) < eps, "profile tube")

    def local(i, p):
        a, b = kernel(tilts[i], p)
        l, h = fair[i]
        return (1, r)[i] * a / h, (1, r)[i] * b / l

    price = F(".352323")
    n = 2200
    sag = F(2, n * (n + 1))
    for j in range(n + 1):
        a = F(j * (j + 1), 2 * n * (n + 1))
        for p in (a, 1 - a):
            yl, yh = local(0, p)
            zl, zh = local(1, 1 - p)
            line = F(".192715") - F(".101430") * p
            check(max(price * (zh - yl), (1 - price) * (yh - zl)) + sag < line,
                  "satellite line")
            check(price * yh + (1 - price) * zh + line + sag < F("1.11921"), "cloud line")
    barrier = F("1.14209")
    check(F("1.11921") + 3 * eps < F("1.11922") < F(49, 50) * barrier, "98% method wall")

    probes = [tuple(map(F, row)) for row in (
        (".327339", ".873716", ".803301", ".848476", ".8", ".00261612", "-.295585"),
        (".255329", ".810300", ".753017", ".791747", ".73368", ".00112825", "-.428992"),
    )]
    native = 0
    for i, (l, h, d, v, b, c, zeta) in enumerate(probes):
        x = (q, 1 - q)[i]
        a = (h - x) / (h - l)
        u = a * l / d
        check(0 < l < x < h < 1 and l < d < 1 and x < v < 1 and x < b < 1 and 0 < u < a < 1,
              "valid posterior laws")
        root = local(i, x)[0]
        check(root - x / b * local(i, b)[1] - 2 * eps > barrier / 2,
              "individual UV constraint")
        check(root + x / b * (local(1 - i, 1 - b)[0] - local(i, b)[1]) - 3 * eps > barrier,
              "both directional bounds")
        check(root - u * local(i, d)[1] - (1 - a) * local(i, h)[1] - 2 * eps > barrier / 2,
              "surplus rate-normal coefficient")
        native += root + a * local(i, l)[0] - (1 - a) * local(i, h)[1] - 2 * u * local(i, d)[1]
        opposite = probes[1 - i][3]
        left = 1 - opposite
        check(0 < left < l < x < v < h < 1 and left < F(1, 2), "joint-probe interlacing")
        common = ((left, (v-x)/(v-left)), (v, (x-left)/(v-left)))
        for lo, hi in ((0, v), (left, 1)):
            weights = [(p-lo)/(hi-lo) for p, _ in common]
            check(min(weights) >= 0 and max(weights) <= 1
                  and sum(w * m for w, (_, m) in zip(weights, common)) == (x-lo)/(hi-lo),
                  "common garbling")

        def odds_variance(law):
            odds = [(p/(1-p), m*(1-p)/(1-x)) for p, m in law]
            mean = x/(1-x)
            check(sum(m for z, m in odds) == 1 and sum(z*m for z, m in odds) == mean,
                  "odds normalization")
            return sum(m*(z-mean)**2 for z, m in odds)

        kappa = F(3, 100)
        check(odds_variance(common) > (1+kappa)*odds_variance(((l, a), (h, 1-a))),
              "odds variance comparison")
        check(2*c*hd < 4*kappa*(1-x)*left*ONE*(1+zeta)**3, "perspective convexity")
        head = [(u, d), (-a, l), ((1 - x) / opposite, 1 - opposite)]
        fine = [(u, d), (1 - a, h), (-x / v, v)]
        check(c > 0 and -1 < zeta < 0, "convex refinement credit")
        n = 2520
        for row, sign in ((head, 1), (fine, -1)):
            bound = sum(abs(w) for w, _ in row) * ONE / ld + 2 * c * zeta**2 / (1 + zeta)**3
            check(bound < 5, "tilt curvature")
            for side in (1, -1):
                for j in range(n + 1):
                    t = side * F(n * n - j * j, n * n)
                    value = sign * c / (1 + zeta * t) if side > 0 else 0
                    for w, p in row:
                        if t:
                            value += w * kernel(t, p)[w < 0] / t**2
                        else:
                            value += w * 2 * p * (1 - p) * ONE / (ld if w < 0 else hd)
                    check(value > F(45, 8 * n * n), "refinement credit on a closed tilt panel")
    check(native / 2 - 4 * eps > barrier, "equal-share chain")

    x, a, b = map(F, (".53577", ".2395", ".8645"))
    right = (x - a) / (b - a)
    A = local(0, x)[0] + right * (local(1, 1 - b)[0] - local(0, b)[1])
    B = local(1, 1 - x)[0] + (1 - right) * (local(0, a)[0] - local(1, 1 - a)[1])
    check(0 < right < 1 and min(A, B) - 3 * eps > F("1.11915") > F(491, 500) * F("1.1396"),
          "asymmetric trial")
    n = 448
    grid = [F(j * (j + 1), 2 * n * (n + 1)) for j in range(n + 1)]
    grid += [1 - p for p in grid[-2::-1]]

    def roof(values):
        return nodal_roof(grid, values)

    ports, bulk = [], 10**7
    for i, params in enumerate(((".38283", "8.6539", ".12117"), (".65386", "2.70436", ".06299"))):
        h, a, b = map(F, params)
        check(0 < b < a * h < a < bulk and a + bulk <= 2 * 10**7, "balanced experiment")
        for flux, mass in ((a * h, bulk), (a * h - b, bulk - b)):
            check(2 * flux**2 / mass < 3 * eps, "omitted balance column")
        row = []
        for p in grid:
            z = 1 - p if i else p
            f, g = kernel(h, z), kernel(-1, z)
            row.append((*local(i, z), a * f[0], a * f[1],
                        a * f[0] + b * g[0], a * f[1] + b * g[1]))
        ports.append(row)
    due, height = [0] * len(grid), 0
    for i, w in enumerate((3, 1)):
        row, rest = ports[i], 4 - w
        t = roof([rest * (y[5] - y[0]) for y in row])
        t = roof([z + w * (y[3] - y[0]) for z, y in zip(t, row)])
        t = roof([z + w * (y[1] - y[2]) for z, y in zip(t, row)])
        crossed = roof([rest * (z[3] - y[4]) for z, y in zip(ports[1 - i], row)])
        due = [v + rest * y[1] + a + b for v, y, a, b in zip(due, row, t, crossed)]
        y = row[n]
        height += 4 * y[1] + 2 * w * y[3] + rest * y[5]
    check((max(due) + F(2, n * (n + 1)) * height) / 4 + 19 * eps < F("1.1396"),
          "asymmetric upper")
    print(type(engine).__name__, "block equal-share wall, UV and local 98.2% comparison passed", flush=True)


def spectral_strips(engine):
    """Upper on the two pole differences over whole prior and strength panels."""
    n, scale, radial = 512, 1 << 40, 1000 << 14
    den = 2*n*n
    ld, hd = engine(2)
    dl, dh = engine(den)

    def pole(a):
        if a == 0 or a == den:
            return 0, 0
        l, h = engine(a)
        return (2*a*scale*(dl-h)//(den*hd), ceil_div(2*a*scale*(dh-l), den*ld))

    sag = ceil_div(3*scale, den)
    knots = [(pole(j*j)[1]+sag, pole(den-j*j)[0]) for j in range(n+1)]
    for target, distances in ((980001, (248, 214, 175, 139, 107, 97, 94)),
                              (975100, (276, 240, 198, 161, 129, 120, 118))):
        bounds = (705, 760, 800, 850, 900, 950, 970, 1000)
        paid = 0
        for lo, hi, d in zip(bounds, bounds[1:], distances):
            pending = [(lo << 14, hi << 14)]
            while pending:
                a, b = pending.pop()
                k, j = a*d, b*d
                c, e = 1000*(radial-a)+k, 1000*(radial-b)+j
                pos = max(c*p-k*l for p, l in knots)
                neg = max(j*p-e*l for p, l in knots)
                if target*pos*neg <= (10**6-target)*1000*radial*scale*(pos+neg):
                    paid += 1
                    continue
                mid = (a+b)//2
                check(a < mid < b, "unpaid tilt-CDF strength panel")
                pending.extend(((a, mid), (mid, b)))
        print(f"{type(engine).__name__} restricted tilt-CDF target {target}/1e6: "
              f"{paid} strength panels", flush=True)


# Three-receiver chord tests: integer logarithms and direct likelihood ratios.
def log_unit(a, b):
    # 1 <= a/b <= 2. Bound each reduced odd power separately, in Q80.
    h, k = a-b, a+b
    lower, upper = ONE*h//k, ceil_div(ONE*h,k)
    m = M = 0
    for j in range(1, 84, 2):
        m += lower//j
        M += ceil_div(upper,j)
        lower = lower*h*h//(k*k)
        upper = ceil_div(upper*h*h,k*k)
    return 2*m, 2*M+1  # 2*(1/3)^85/(1-1/9) < 2^-80


LN2 = log_unit(2, 1)


@lru_cache(maxsize=131072)
def nlog(n):
    if not n:
        return 0, 0
    e=n.bit_length()-1
    l,h=log_unit(n,1<<e)
    return n*(e*LN2[0]+l), n*(e*LN2[1]+h)


def table(B):
    left=[0,1]
    while left[-1]<Q//2:
        a=left[-1]
        w=max(b for b in (1,2,4,8,16,32,64) if a%b==0 and b*b<=4*a)
        left.append(a+w)
    x=left+[Q-k for k in reversed(left[:-1])]
    rows=[]; base=B*B
    for j in range(B+1):
        t=base-(B-j)**2
        c,d=nlog(base+t),nlog(base-t)
        den=(Q*(c[0]+d[0]-2*nlog(base)[1]), Q*(c[1]+d[1]-2*nlog(base)[0]))
        row=[]
        for p in x:
            if not t:
                num=4*S*p*(Q-p)
                l,h=num//(Q*Q),ceil_div(num,Q*Q)
            else:
                z=p*(base+t)+(Q-p)*(base-t); zl,zh=nlog(z)
                nl=p*c[0]+(Q-p)*d[0]-zh+z*12*LN2[0]
                nh=p*c[1]+(Q-p)*d[1]-zl+z*12*LN2[1]
                check(den[0]>0, 'numeric gate: den[0]>0')
                l,h=max(0,2*S*nl//den[1]),ceil_div(2*S*nh,den[0])
            if p in (0,Q//2,Q):
                exact=S if p==Q//2 else 0
                check(l<=exact<=h, 'numeric gate: l<=exact<=h')
                l=h=exact
            check(0<=l<=h<=2*S, 'numeric gate: 0<=l<=h<=2*S')
            row.append((l,h))
        rows.append(row)
    return x,rows


def chord_budget(x):
    check(8*ONE < 3*(ONE+ONE+ONE//2+ONE//6+ONE//24), 'numeric gate: 8*ONE < 3*(ONE+ONE+ONE//2+ONE//6+ONE//24)')
    for a,b in zip(x,x[1:]):
        if a>=Q//2: break
        if not a:
            check(b==1, 'numeric gate: b==1')
        else:
            check((b-a)**2<=min(4*a,4096), 'numeric gate: (b-a)**2<=min(4*a,4096)')
    # F(l) >= sum_{j=0}^63 l^(2j)/((2j+1)(2j+2)).
    for k in range(1024):
        power=ONE; lower=0
        for j in range(64):
            lower+=power//((2*j+1)*(2*j+2))
            power=power*k*k//(1024**2)
        check(3*(2048-k-1)*lower >= 2048*ONE, 'numeric gate: 3*(2048-k-1)*lower >= 2048*ONE')


def signed_debit(x):
    # Green integrals of a constant curvature on each short prior subpanel.
    n,m,unit=512,32,1<<26
    fv=[]
    for k in range(n):
        power=ONE;total=0
        for j in range(96):
            total+=power//((2*j+1)*(2*j+2));power=power*k*k//(n*n)
        fv.append(total)
    check(20*3*ONE <=13*8*fv[7*n//8], 'numeric gate: 20*3*ONE <=13*8*fv[7*n//8]')
    check(8*10<13*Q, 'numeric gate: 8*10<13*Q')
    cap=(147,130)
    for a,b in zip(x[1:64],x[2:65]):
        w=b-a
        lowers=[4*w*w*ONE*m*unit//(2*LN2[1]*(m*(Q-a)-j*w)) for j in range(m)]
        for k,fl in enumerate(fv):
            upper=[ceil_div(4*w*w*ONE*n*m*unit,fl*(n*Q*m-(k+1)*(m*(Q-2*a)-2*j*w))) for j in range(m)]
            for co,goal in ((upper,cap[0]),([max(0,u-l) for u,l in zip(upper,lowers)],cap[1])):
                right=sum((2*(m-j)-1)*v for j,v in enumerate(co));left=previous=0
                for j,v in enumerate(co):
                    left+=(2*j+1)*v;right-=(2*(m-j)-1)*v
                    node=(m-1-j)*left+(j+1)*right
                    check(100*(4*max(previous,node)+m*v)<=goal*8*m**3*unit, 'numeric gate: 100*(4*max(previous,node)+m*v)<=goal*8*m**3*unit')
                    previous=node
                check(previous==right==0, 'numeric gate: previous==right==0')


CHECK = r'''
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std; using L=long long;
const int N=129,T=128,S=1048576,D=384;
int x[N],l[N][T],h[N][T],raw[257][N][2];
L ceilq(L a,L b){return a/b+(a%b>0);}
void gate(int n,int m,int b,int c){
  vector<int> refs; for(int z=0;z<N;z++)if(x[z]>=1408&&x[z]<=2688&&x[z]%64==0)refs.push_back(z);
  for(int q=0;q<N;q++)for(int a=0;a<=q;a++)for(int z=max(a+1,q);z<N;z++){
    L u=x[z]-x[q],v=x[q]-x[a],d=u+v,E=0; array<L,T>j;
    for(int k=0;k<T;k++){
      E=max(E,u*h[a][k]+v*h[z][k]);
      j[k]=b*m*(d*h[q][k]-u*l[a][k]-v*l[z][k]);
    }
    L rhs=b*(n*E+(n+m)*d*D);bool ok=false;
    for(int r:refs){
      int k=0;for(;k<T;k++)if(c*m*d*l[r][k]-j[k]<rhs)break;
      if(k==T){ok=true;break;}
    }
    if(!ok)throw runtime_error("unpaid coalition chord");
  }
}
using Row=array<L,N>;
Row roof(Row a){
  int idx[N],cnt=0;for(int z=0;z<N;z++){
    while(cnt>=2){int i=idx[cnt-2],j=idx[cnt-1];
      if((a[j]-a[i])*(x[z]-x[j])>(a[z]-a[j])*(x[j]-x[i]))break;cnt--;}
    idx[cnt++]=z;}
  Row out;for(int k=1;k<cnt;k++){int i=idx[k-1],j=idx[k];for(int z=i;z<=j;z++)
    out[z]=ceilq((x[j]-x[z])*a[i]+(x[z]-x[i])*a[j],x[j]-x[i]);}return out;
}
void vertex(int s,int t){
  for(int mid=0;mid<T;mid++){Row left{},right{};
    for(int end=0;end<T;end++){Row a,b;for(int z=0;z<N;z++){
        a[z]=L(s)*h[z][mid]-80LL*l[z][end];b[z]=L(t)*h[z][end]-L(s)*l[z][mid];}
      auto aa=roof(a),bb=roof(b);for(int z=0;z<N;z++){
        left[z]=max(left[z],80LL*h[z][end]+aa[z]);right[z]=max(right[z],bb[z]);}}
    for(int z=0;z<N;z++)if(17*(left[z]+right[z]+L(80+s+t)*D)>12LL*(80+s+t)*S)
      throw runtime_error("unpaid common-middle strength vertex");
  }
}
void merge_price(){
  const int ns=4,weak[ns]={15,17,19,21};array<L,ns> bound{};
  for(int a=0;a<N-1;a++)for(int b=a+1;b<N;b++)for(int q=a;q<=b;q++){
    L u=x[b]-x[q],v=x[q]-x[a],d=u+v,top=0,bottom=2LL*S*d;
    for(int k=0;k<T;k++){
      top=max(top,d*h[q][k]-u*l[a][k]-v*l[b][k]);
      bottom=min(bottom,d*l[q][k]-u*h[a][k]-v*h[b][k]);
    }
    bottom=max(0LL,bottom);
    for(int j=0;j<ns;j++)bound[j]=max(bound[j],ceilq(1000000LL*
        (weak[j]*top-100*bottom+(100+weak[j])*d*D),100LL*d*S));
  }
  cout<<"Q80 weak-message replacement debit (ppm of m):";
  for(int j=0;j<ns;j++)cout<<" "<<weak[j]<<"/100:"<<bound[j];cout<<'\n';
  const int paid[]={19261,24251,29747,35757};
  for(int j=0;j<ns;j++)if(bound[j]>paid[j])throw runtime_error("weak-message budget exceeded");
}
int main(){for(int&i:x)cin>>i;for(auto&r:raw)for(auto&p:r)cin>>p[0]>>p[1];
 if(!cin||x[0]!=0||x[N-1]!=4096)return 2;
 for(int j=0;j<T;j++)for(int z=0;z<N;z++){int i=4*j-256,k=i+4;
  auto a=raw[abs(i)][i<0?N-1-z:z],b=raw[abs(k)][k<0?N-1-z:z];
  l[z][j]=min(a[0],b[0]);h[z][j]=max(a[1],b[1]);}
 gate(27,40,93,100);gate(69,100,37,40);
 vertex(54,0);vertex(27,27);vertex(80,0);vertex(80,80);merge_price();
 cout<<"Q80: both coalition strength strips and all four complementary vertices paid\n";
}
'''


class Real(ctypes.Structure):
    _fields_=[("precision",ctypes.c_long),("sign",ctypes.c_int),("exponent",ctypes.c_long),
              ("limb",ctypes.POINTER(ctypes.c_ulong))]


class Likelihood:
    def __init__(self):
        self.lib=ctypes.CDLL("libmpfr.so.6")
        ptr=ctypes.POINTER(Real); ui=ctypes.c_ulong; si=ctypes.c_long; i=ctypes.c_int
        for name,result,args in [("init2",None,(ptr,si)),("clear",None,(ptr,)),
           ("set_ui",i,(ptr,ui,i)),("div_ui",i,(ptr,ptr,ui,i)),("log",i,(ptr,ptr,i)),
           ("mul_ui",i,(ptr,ptr,ui,i)),("add",i,(ptr,ptr,ptr,i)),("div",i,(ptr,ptr,ptr,i)),
           ("get_si",si,(ptr,i)),("cmp_ui",i,(ptr,ui)),("number_p",i,(ptr,))]:
            f=getattr(self.lib,"mpfr_"+name);f.argtypes=args;f.restype=result
            setattr(self,name,f)
        self.n=[Real() for _ in range(7)]
        for v in self.n:self.init2(ctypes.byref(v),256)
        self.a=[ctypes.byref(v) for v in self.n]

    def close(self):
        for v in self.n:self.clear(ctypes.byref(v))

    def mass(self,at,t,k,rounding,base=65536):
        # Q*T times the column information; zero probabilities are not logged.
        n,d=base+t,base-t
        z=k*n+(4096-k)*d;v=self.a[at];scratch=self.a[6]
        self.set_ui(v,0,rounding)
        for p,a in ((k,n),(4096-k,d)):
            if not p*a:continue
            self.set_ui(scratch,4096*a,rounding);self.div_ui(scratch,scratch,z,rounding)
            self.log(scratch,scratch,rounding);self.mul_ui(scratch,scratch,p*a,rounding)
            self.add(v,v,scratch,rounding)
        check(self.number_p(v), 'numeric gate: self.number_p(v)')

    def kernels(self,grid,B):
        base=B*B
        rows=[]
        for j in range(B+1):
            t=2*B*j-j*j
            if t==0:
                row=[]
                for k in grid:
                    u=4*k*(4096-k)*RATE
                    row.append((u//(4096**2),-(-u//(4096**2))))
                check(3*(2*base-(2*B-1))>=4*base, 'numeric gate: 3*(2*base-(2*B-1))>=4*base')
                rows.append(row);continue
            for idx,r in ((0,3),(1,2)):self.mass(idx,t,2048,r,base)
            check(self.cmp_ui(self.a[0],0)>0, 'numeric gate: self.cmp_ui(self.a[0],0)>0')
            if j<B:
                nxt=2*B*(j+1)-(j+1)**2
                self.mul_ui(self.a[4],self.a[0],3*(2*base-nxt),3)
                check(self.cmp_ui(self.a[4],2*4096*t*t)>=0, 'numeric gate: self.cmp_ui(self.a[4],2*4096*t*t)>=0')
            row=[]
            for k in grid:
                if k in (0,2048,4096):
                    val=RATE if k==2048 else 0
                    row.append((val,val));continue
                for idx,r in ((2,3),(3,2)):
                    self.mass(idx,t,k,r,base)
                    check(self.cmp_ui(self.a[idx],0)>0, 'numeric gate: self.cmp_ui(self.a[idx],0)>0')
                    self.div(self.a[idx],self.a[idx],self.a[3-idx],r)
                    self.mul_ui(self.a[idx],self.a[idx],RATE,r)
                lo=self.get_si(self.a[2],3);hi=self.get_si(self.a[3],2)
                check(0<=lo<=hi<=2*RATE, 'numeric gate: 0<=lo<=hi<=2*RATE')
                row.append((lo,hi))
            rows.append(row)
        return rows


def signed_debit_directed(grid,calc):
    # Integrate successive second differences of a curvature majorant with zero end values.
    scale=1<<25; subdivisions=48
    samples=[512*j-j*j for j in range(257)]
    def fair(t,rd):
        if not t:return scale//2
        calc.mass(0,t,2048,rd);v=calc.a[0]
        calc.mul_ui(v,v,16*scale,rd);calc.div_ui(v,v,t*t,rd)
        return calc.get_si(v,rd)
    fair_low=[fair(t,3) for t in samples[:-1]]
    fair_top=fair(65536,2)
    check(20*3*scale<=13*8*fair(57344,3) and 80<=13*4096, 'numeric gate: 20*3*scale<=13*8*fair(57344,3) and 80<=13*4096')
    ceil=lambda t,d:-(-t//d)
    for a,b in zip(grid,grid[1:]):
        if not a or b>2048:continue
        m=subdivisions; dx=b-a
        pts=[m*a+i*dx for i in range(m)]
        lower=[(2*m*dx*dx*scale*scale)//(fair_top*(4096*m-z)) for z in pts]
        for idx,r in enumerate(samples[1:]):
            hi=[ceil(4*m*65536*scale*scale*dx*dx,fair_low[idx]*(4096*m*65536-r*(4096*m-2*z))) for z in pts]
            for ext,goal in ((hi,147),([max(0,u-l) for u,l in zip(hi,lower)],130)):
                turn=[u+v for u,v in zip(ext,ext[1:])]
                step=sum((m-i)*s for i,s in enumerate(turn,1));node=0
                for i,k in enumerate(ext):
                    nxt=node+step
                    check(100*(4*max(node,nxt)+m*k)<=8*m**3*scale*goal, 'numeric gate: 100*(4*max(node,nxt)+m*k)<=8*m**3*scale*goal')
                    node=nxt
                    if i+1<m:step-=m*turn[i]
                check(node==0, 'numeric gate: node==0')


def mesh():
    def cut(a,b):
        w=b-a
        if w==1 or (w<=64 and w*w<=4*a):
            return [a]
        m=(a+b)//2
        return cut(a,m)+cut(m,b)
    left=cut(0,2048)
    z=left+[2048]+[4096-k for k in reversed(left)]
    check(len(z)==129 and z[:2]==[0,1] and max(b-a for a,b in zip(z,z[1:]))==64, 'numeric gate: len(z)==129 and z[:2]==[0,1] and max(b-a for a,b in zip(z,z[1:]))==64')
    for a,b in zip(z,z[1:]):
        check(b-a==1 or (b-a)**2<=4*min(a,4096-b), 'numeric gate: b-a==1 or (b-a)**2<=4*min(a,4096-b)')
    return z


GATE=r'''
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
#include <stdexcept>
#include <vector>
using namespace std;using Z=long long;
const int N=129,B=256;int ticks[N];struct Pair{int low,high;};Pair f[B][N];
Z floorz(Z a,Z b){return a/b-(a%b<0);}
void disjoint(int vnum,int vden,int pn,int pd){
 vector<int> ref;for(int z=0;z<N;z++)if(ticks[z]>=1280&&ticks[z]<=2816)ref.push_back(z);
 int paid=0;
 for(int i=0;i<N-1;i++)for(int j=i+1;j<N;j++){
  int width=ticks[j]-ticks[i];
  for(int z=i;z<=j;z++){
   Z strong[B],weak=0;int b=ticks[z]-ticks[i],a=width-b;
   for(int t=0;t<B;t++){const auto& y=f[t];
    strong[t]=y[z].high-floorz(Z(a)*y[i].low+Z(b)*y[j].low,width);
    weak=max(weak,-floorz(-Z(a)*y[i].high-Z(b)*y[j].high,width));}
   vector<int> admissible=ref;
   for(int t=0;t<B&&!admissible.empty();t++){
    Z bill=pn*(vden*strong[t]+vnum*weak+384LL*(vden+vnum));
    admissible.erase(remove_if(admissible.begin(),admissible.end(),[&](int k){
      return Z(f[t][k].low)*pd*vden<bill;}),admissible.end());
   }
   if(admissible.empty())throw runtime_error("no common unicast at both-atom split");paid++;
  }
 }
 if(paid!=N*(N-1)*(N+4)/6)throw runtime_error("missing split");
}
using Row=array<Z,N>;
Row pooled(const Row&y){
 struct Seg{int start,end,dx;Z dy;};vector<Seg> st;
 for(int j=1;j<N;j++){
  Seg v={j-1,j,ticks[j]-ticks[j-1],y[j]-y[j-1]};
  while(!st.empty()&&st.back().dy*v.dx<=v.dy*st.back().dx){
   auto a=st.back();st.pop_back();v={a.start,v.end,a.dx+v.dx,a.dy+v.dy};}
  st.push_back(v);}
 Row out;for(auto a:st)for(int z=a.start;z<=a.end;z++)
   out[z]=y[a.start]-floorz(-a.dy*(ticks[z]-ticks[a.start]),a.dx);
 return out;
}
void complementary(int y,int z,int den){
 for(int m=0;m<B;m++){
  Row tail{};for(int c=0;c<B;c++){Row d;
   for(int k=0;k<N;k++)d[k]=Z(z)*f[c][k].high-Z(y)*f[m][k].low;
   auto h=pooled(d);for(int k=0;k<N;k++)tail[k]=max(tail[k],h[k]);}
  for(int a=0;a<B;a++){Row d;for(int k=0;k<N;k++)d[k]=Z(y)*f[m][k].high-Z(den)*f[a][k].low;
   auto h=pooled(d);for(int k=0;k<N;k++){
    Z sum=Z(den)*f[a][k].high+h[k]+tail[k]+384LL*(den+y+z);
    if(sum*17>12LL*(den+y+z)*1048576)throw runtime_error("strength invoice exceeded");}}
 }
}
void deletion(){
 const int n[]={15,17,19,21};array<Z,4> answers{};
 for(int l=0;l<N-1;l++)for(int r=l+1;r<N;r++){
  int width=ticks[r]-ticks[l];
  for(int q=l;q<=r;q++){
   int b=ticks[q]-ticks[l],a=width-b;Z high=0,low=2*1048576;
   for(auto& col:f){
    Z lo=floorz(Z(a)*col[l].low+Z(b)*col[r].low,width);
    Z hi=-floorz(-Z(a)*col[l].high-Z(b)*col[r].high,width);
    high=max(high,col[q].high-lo);low=min(low,col[q].low-hi);
   }
   for(int j=0;j<4;j++){
    Z cost=Z(n[j])*high-100*max(Z(0),low)+(100+n[j])*384;
    answers[j]=max(answers[j],-floorz(-cost*1000000,100LL*1048576));
   }
  }
 }
 printf("MPFR-256 weak-to-strong replacement upper (ppm of m):");
 for(int j=0;j<4;j++)printf(" %d/100:%lld",n[j],answers[j]);puts("");
 const int cap[]={19205,24206,29703,35722};
 for(int j=0;j<4;j++)if(answers[j]>cap[j])throw runtime_error("replacement debit");
}
int main(){for(int&i:ticks)if(scanf("%d",&i)!=1)return 2;
 for(auto& row:f)for(auto& u:row)if(scanf("%d%d",&u.low,&u.high)!=2||u.low>u.high)return 2;
 disjoint(27,40,93,100);disjoint(69,100,37,40);
 complementary(27,0,40);complementary(27,27,80);complementary(1,0,1);complementary(1,1,1);deletion();
 puts("MPFR-256: both chord covers and complementary ordered paths paid");
}
'''
# END NUMERIC KERNELS


def two_inputs():
    series, directed = Qlog(), Mlog()
    try:
        arc = make(series)
        check(arc == make(directed), "triangular grid: distinct arithmetic inputs")
        comparison_control(series)
        comparison_control(directed)
        spectral_strips(series)
        spectral_strips(directed)
    finally:
        directed.close()
    polar = build(Series())
    directed = Directed()
    try:
        ref = build(directed)
    finally:
        directed.close()
    check(len(polar) == len(ref) == 402, "square grid: table height")
    for i, (a, b) in enumerate(zip(polar, ref)):
        check(len(a) == len(b), "square grid: table width")
        if i <= 144:
            check(a[2:] == b[2:], "square grid: distinct unit dictionaries")
        for j in range(0, 2 if i <= 144 else len(a), 2):
            a[j], a[j + 1] = min(a[j], b[j]), max(a[j + 1], b[j + 1])
    return arc, polar


# Closed products: three moment triangles and a strength triangle, in 2^-22 units.
FACE_PRODUCTS = {
    "A": (((167936, 1054528), (172032, 1039488), (180224, 1042176)),
          ((-3244032, 3634944), (-3244032, 3610624), (-3227648, 3634944)),
          ((3784704, 3732224), (3801088, 3707904), (3801088, 3732224)),
          ((3598336, 3598336), (3600384, 3596288), (3600384, 3600384))),
    "B": (((0, 131072), (8192, 100992), (12288, 118720)),
          ((-3989504, 4109184), (-3997696, 4097024), (-3989504, 4097024)),
          ((0, 4063232), (-8192, 4033152), (0, 4030464)),
          ((3962880, 3831808), (3964928, 3833856), (3962880, 3833856))),
    "C": (((335872, 142976), (331776, 125248), (344064, 112896)),
          ((-3440640, 3561984), (-3448832, 3561984), (-3448832, 3549824)),
          ((909312, 3472384), (917504, 3472384), (909312, 3442304)),
          ((3932160, 3930112), (3934208, 3930112), (3932160, 3932160))),
    "D": (((98304, 1179136), (90112, 1176448), (102400, 1164096)),
          ((-3530752, 3622784), (-3530752, 3610624), (-3522560, 3610624)),
          ((3194880, 3343104), (3211264, 3343104), (3203072, 3355264)),
          ((3739648, 3502080), (3741696, 3504128), (3739648, 3504128))),
    "E": (((978944, 1532224), (983040, 1547264), (983040, 1517184)),
          ((2916352, 3926784), (2916352, 3902464), (2908160, 3914624)),
          ((-3358720, 3537664), (-3350528, 3525504), (-3350528, 3537664)),
          ((3979264, 3336192), (3977216, 3336192), (3977216, 3334144))),
}

# Root, relative masses, branches (mean, left owner, right owner, left, right), basis points.
FACE_TREES = {
    "A": (2048, (1, 1), ((1280, 2, 0, 384, 2816), (2816, 0, 1, 1280, 3712)), 9355),
    "B": (2304, (2, 11), ((896, 2, 0, 256, 1792), (2560, 0, 1, 1280, 3712)), 9333),
    "C": (2176, (1, 3), ((1024, 2, 0, 256, 2048), (2560, 0, 1, 1152, 3712)), 9483),
    "D": (2176, (6, 11, 1), ((1152, 2, 0, 384, 2560), (2688, 0, 1, 1152, 3712),
                             (2688, 0, 1, 1280, 3712)), 9347),
    "E": (1920, (215, 84, 13), ((1408, 1, 0, 384, 2560), (3072, 0, 2, 1408, 3712),
                                (2944, 0, 2, 1408, 3712)), 9381),
}


def barycentric(triangle, x, y, scale=1):
    (a, b), (c, d), (e, f) = triangle
    det = (c - a) * (f - b) - (e - a) * (d - b)
    s = (x - scale * a) * (f - b) - (y - scale * b) * (e - a)
    t = (c - a) * (y - scale * b) - (d - b) * (x - scale * a)
    return (scale * det - s - t, s, t), det


def face_price(points, triangle):
    """Choose slopes by barycentric pivots; reprice the intercept at every name."""
    x, y = map(sum, zip(*triangle))
    for j in range(1, len(points) - 1):
        base = (0, j, len(points) - 1)
        w, det = barycentric([points[k] for k in base], x, y, 3)
        if points[j][0] and min(w) > 0 and det > 0:
            break
    else:
        raise ArithmeticError("no strictly interior mixture of nonzero tilt knots")

    def upper(values):
        if min(values) == max(values):
            return F(values[0])
        ids, seen = list(base), set()
        while tuple(ids) not in seen:
            seen.add(tuple(ids))
            tri = [points[k] for k in ids]
            weights, den = barycentric(tri, x, y, 3)
            check(den > 0 and min(weights) >= 0, "invalid spectral pivot")
            (x0, y0), (x1, y1), (x2, y2) = tri
            a, b, c = (values[k] for k in ids)
            u = (b - a) * (y2 - y0) - (c - a) * (y1 - y0)
            v = (x1 - x0) * (c - a) - (x2 - x0) * (b - a)
            residual = [den * h - u * s - v * t for h, (s, t) in zip(values, points)]
            entering = max(range(len(points)), key=residual.__getitem__)
            intercept = residual[entering]
            if intercept == residual[ids[0]]:
                return F(intercept + max(u * s + v * t for s, t in triangle), den)
            direction, _ = barycentric(tri, *points[entering])
            leaving = min((k for k in range(3) if direction[k] > 0),
                          key=lambda k: (F(weights[k], direction[k]), ids[k]))
            ids[leaving] = entering
        raise ArithmeticError("cycling spectral pivots")

    return upper


def closed_faces(grid, coarse):
    unit = 1 << 22
    i, j = grid.index(512), grid.index(3584)
    skew = [sum(row[i]) - sum(row[j]) for row in coarse]
    even = [sum(row[i]) + sum(row[j]) for row in coarse]
    names = [64 * ((65536 * s + skew[-1] // 2) // skew[-1]) for s in skew]
    check(names == sorted(names) and names[0] == 0 and names[-1] == unit, "skew calibration")
    width = even[-1] - even[0]
    levels = []
    for k in range(5):
        h = next(z for z, x in enumerate(names) if 4*x >= k*unit)
        levels.append((256 * (even[h] - even[0]) + width // 2) // width)
    check(levels == [0, 21, 80, 161, 256], "calibrated polygon")
    points = []
    for x in [-v for v in names[:0:-1]] + names:
        k = min(3, 4 * abs(x) // unit)
        extra = (4 * abs(x) - k * unit) * (levels[k+1] - levels[k])
        check(extra % 256 == 0, "integral moment name")
        points.append((x, (unit * levels[k] + extra) // 256))
    signed = [r[::-1] for r in coarse[:0:-1]] + coarse
    wide = []
    for k in range(len(signed)):
        adjacent = signed[max(0, k-1):k+2]
        wide.append([(min(a for a, b in col), max(b for a, b in col)) for col in zip(*adjacent)])

    check(FACE_PRODUCTS.keys() == FACE_TREES.keys(), "missing local tree")
    for name, box in FACE_PRODUCTS.items():
        check(all(barycentric(face, 0, 0)[1] for face in box), "degenerate face")
        check(all(0 <= t <= s <= unit for s, t in box[3]), "invalid strength face")
        check(0 < sum(t for s, t in box[3]) < sum(s for s, t in box[3]) < 3*unit,
              "strict ordering at center")
        price = [face_price(points, face) for face in box[:3]]
        strengths = [(F(1),)] + [tuple(F(v, unit) for v in col) for col in zip(*box[3])]

        def upper(arm, row):
            den = math.lcm(*(c.denominator for c in row.values()))
            terms = [(grid.index(p), int(c*den)) for p, c in row.items() if c]
            values = [sum(c * band[z][c > 0] for z, c in terms) for band in wide]
            h = price[arm](values) / den
            return max(r * h for r in strengths[arm])

        high = [[upper(k, {p: 1}) for p in grid] for k in range(3)]
        low = [[-upper(k, {p: -1}) for p in grid] for k in range(3)]

        def roof(i, j, weight=1):
            return nodal_roof(grid, [weight * h - l for h, l in zip(high[i], low[j])])

        fee = F(3 * S, 2 * Q) * sum(max(r) for r in strengths)
        if name == "B":
            paths = []
            for k in range(3):
                i, j = (v for v in (1, 2, 0) if v != k)
                paths.append([sum(row) for row in zip(high[i], roof(j, i), roof(k, j, F(7, 8)))])
            ceiling = max(map(sum, zip(*paths))) * F(8, 23) + fee
        else:
            legs = [nodal_roof(grid, [v + (h - l)/2 for v, h, l in zip(roof(0, j), high[j], low[0])])
                    for j in (1, 2)]
            ceiling = max(a+b+(c+d)/2 for a, b, c, d in zip(*legs, high[1], high[2])) + fee + F(3*S, 2*Q)
            if name == "D":
                paths = [[sum(row) for row in zip(high[i], roof(j, i), roof(k, j))]
                         for i, j, k in permutations(range(3))]
                ordinary = max(min(max(row[z:z+2]) for row in paths) for z in range(len(grid)-1))
                ceiling = min(ceiling, ordinary + fee)

        root, nums, branches, goal = FACE_TREES[name]
        masses = [F(x, sum(nums)) for x in nums]
        check(root in grid and len(nums) == len(branches) and min(masses) > 0
              and sum(m * b[0] for m, b in zip(masses, branches)) == root, "local root")
        bills = []
        for d in range(3):
            choices = [(d,) if d in (i, j) else (i, j) for _, i, j, _, _ in branches]
            for elected in product(*choices):
                # Upper-bound the negative of each entire decoder form.
                rows = [{}, {}, {}]
                rows[d][root] = -1
                for m, (z, i, j, a, b), e in zip(masses, branches, elected):
                    check(i != j and 0 <= i < 3 and 0 <= j < 3 and a < z < b
                          and {a, z, b} <= set(grid), "local branch")
                    left = m * F(b-z, b-a)
                    for arm, p, c in ((d, z, m), (e, z, -m), (e, a, left), (e, b, m-left),
                                      (i, a, -left), (j, b, left-m)):
                        rows[arm][p] = rows[arm].get(p, 0) + c
                bills.append(-sum(upper(k, r) for k, r in enumerate(rows)))
        lower = min(bills)
        check(10000 * lower > goal * ceiling > 0, f"underpaid local product {name}")
        print(f"Restricted {name}: L >= {lower*10**9//S}/1e9, U <= {-(-ceiling*10**9//S)}/1e9, "
              f"floor ppm {10**6*lower//ceiling}", flush=True)


def surround(grid, coarse, fine):
    """All priors share the same coarse weights, before any plane is chosen."""
    check(len(coarse) == 257 and len(fine) == 1025 and fine[::4] == coarse,
          "inconsistent nested tilt meshes")
    worst = F(0)
    for i in range(0, 1024, 4):
        # d_j = 1 - ((1024-j)/1024)^2. Interpolate in tilt, not index.
        width = (1024 - i)**2 - (1020 - i)**2
        for j in range(i + 1, i + 4):
            r = (1024 - i)**2 - (1024 - j)**2
            l = width - r
            error = 0
            for z in range(len(grid)):
                a, b, c = coarse[i // 4][z], coarse[i // 4 + 1][z], fine[j][z]
                error = max(error, l * a[0] + r * b[0] - width * c[0],
                            width * c[1] - l * a[1] - r * b[1])
            worst = max(worst, F(error, width))
    fee = F(27 * S, 4 * 1024**2)
    # Replace F-reweighted interpolation by ordinary interpolation in tilt.
    # The derivative of the first 1024 nonconstant terms sums to <= H_1024/2.
    jump = max(max(v[1]-u[0], u[1]-v[0]) for a, b in zip(fine, fine[1:]) for u, v in zip(a, b))
    check(sum(F(1, j) for j in range(1, 1025)) < 8, "harmonic sum")
    remap = F(jump, 2) * (F(8, 1024) + F(1, 4096))
    check(worst <= F(117, 10) and jump <= 444 and remap < 2 and worst + fee + remap <= 32,
          "insufficient continuous tilt allowance")
    print(f"Three-receiver tilt collar: {worst} + {fee} + {remap} <= 32 ticks of 2^-20", flush=True)
    wide = []
    for row in coarse:
        band = []
        for p, (lo, hi) in zip(grid, row):
            if p in (0, Q // 2, Q):
                check(lo == hi == (S if p == Q // 2 else 0), "anchor")
            else:
                lo, hi = lo - 32, hi + 32
            check(0 <= lo <= hi <= 2 * S, "unclipped collar")
            band.append((lo, hi))
        wide.append(band)
    return wide


def text_rows(rows):
    return ("\n".join(" ".join(map(str, row)) for row in rows) + "\n").encode("ascii")


def pack(rows):
    return text_rows([v for pair in row for v in pair] for row in rows)


def compile_cpp(work, name, source, *, search=False, native=False):
    path = work / name
    opts = ["-march=native"] if native else []
    if search:
        opts.extend(["-ffp-contract=off", "-fno-strict-overflow"])
    else:
        opts.extend(["-fsanitize=signed-integer-overflow", "-fno-sanitize-recover=all"])
    subprocess.run(["g++", "-x", "c++", "-std=c++17", "-O3", "-pipe", *opts,
                    "-", "-o", path], input=source.encode("ascii"), check=True)
    return path


def three_inputs(work):
    grid, coarse = table(256)
    subgrid, fine = table(1024)
    check(grid == subgrid == mesh(), "prior grids disagree")
    check([grid.index(i * Q // 8) for i in range(9)] == [0, 32, 48, 56, 64, 72, 80, 96, 128],
          "closed group boundaries")
    check(sum((len(grid) - h) * (h + 1) for h in range(1, len(grid))) == 366016,
          "number of nodal chords with a marked mean")
    chord_budget(grid)
    signed_debit(grid)
    direct = Likelihood()
    try:
        peer = direct.kernels(grid, 256)
        check(coarse == peer and fine == direct.kernels(grid, 1024), "Q80/MPFR tilt mismatch")
        signed_debit_directed(grid, direct)
    finally:
        direct.close()
    gridline = text_rows([grid])
    qgate = compile_cpp(work, "chords", CHECK)
    subprocess.run([qgate], input=gridline + pack(coarse), check=True)
    raw = [r[::-1] for r in peer[:0:-1]] + peer
    bins = [[(min(l, u), max(h, v)) for (l, h), (u, v) in zip(raw[i], raw[i + 2])]
            for i in range(0, 512, 2)]
    mgate = compile_cpp(work, "pooled", GATE)
    subprocess.run([mgate], input=gridline + pack(bins), check=True)
    closed_faces(grid, coarse)
    band = surround(grid, coarse, fine)
    return text_rows([[len(grid), 256, Q, S]]) + gridline + pack(band)


def two_covers(work, inputs):
    for name, src, data, last, strip, bits in [
        ("triangular", ARC, inputs[0], "arc 3 leaves", "arc98 3 leaves", 30),
        ("square", POLAR, inputs[1], "polar 0 domains", "polar98 2 domains", 33),
    ]:
        verifier = compile_cpp(work, name, src, native=True)
        numeric = text_rows(data)
        for command, count, prefix in (([verifier, "strip"], 3, strip), ([verifier], 4, last)):
            out = subprocess.run(command, input=numeric, stdout=subprocess.PIPE,
                                 check=True).stdout.decode("ascii").splitlines()
            check(len(out) == count and out[-1].startswith(prefix), f"incomplete {name} cover")
            check(F(int(out[-1].split()[-1]), 1 << bits) >= PAIR_RESERVE,
                  f"{name}: insufficient uniform rounding reserve")
            print(f"K=2 {name}: {out[-1]}", flush=True)


def three_cover(work, data, start, end, *, higher=False):
    # Producer and judge are separate processes. Only the judge may accept.
    producer = compile_cpp(work, "propose", OFFER, search=True, native=True)
    reader = compile_cpp(work, "read", READER, native=True)
    numeric = work / "ordinates"
    numeric.write_bytes(data)
    goal = 186 if higher else 185
    ranges = ([(0, 3), (192, 195), (224, 232), (232, 240), (240, 256)] if higher else
              [(a, min(end, a + 16)) for a in range(start, end, 16)])
    counts = [0, 0, 0]
    for a, b in ranges:
        args = [str(goal), str(a), str(b)]
        with numeric.open("rb") as inp, subprocess.Popen(
                [producer, *args, "64"], stdin=inp, stdout=subprocess.PIPE) as sender:
            try:
                out = subprocess.run([reader, numeric, *args], stdin=sender.stdout,
                                     stdout=subprocess.PIPE, check=True).stdout.decode("ascii").strip()
            finally:
                sender.stdout.close()
            check(sender.wait() == 0, f"producer failed [{a},{b})")
        check(out.startswith(f"PEER target={goal} tables=1 sections={b-a} ") and out.endswith(" open=0"),
              f"incomplete proof [{a},{b})")
        fields = dict(re.findall(r"(\w+)=(\d+)", out))
        n, l, w = (int(fields[k]) for k in ("nodes", "leaves", "grouped_witnesses"))
        check(n == 2 * l - roots(a, b) and w > 0, "wrong closed root count")
        counts = [x + y for x, y in zip(counts, (n, l, w))]
        print(f"[{a},{b}) {out}", flush=True)
    scope = "38 sectors at 186/200" if higher else f"[{start},{end})"
    print(f"Compact reproof {scope}: nodes={counts[0]} leaves={counts[1]} "
          f"grouped_witnesses={counts[2]} open=0", flush=True)


def original(directory, records, start, end):
    pins = {
        "k320_K20_07_185.json": hashlib.sha256(INDEX.encode()).hexdigest(),
        "k320_K20_07_q80.py": "ab90bc0416697369e14c3571700ff750cb4296d9973bca97a43b20945f435703",
        "k320_K20_07_mpfr.py": "6ab50ad260e829aaeb2bd20e86e16d64155d79b95f6c5116ac86708e99dd64ed",
        "swX06_cover.py": "f707d01c51b687a88a37e826c9b9bc97b0e9b15e53db29f577e106c538b806cf",
        "swX06_reader.py": "ce70240b2cd7c93b697bd15b3541731203c82f98a5197b09e4c782bc2f133bc3",
        "swW03_numbers.py": "3f1ef5d43ce829eaf5a6221a4b285b06fdc4f7c6429f42ab7909f0bade05da1f",
        "swW03_cover.py": "f7e55cfe61e22646558db8ebaed100a91bb63337410bbd3d31f3b585e9697217",
        "swW03_replay.py": "7a625fe3da20cc35e90718b53ca1ada1283285e12e3a9222fa792f521d154193",
    }
    for name, digest in pins.items():
        check(hashlib.sha256((directory / name).read_bytes()).hexdigest() == digest,
              f"unrecognized edition: {name}")
    selected = [r for r in records if start <= r[0] and r[1] <= end]
    check(selected and (selected[0][0], selected[-1][1]) == (start, end),
          "historical range must align with the deposited index")
    # The originals use Python assertions. Do not propagate optimization.
    python = [sys.executable, "-B", "-I"]
    cmd = [*python, directory / "k320_K20_07_q80.py", "--replay"]
    judge = [*python, directory / "k320_K20_07_mpfr.py", "--replay"]
    pair = ["--pair", "--vertical", "0", "32", "190"]
    with tempfile.TemporaryFile(dir=os.environ["TMPDIR"]) as log, subprocess.Popen(
            [*cmd, *pair], stdout=subprocess.PIPE, stderr=log) as sender:
        try:
            receipt = subprocess.run([*judge, *pair], stdin=sender.stdout, stdout=subprocess.PIPE,
                                     text=True, check=True).stdout.strip()
        finally:
            sender.stdout.close()
        status = sender.wait()
        log.seek(0)
        transcript = log.read().decode()
        check(status == 0 and re.search(
            r"^target=190 range=\[0,32\) sections=32 nodes=767020 leaves=383559 roots=98 .* open=0$",
            transcript, re.M), f"pair producer rejected: {transcript}")
    check(receipt.startswith("PEER target=190 tables=1 sections=32 nodes=767020 leaves=383559 "
                             "grouped_witnesses=440255 ") and receipt.endswith(" open=0"),
          "wrong independent pair receipt")
    print(receipt, flush=True)
    with subprocess.Popen([*cmd, "--cover-185", str(start), str(end)],
                          stdout=subprocess.PIPE, text=True) as replay:
        for a, b, _, n, l, bills in selected:
            line = replay.stdout.readline().strip()
            check(line.startswith(f"[{a},{b}) PEER target=185 tables=1 sections={b-a} nodes={n} leaves={l} ")
                  and f" grouped_witnesses={bills} " in line and line.endswith(" open=0"),
                  f"missing or changed historical receipt [{a},{b}): {line}")
            print(line, flush=True)
        end_marker = f"replayed {len(selected)} complete ranges [{start},{end}); open=0"
        check(replay.stdout.read().splitlines() == [end_marker], "bad historical end marker")
        check(replay.wait() == 0, "historical replay failed")
        print(end_marker)


# BEGIN INTEGER READERS AND UNTRUSTED PROPOSALS
# Common proposal engine; no floating payment is accepted.
PROPOSE_TWO = r'''
#define REPLAY
#include <bits/stdc++.h>
using namespace std;
#ifndef HALF
#define HALF 100
#endif
#ifndef AM
#define AM 160
#endif
constexpr int N=HALF, D=2*N+1, M=AM,K=2*M+1;
using Row=array<double,D>;
using S=array<double,K>;
double rho=.9751,tax=1.5/N/(N+1.),angpad=.000035;
Row p;
S x,v,w,t,mid;
array<Row,K> T;
array<S,D> W;
double ell(double x){return x<=0?0:x*log2(x);}
double k0(double t,double p){return (1-p)*ell(1-t)+p*ell(1+t)-ell(1+t*(2*p-1));}
int near(double u){
 int i=lower_bound(p.begin(),p.end(),u)-p.begin();
 return i==0?0:i==D?D-1:abs(p[i]-u)<abs(p[i-1]-u)?i:i-1;
}
void init(){
#ifdef SQUARE
 tax=1.5/N/N;
 for(int i=0;i<=N;i++)p[2*N-i]=1-(p[i]=double(i)*i/(2.*N*N));
#else
 for(int i=0;i<=N;i++)p[2*N-i]=1-(p[i]=double(i)*(i+1)/(2.*N*(N+1)));
#endif
 int b=near(.18),a=near(.052);
 for(int j=0;j<K;j++){
  t[j]=(j<M?-1.:1.)*(1-pow(double(min(j,2*M-j))/M,2));
  mid[j]=k0(t[j],.5);
  for(int i=0;i<D;i++)W[i][j]=T[j][i]=j==M?4*p[i]*(1-p[i]):k0(t[j],p[i])/mid[j];
  x[j]=T[j][b]-T[j][2*N-b];
  v[j]=T[j][b]+T[j][2*N-b];
  w[j]=T[j][a]-T[j][2*N-a];
 }
 double x1=x.back(),v0=v[M],v1=v.back(),w1=w.back();
 for(int i=0;i<K;i++){
  x[i]/=x1;v[i]=(v[i]-v0)/(v1-v0);w[i]=(w[i]-w1*x[i])*20;
 }
}
struct Point{
 double x,v,w;
};
struct Plane {
 double a,b,c,d;
 double operator()(Point p)const{return a+b*p.x+c*p.v+d*p.w;}
};
vector<Plane> ov,wlows,whigh;
void fan(){
 for(int i=0;i<K-1;i++){
  double slope=(v[i+1]-v[i])/(x[i+1]-x[i]),h=1.;
  for(int j=0;j<K;j++)h=min(h,v[j]-slope*x[j]);
  ov.push_back({h,slope,0,0});
  for(int s:{0,K-1})if(s!=i&&s!=i+1){
   double z=(w[i+1]-w[i])/(x[i+1]-x[i]);
   double c=(w[s]-w[i]-z*(x[s]-x[i]))/(v[s]-v[i]-slope*(x[s]-x[i]));
   double b=z-c*slope;
   if(abs(c)>200||abs(b)>200)continue;
   double l=1000,r=-1000;
   for(int j=0;j<K;j++){
    double u=w[j]-b*x[j]-c*v[j];
    l=min(l,u);r=max(r,u);
   }
   wlows.push_back({l,b,c,0});whigh.push_back({r,b,c,0});
  }
 }
}
Plane best(const vector<Plane>& set,Point p,int s){
 Plane r=set[0];
 for(auto &f:set)if(s*f(p)<s*r(p))r=f;
 return r;
}
template<int dim> struct Linear{
 int B[dim];
 double inv[dim][dim]{};
 Point aim;
 double orient;
 bool prepare(Point q){
  aim=q;
  int a=lower_bound(x.begin(),x.end(),q.x)-x.begin();
  a=clamp(a,1,K-1);
  if constexpr(dim==3){
   if(q.x>=0)B[0]=0,B[1]=a-1,B[2]=a;
   else B[0]=K-1,B[1]=a-1,B[2]=a;
   for(int i=0;i<dim;i++)inv[i][i]=1;
   if(!inverse())return false;
   for(int k=0;k<K;k++){
    double u[3]={1,q.x,q.v};
    double mn=0;int r=-1;
    for(int i=0;i<dim;i++){
     double z=0;for(int j=0;j<dim;j++)z+=inv[i][j]*u[j];
     if(z<mn)r=i,mn=z;
    }
    if(mn>=-1.e-8)return true;
    if(q.x>=0){if(B[2]==K-1)return false;B[1]++;B[2]++;}
    else {if(B[1]==0)return false;B[1]--;B[2]--;}
    if(!inverse())return false;
   }
  }else{
   B[0]=0;B[1]=K-1;
   for(int i=1;i<K-2;i++){
    if((w[i]-q.w*(1-v[i])/(1-q.v))*(w[i+1]-q.w*(1-v[i+1])/(1-q.v))>.00000001)continue;
    B[2]=i;B[3]=i+1;
    if(!inverse())continue;
    bool ok=true;
    for(int i=0;i<dim;i++)if(inv[i][0]+inv[i][1]*q.x+inv[i][2]*q.v+inv[i][3]*q.w< -1.e-7)ok=false;
    if(ok)return true;
   }
  }
  return false;
 }
 bool inverse(){
  double f[dim][2*dim]={};
  for(int i=0;i<dim;i++){
   int j=B[i];f[0][i]=1;f[1][i]=x[j];f[2][i]=v[j];if constexpr(dim==4)f[3][i]=w[j];f[i][i+dim]=1;
  }
  for(int a=0;a<dim;a++){
   int h=a;
   for(int i=a+1;i<dim;i++)if(abs(f[i][a])>abs(f[h][a]))h=i;
   if(abs(f[h][a])<1.e-14)return false;
   if(h!=a)swap(f[a],f[h]);
   double s=1/f[a][a];
   for(int j=a;j<2*dim;j++)f[a][j]*=s;
   for(int i=0;i<dim;i++)if(i!=a){
    double s=f[i][a];for(int j=a;j<2*dim;j++)f[i][j]-=s*f[a][j];
   }
  }
  for(int i=0;i<dim;i++)for(int j=0;j<dim;j++)inv[i][j]=f[i][j+dim];
  return true;
 }
 Plane fit(const S& y,double sign){
  Plane ans={};double best=1e100;
  for(int it=0;it<22;it++){
   double d[4]={};
   for(int j=0;j<dim;j++)for(int a=0;a<dim;a++)d[j]+=y[B[a]]*inv[a][j];
   double maxgap=-1e100;int col=-1;
   for(int i=0;i<K;i++){
    double gap=sign*(y[i]-d[1]*x[i]-d[2]*v[i]-d[3]*w[i]);
    if(gap>maxgap)maxgap=gap,col=i;
   }
   Plane pl={sign*maxgap,d[1],d[2],d[3]};
   if(sign*pl(aim)<best)best=sign*pl(aim),ans=pl;
   if(maxgap-sign*d[0]<1.e-10)break;
   int r=-1;double ratio=1e100;
   for(int a=0;a<dim;a++){
    double u=inv[a][0]+inv[a][1]*x[col]+inv[a][2]*v[col];
    double f=inv[a][0]+inv[a][1]*aim.x+inv[a][2]*aim.v;
    if constexpr(dim==4)u+=inv[a][3]*w[col],f+=inv[a][3]*aim.w;
    if(u>1.e-9&&f<ratio*u)r=a,ratio=f/u;
   }
   if(r<0||B[r]==col)break;
   B[r]=col;
   if(!inverse()){cerr<<"singular\n";exit(3);}
  }
  return ans;
 }
};
struct Arm{
 Row l,h;
 Point q;
 double fund;
 int id;
};
struct Ivl {double l,h;double m()const{return (l+h)/2;} double len()const{return h-l;}};
struct Box{
 Ivl a,b,c;
 auto key()const{return array<double,6>{a.l,a.h,b.l,b.h,c.l,c.h};}
};
struct Sketch {
 Plane vl,l0,h0,cost;
 int gamma=0;
 array<Plane,D> lo,hi;
};
map<array<double,6>,Sketch> hints;
int ids=0;
using List=vector<Arm>;
map<array<double,6>,List> boxes;
List& generate(Box box){
 auto key=box.key();
 auto& list=boxes[key];if(!list.empty())return list;
 auto& hint=hints[key];
 auto [A,B,C]=box;
 double xc=A.m();
 int i=clamp(int(lower_bound(x.begin(),x.end(),xc)-x.begin()),1,K-1);
 double slope=(v[i]-v[i-1])/(x[i]-x[i-1]);
 double ic=v[i]-slope*x[i];
 for(int j=0;j<K;j++)ic=min(ic,v[j]-slope*x[j]);
 auto vy=[&](double u,double d){return (ic+slope*u)*(1-d)+d;};
 double vc=vy(xc,B.m());
 Linear<3> base;
 if(!base.prepare({xc,vc,0})){cerr<<"no center\n";exit(2);}
 Plane wl=base.fit(w,-1),wh=base.fit(w,1);
 auto make=[&](double a,double b,double c){
  Point q={a,vy(a,b),0};q.w=(1-c)*wl(q)+c*wh(q);return q;
 };
 Point q=make(xc,B.m(),C.m());
 Linear<4> lp;
 if(!lp.prepare(q)){
  cerr<<"missing center "<<q.x<<" "<<q.v<<" "<<q.w<<" "<<wl(q)<<" "<<wh(q)<<endl;
  exit(2);
 }
 Plane cash={1,0,0,0}; double bestfund=1;
 for(double s:{.0,.15,.35,.50,.65,.8,1.,1.3,1.7,2.,2.5,3.,4.,6.,9.,13.,20.,30.,50.,80.}){
  S cost;
  double g=xc>=0?s:-s;
  for(int j=0;j<K;j++){
    double u=t[max(0,j-1)],z=t[min(K-1,j+1)];
    double lm=1+min(g*u,g*z);
    double mm=max(mid[max(0,j-1)],mid[min(K-1,j+1)]);
#ifdef SQUARE
    cost[j]=lm>=0?min(200.,lm/mm):j==M?-.35*s*s:max(-.35*s*s,lm/(min(mid[max(0,j-1)],mid[min(K-1,j+1)])));
#else
    cost[j]=lm>=0?min(200.,lm/mm):max(-.35*s*s,lm/(min(mid[max(0,j-1)],mid[min(K-1,j+1)])));
#endif
  }
  auto update=[&](Plane c){
   double mn=1e100;for(double a:{A.l,A.h})for(double b:{B.l,B.h})for(double h:{C.l,C.h})mn=min(mn,c(make(a,b,h)));
   if(mn<1.)return;
   double score=sqrt(mn*c(q));
   if(score>bestfund)bestfund=score,cash=c,hint.gamma=lround(g*100);
  };
  auto model=lp; auto co=base;
  update(model.fit(cost,-1)); update(co.fit(cost,-1));
  double g0=1.e30;
  for(int j=0;j<K;j++){
   int a=xc>0?j:K-1-j;
   if(j)g0=min(g0,(cost[a]-(xc>0?cost[0]:cost[K-1]))/(1+x[j]));
  }
  update({(xc>0?cost[0]:cost[K-1])+g0,xc>0?g0:-g0,0,0});
 }
 Plane vm=best(ov,q,-1),l0=best(wlows,q,-1),h0=best(whigh,q,1);
 hint.vl=vm;hint.l0=l0;hint.h0=h0;
 auto pt=[&](double a,double b){
  double z=(b==B.l?vm({a,0,0}):best(ov,{a,0,0},-1)({a,0,0}));
  return Point{a,z*(1-b)+b,0};
 };
 double dh=0,dl=0;
 if(C.l>0||C.h<1)for(double a:{A.l,A.h})for(double b:{B.l,B.h}){
  Point z=pt(a,b);
  dl=max(dl,best(wlows,z,-1)(z)-l0(z));
  dh=max(dh,h0(z)-best(whigh,z,1)(z));
 }
 for(double a:{A.l,A.h})for(double b:{B.l,B.h})for(double c:{C.l,C.h}){
   auto j=pt(a,b);
   j.w=(1-c)*l0(j)+c*h0(j)+(c==C.l?-c*dh:(1-c)*dl);
   list.push_back({{},{},j,cash(j),ids++});
 }
 if(any_of(list.begin(),list.end(),[](auto &a){return a.fund<.8||!isfinite(a.fund);})){
  for(auto& u:list)u.fund=1.;
  hint.gamma=0;cash={1,0,0,0};
 }
 hint.cost=cash;
 auto lo=lp,hi=lp;
 for(int i=0;i<D;i++){
  auto l=lo.fit(W[i],-1),h=hi.fit(W[i],1);
  hint.lo[i]=l;hint.hi[i]=h;
  double pad=i==0||i==N||i==D-1?0:angpad;
  for(auto &u:list){
   u.l[i]=l(u.q)-pad;u.h[i]=h(u.q)+pad;
  }
 }
 return list;
}
using V=double;
int hull(Row& a,int *id){
 int len=0;
 for(int i=0;i<D;i++){
  while(len>1){
   int h=id[len-1],l=id[len-2];
   if((a[h]-a[l])*(p[i]-p[h])>(a[i]-a[h])*(p[h]-p[l]))break;len--;
  }
  id[len++]=i;
 }
 for(int j=1;j<len;j++){
  int x=id[j-1],y=id[j];
  double m=(a[y]-a[x])/(p[y]-p[x]);
  for(int k=x+1;k<y;k++)a[k]=a[x]+m*(p[k]-p[x]);
 }
 return len;
}
Row roof(Row a){int id[D];hull(a,id);return a;}
Row operator+(Row a,const Row &b){for(int i=0;i<D;i++)a[i]+=b[i];return a;}
Row operator-(Row a,const Row &b){for(int i=0;i<D;i++)a[i]-=b[i];return a;}
Row operator*(double h,Row a){for(int i=0;i<D;i++)a[i]*=h;return a;}
Row mir(Row a){reverse(a.begin(),a.end());return a;}
double maxval(const Row& a){return *max_element(a.begin(),a.end());}

using Pt=array<double,3>;
constexpr int VIRT=256;
Row raw[VIRT+1];
long long banks=0,entries=0,visits=0,zeros=0,steps=0,nword=0,pairs=0,limit=100000;
int maxdepth=0;
bool verbose=false,noword=false;
void prep(){
 init();fan();
 for(int i=0;i<=VIRT;i++)for(int j=0;j<D;j++)raw[i][j]=k0(double(i)/VIRT,p[j]);
}
double d0(double t){return .5*(ell(1-t)+ell(1+t));}
struct Port{Row f,g,own;double fee;};
struct Knobs {double a,b,z;};
Knobs par(double c,Pt v){
 double a=clamp(v[0],.001,.99999),b=clamp(v[1],.00001,.999999);
 return {a,b,clamp(v[2]*(a+b)/(a*c),0.,b)};
}
Port construct(const Arm& u,Knobs k,double r,bool rev){
 double a=k.a,b=k.b,z=k.z,c=u.fund;
 auto inter=[](double y){
  int i=clamp(int(y*VIRT),0,VIRT-1);double t=clamp(y*VIRT-i,0.,1.);
  return (1-t)*raw[i]+t*raw[i+1];
 };
 double lo=r*c*b/(a+b),hi=r*c*a/(a+b);
 Row f=lo*inter(a),g=f;
 f=f+hi*mir(inter(b));
 int i=clamp(int(b*VIRT),0,VIRT-1);double t=b*VIRT-i;
 for(int j:{i,i+1}){
  double y=double(j)/VIRT,v=y*(z/b);
  Row gain=v*raw[VIRT];
  if(v<1.)gain=gain+(1-v)*inter((y-v)/(1-v));
  g=g+(hi*(j==i?1-t:t))*mir(gain);
 }
 Row own=roof((r*u.h-f)+roof((f-r*u.l)+roof(g-r*u.l)));
 double fee=tax*(2*r+2*f[N]+g[N]);
 if(rev)return {mir(f),mir(g),mir(own),fee};
 return {f,g,own,fee};
}
double low(double f,double cash,double a){
 double h=d0(a),v=clamp(1.38*f/(cash*a),.00005,.9995);
 double m=f/cash;
 for(int i=0;i<5;i++){
  double g=log2(1+v),u=log2(1-v);
  double y=(v*h+.5*a*((1+v)*g+(1-v)*u)-m*(v+a));
  double z=h+.5*a*(g-u)-m;
  if(z<=0)v=.99999;
  else v=clamp(v-y/z,.00001,.999999);
 }
 return v;
}
Pt tune(const Arm& a){
 ++banks;
 double x=a.q.x,v=a.q.v;
 auto eval=[&](Pt z){
  double k=clamp(z[0],.0001,.99999);
  auto port=construct(a,par(a.fund,{k,low(z[1],a.fund,k),z[2]}),1,false);
  Row r=roof(mir(port.f)-port.g);
  return r[N]+port.own[N]+port.fee;
 };
 Pt g={clamp(.03+.63*x+.64/sqrt(a.fund),.20,.97),1-.11*x,.145*x};
 using P=pair<double,Pt>;array<P,4> nodes;
 auto dot=[&](Pt z){
  z[0]=clamp(z[0],.001,.99999);z[1]=clamp(z[1],.6,1.05);z[2]=clamp(z[2],0.,.5);
  return P{eval(z),z};
 };
 for(int i=0;i<4;i++){
  auto z=g;if(i<3)z[i]+=(i?.035:g[0]>.8?-.125:.125);
  nodes[i]=dot(z);
 }
 for(int l=0;l<70;l++){
  sort(nodes.begin(),nodes.end());
  if(nodes[3].first-nodes[0].first<.000003)break;
  auto step=[&](double h){
   Pt z={};
   for(int j=0;j<3;j++)for(int i=0;i<3;i++)z[j]+=((1+h)*nodes[i].second[j]-h*nodes[3].second[j])/3;
   return dot(z);
  };
  auto y=step(1);
  if(y<nodes[0])nodes[3]=min(y,step(2));
  else if(y<nodes[2])nodes[3]=y;
  else{
   auto v=step(y<nodes[3]?.5:-.5);
   if(v<min(y,nodes[3]))nodes[3]=v;
   else for(int i=1;i<4;i++){
    Pt z;for(int k=0;k<3;k++)z[k]=.5*(nodes[0].second[k]+nodes[i].second[k]);
    nodes[i]=dot(z);
   }
  }
 }
 return min_element(nodes.begin(),nodes.end())->second;
}
map<int,Pt> ctrl;
map<pair<int,int>,Port> ports;
Port& port(const Arm& a,double r,bool rev){
 double s=rev?(r-1)/r:1-r;
 int t=rev?-round(r*1e6):round(r*1e6);
 auto key=make_pair(a.id,t);
 auto [f,ok]=ports.try_emplace(key);
 if(ok){
  auto [u,in]=ctrl.try_emplace(a.id);
  if(in)u->second=tune(a);
  Pt v=u->second;
  v[0]=clamp(v[0]-.145*s,.01,.99999);
  v[1]=low(v[1]-.286*s,a.fund,v[0]);v[2]-=.09*s;
  f->second=construct(a,par(a.fund,v),rev?r:1,rev);
 }
 return f->second;
}
constexpr int UM=7;
int us=5;
struct Marks{
 const Arm *y,*z;double r;
 double cap[UM];
 bool improved=false;
 array<double,6> initial() const{
  array<double,6> c;
  for(int j:{0,3}){
   auto &u=j?*z:*y;Pt a=ctrl[u.id];
   double s=j?(r-1)/r:1-r;
   c[j]=a[0]-.145*s;c[j+1]=a[1]-.286*s;c[j+2]=a[2]-.09*s;
  }
  return c;
 }
 using V=array<double,6>;using U=pair<double,V>;
 V knobs{};
 U dot(V)const;
 void direct(){
  auto b=r*mir(z->h),c=r*mir(z->l);
  Row a=y->h+roof(b-y->l),d=b+roof(y->h-c);
  for(int u=0;u<5;u++){
   double g=.25*u;
   cap[u]=rho*(maxval(g*a+(1-g)*d)+tax*(1+r));
  }
 }
 void word(){
  auto &a=port(*y,r,0),&b=port(*z,r,1);
  Row w=y->h+r*mir(z->h)+a.own+b.own+roof(a.f-b.g)+roof(b.f-a.g);
  cap[5]=rho*.5*(maxval(w)+a.fee+b.fee);
  knobs=initial();
 }
 V refine(bool debug=false);
};
int refined=0;
Marks::U Marks::dot(V c)const{
  auto u=[&](const Arm& a,int j){
   c[j]=clamp(c[j],.01,.999999);
   c[j+1]=clamp(c[j+1],.45,1.15);
   c[j+2]=clamp(c[j+2],.0,.45);
   double b=low(c[j+1],a.fund,c[j]);
   return construct(a,par(a.fund,{c[j],b,c[j+2]}),j?r:1,j);
  };
  auto a=u(*y,0),b=u(*z,3);
  Row w=y->h+r*mir(z->h)+a.own+b.own+roof(a.f-b.g)+roof(b.f-a.g);
  return U{rho*.5*(maxval(w)+a.fee+b.fee),c};
}
Marks::V Marks::refine(bool debug){
 improved=true;refined++;
 V c=initial();
 constexpr int n=6;array<U,n+1> q;
 for(int i=0;i<=n;i++){
  V a=c;if(i<n)a[i]+=(i%3==0?(c[i]>.8?-.07:.07):i%3==1?.023:-.035);
  q[i]=dot(a);
 }
 for(int it=0;it<73;it++){
  sort(q.begin(),q.end());if(q[n].first-q[0].first<.00001)break;
  V m={};
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)m[j]+=q[i].second[j]/n;
  auto step=[&](double h){
   V z;for(int j=0;j<n;j++)z[j]=(1+h)*m[j]-h*q[n].second[j];return dot(z);
  };
  auto y=step(1);
  if(y<q[0])q[n]=min(y,step(2));
  else if(y<q[n-1])q[n]=y;
  else q[n]=min(y,step(y<q[n]?.5:-.5));
 }
 auto winner=*min_element(q.begin(),q.end());
 if(debug){
  cerr<<"refine "<<cap[5]<<" to "<<winner.first<<": ";for(auto a:c)cerr<<a<<" ";cerr<<" -> ";for(auto a:winner.second)cerr<<a<<" ";cerr<<endl;
 }
 if(winner.first<cap[5])cap[5]=winner.first,knobs=winner.second;
 for(int i=0;i<6;i++)c[i]=winner.second[i]-c[i];
 return c;
}
struct Patch {
 Marks::V v;
 double x[11];
 Patch(const Marks &m){
  auto a=m.initial();
  for(int j=0;j<6;j++)x[j]=a[j]*(j%3==0?.7:1.);
  x[6]=m.r;
  for(int k:{0,1}){auto u=k?m.z:m.y;x[7+2*k]=u->q.x*.5;x[8+2*k]=u->q.v*.5;}
 }
 double dist(const Patch& p)const{
  double d=0;for(int i=0;i<11;i++)d+=(x[i]-p.x[i])*(x[i]-p.x[i]);return d;
 }
};
vector<Patch> book;
int tried=0;
void petal(Marks &m,int best){
 if(best<0)return;
 auto v=m.initial();
 for(int i=0;i<6;i++)v[i]+=book[best].v[i];
 auto result=m.dot(v);
 if(result.first<m.cap[5])m.cap[5]=result.first,m.knobs=result.second;
 ++tried;
}
int closest(const Patch& p){
 double near=.20;int best=-1;
 for(int j=book.size()-1;j>=max(0,int(book.size())-120);j--){
  double d=book[j].dist(p);
  if(d<near)near=d,best=j;
 }
 return best;
}
using Layer=array<Marks,64>;
map<tuple<int,int,int>,Layer> direct_cache;
set<tuple<int,int,int>> full;
Layer& layer(List &a,List &b, double r,bool word){
 auto key=make_tuple(a[0].id,b[0].id,int(round(r*1e6)));
 auto [iter,init]=direct_cache.try_emplace(key);
 bool enrich=word&&full.insert(key).second;
 if(init||enrich){
  int j=0;
  for(auto& y:a)for(auto& z:b){
   auto& h=iter->second[j++];
   if(init){h.y=&y;h.z=&z;h.r=r;h.direct();}
   if(enrich)h.word();
  }
  if(init)entries++;
  if(enrich)nword++;
 }
 return iter->second;
}
struct Trial{int a,b,x,c,d,u;};
struct Offer{
 int left,right;
 vector<pair<Trial,double>> mix;
};
struct Cut{
 int split;
 vector<Offer> menu;
};
vector<Cut> proof;
double payoff(Trial t,const Marks& m,double l){
 auto [a,b,x,c,d,u]=t;
 double r=m.r;
 auto& y=*m.y;auto& z=*m.z;
 auto fee=[&](int i,bool which){
  return which?(1-l)*(y.l[i]-r*z.h[2*N-i]):l*(r*z.l[2*N-i]-y.h[i]);
 };
 double val=l*y.l[x]+(1-l)*r*z.l[2*N-x]+(a==b?fee(a,c):((p[b]-p[x])*fee(a,c)+(p[x]-p[a])*fee(b,d))/(p[b]-p[a]));
 return val-m.cap[u];
}
struct Mix {
 Row bare={},L={},R={};double prices[UM]={};
 void add(const Marks& m,double l,double weight){
  double r=m.r;auto& y=*m.y;auto& z=*m.z;
  for(int i=0;i<D;i++){
   int j=2*N-i;
   bare[i]+=weight*(l*y.l[i]+(1-l)*r*z.l[j]);
   L[i]+=weight*(1-l)*(y.l[i]-r*z.h[j]);
   R[i]+=weight*l*(r*z.l[j]-y.h[i]);
  }
  for(int u=0;u<us;u++)prices[u]+=weight*m.cap[u];
 }
 pair<double,Trial> best(){
  Row f;for(int i=0;i<D;i++)f[i]=max(L[i],R[i]);
  int id[D],n=hull(f,id);
  f=f+bare;
  int x=max_element(f.begin(),f.end())-f.begin();
  int j=lower_bound(id,id+n,x)-id;
  int a=(id[j]==x?id[j]:id[j-1]),b=id[j];
  int u=min_element(prices,prices+us)-prices;
  return {f[x]-prices[u],{a,b,x,L[a]>R[a],L[b]>R[b],u}};
 }
};
constexpr int MX=26;
struct LP{
 int R,C;
 double data[MX][MX];
 double alpha[MX],beta[MX];
 double solve(){
  double a[MX+1][MX+1];int r[MX],c[MX];
  for(int i=0;i<R;i++){
   r[i]=i;for(int j=0;j<C;j++)a[i][j]=data[i][j]+4;
   a[i][C]=1;
  }
  for(int j=0;j<C;j++)a[R][j]=-1,c[j]=MX+j;
  a[R][C]=0;
  for(int it=0;it<100;it++){
   int k=min_element(a[R],a[R]+C)-a[R];
   if(a[R][k]>=-1.e-10){
    if(a[R][C]<1.e-6)return -1.e10;
    fill_n(alpha,R,0.);fill_n(beta,C,0.);
    for(int i=0;i<R;i++)if(r[i]>=MX)beta[r[i]-MX]=a[i][C]/a[R][C];
    for(int j=0;j<C;j++)if(c[j]<MX)alpha[c[j]]=a[R][j]/a[R][C];
    return 1./a[R][C]-4;
   }
   double z=1.e20;int h=-1;
   for(int i=0;i<R;i++)if(a[i][k]>1.e-10&&a[i][C]<z*a[i][k])h=i,z=a[i][C]/a[i][k];
   if(h<0)return -1.e10;
   swap(r[h],c[k]);double d=1./a[h][k];a[h][k]=1;
   for(int j=0;j<=C;j++)a[h][j]*=d;
   for(int i=0;i<=R;i++)if(i!=h){
    double u=a[i][k];a[i][k]=0;for(int j=0;j<=C;j++)a[i][j]-=u*a[h][j];
   }
  }
  return -1.e10;
 }
};
struct Game{
 Marks* arm[128];
 int blamed=-1;
 int corner[MX],cnt=0;
 double loss=1;array<double,8> scores{};
 vector<Offer> menu;
 void init(List& a,List& b,Ivl r,bool word){
  us=word?6:5;
  int j=0;for(double t:{r.l,r.h})for(auto& p:layer(a,b,t,word))arm[j++]=&p;
 }
 int count=0;
 double worst=1.;
 int worstcase=-1;
 double failmid=.5;
 bool solve(double l,double h){
  LP lp;int &nr=lp.R,&nc=lp.C;
  Trial trial[MX];int test[MX];double U[2]={l,h};
  test[0]=0;test[1]=255;
  nr=0;nc=2;
  lp.beta[0]=lp.beta[1]=.5;
  auto get=[&](int i,int j){return payoff(trial[i],*arm[j>>1],U[j&1]);};
  for(int it=0;it<MX-1;it++){
   steps++;
   Mix mix;
   for(int j=0;j<nc;j++)if(lp.beta[j]>1.e-10)mix.add(*arm[test[j]>>1],U[test[j]&1],lp.beta[j]);
   auto [gap,t]=mix.best();
   if(gap< -1.e-9){
    loss=-gap;failmid=0;blamed=test[max_element(lp.beta,lp.beta+nc)-lp.beta]>>1;
    cnt=0;for(int j=0;j<nc;j++)if(lp.beta[j]>.000001)corner[cnt++]=test[j]>>1;
    scores.fill(0);
    for(int j=0;j<nc;j++){
     failmid+=U[test[j]&1]*lp.beta[j];
     for(int k=0;k<8;k++)if(test[j]>>k&1)scores[7-k]+=lp.beta[j];
    }
    return false;
   }
   trial[nr]=t;
   for(int j=0;j<nc;j++)lp.data[nr][j]=get(nr,test[j]);
   nr++;
   for(;nc<MX-1;){
    double value=lp.solve();
    if(value<-100){loss=.0001;return false;}
    if(value<1.e-10)break;
    double worst=1e100;int bad=-1;
    double mm[256]={};
    for(int k=0;k<nr;k++)if(lp.alpha[k]>0){
     for(int j=0;j<256;j++)mm[j]+=lp.alpha[k]*get(k,j);
    }
    for(int j=0;j<256;j++)if(mm[j]<worst)bad=j,worst=mm[j];
    if(worst>=1.e-10){
     if(h>l){
      Offer o{int(lround(1024*l)),int(lround(1024*h)),{}};
      for(int k=0;k<nr;k++)if(lp.alpha[k]>0)o.mix.push_back({trial[k],lp.alpha[k]});
      menu.push_back(move(o));
     }
     ++count;return true;
    }
    test[nc]=bad;
    for(int j=0;j<nr;j++)lp.data[j][nc]=get(j,bad);
    nc++;
   }
   if(nc>=MX-1)break;
  }
  loss=.0001;failmid=(l+h)*.5;
  return false;
 }
 bool all(double a,double b,int depth){
  if(depth==0)menu.clear();
  if(solve(a,b))return true;
  if(failmid-a<1.e-8||b-failmid<1.e-8||depth>=10)return false;
  if(loss>1.2*(b-a)*scores[7]*(1-scores[7]))return false;
  if(depth==0 && !solve(failmid,failmid))return false;
  double c=(a+b)*.5;
  return all(a,c,depth+1)&&all(c,b,depth+1);
 }
 bool pays(){
  if(!all(0,1,0))return false;
  proof.push_back({-1,move(menu)});
  return true;
 }
};
struct Case{Box a,b;Ivl r;};
int hist[7];
void print(Case z){
 for(auto i:{z.r,z.a.a,z.a.b,z.a.c,z.b.a,z.b.b,z.b.c})cerr<<"["<<i.l<<","<<i.h<<"] ";
 cerr<<endl;
}
void stats(){
 cerr<<"visits "<<visits<<" zero "<<zeros<<" angles "<<boxes.size()<<" direct "<<entries<<" word "<<nword
     <<" banks "<<banks<<" refined "<<refined<<" tried "<<tried<<" steps "<<steps<<" maxdepth "<<maxdepth<<" sec "<<clock()/double(CLOCKS_PER_SEC)<<" splits ";
 for(auto k:hist)cerr<<k<<" ";cerr<<endl;
}
bool run(Case cell,int deep){
 auto [a,b,r]=cell;
 if(a.a.h+b.a.h<0.){proof.push_back({7,{}});return true;}
 visits++;maxdepth=max(deep,maxdepth);
 if(!(visits%10000)){stats();print(cell);}
 if(visits>limit)return false;
 auto& x=generate(a);auto& z=generate(b);
 Game g;
 g.init(x,z,r,0);
 if(g.pays()){zeros++;return true;}
 bool tryword=!noword&&r.l>.65&&a.a.h>.05&&b.a.h>.05&&a.a.len()+b.a.len()<=.6&&r.len()<=.13&&g.loss<.05;
 if(tryword){
  g.init(x,z,r,1);
  if(g.pays())return true;
  int calls=0;
  if(g.blamed>=0&&g.loss<.03&&deep>=7){
   int match[128];fill_n(match,128,-2);
   for(int k=0;k<48&&g.blamed>=0&&g.loss<.03;k++){
    bool change=false;
    double high=0;int at=-1;
    int group=-1;
    for(int j=0;j<g.cnt;j++){
     int i=g.corner[j];auto u=g.arm[i];
     if(u->improved)continue;
     int b=closest(Patch(*u));double orig=u->cap[5];
     if(b!=match[i])petal(*u,b),match[i]=b;
     if(u->cap[5]<orig-1.e-6)change=true,group=b;
     double t=u->cap[5]-*min_element(u->cap,u->cap+5);
     if(t>high||at<0)at=i,high=t;
    }
    if(!change){
     if(at<0||calls>=1+(deep>=14)+(deep>=18)+(deep>=23)*5)break;
     auto u=g.arm[at];
     double r=u->cap[5]; Patch q(*u);q.v=u->refine();calls++;
     if(u->cap[5]<r-.00015)group=book.size(),book.push_back(q);
     if(u->cap[5]>=r-.00001)break;
    }
    if(group>=0){
     for(int i=0;i<128;i++){
      auto u=g.arm[i];
      if(match[i]!=group&&book[group].dist(Patch(*u))<(deep>22?.08:.012)){
       petal(*u,group);match[i]=group;
      }
     }
     if(deep>=27){
      for(int j=0;j<128;j++){
       auto m=g.arm[j];
       if(!m->improved){
        Patch q(*m);
        int a=closest(q);petal(*m,a);
       }
      }
      if(g.pays())return true;
      for(int k=0;k<128;k++){
       int c=-1;for(int j=0;j<g.cnt;j++)if(!g.arm[g.corner[j]]->improved)c=g.corner[j];
       if(c<0)break;
       auto m=g.arm[c];Patch p(*m);p.v=m->refine();
       book.push_back(p);
       for(int i=0;i<128;i++)if(!g.arm[i]->improved&&p.dist(Patch(*g.arm[i]))<.05)petal(*g.arm[i],book.size()-1);
       if(g.pays())return true;
      }
     }
    }
    if(g.pays())return true;
   }
  }
 }
 if(verbose && deep<10){cerr<<deep<<" "<<g.loss<<" "<<g.failmid<<" ";print(cell);}
 auto scale=[](Box c){
  return array<double,3>{.23*c.a.len(),.092*(1.-abs(c.a.m())*.7)*c.b.len(),.021*(1.-abs(c.a.m())*.65)*c.c.len()};
 };
 auto m=scale(a),n=scale(b);
 double vals[7]={r.len(),m[0],m[1],m[2],n[0],n[1],n[2]};
 for(int k=0;k<7;k++)vals[k]*=.45+g.scores[k]*(1.-g.scores[k])*2.2;
 int j=max_element(vals,vals+7)-vals;
 if(deep>=36||vals[j]<.0004){
  stats();print(cell);cerr<<"FAIL "<<g.loss<<" "<<g.failmid<<" word "<<tryword<<" dual ";
  for(auto v:g.scores)cerr<<v<<" ";cerr<<endl;
  for(auto i:{0,1,126,127}){
   auto m=*g.arm[i];
   Mix mix;mix.add(m,g.failmid,1);
   auto [net,trial]=mix.best();
   for(auto h:{m.y,m.z}){
    cerr<<"shape "<<h->q.x<<" "<<h->q.v<<" "<<h->q.w<<" cash "<<h->fund<<" knobs ";
    for(auto f:ctrl[h->id])cerr<<f<<" ";cerr<<" width "<<maxval(h->h-h->l)<<endl;
   }
   cerr<<"paid "<<net<<" trial "<<p[trial.a]<<" "<<p[trial.b]<<" "<<p[trial.x]<<" vs";
   for(int u=0;u<us;u++)cerr<<" "<<m.cap[u];
   cerr<<endl;
  }
  return false;
 }
 ++hist[j];Case d=cell;
 proof.push_back({j,{}});
 auto select=[&](Case &c)->Ivl&{
  Ivl *l[]={&c.r,&c.a.a,&c.a.b,&c.a.c,&c.b.a,&c.b.b,&c.b.c};return *l[j];
 };
 select(cell).h=select(d).l=select(cell).m();
 return run(d,deep+1)&&run(cell,deep+1);
}
'''


ARC = PROPOSE_TWO + r'''namespace audit {
using I=long long;using Big=__int128_t;
constexpr I F=1LL<<34,G=1LL<<30,H=100000000,den=2*N*(N+1),mass=1<<23;
using Line=array<I,D>;
using Grid=array<I,K>;
void ck(bool b,const char *s){if(!b)throw runtime_error(s);}
I up(Big n,I d){
 ck(d>0&&n<Big(1LL<<61)*d&&n>-Big(1LL<<61)*d,"outward division");
 return I(n/d)+(n%d>0);
}
I dn(Big n,I d){return -up(-n,d);}
I fl(Big n){
 Big v=n>>34;
 ck(v>-(Big(1)<<61)&&v<(Big(1)<<61),"fixed-point conversion");
 return I(v);
}
I hi(Big n){return -fl(-n);}
I snap(double v,I d){
 ck(isfinite(v)&&abs(v*d)<double(1LL<<60),"finite proposal");
 return llround(v*d);
}
I dy(double a){I i=snap(a,F);ck(double(i)/F==a&&abs(i)<=F,"dyadic");return i;}
struct P{I x,v,w;};
struct Form{
 I a,b,c,d;
 Big dot(P p)const{return Big(a)*F+Big(b)*p.x+Big(c)*p.v+Big(d)*p.w;}
 I at(P p,bool top)const{return top?hi(dot(p)):fl(dot(p));}
};
array<P,K> pts;
Grid xx,vv,ww,dl,dh;
array<Grid,D> unit;
Line prior;
Line raw[VIRT+1];
vector<Form> lowV,lowW,highW;
Form support(Plane pl,const Grid& y,bool top){
 Form a={0,snap(pl.b,F),snap(pl.c,F),snap(pl.d,F)};
 Big h=0;
 for(int j=0;j<K;j++){
  Big m=Big(y[j])*F-a.dot(pts[j]);
  if(!j||(top?m>h:m<h))h=m;
 }
 a.a=top?hi(h):fl(h);
 return a;
}
void intake(){
 ck(N==100&&M==160&&VIRT==256&&(-9LL>>3)==-2,"proof mesh");
 for(int i=0;i<=N;i++){prior[i]=i*(i+1);prior[2*N-i]=den-prior[i];}
 for(int j=0;j<=M;j++){
  I a,b;
  ck(bool(cin>>a>>b)&&0<=a&&a<=b&&b<=F,"fair column");
  dl[M+j]=dl[M-j]=a;dh[M+j]=dh[M-j]=b;
  for(int i=0;i<D;i++){
   I h;ck(bool(cin>>h)&&h>=0&&h<=2*F,"unit");
   unit[i][M+j]=unit[2*N-i][M-j]=h;
  }
 }
 for(int i=0;i<D;i++)for(int j=0;j<K;j++)
  ck(unit[i][j]==unit[2*N-i][K-1-j]&&
     (i!=N||unit[i][j]==F)&&((i!=0&&i!=D-1)||!unit[i][j]),"unit mirror");
 for(auto &r:raw)for(auto &a:r)ck(bool(cin>>a)&&0<=a&&a<=2*F,"physical data");
 for(int j=M;j<K;j++){
  I a=clamp(snap(x[j],F),0LL,F),b=clamp(snap(v[j],F),0LL,F);
  I c=snap(w[j],F);
  if(j==M)a=c=0;
  ck(abs(c)<=3*F,"third coordinate");
  pts[j]={a,b,c};pts[K-1-j]={-a,b,-c};
 }
 for(int j=0;j<K;j++){xx[j]=pts[j].x;vv[j]=pts[j].v;ww[j]=pts[j].w;}
 for(auto l:ov){ck(!l.c&&!l.d&&abs(l.b)<1000,"V slope");lowV.push_back(support(l,vv,false));}
 for(auto l:wlows){ck(!l.d&&abs(l.b)+abs(l.c)<500,"W minus");lowW.push_back(support(l,ww,false));}
 for(auto l:whigh){ck(!l.d&&abs(l.b)+abs(l.c)<500,"W plus");highW.push_back(support(l,ww,true));}
 ck(!lowV.empty()&&!lowW.empty()&&!highW.empty(),"global fan");
}
Grid budget(int gamma){
 Grid bill;
 I m=100*M*M;ck(abs(gamma)<=8000,"mass slope");
 auto tk=[](int j)->I{I k=min(j,K-1-j);return I(j<M?-1:1)*(M*M-k*k);};
 for(int j=0;j<K;j++){
  int a=max(0,j-1),b=min(K-1,j+1);
  I l=m+min(gamma*tk(a),gamma*tk(b));
  if(l>=0)bill[j]=min(200*F,dn(Big(l)*F*F,m*max(dh[a],dh[b])));
  else{
   bill[j]=dn(-Big(35)*gamma*gamma*F,1000000);
   I bottom=min(dl[a],dl[b]);
   if(bottom>0&&tk(a)*tk(b)>0)bill[j]=max(bill[j],dn(Big(l)*F*F,m*bottom));
  }
 }
 return bill;
}
struct Fiber{Line l,h;I cash;};
using Oct=array<Fiber,8>;
map<array<double,6>,Oct> cache;
const Oct& native(Box a){
 auto key=a.key();auto [iter,make]=cache.try_emplace(key);
 auto& oct=iter->second;if(!make)return oct;
 const auto &u=hints.at(key);
 auto get=[&](const vector<Form>& family, Plane f,const Grid& z,bool top){
  auto r=support(f,z,top);
  ck(any_of(family.begin(),family.end(),[&](Form p){
   return p.a==r.a&&p.b==r.b&&p.c==r.c&&p.d==r.d;
  }),"fixed chart");
  return r;
 };
 auto vm=get(lowV,u.vl,vv,0),lo=get(lowW,u.l0,ww,0),hiw=get(highW,u.h0,ww,1);
 array<P,8> h;
 I edown=0,eup=0;
 for(int i=0;i<8;i+=2){
  I s=dy((i&4)?a.a.h:a.a.l);
  I y=dy((i&2)?a.b.h:a.b.l);
  P p={s,0,0};
  I m=vm.at(p,0);
  if(i&2)for(auto g:lowV)m=max(m,g.at(p,1));
  p.v=y+((i&2)?hi(Big(F-y)*m):fl(Big(F-y)*m));
  ck(abs(p.v)<4*F,"v range");
  h[i]=h[i+1]=p;
  for(const auto& g:lowW)edown=max(edown,hi(g.dot(p)-lo.dot(p)));
  for(const auto& g:highW)eup=max(eup,hi(hiw.dot(p)-g.dot(p)));
 }
 Form cash=support(u.cost,budget(u.gamma),false);
 for(int j=0;j<8;j++){
  I c=dy((j&1)?a.c.h:a.c.l);
  I d=lo.at(h[j],j&1),e=hiw.at(h[j],j&1);
  if(j&1)h[j].w=hi(Big(F-c)*(d+edown)+Big(c)*e);
  else h[j].w=fl(Big(F-c)*d+Big(c)*(e-eup));
  ck(abs(h[j].w)<100*F,"w range");
  oct[j].cash=min(500*F,cash.at(h[j],0));
  ck(oct[j].cash>=F/2,"positive virtual cash");
 }
 I err=up(35*F,1000000);
 for(int i=0;i<D;i++){
  auto l=support(u.lo[i],unit[i],0),r=support(u.hi[i],unit[i],1);
  I fee=(i==0||i==N||i==D-1)?0:err;
  for(int j=0;j<8;j++){
   auto& f=oct[j];
   f.l[i]=fl(Big(l.at(h[j],0)-fee)*G);
   f.h[i]=hi(Big(r.at(h[j],1)+fee)*G);
   ck(abs(f.l[i])<16*G&&abs(f.h[i])<16*G,"native range");
  }
 }
 return oct;
}
struct R{Line lo,hi;};
R scale(const Fiber& f,I r,bool mirror){
 R a;
 for(int i=0;i<D;i++){
  int j=mirror?D-1-i:i;
  a.lo[j]=fl(Big(r)*f.l[i]);
  a.hi[j]=hi(Big(r)*f.h[i]);
 }
 return a;
}
Line roof(const Line& a,const Line& b,Line f={}){
 int q[D],len=0;
 for(int j=0;j<D;j++){
  f[j]+=a[j]-b[j];
  ck(abs(f[j])<=256*G,"hull range");
  while(len>=2){
   int i=q[len-2],k=q[len-1];
   if((f[k]-f[i])*(prior[j]-prior[k])>(f[j]-f[k])*(prior[k]-prior[i]))break;
   --len;
  }
  q[len++]=j;
 }
 for(int j=1;j<len;j++){
  int l=q[j-1],r=q[j];I h=prior[r]-prior[l];
  for(int i=l+1;i<r;i++){
   I delta=(f[r]-f[l])*(prior[i]-prior[l]);
   f[i]=f[l]+delta/h+(delta%h>0);
  }
 }
 return f;
}
struct Shop{R f,g;Line own;I height;};
Shop virtuals(const R& y,const Fiber& f,double a,double b,double z,I r,bool rev){
 I i=clamp(snap(a,H),1LL,H-1);
 I k=clamp(snap(b,H),1LL,H-1);
 I u=clamp(snap(z,H),0LL,H);
 struct Bill{I l,h;};
 auto mul=[](Bill v,I n,I d)->Bill{
  ck(n>=0&&n<=d&&d>0,"probability");
  return {dn(Big(v.l)*n,d),up(Big(v.h)*n,d)};
 };
 Bill amt=mul({f.cash,f.cash},r,F);
 Shop s{};
 auto add=[&](R& dst,I j,Bill p){
  ck(abs(j)<=VIRT&&0<=p.l&&p.l<=p.h&&p.h<=501*F,"branch");
  auto& v=raw[abs(j)];
  for(int i=0;i<D;i++){
   int l=((j<0)!=rev)?D-1-i:i;
   dst.lo[l]+=I(Big(p.l)*max(0LL,v[i]-1)>>38);
   dst.hi[l]+=I((Big(p.h)*(v[i]+1)+(Big(1)<<38)-1)>>38);
  }
 };
 auto spread=[&](Bill q,I t,I den,auto action){
  ck(0<=t&&t<=den&&den>0,"splitting");
  I j=t*VIRT/den,h=t*VIRT-j*den;
  action(j,mul(q,den-h,den));
  if(h)action(j+1,mul(q,h,den));
 };
 spread(mul(amt,k,k+i),i,H,[&](I j,Bill v){
  add(s.f,j,v);add(s.g,j,v);
 });
 spread(mul(amt,i,k+i),k,H,[&](I j,Bill v){
  add(s.f,-j,v);
  I t=VIRT*H-j*u;
  add(s.g,-VIRT,mul(v,j*u,VIRT*H));
  if(t)spread(mul(v,t,VIRT*H),j*(H-u),t,[&](I n,Bill v){add(s.g,-n,v);});
 });
 for(auto t:{&s.f,&s.g})for(int i=0;i<D;i++)ck(0<=t->lo[i]&&t->lo[i]<=t->hi[i]&&t->hi[i]<8*G,"virtual height");
 s.own=roof(y.hi,s.f.lo,roof(s.f.hi,y.lo,roof(s.g.hi,y.lo)));
 s.height=2*hi(Big(r)*G)+2*s.f.hi[N]+s.g.hi[N];
 return s;
}
struct Rates{I price[6]={};};
using Batch=array<Rates,128>;
long long leaves=0,actions=0,uses=0,nptr=0;
I margin=G;
void fill(Batch& out,const Case& cell,const Oct& a,const Oct& b,const array<bool,6>& used,bool strip){
 const I num=strip?980001:9751,base=strip?1000000:10000;
 int k=0;
 auto &first=boxes.at(cell.a.key()),&second=boxes.at(cell.b.key());
 for(double d:{cell.r.l,cell.r.h}){
  I r=dy(d);
  auto key=make_tuple(first[0].id,second[0].id,int(round(d*1e6)));
  const Layer& plan=direct_cache.at(key);
  for(int i=0;i<8;i++)for(int j=0;j<8;j++,k++){
   R y=scale(a[i],F,false),z=scale(b[j],r,true);
   auto& price=out[k].price;
   Line h=roof(z.hi,y.lo),t=roof(y.hi,z.lo);
   I e=up(Big(3)*(G+hi(Big(r)*G)),den);
   for(int u=0;u<5;u++)if(used[u]){
    I maxv=0;
    for(int s=0;s<D;s++)maxv=max(maxv,u*(y.hi[s]+h[s])+(4-u)*(z.hi[s]+t[s]));
    price[u]=up(Big(num)*((maxv+3)/4+e),base);
   }
   if(used[5]){
    const auto &detail=plan[i*8+j].knobs;
    auto build=[&](bool weak){
     int o=weak?3:0;
     const auto &m=weak?second[j]:first[i];
     double u=clamp(detail[o],.01,.99999);
     double b0=low(detail[o+1],m.fund,u);
     double f=detail[o+2]*(u+b0)/(m.fund*u*b0);
     return virtuals(weak?z:y,weak?b[j]:a[i],u,b0,f,weak?r:F,weak);
    };
    auto c=build(0),g=build(1);
    auto f=roof(c.f.hi,g.g.lo),l=roof(g.f.hi,c.g.lo);
    I top=0;
    for(int s=0;s<D;s++)top=max(top,y.hi[s]+z.hi[s]+f[s]+l[s]+c.own[s]+g.own[s]);
    price[5]=up(Big(num)*(top+up(3*(c.height+g.height),den)),2*base);
    uses++;
   }
  }
 }
}
void verify(Case cell,int depth,bool strip){
 ck(depth<37&&nptr<(long long)proof.size(),"closed cover");
 auto &f=proof[nptr++];
 if(f.split==7){ck(dy(cell.a.a.h)+dy(cell.b.a.h)<0,"angular reflection");return;}
 if(f.split>=0){
  ck(f.split<7,"axis");
  auto coord=[&](Case& g)->Ivl&{
   Ivl *v[]={&g.r,&g.a.a,&g.a.b,&g.a.c,&g.b.a,&g.b.b,&g.b.c};return *v[f.split];
  };
  Case upper=cell;
  I m=(dy(coord(cell).l)+dy(coord(cell).h))/2;
  ck(m>dy(coord(cell).l)&&m<dy(coord(cell).h),"binary partition");
  coord(upper).l=coord(cell).h=double(m)/F;
  verify(upper,depth+1,strip);verify(cell,depth+1,strip);return;
 }
 auto &a=native(cell.a),&b=native(cell.b);
 array<bool,6> used{};
 for(auto& offer:f.menu)for(auto [t,v]:offer.mix){
  ck(t.u>=0&&t.u<6,"upper choice");used[t.u]=true;
 }
 Batch due;
 fill(due,cell,a,b,used,strip);
 int next=0;
 for(auto& offer:f.menu){
  ck(offer.left==next&&offer.right>next&&offer.right<=1024,"price partition");
  next=offer.right;
  I la[8][2]={},lb[8][2]={},cash[6]={};
  I rest=mass;
  ck(!offer.mix.empty()&&offer.mix.size()<=26,"mixture");
  for(size_t d=0;d<offer.mix.size();d++){
   auto [t,v]=offer.mix[d];
   I m=d+1==offer.mix.size()?rest:clamp<I>(snap(v,mass),0,rest);rest-=m;
   cash[t.u]+=m;
   ck(0<=t.a&&t.a<=t.x&&t.x<=t.b&&t.b<D&&min(t.c,t.d)>=0&&max(t.c,t.d)<=1,"marked input");
   I w=prior[t.b]-prior[t.x],h=prior[t.x]-prior[t.a];if(!w&&!h)w=1;
   for(int i=0;i<8;i++){
    const auto& y=a[i];const auto& z=b[i];
    la[i][0]+=m*(y.l[t.x]-up(w*(1-t.c)*y.h[t.a]+h*(1-t.d)*y.h[t.b],w+h));
    la[i][1]+=m*dn(w*t.c*y.l[t.a]+h*t.d*y.l[t.b],w+h);
    lb[i][0]+=m*dn(w*(1-t.c)*z.l[2*N-t.a]+h*(1-t.d)*z.l[2*N-t.b],w+h);
    lb[i][1]+=m*(z.l[2*N-t.x]-up(w*t.c*z.h[2*N-t.a]+h*t.d*z.h[2*N-t.b],w+h));
   }
  }
  ck(!rest,"trial mass");
  int h=0;
  for(double d:{cell.r.l,cell.r.h})for(int i=0;i<8;i++)for(int j=0;j<8;j++,h++){
   Big upper=0;for(int u=0;u<6;u++)upper+=Big(cash[u])*due[h].price[u];
   I aa=la[i][0]+fl(Big(dy(d))*lb[j][0]),bb=la[i][1]+fl(Big(dy(d))*lb[j][1]);
   for(I s:{offer.left,offer.right}){
    Big val=Big(s)*aa+Big(1024-s)*bb-Big(1024)*upper;
    if(val<0){print(cell);cerr<<"point "<<h<<" lambda "<<s<<" miss "<<double(val)/(1024.*mass*G)<<endl;}
    ck(val>=0,"price shortfall");
    margin=min(margin,dn(val,1024*mass));
   }
  }
  actions++;
 }
 ck(next==1024,"all prices");leaves++;
}
void replay(bool strip){
 intake();
 for(int d=strip?1:0;d<4;d++){
  Box pos={{0,1},{0,1},{0,1}},neg={{-1,0},{0,1},{0,1}};
  Case root{d==2?neg:pos,d==3?neg:pos,d==0?Ivl{.75,1}:(strip||d==1)?Ivl{0,.75}:Ivl{0,1}};
  proof.clear();nptr=0;
  ck(run(root,0),"proposal search incomplete");
  verify(root,0,strip);
  ck(nptr==(long long)proof.size(),"trailing cover data");
  cout<<(strip?"arc98 ":"arc ")<<d<<" leaves "<<leaves<<" prices "<<actions<<" ordered "<<uses<<" slack/2^30 "<<margin<<endl;
  direct_cache.clear();full.clear();book.clear();ports.clear();ctrl.clear();
 }
}
}
int main(int argc,char** argv){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 bool strip=argc==2&&string(argv[1])=="strip";
 if(argc!=1&&!strip)return 2;
 prep();rho=strip?.9801:.9752;limit=300000;
 audit::replay(strip);stats();
}

'''


POLAR = "#define HALF 116\n#define AM 144\n#define SQUARE\n" + PROPOSE_TWO + r'''namespace polar {
using Z=__int128;
using L=int64_t;
constexpr L S=1LL<<33,H=1LL<<24,TICK=1LL<<21;
constexpr int Q=256;
void require(bool ok,const char *msg){if(!ok)throw logic_error(msg);}
L down(Z a,Z b){
 require(b>0,"division sign");
 Z r=a/b-(a%b<0);
 require(-Z(1LL<<60)<r&&r<Z(1LL<<60),"integer range");
 return L(r);
}
L ceilq(Z a,Z b){return -down(-a,b);}
L eq(Z a){
 Z v=a>>33;
 require(v>-(Z(1)<<60)&&v<(Z(1)<<60),"fixed-point conversion");
 return L(v);
}
L greaterq(Z a){return -eq(-a);}
L proposal(double a,L s=S){
 require(isfinite(a)&&abs(a*s)<double(1LL<<57),"proposed coefficient");
 return llround(a*s);
}
using Col=array<L,D>;
struct Both{Col a,b;};
struct Pt3{L x,v,w;};
struct Coeff{
 array<L,3> b;Z a;
 Z eval(Pt3 p)const{return a+Z(b[0])*p.x+Z(b[1])*p.v+Z(b[2])*p.w;}
};
using Vector=array<L,K>;
array<Pt3,K> vertices;
Vector even,odd,top,bot,tilt;
array<Vector,D> unit;
array<Both,Q+1> obs;
vector<Coeff> fV,fL,fU;
Coeff price(Vector const& a,const Plane& model,bool upper){
 int sign=upper?1:-1;
 Coeff p={{proposal(model.b),proposal(model.c),proposal(model.d)},0};
 Z excess=-Z(1LL<<61)*S;
 for(int k=K-1;k>=0;--k)excess=max(excess,sign*(Z(S)*a[k]-p.eval(vertices[k])));
 p.a=excess*sign;
 return p;
}
L pos(int i){return i>N?2*N*N-L(D-1-i)*(D-1-i):L(i)*i;}
void load(){
 require(N==116&&M==144&&Q==VIRT&&((-3LL)>>1)==-2,"mesh parameters");
 for(int j=0;j<=M;j++){
  L a,b;
  require(bool(cin>>a>>b)&&0<=a&&a<=b&&b<=S+1,"fair data");
  bot[j]=bot[2*M-j]=a;top[j]=top[2*M-j]=min(b,S);
  tilt[j]=j*j-M*M;
  tilt[2*M-j]=-tilt[j];
  for(int i=0;i<D;i++){
   L u;require(bool(cin>>u)&&u>=0&&u<=2*S,"native likelihood");
   unit[i][2*M-j]=unit[2*N-i][j]=u;
  }
 }
 for(auto &d:obs)for(int i=0;i<D;i++){
  require(bool(cin>>d.a[i]>>d.b[i])&&0<=d.a[i]&&d.a[i]<=d.b[i]&&d.b[i]<=2*S,"port likelihood");
 }
 int a=near(.18),b=near(.052);
 L dx=unit[a].back()-unit[2*N-a].back();
 L start=unit[a][M]+unit[2*N-a][M],width=unit[a].back()+unit[2*N-a].back()-start;
 L spread=unit[b].back()-unit[2*N-b].back();
 require(dx>0&&width>0,"pin normalization");
 for(int j=0;j<K;j++){
  for(int i=0;i<D;i++)require(unit[i][j]==unit[2*N-i][2*M-j],"signed unit law");
  require(unit[0][j]==0&&unit[N][j]==S,"anchors");
  L s=Z(unit[a][j]-unit[2*N-a][j])*S/dx;
  even[j]=down(Z(unit[a][j]+unit[2*N-a][j]-start)*S,width);
  odd[j]=20*(unit[b][j]-unit[2*N-b][j]-L(Z(spread)*s/S));
  vertices[j]={s,even[j],odd[j]};
  require(abs(s)<=S&&0<=even[j]&&even[j]<=S&&abs(odd[j])<2*S,"normalization");
 }
 for(Plane a:ov){require(!a.c&&!a.d&&abs(a.b)<1024,"even fan");fV.push_back(price(even,a,false));}
 for(Plane a:wlows){require(!a.d&&abs(a.b)+abs(a.c)<512,"lower fan");fL.push_back(price(odd,a,false));}
 for(Plane a:whigh){require(!a.d&&abs(a.b)+abs(a.c)<512,"upper fan");fU.push_back(price(odd,a,true));}
 require(!fV.empty()&&!fL.empty()&&!fU.empty(),"nonempty fans");
 for(int j=0;j<K;j++){
  int k=K-1-j;
  require(vertices[k].x==-vertices[j].x&&even[k]==even[j]&&odd[k]==-odd[j],"odd reflection");
 }
}
struct Seg{L a,b;};
struct Key{
 array<Seg,3> lim;
 array<double,6> index()const{
  array<double,6> r;
  for(int i=0;i<3;i++){
   r[2*i]=double(lim[i].a)/S;r[2*i+1]=double(lim[i].b)/S;
  }
  return r;
 }
};
struct Octant{array<Both,8> table;L funds[8];};
map<array<double,6>,Octant> known;
Coeff support(const vector<Coeff>& list, Plane v){
 auto it=find_if(list.begin(),list.end(),[&](const Coeff& q){
  return q.b==array<L,3>{proposal(v.b),proposal(v.c),proposal(v.d)};
 });
 require(it!=list.end(),"global polar chart");return *it;
}
Vector fund(int h){
 require(abs(h)<=8000,"funding coefficient");
 Vector u;
 for(int k=K-1;k>=0;k--){
  u[k]=200*S;
  for(int i=max(0,k-1);i<=min(k,K-2);i++){
   Z scale=100*M*M;
   Z v=scale+min(h*tilt[i],h*tilt[i+1]);
   if(v>=0)u[k]=min(u[k],down(v*S*S,scale*max(top[i],top[i+1])));
   else{
    L lower=down(-Z(7)*h*h*S,200000);
    if(bot[i]&&bot[i+1])lower=max(lower,down(v*S*S,scale*min(bot[i],bot[i+1])));
    u[k]=min(u[k],lower);
   }
  }
 }
 return u;
}
const Octant& estimate(Key key){
 auto name=key.index();auto [where,create]=known.try_emplace(name);
 auto& out=where->second;if(!create)return out;
 auto &h=hints.at(name);
 auto vf=support(fV,h.vl),lf=support(fL,h.l0),uf=support(fU,h.h0);
 const auto [xx,vv,ww]=key.lim;
 array<Pt3,8> points{};
 Z dwl=0,dwu=0;
 for(int i=7;i>=1;i-=2){
  auto& b=points[i];b.x=i>=4?xx.b:xx.a;
  Z vm=vf.eval(b);
  if(i&2)for(const auto &k:fV)vm=max(vm,k.eval(b));
  b.v=i&2?vv.b+ceilq(vm*(S-vv.b),Z(S)*S):vv.a+down(vm*(S-vv.a),Z(S)*S);
  require(abs(b.v)<4*S,"even coordinate");
  points[i-1]=b;
  for(auto &l:fL)dwl=max(dwl,l.eval(b)-lf.eval(b));
  for(auto &u:fU)dwu=max(dwu,uf.eval(b)-u.eval(b));
 }
 for(int i=0;i<8;i++){
  auto& p=points[i];
  L t=i&1?ww.b:ww.a;
  Z low=lf.eval(p),high=uf.eval(p);
  Z gap=(i&1)?(S-t)*dwl:-t*dwu;
  Z r=low*(S-t)+high*t+gap;
  p.w=i&1?ceilq(r,Z(S)*S):down(r,Z(S)*S);
  require(abs(p.w)<100*S&&abs(p.v)<4*S,"polar corner");
 }
 auto bill=price(fund(h.gamma),h.cost,false);
 for(int i=0;i<8;i++){
  out.funds[i]=min({256*S,eq(bill.eval(points[i])),proposal(boxes.at(name)[i].fund)});
  require(out.funds[i]>S/3,"available mass");
 }
 for(int i=D-1;i>=0;--i){
  auto low=price(unit[i],h.lo[i],false),high=price(unit[i],h.hi[i],true);
  L fee=(i%N==0?0:(35*S+999999)/1000000);
  for(int j=0;j<8;j++){
   auto& q=out.table[j];
   q.a[i]=eq(low.eval(points[j]))-fee;
   q.b[i]=greaterq(high.eval(points[j]))+fee;
   require(abs(q.a[i])<16*S&&abs(q.b[i])<16*S,"angular collar");
  }
 }
 return out;
}
struct Law{
 int j[8],n=0;
 Z charge[8];
 void entry(int tilt,Z size){
  if(!size)return;
  require(abs(tilt)<=Q&&size>=0&&n<8,"positive split");
  j[n]=tilt;charge[n++]=size;
 }
 void spread(int sign,Z size,L a,L b){
  require(b>0&&0<=a&&a<=b,"split location");
  L k=Q*a/b,r=Q*a%b;
  entry(sign*k,size*(b-r));entry(sign*(k+1),size*r);
 }
 Both values(Z den,L mass,L scale,bool reverse)const{
  require(mass>0&&mass<=256*S&&scale>=0&&scale<=S,"input to port");
  Both g={}; Z sum=0,mean=0;
  for(int k=0;k<n;k++){
   int t=j[k];Z u=charge[k];sum+=u;mean+=u*t;
   require(u<=den,"unit probability");
   L w=eq(Z(down(mass*u,den))*scale);
   L z=greaterq(Z(ceilq(mass*u,den))*scale);
   auto& raw=obs[abs(t)];
   for(int i=0;i<D;i++){
    int c=((t<0)==reverse)?i:D-1-i;
    g.a[c]+=eq(Z(w)*raw.a[i]);g.b[c]+=greaterq(Z(z)*raw.b[i]);
   }
  }
  require(sum==den&&!mean,"mass and tilt balance");
  for(int k=0;k<D;k++)require(g.a[k]>=0&&g.b[k]>=g.a[k]&&g.b[k]<=10*S,"port bound");
  return g;
 }
};
Col pool(const Both& a,const Both& b,Col gain={}){
 int ends[D],n=0;
 for(int i=D-1;i>=0;i--){
  gain[i]+=a.b[i]-b.a[i];require(abs(gain[i])<=200*S,"roof guard");
  if(i==D-1)continue;
  int j=i+1;
  while(n){
   int k=ends[n-1];
   if((gain[j]-gain[i])*(pos(k)-pos(j))>=(gain[k]-gain[j])*(pos(j)-pos(i)))break;
   --n;j=k;
  }
  ends[n++]=j;
 }
 int i=0;
 while(n){
  int k=ends[--n];
  L span=pos(k)-pos(i);
  for(int j=i+1;j<k;j++){
   L val=gain[i]*(pos(k)-pos(j))+gain[k]*(pos(j)-pos(i));
   gain[j]=val/span+(val%span>0);
  }
  i=k;
 }
 require(i==D-1,"majorant range");return gain;
}
struct Read{Both coarse,fine;Col inner;L fee;};
Read design(const Both& native,L budget,L scale,bool rev,const Arm& a,const double* y){
 double u=clamp(y[0],.01,.99999);
 double b=low(y[1],a.fund,u);
 L q=clamp<L>(proposal(u,H),1,H-1),r=clamp<L>(proposal(b,H),1,H-1);
 L s=clamp<L>(proposal(y[2]*(u+b)/(a.fund*u*b),H),0,H);
 Law small,big;small.spread(1,r,q,H);small.spread(-1,q,r,H);
 for(int i=0;i<small.n;i++){
  int t=small.j[i];Z p=small.charge[i];
  if(t>=0)big.entry(t,p*(Q*H));
  else{
   L a=Q*H+t*s;
   big.entry(-Q,p*(-t*s));
   if(a>0)big.spread(-1,p,-t*(H-s),a);
  }
 }
 Z den=(q+r)*H;
 auto f=small.values(den,budget,scale,rev),g=big.values(den*Q*H,budget,scale,rev);
 auto inner=pool(native,f,pool(f,native,pool(g,native)));
 return {f,g,inner,2*scale+2*f.b[N]+g.b[N]};
}
struct Fees{L u[6]={};};
struct Region{array<Seg,7> cuts;};
struct Pair{
 const Octant &strong,&weak;
 const List &ya,&za;
 L r;
 const Layer* guesses;
 Fees get(int j,int k,const array<int,6>& dir){
  Both y=strong.table[j],z;
  auto& w=weak.table[k];
  for(int i=0;i<D;i++){
   z.a[D-1-i]=eq(Z(w.a[i])*r);
   z.b[D-1-i]=greaterq(Z(w.b[i])*r);
  }
  Fees h;
  if(dir[0]+dir[1]+dir[2]+dir[3]+dir[4]){
   Col d=pool(y,z),e=pool(z,y);
   for(int i=D-1;i>=0;i--){
    L v=z.b[i]+d[i],s=y.b[i]+e[i]-v;
    for(int c=4;c>=0;c--)if(dir[c])h.u[c]=max(h.u[c],4*v+c*s);
   }
   for(int c=0;c<5;c++)if(dir[c]){
    h.u[c]=ceilq(h.u[c],4)+ceilq(3*(S+r),2*N*N);
   }
  }
  if(dir[5]){
   auto knobs=guesses->at(j*8+k).knobs;
   Read a=design(y,strong.funds[j],S,0,ya[j],knobs.data());
   Read b=design(z,weak.funds[k],r,1,za[k],knobs.data()+3);
   auto f=pool(a.coarse,b.fine),g=pool(b.coarse,a.fine);
   for(int i=0;i<D;i++){
    L due=y.b[i]+z.b[i]+a.inner[i]+b.inner[i]+f[i]+g[i];
    h.u[5]=max(due,h.u[5]);
   }
   h.u[5]=ceilq(h.u[5]+ceilq(3*(a.fee+b.fee),2*N*N),2);
  }
  return h;
 }
};
long long paid=0,regions=0,oracles=0;
L slack=S;
struct Pay{
 L a=0,b=0;
 void add(const Both& c,Trial t,L size,bool right){
  int i=t.a,j=t.b,k=t.x;int m=t.c,n=t.d;
  L l=pos(j)-pos(k),r=pos(k)-pos(i);
  if(!l&&!r)r=1;
  if(right)i=2*N-i,j=2*N-j,k=2*N-k,m=1-m,n=1-n;
  L bare=c.a[k]-ceilq(l*(1-m)*c.b[i]+r*(1-n)*c.b[j],l+r);
  L gain=down(l*m*c.a[i]+r*n*c.a[j],l+r);
  a+=size*(right?gain:bare);b+=size*(right?bare:gain);
 }
};
void leaf(const Region& cell,const vector<Offer>& prices,bool strip){
 const L numerator=strip?980001:9751,denominator=strip?1000000:10000;
 auto &c=cell.cuts;
 Key x{{c[1],c[2],c[3]}},y{{c[4],c[5],c[6]}};
 auto &first=estimate(x),&last=estimate(y);
 auto &ay=boxes.at(x.index()),&az=boxes.at(y.index());
 array<int,6> kinds{};
 for(auto &menu:prices)for(auto &action:menu.mix){
  require(action.first.u>=0&&action.first.u<6,"upper index");
  kinds[action.first.u]=1;
 }
 Fees table[2][8][8];L rates[]={c[0].a,c[0].b};
 for(int i=0;i<2;i++){
  auto key=make_tuple(ay[0].id,az[0].id,int(round(double(rates[i])*1e6/S)));
  Pair f{first,last,ay,az,rates[i],&direct_cache.at(key)};
  for(int j=0;j<8;j++)for(int k=0;k<8;k++)table[i][j][k]=f.get(j,k,kinds);
 }
 if(kinds[5])oracles+=128;
 int start=1024;
 for(auto g=prices.rbegin();g!=prices.rend();++g){
  require(g->right==start&&g->left>=0&&g->left<start,"complete price sectors");
  start=g->left;
  Pay ys[8],zs[8];L q[6]={};
  L used=0;
  for(auto it=g->mix.rbegin();it!=g->mix.rend();++it){
   auto [t,u]=*it;
   require(t.a>=0&&t.b<D&&t.a<=t.x&&t.x<=t.b&&(t.c==0||t.c==1)&&(t.d==0||t.d==1),"trial");
   L m=min(TICK-used,max<L>(0,proposal(u,TICK)));
   if(it+1==g->mix.rend())m=TICK-used;
   used+=m;q[t.u]+=m;
   for(int j=0;j<8;j++){
    ys[j].add(first.table[j],t,m,0);zs[j].add(last.table[j],t,m,1);
   }
  }
  require(used==TICK,"support probability");
  for(int i=0;i<2;i++)for(int j=0;j<8;j++)for(int k=0;k<8;k++){
   Z cost=0;for(int c=0;c<6;c++)cost+=Z(table[i][j][k].u[c])*q[c];
   L a=ys[j].a+eq(Z(zs[k].a)*rates[i]),b=ys[j].b+eq(Z(zs[k].b)*rates[i]);
   int l=a>=b?g->left:g->right;
   Z s=denominator*(Z(l)*a+Z(1024-l)*b)-1024*numerator*cost;
   if(s<0){
    for(auto &p:cell.cuts)cerr<<double(p.a)/S<<".."<<double(p.b)/S<<" ";
    cerr<<" shortfall "<<double(s)/(1024.*denominator*TICK*S)<<" corner "<<i<<j<<k<<endl;
    auto &p=direct_cache.at(make_tuple(ay[0].id,az[0].id,int(round(double(rates[i])*1e6/S))))[8*j+k];
    for(int u=0;u<6;u++)if(q[u])cerr<<u<<" normalized cost "<<double(table[i][j][k].u[u])/S<<" proposal "<<p.cap[u]/rho<<endl;
    cerr<<" funded "<<double(first.funds[j])/S<<" "<<double(last.funds[k])/S<<" nominal "<<ay[j].fund<<" "<<az[k].fund<<endl;
   }
   require(s>=0,"mixed prices");
   slack=min(slack,down(s,1024*denominator*TICK));
  }
  ++paid;
 }
 require(!start,"lambda zero");regions++;
}
void verify(Region root,bool strip){
 vector<Region> pending{root};
 for(auto &item:proof){
  require(!pending.empty(),"excess cut");
  auto a=pending.back();pending.pop_back();
  int s=item.split;
  if(s==-1){leaf(a,item.menu,strip);continue;}
  if(s==7){require(a.cuts[1].b < -a.cuts[4].b,"ignored sign");continue;}
  require(0<=s&&s<7,"geometric split");
  Region b=a;
  auto [l,h]=a.cuts[s];
  require(h-l>=2&&(h-l)%2==0,"exact halves");
  b.cuts[s].a=a.cuts[s].b=(l+h)/2;
  pending.push_back(a);pending.push_back(b);
 }
 require(pending.empty(),"unpaid domains");
}
void checked(bool strip){
 load();
 for(int d:{1,3,2,0}){
  if(strip&&!d)continue;
  Seg one{0,S},minus{-S,0};
  Seg rate=d==0?Seg{3*S/4,S}:(strip||d==1)?Seg{0,3*S/4}:one;
  Region region{{rate,d==2?minus:one,one,one,d==3?minus:one,one,one}};
  Box f{{0,1},{0,1},{0,1}},g=f;
  if(d==2)f.a={-1,0};
  if(d==3)g.a={-1,0};
  Case c{f,g,{double(rate.a)/S,double(rate.b)/S}};
  proof.clear();
  require(run(c,0),"search failed");
  verify(region,strip);
  cout<<(strip?"polar98 ":"polar ")<<d<<" domains "<<regions<<" intervals "<<paid<<" bank checks "<<oracles<<" min/Q33 "<<slack<<endl;
  ctrl.clear();ports.clear();book.clear();direct_cache.clear();full.clear();
 }
}
}
int main(int argc,char** argv){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 bool strip=argc==2&&string(argv[1])=="strip";
 if(argc!=1&&!strip)return 2;
 prep();rho=strip?.9801:.9752;limit=260000;
 polar::checked(strip);stats();
}

'''


# Independent stack traversal with all integer decoder elections and price mixtures.
READER = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <tuple>
#include <unordered_map>
#include <vector>
using namespace std;
using L=int64_t;using W=__int128_t;
constexpr int unit=4194304, rate=1048576, den=4096, half=256;
void must(bool ok,const char* why){if(!ok)throw runtime_error(why);}
int take(){int c=cin.get();must(c!=EOF,"truncated proof");return c;}
int readint(){uint32_t t=0;for(int s=0;s!=32;s+=8)t|=uint32_t(take())<<s;return int32_t(t);}
L floorq(L a,L b){must(b>0,"denominator");return a>=0?a/b:-1-((-1-a)/b);}
int roundbound(W a,L b,bool low){
    W t=a/b,r=a%b;if(low&&r<0)--t;if(!low&&r>0)++t;
    must(t>=-(1<<28)&&t<=(1<<28),"bound too large");return int(t);
}
using P=array<int,2>;using Face=array<P,3>;using Box=array<Face,4>;
using Strip=array<int,2>;using Curve=vector<Strip>;
vector<int> grid;
array<int,5> floorline;
array<int,9> divisions;
vector<P> names;
vector<Curve> experiments;
int n;
void numeric(const char* path){
    ifstream in(path);int b,q,s;must(bool(in>>n>>b>>q>>s),"missing numeric input");
    must(b==half&&q==den&&s==rate&&n>=65&&n<255,"unexpected numeric header");
    grid.resize(n);for(int& x:grid)must(bool(in>>x),"missing prior");
    must(grid[0]==0&&grid[n-1]==den,"grid endpoints");
    for(int k=1;k<n;k++){
        int step=grid[k]-grid[k-1],dist=min(grid[k-1],den-grid[k]);
        must(step>0&&grid[k]==den-grid[n-1-k],"grid order or reflection");
        must(dist?step*step<=4*dist:step==1,"failed curvature debit");
    }
    for(int i=0;i<9;i++){
        int j=find(grid.begin(),grid.end(),i*den/8)-grid.begin();
        must(j<n,"group boundary");divisions[i]=j;
    }
    vector<Curve> rows(half+1,Curve(n));
    for(auto& curve:rows)for(int z=0;z<n;z++){
        auto& e=curve[z];must(bool(in>>e[0]>>e[1]),"short numeric row");
        must(e[0]>=0&&e[0]<=e[1]&&e[1]<=2*rate,"kernel band");
        if(z==0||z==n-1||grid[z]==den/2)
            must(e[0]==e[1]&&e[0]==(grid[z]==den/2?rate:0),"fixed kernel value");
    }
    string tmp;must(!(in>>tmp),"trailing numeric data");
    vector<int> odd,even,xx;
    for(auto &c:rows){
        int left=c[divisions[1]][0]+c[divisions[1]][1],right=c[divisions[7]][0]+c[divisions[7]][1];
        odd.push_back(left-right);even.push_back(left+right);
    }
    must(odd.back()>0&&even.back()>even.front(),"singular coordinate calibration");
    for(int v:odd)xx.push_back(64*int(floorq(L(v)*(unit/64)+odd.back()/2,odd.back())));
    must(is_sorted(xx.begin(),xx.end())&&xx.front()==0&&xx.back()==unit,"invalid skew names");
    for(int j=0;j<=4;j++){
        int i=0;while(xx.at(i)<j*unit/4)++i;
        int d=even.back()-even.front();
        floorline[j]=int(unit/256*floorq(256LL*(even[i]-even.front())+d/2,d));
    }
    must(floorline[0]==0&&floorline[4]==unit&&floorline[1]>=0,"polygon ends");
    for(int j=1;j<4;j++)must(floorline[j+1]+floorline[j-1]>=2*floorline[j],"polygon convexity");
    for(int j=-half;j<=half;j++){
        int x=xx[abs(j)],k=min(3,4*x/unit);
        L ev=L(unit*(k+1)/4-x)*floorline[k]+L(x-unit*k/4)*floorline[k+1];
        must(ev%(unit/4)==0,"nonintegral chart ordinate");
        names.push_back({j<0?-x:x,int(ev/(unit/4))});
        auto c=rows[abs(j)];if(j<0)reverse(c.begin(),c.end());experiments.push_back(move(c));
    }
}
struct Eq{int u,v,w; L val(P p)const{return L(u)*unit+L(v)*p[0]+L(w)*p[1];}};
using Form=array<Eq,2>;
set<array<int,5>> priced;
void price(Eq f,int z,int side){
    if(!priced.insert({z,side,f.u,f.v,f.w}).second)return;
    must(abs(L(f.u))<=16LL*rate&&abs(L(f.v))<=4LL*rate&&abs(L(f.w))<=4LL*rate,"unbounded plane");
    for(size_t j=0;j<names.size();j++){
        L x=f.val(names[j]);
        if(!side)must(x<=L(unit)*experiments[j][z][0],"invalid lower plane");
        else must(x>=L(unit)*experiments[j][z][1],"invalid upper plane");
    }
}
struct Tile{Face f;vector<Form> form;};
vector<Tile> tiles;
void shape_record(){
    must(readint()==int(tiles.size()),"unordered shape id");Tile t;
    for(auto &p:t.f)for(auto &u:p){u=readint();must(abs(L(u))<=unit,"shape coordinate");}
    for(int z=0;z<n;z++){
        Form f;for(int dir=0;dir<2;dir++){
            f[dir]={readint(),readint(),readint()};price(f[dir],z,dir);
        }t.form.push_back(f);
    }tiles.push_back(move(t));
}
struct ArrHash{template<size_t N>size_t operator()(const array<int,N>& k)const{
    uint64_t x=17;for(int i:k)x=x*1000003+uint32_t(i);return x;
}};
unordered_map<array<int,3>,int,ArrHash> curveidx;
vector<Curve> curves;
unordered_multimap<uint64_t,int> bycontent;
int vertex(int id,int k,int r){
    if(!r)return 0;array<int,3> key{id,k,r};
    auto it=curveidx.find(key);if(it!=curveidx.end())return it->second;
    auto& t=tiles[id];Curve c;
    for(auto sheet:t.form){
        int l=roundbound(W(r)*sheet[0].val(t.f[k]),L(unit)*unit,true);
        int h=roundbound(W(r)*sheet[1].val(t.f[k]),L(unit)*unit,false);
        must(l<=h,"empty corner interval");c.push_back({l,h});
    }
    uint64_t hash=1469598103934665603ULL;
    for(auto bounds:c)for(int x:bounds)hash=(hash^uint32_t(x))*1099511628211ULL;
    auto range=bycontent.equal_range(hash);
    for(auto p=range.first;p!=range.second;++p)if(curves[p->second]==c){
        int i=p->second;curveidx.emplace(key,i);return i;
    }
    int i=curves.size();curves.push_back(move(c));bycontent.emplace(hash,i);curveidx.emplace(key,i);return i;
}
struct Pool{int left,right;L change,width;};
unordered_map<array<int,2>,vector<int>,ArrHash> majorants;
const vector<int>& concavify(int positive,int negative){
    array<int,2> key{positive,negative};auto it=majorants.find(key);if(it!=majorants.end())return it->second;
    vector<int> f(n),poly(n);for(int j=0;j<n;j++)f[j]=curves[positive][j][1]-curves[negative][j][0];
    vector<Pool> pools;
    for(int j=1;j<n;j++){
        Pool p{j-1,j,L(f[j])-f[j-1],grid[j]-grid[j-1]};
        while(!pools.empty()){
            const Pool& a=pools.back();if(a.change*p.width>=p.change*a.width)break;
            p.left=a.left;p.width+=a.width;p.change+=a.change;pools.pop_back();
        }
        pools.push_back(p);
    }
    for(auto b:pools)for(int z=b.left;z<=b.right;z++)
        poly[z]=f[b.left]-int(floorq(-b.change*(grid[z]-grid[b.left]),b.width));
    return majorants.emplace(key,move(poly)).first->second;
}
using Arms=array<int,3>;
using Ceiling=array<int,8>;
unordered_map<Arms,Ceiling,ArrHash> ceilings;
const Ceiling& path(Arms order){
    auto it=ceilings.find(order);if(it!=ceilings.end())return it->second;
    if(ceilings.size()>360000)ceilings.clear();
    if(majorants.size()>52000)majorants.clear();
    auto& g=concavify(order[1],order[0]);auto& h=concavify(order[2],order[1]);Ceiling c{};
    for(int j=0;j<8;j++){
        int maxval=-(1<<28);
        for(int z=divisions[j];z<=divisions[j+1];z++)
            maxval=max(maxval,curves[order[0]][z][1]+g[z]+h[z]);
        c[j]=maxval;
    }return ceilings.emplace(order,c).first->second;
}

using LongCurve=vector<L>;
unordered_map<array<int,2>,LongCurve,ArrHash> tailbook;
unordered_map<Arms,Ceiling,ArrHash> solved;

const LongCurve& reduced(int gain,int debit){
    array<int,2> key{gain,debit};auto it=tailbook.find(key);
    if(it!=tailbook.end())return it->second;
    LongCurve y(n),result(n);
    for(int j=0;j<n;j++)y[j]=7LL*curves[gain][j][1]-8LL*curves[debit][j][0];
    vector<Pool> slopes;
    for(int j=1;j<n;j++){
        Pool s{j-1,j,y[j]-y[j-1],grid[j]-grid[j-1]};
        while(!slopes.empty()&&s.change*slopes.back().width>=slopes.back().change*s.width){
            auto a=slopes.back();slopes.pop_back();s.left=a.left;s.width+=a.width;s.change+=a.change;
        }slopes.push_back(s);
    }
    for(auto s:slopes)for(int j=s.left;j<=s.right;j++)
        result[j]=y[s.left]-floorq(-s.change*(grid[j]-grid[s.left]),s.width);
    return tailbook.emplace(key,move(result)).first->second;
}

unordered_map<array<int,2>,LongCurve,ArrHash> legs;
unordered_map<Arms,Ceiling,ArrHash> stars;
const LongCurve& nested(int j,int i){
    array<int,2> key{j,i};auto it=legs.find(key);if(it!=legs.end())return it->second;
    const auto& g=concavify(j,i);LongCurve f(n),out(n);vector<Pool> pool;
    for(int z=0;z<n;z++)f[z]=2LL*g[z]+curves[i][z][1]-curves[j][z][0];
    for(int z=1;z<n;z++){
        Pool v{z-1,z,f[z]-f[z-1],grid[z]-grid[z-1]};
        while(!pool.empty()&&pool.back().change*v.width<v.change*pool.back().width){
            v.left=pool.back().left;v.width+=pool.back().width;v.change+=pool.back().change;pool.pop_back();
        }pool.push_back(v);
    }
    for(auto p:pool)for(int z=p.left;z<=p.right;z++)
        out[z]=f[p.left]-floorq(-p.change*(grid[z]-grid[p.left]),p.width);
    return legs.emplace(key,move(out)).first->second;
}
const Ceiling& star(Arms order){
    int j=order[0],x=min(order[1],order[2]),y=max(order[1],order[2]);Arms key{j,x,y};
    auto it=stars.find(key);if(it!=stars.end())return it->second;
    if(stars.size()>55000)stars.clear();if(legs.size()>32000)legs.clear();
    if(majorants.size()>52000)majorants.clear();
    const auto& a=nested(j,x);const auto& b=nested(j,y);Ceiling out;
    L debit=-floorq(-3LL*curves[j][divisions[4]][1],2*den);
    for(int g=0;g<8;g++){
        L best=-(1LL<<60);
        for(int z=divisions[g];z<=divisions[g+1];z++)
            best=max(best,a[z]+b[z]+curves[x][z][1]+curves[y][z][1]);
        out[g]=roundbound(best,2,false)+debit;
    }return stars.emplace(key,out).first->second;
}
const Ceiling& read_price(Arms order,int folded){
    if(folded==2)return star(order);
    if(!folded)return path(order);
    auto it=solved.find(order);if(it!=solved.end())return it->second;
    if(solved.size()>70000)solved.clear();if(tailbook.size()>24000)tailbook.clear();
    if(majorants.size()>52000)majorants.clear();
    LongCurve total(n,0);
    for(int k=0;k<3;k++){
        vector<int> left;for(int i=0;i<3;i++)if(i!=k)left.push_back(order[i]);
        const auto& first=concavify(left[1],left[0]);const auto& last=reduced(order[k],left[1]);
        for(int j=0;j<n;j++)total[j]+=8LL*(curves[left[0]][j][1]+L(first[j]))+last[j];
    }
    Ceiling u;for(int g=0;g<8;g++){
        auto x=max_element(total.begin()+divisions[g],total.begin()+divisions[g+1]+1);
        u[g]=roundbound(*x,23,false);
    }return solved.emplace(order,u).first->second;
}
using Enc=array<int,11>;
struct Term{int arm,k,side;L coeff;};
struct Policy{L scale;vector<vector<Term>> alternatives;};
map<Enc,Policy> library;
const Policy& decode(const Enc& e){
    auto it=library.find(e);if(it!=library.end())return it->second;
    int q=e[0],left=e[1],right=e[2];
    must(q<n,"root prior");
    bool split=left!=255;
    must(split?(right<n&&left<q&&q<right):right==255,"root bracket");
    int parent[2]={split?left:q,right},cnt=split?2:1;
    L den0=split?grid[right]-grid[left]:1,w0[2]={split?grid[right]-grid[q]:1,split?grid[q]-grid[left]:0};
    int nc[2]={1,1};L divisor[2]={1,1};
    for(int t=0;t<cnt;t++){
        int k=3+4*t,i=e[k],j=e[k+1],a=e[k+2],b=e[k+3];
        must(i<6&&j<3,"branch owner");
            if(i>=3){i-=3;must(split && i!=j,"invalid common refinement");}
        if(i!=j){must(a<parent[t]&&parent[t]<b&&b<n,"child bracket");nc[t]=2;divisor[t]=grid[b]-grid[a];}
    }
    Policy res;res.scale=den0*lcm(divisor[0],divisor[1]);
    for(int d=0;d<(split?3:1);d++)for(int il=0;il<nc[0];il++)for(int ir=0;ir<nc[1];ir++){
        bool keep=true; map<pair<int,int>,L> expr;
        if(split)expr[{d,q}]+=res.scale;
        for(int t=0;t<cnt;t++){
            int k=3+4*t,i=e[k],j=e[k+1],a=e[k+2],b=e[k+3],z=parent[t],elected=(t?ir:il)?j:i;
            bool lifted=i>=3;if(lifted)i-=3;
            elected=(t?ir:il)?j:i;
            if(split && i!=j && (lifted || d==i || d==j)){
                if((t?ir:il)!=0){keep=false;break;} elected=d;
            }
            L mass=w0[t]*(res.scale/den0);
            if(split)expr[{d,z}]-=mass;
            expr[{elected,z}]+=mass;
            if(i!=j){
                L ml=(mass/divisor[t])*(grid[b]-grid[z]),mr=mass-ml;
                must(mass%divisor[t]==0,"invalid common denominator");
                expr[{elected,a}]-=ml;expr[{elected,b}]-=mr;
                expr[{i,a}]+=ml;expr[{j,b}]+=mr;
            }
        }
        if(!keep)continue; vector<Term> row;for(auto [ind,v]:expr)if(v)row.push_back({ind.first,ind.second,v<0,v});
        res.alternatives.push_back(move(row));
    }
    must(!res.alternatives.empty(),"empty decoder bill");
    return library.emplace(e,move(res)).first->second;
}
struct Combo{int mass,kind;Arms order;const Policy* tree;};
struct Trial{int mask;vector<Combo> combo{};};
using Ordered=array<Arms,6>;
const Ordered orders={{{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}}};
struct Pending{Box box;int owing;};
vector<Pending> pending;
int goal,startat,endat,nextroot;L nodes=0,terminal=0,claims=0,roots=0;
void root(){
    must(pending.empty()&&nextroot<endat&&readint()==nextroot,"root coverage");
    int i=nextroot++;array<int,3> sector{i/64,(i/8)%8-4,i%8-4};Box b;array<vector<Face>,3> choices;
    for(int s=0;s<3;s++){
        int j=sector[s];
        P l{j*(unit/4),floorline[abs(j)]},r{(j+1)*(unit/4),floorline[abs(j+1)]};
        {
            P outer=j<0?l:r,inner=j<0?r:l,bottom=outer;outer[1]=inner[1]=unit;
            choices[s].push_back({inner,l,r});
            if(outer!=bottom)choices[s].push_back({inner,outer,bottom});
        }
    }
    b[3]={P{0,0},P{unit,0},P{unit,unit}};
    for(auto& c:choices)reverse(c.begin(),c.end());
    for(auto a:choices[0])for(auto p:choices[1])for(auto q:choices[2]){
        b[0]=a;b[1]=p;b[2]=q;pending.push_back({b,255});roots++;
    }
}
void check_node(){
    must(!pending.empty(),"unexpected node");auto task=pending.back();pending.pop_back();nodes++;
    if(library.size()>4096)library.clear();
    if(curves.size()>90000||curveidx.size()>300000){
        ceilings.clear();majorants.clear();curveidx.clear();bycontent.clear();curves.resize(1);legs.clear();stars.clear();solved.clear();tailbook.clear();
    }
    Arms id;for(int i=0;i<3;i++){id[i]=readint();must(id[i]>=0&&size_t(id[i])<tiles.size()&&tiles[id[i]].f==task.box[i],"shape not the pending closed face");}
    int dim=take(),edge=take(),nw=take();
    vector<Trial> ws;int m=task.owing;
    for(int k=0;k<nw;k++){
        int bits=take(),np=take();
        must(bits&&(bits&m)==bits,"unowed or repeated group");
        m-=bits;
        must(np>0&&np<=26,"policy support size");
        Trial w{bits};L mass=0;
        for(int j=0;j<np;j++){
            int weight=readint(),o=take();
            must(weight>0&&weight<=(1<<22)&&o<15,"policy mixture member");
            Enc t;for(int& v:t)v=take();
            int kind=o<6?0:o<9?2:1;
            w.combo.push_back({weight,kind,orders[o<6?o:o<9?2*(o-6):o-9],&decode(t)});
            mass+=weight;
        }
        must(mass<=(1<<22),"policy mixture scale");
        ws.push_back(move(w));claims++;
    }
    if(!ws.empty())for(P st:task.box[3]){
        int debit=int(-floorq(-3LL*rate*(unit+st[0]+st[1]),2LL*den*unit));
        array<Arms,3> corner;for(int k=0;k<3;k++){
            corner[0][k]=vertex(id[0],k,unit);corner[1][k]=vertex(id[1],k,st[0]);corner[2][k]=vertex(id[2],k,st[1]);
        }
        for(int a:corner[0])for(int j=0;j<(st[0]?3:1);j++)for(int k=0;k<(st[1]?3:1);k++){
            Arms v{a,corner[1][j],corner[2][k]};
            for(const auto& w:ws){
                auto low=[&](const Policy& t){
                    int ans=1<<28;for(auto& row:t.alternatives){
                        W s=0;for(auto term:row)s+=W(term.coeff)*curves[v[term.arm]][term.k][term.side];
                        ans=min(ans,roundbound(s,t.scale,true));
                    }return ans;
                };
                W gap=0;
                for(auto& a:w.combo){
                    auto& o=a.order;
                    auto& u=read_price({v[o[0]],v[o[1]],v[o[2]]},a.kind);
                    int hi=-(1<<28);
                    for(int g=0;g<8;g++)if((w.mask>>g)&1)hi=max(hi,u[g]);
                    gap+=W(a.mass)*(200LL*low(*a.tree)-L(goal)*(hi+debit));
                }
                must(gap>=0,"failed multi-policy comparison");
            }
        }
    }
    if(!m){must(dim==255&&edge==255,"redundant or forged branch");terminal++;return;}
    must(dim<4&&edge<3,"unpaid group at leaf");int j=(edge+1)%3;P p;
    for(int s=0;s<2;s++){
        int sum=task.box[dim][edge][s]+task.box[dim][j][s];must(sum%2==0,"non-dyadic midpoint");p[s]=sum/2;
    }
    Pending a{task.box,m},b=a;a.box[dim][edge]=p;b.box[dim][j]=p;
    pending.push_back(b);pending.push_back(a);
}
int main(int argc,char** argv){try{
    ios::sync_with_stdio(false);cin.tie(nullptr);must(argc==5,"arguments");
    goal=stoi(argv[2]);startat=stoi(argv[3]);endat=stoi(argv[4]);nextroot=startat;
    must((goal==185||goal==186)&&startat>=0&&endat<=256&&startat<endat,"scope");
    numeric(argv[1]);curves.emplace_back(n,Strip{0,0});
    string magic;for(int j=0;j<8;j++)magic+=char(take());must(magic=="VERTmix1","wrong proof type");
    for(;;){
        int op=take();if(op=='s')shape_record();else if(op=='r')root();else if(op=='n')check_node();
        else if(op=='z')break;else throw runtime_error("unknown proof opcode");
    }
    must(pending.empty()&&nextroot==endat&&cin.peek()==EOF,"truncated forest or trailing data");
    must(nodes==2*terminal-roots,"forest count");
    cout<<"PEER target="<<goal<<" tables=1 sections="<<endat-startat
        <<" nodes="<<nodes<<" leaves="<<terminal<<" grouped_witnesses="<<claims
        <<" repriced_planes="<<priced.size()<<" open=0\n";
    return 0;
}catch(const exception& e){cerr<<"REJECT: "<<e.what()<<'\n';return 1;}}
'''


# Untrusted search only. Small matrix games suggest rational comparison mixtures.
OFFER = r'''#include <cstring>

#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <limits>
#include <map>
#include <memory>
#include <stdexcept>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>
using namespace std;
using I=long long;
constexpr int SW=16,EW=6,START=4,A=1<<22,H=4,G=8,K=16;
int N,B,Q,S,target=92,first=0,last=256,depthlim=64;
constexpr bool robust=false,stream_proof=true,vertical=true;
void oct(int x){cout.put(char(x));}
void word(int x){uint32_t u=uint32_t(x);for(int k=0;k<4;k++)oct((u>>(8*k))&255);}
vector<int> p,groupL,groupR,kn;
array<int,H+1> even_knot;
I dn(I x,I d){if(d<=0)throw runtime_error("denominator"); return x/d-(x%d<0);}
I up(I x,I d){return -dn(-x,d);}
int safe(I n){if(n<-(1LL<<30)||n>(1LL<<30))throw runtime_error("ordinate overflow");return int(n);}
struct Point{int x,y;};
Point mid(Point a,Point b){
    if((a.x+b.x)%2||(a.y+b.y)%2)throw runtime_error("dyadic depth exhausted");
    return {(a.x+b.x)/2,(a.y+b.y)/2};
}
struct Plane{int a,b,c; I at(Point z)const{return I(a)*A+I(b)*z.x+I(c)*z.y;}};
struct Band{vector<int> l,h; bool operator==(const Band &o)const{return l==o.l&&h==o.h;}};
struct BandHash{size_t operator()(const Band& v)const{
    uint64_t k=0x9e3779b97f4a7c15ULL;
    for(int x:v.l)k=(k^unsigned(x))*0x100000001b3ULL;
    for(int x:v.h)k=(k^unsigned(x))*0x100000001b3ULL;
    return k;
}};
vector<Band> bands;
unordered_map<Band,int,BandHash> band_id;
int intern(Band b){
    auto it=band_id.find(b); if(it!=band_id.end())return it->second;
    int id=bands.size();band_id.emplace(b,id);bands.push_back(move(b));return id;
}
vector<vector<Plane>> lower,upper;
void read_model(){
    if(!(cin>>N>>B>>Q>>S)||Q!=4096||B!=256||S!=(1<<20)||N<32||N>256)throw runtime_error("header");
    p.resize(N);for(int& x:p)if(!(cin>>x))throw runtime_error("prior");
    if(p.front()!=0||p.back()!=Q)throw runtime_error("endpoints");
    for(int z=1;z<N;z++){
        int w=p[z]-p[z-1],m=min(p[z-1],Q-p[z]);
        if(w<=0||p[N-z]!=Q-p[z-1]||(m==0?w!=1:w*w>4*m))throw runtime_error("prior curvature bound");
    }
    auto index=[](int x){auto it=lower_bound(p.begin(),p.end(),x);if(it==p.end()||*it!=x)throw runtime_error("grid");return int(it-p.begin());};
    for(int j=0;j<=K;j++)kn.push_back(index(Q*j/K));
    for(int g=0;g<G;g++){groupL.push_back(index(Q*g/G));groupR.push_back(index(Q*(g+1)/G));}
    vector<Band> pos(B+1);
    for(auto &b:pos){b.l.resize(N);b.h.resize(N);for(int z=0;z<N;z++){
        if(!(cin>>b.l[z]>>b.h[z])||b.l[z]>b.h[z]||b.l[z]<0||b.h[z]>2*S)throw runtime_error("numeric table");
    }}
    string trailing;if(cin>>trailing)throw runtime_error("extra table entries");
    vector<int> skew(B+1),extra(B+1),xcoord(B+1);
    int u0=index(Q/8),u1=index(7*Q/8);
    for(int j=0;j<=B;j++){
        int f=pos[j].l[u0]+pos[j].h[u0],g=pos[j].l[u1]+pos[j].h[u1];
        skew[j]=f-g;extra[j]=f+g;
    }
    if(skew[0]!=0||skew[B]<=0||extra[B]<=extra[0])throw runtime_error("shape anchors");
    for(int j=0;j<=B;j++){
        xcoord[j]=64*safe(dn(I(skew[j])*(A/64)+skew[B]/2,skew[B]));
        if(xcoord[j]<0||xcoord[j]>A||(j&&xcoord[j]<xcoord[j-1]))throw runtime_error("shape names");
    }
    for(int i=0;i<=H;i++){
        int j=lower_bound(xcoord.begin(),xcoord.end(),i*(A/H))-xcoord.begin();
        even_knot[i]=(A/256)*safe(dn(256LL*(extra[j]-extra[0])+(extra[B]-extra[0])/2,extra[B]-extra[0]));
    }
    if(even_knot[0]!=0||even_knot[H]!=A||even_knot[1]<0)throw runtime_error("moment endpoints");
    for(int j=1;j<H;j++)if(2*even_knot[j]>even_knot[j-1]+even_knot[j+1])throw runtime_error("nonconvex lower chain");
    vector<Point> chart; vector<Band> box;
    for(int j=-B;j<=B;j++){
        int w=xcoord[abs(j)],i=min(H-1,w/(A/H));
        I n=I(w-i*(A/H))*(even_knot[i+1]-even_knot[i]);
        if(n%(A/H))throw runtime_error("nonintegral chart");
        chart.push_back({j<0?-w:w,even_knot[i]+safe(n/(A/H))});
        Band bnd;bnd.l.resize(N);bnd.h.resize(N);
        for(int z=0;z<N;z++){
            int k=j<0?N-1-z:z;
            bnd.l[z]=pos[abs(j)].l[k];bnd.h[z]=pos[abs(j)].h[k];
        }
        box.push_back(move(bnd));
    }
    vector<Point> samples;
    for(int u=-32;u<=32;u++){
        int j=(u+32)*B/32; Point f=chart.at(j);
        for(int v=0;v<=20;v++)samples.push_back({f.x,f.y+(A-f.y)*v/20});
    }
    lower.resize(N);upper.resize(N);
    for(int z=0;z<N;z++){
        map<pair<int,int>,int> slopes;slopes[{0,0}]=1;
        // Floating fits only propose slopes. The intercept of each is certified
        // at all signed names, including the continuous interpolation collar.
        for(int i=0;i<2*B;i+=B/8)for(int j=i+B/8;j<2*B;j+=B/8)for(int k=j+B/8;k<=2*B;k+=B/8){
            double x=(chart[j].x-chart[i].x)/double(A),y=(chart[j].y-chart[i].y)/double(A);
            double X=(chart[k].x-chart[i].x)/double(A),Y=(chart[k].y-chart[i].y)/double(A),det=x*Y-X*y;
            if(abs(det)<1e-10)continue;
            auto nom=[&](int n){return (box[n].l[z]+box[n].h[z])*0.5;};
            double h=nom(j)-nom(i),hh=nom(k)-nom(i);
            double b=(h*Y-hh*y)/det,c=(x*hh-X*h)/det;
            if(abs(b)<4*S&&abs(c)<4*S)slopes[{int(lround(b)),int(lround(c))}]=1;
        }
        vector<Plane> ls,hs;
        for(auto kv:slopes){
            auto [b,c]=kv.first;I low=1LL<<60,high=-(1LL<<60);
            for(int i=0;i<=2*B;i++){
                I v=I(b)*chart[i].x+I(c)*chart[i].y;
                low=min(low,I(A)*box[i].l[z]-v);high=max(high,I(A)*box[i].h[z]-v);
            }
            ls.push_back({safe(dn(low,A)),b,c});hs.push_back({safe(up(high,A)),b,c});
        }
        vector<bool> useL(ls.size()),useH(hs.size());
        for(Point c:samples){
            int l=0,h=0;for(int j=1;j<int(ls.size());j++){
                if(ls[j].at(c)>ls[l].at(c))l=j;
                if(hs[j].at(c)<hs[h].at(c))h=j;
            }
            useL[l]=useH[h]=true;
        }
        for(int j=0;j<int(ls.size());j++){if(useL[j])lower[z].push_back(ls[j]);if(useH[j])upper[z].push_back(hs[j]);}
    }
}
using Tri=array<Point,3>;
struct Shape{Tri t;array<int,3> ids;int center,enclosure,edge;I diam;array<int,2> child{{-1,-1}};};
vector<Shape> shapes;
map<array<int,6>,int> shape_key;
I metric(Point a,Point b,bool strength){
    I x=a.x-b.x,y=a.y-b.y;
    return strength?SW*(x*x+y*y):x*x+ y*y/EW;
}
pair<int,I> longest(const Tri &t,bool strength){
    int e=0;I d=-1;for(int k=0;k<3;k++){
        I n=metric(t[k],t[(k+1)%3],strength);
        if(n>d){e=k;d=n;}
    }return {e,d};
}
int shape(Tri t){
    array<int,6> key;for(int i=0;i<3;i++){key[2*i]=t[i].x;key[2*i+1]=t[i].y;}
    auto it=shape_key.find(key);if(it!=shape_key.end())return it->second;
    Shape sh;sh.t=t;tie(sh.edge,sh.diam)=longest(t,false);
    array<Band,3> b;Band c,enclosure;vector<Plane> sheets;
    for(int z=0;z<N;z++){
        auto best=[&](const vector<Plane>& v,int sign){
            int j=0;I high=-(1LL<<60);
            for(int k=0;k<int(v.size());k++){
                I val=sign*(v[k].at(t[0])+v[k].at(t[1])+v[k].at(t[2]));
                if(val>high){high=val;j=k;}
            }return v[j];
        };
        auto l=best(lower[z],1),h=best(upper[z],-1);I avg=0;
        if(stream_proof){sheets.push_back(l);sheets.push_back(h);}
        for(int i=0;i<3;i++){
            int x=safe(dn(l.at(t[i]),A)),y=safe(up(h.at(t[i]),A));
            if(x>y)throw runtime_error("crossed physical moment planes");
            b[i].l.push_back(x);b[i].h.push_back(y);avg+=x+y;
        }
        c.l.push_back(safe(dn(avg,6)));c.h.push_back(c.l.back());
        if(robust){
            enclosure.l.push_back(safe(dn(I(b[0].l.back())+b[1].l.back()+b[2].l.back(),3)));
            enclosure.h.push_back(safe(up(I(b[0].h.back())+b[1].h.back()+b[2].h.back(),3)));
        }
    }
    for(int i=0;i<3;i++)sh.ids[i]=intern(move(b[i]));
    sh.center=intern(move(c));sh.enclosure=robust?intern(move(enclosure)):sh.center;
    int id=shapes.size();shapes.push_back(sh);shape_key[key]=id;
    if(stream_proof){
        oct('s');word(id);for(auto pt:t){word(pt.x);word(pt.y);}
        for(Plane f:sheets){word(f.a);word(f.b);word(f.c);}
    }return id;
}
array<Tri,2> split(const Tri &t,int e){
    Tri l=t,r=t;int i=(e+1)%3;auto m=mid(t[e],t[i]);l[e]=r[i]=m;return {l,r};
}
array<int,2> subdiv(int id){
    if(shapes[id].child[0]<0){
        auto t=split(shapes[id].t,shapes[id].edge);
        array<int,2> ids={shape(t[0]),shape(t[1])};shapes[id].child=ids;
    }return shapes[id].child;
}
map<pair<int,int>,int> scaled;
int zero;
int scale(int id,int r){
    if(r==A)return id;if(!r)return zero;
    auto key=make_pair(id,r);auto it=scaled.find(key);if(it!=scaled.end())return it->second;
    Band b;for(int z=0;z<N;z++){
        b.l.push_back(safe(dn(I(r)*bands[id].l[z],A)));
        b.h.push_back(safe(up(I(r)*bands[id].h[z],A)));
    }
    int j=intern(move(b));scaled[key]=j;return j;
}
using Ids=array<int,3>;
const int perm[6][3]={{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
using Roof=vector<int>;
unordered_map<uint64_t,Roof> roofs;
const Roof& roof(int i,int j){
    uint64_t key=uint64_t(unsigned(i))<<32|unsigned(j);
    auto it=roofs.find(key);if(it!=roofs.end())return it->second;
    vector<int> h(numeric_limits<unsigned char>::max()+1),y(N);
    for(int z=0;z<N;z++)y[z]=bands[j].h[z]-bands[i].l[z];
    int n=0;for(int k=0;k<N;k++){
        while(n>=2){
            int a=h[n-2],b=h[n-1];
            if(I(y[b]-y[a])*(p[k]-p[b])>I(y[k]-y[b])*(p[b]-p[a]))break;
            n--;
        }h[n++]=k;
    }
    Roof f(N);int m=0;
    for(int k=0;k<N;k++){
        while(m+1<n-1&&h[m+1]<k)m++;
        int a=h[m],b=h[m+1];f[k]=safe(up(I(p[b]-p[k])*y[a]+I(p[k]-p[a])*y[b],p[b]-p[a]));
    }
    return roofs.emplace(key,move(f)).first->second;
}
struct Branch{int i,j,a,b;};
struct Tree{int q,a,b;Branch l,r;}; // a<0: one branch at q
Branch uni(int d){return {d,d,0,0};}
int diff(const Ids& v,int a,int b,int z){
    if(a==b)return 0;
    return safe(I(bands[v[a]].l[z])-(b<0?0:bands[v[b]].h[z]));
}
int credit(const Ids& v,Branch l,int q,int d){
    if(l.i==l.j)return diff(v,l.i,d,q);
    I w=p[l.b]-p[q],u=p[q]-p[l.a],h=w+u;


    if(l.i>=3)return safe(dn(w*diff(v,l.i-3,d,l.a)+u*diff(v,l.j,d,l.b),h));
    if(d==l.i)return safe(dn(u*diff(v,l.j,l.i,l.b),h));
    if(d==l.j)return safe(dn(w*diff(v,l.i,l.j,l.a),h));
    return min(safe(diff(v,l.i,d,q)+dn(u*diff(v,l.j,l.i,l.b),h)),
               safe(diff(v,l.j,d,q)+dn(w*diff(v,l.i,l.j,l.a),h)));
}
int inner(const Ids& v,const Tree &t){
    if(t.a<0)return credit(v,t.l,t.q,-1);
    int best=1<<30;I w=p[t.b]-p[t.q],u=p[t.q]-p[t.a];
    for(int d=0;d<3;d++)best=min(best,safe(bands[v[d]].l[t.q]+dn(w*credit(v,t.l,t.a,d)+u*credit(v,t.r,t.b,d),w+u)));
    return best;
}
double blend[K+1][K+1][K+1];
double propose_value(const Ids& v,const Tree& t){
    auto ch=[&](Branch b,int q,int d){
        auto delta=[&](int i,int j,int z){return robust?diff(v,i,j,z):bands[v[i]].l[z]-(j<0?0:bands[v[j]].l[z]);};
        if(b.i==b.j)return double(delta(b.i,d,q));
        if(b.a<0||b.b>=N||b.a>=q||b.b<=q)return -1e20;
        double f=double(p[q]-p[b.a])/(p[b.b]-p[b.a]);


        if(b.i>=3)return (1-f)*delta(b.i-3,d,b.a)+f*delta(b.j,d,b.b);
        if(d==b.i)return f*delta(b.j,b.i,b.b);
        if(d==b.j)return (1-f)*delta(b.i,b.j,b.a);
        return min(delta(b.i,d,q)+f*delta(b.j,b.i,b.b),delta(b.j,d,q)+(1-f)*delta(b.i,b.j,b.a));
    };
    if(t.q<=0||t.q>=N-1)return -1e20;
    if(t.a<0)return ch(t.l,t.q,-1);
    if(t.a>=t.q||t.b<=t.q||t.b>=N)return -1e20;
    double f=double(p[t.q]-p[t.a])/(p[t.b]-p[t.a]),s=1e20;
    for(int d=0;d<3;d++)s=min(s,bands[v[d]].l[t.q]+(1-f)*ch(t.l,t.a,d)+f*ch(t.r,t.b,d));
    return s;
}
Tree polish(const Ids& v,Tree t){
    double best=propose_value(v,t);
    for(int step:{3,1,1}){
        auto try_at=[&](int& z){
            int init=z,win=z;
            for(int k:{-step,step})if(init+k>=0&&init+k<N){
                z=init+k;double s=propose_value(v,t);if(s>best){win=z;best=s;}
            }z=win;
        };
        try_at(t.q);if(t.a>=0){try_at(t.a);try_at(t.b);}
        if(t.l.i!=t.l.j){try_at(t.l.a);try_at(t.l.b);}
        if(t.a>=0&&t.r.i!=t.r.j){try_at(t.r.a);try_at(t.r.b);}
    }return t;
}
struct PairMenu{
    array<double,K+1> scores;array<Branch,K+1> branches;
    Branch best{};int q=-1;
};
unordered_map<uint64_t,PairMenu> pair_menus;
const PairMenu& pair_menu(int i,int j){
    uint64_t key=uint64_t(unsigned(i))<<32|unsigned(j);
    auto it=pair_menus.find(key);if(it!=pair_menus.end())return it->second;
    if(pair_menus.size()>50000)pair_menus.clear();
    PairMenu result{};result.scores.fill(-(1<<30));double best=-(1<<30);
    int ids[2]={i,j};
    for(int a=0;a<K;a++)for(int b=a+2;b<=K;b++){
        int l=kn[a],r=kn[b],il=bands[i].l[l]>=bands[j].l[l]?0:1,ir=bands[i].l[r]>=bands[j].l[r]?0:1;
        if(il==ir)continue;
        auto& lf=bands[ids[il]];auto& rt=bands[ids[ir]];Branch branch{il,ir,l,r};
        double dl=lf.l[l]-(robust?rt.h[l]:rt.l[l]),dr=rt.l[r]-(robust?lf.h[r]:lf.l[r]);
        for(int n=a+1;n<b;n++){
            double f=blend[a][b][n],s=min(lf.l[kn[n]]+f*dr,rt.l[kn[n]]+(1-f)*dl);
            if(s>result.scores[n]){result.scores[n]=s;result.branches[n]=branch;}
            if(s>best){best=s;result.best=branch;result.q=kn[n];}
        }
    }return pair_menus.emplace(key,result).first->second;
}
vector<Tree> menu(const Ids& v){
    vector<Tree> out;
    auto simple=[](int q,Branch t){return Tree{q,-1,-1,t,uni(0)};};
    out.push_back(simple(kn[K/2],uni(0)));
    for(int i=0;i<3;i++){
        auto &l=bands[v[i]].l;int q=max_element(l.begin(),l.end())-l.begin();
        out.push_back(simple(q,uni(i)));
    }
    array<Branch,K+1> choice;
    array<double,K+1> score;
    for(int n=0;n<=K;n++){
        int z=kn[n];score[n]=-(1<<30);
        for(int i=0;i<3;i++)if(bands[v[i]].l[z]>score[n]){score[n]=bands[v[i]].l[z];choice[n]=uni(i);}
    }
    for(int i=0;i<3;i++)for(int j=0;j<i;j++){
        auto& pair=pair_menu(v[i],v[j]);auto actual=[&](Branch b){return Branch{b.i?j:i,b.j?j:i,b.a,b.b};};
        for(int n=0;n<=K;n++)if(pair.scores[n]>score[n]){score[n]=pair.scores[n];choice[n]=actual(pair.branches[n]);}
        out.push_back(pair.q<0?simple(kn[K/2],uni(0)):simple(pair.q,actual(pair.best)));
    }

    auto lift=[&](Branch b,int z){
        if(b.i==b.j)return b;
        int d=3-b.i-b.j; Branch flat=b;flat.i+=3;
        return credit(v,flat,z,d)>credit(v,b,z,d)?flat:b;
    };
    for(int n=0;n<=K;n++)choice[n]=lift(choice[n],kn[n]);
    Tree best=out[0];double high=inner(v,best);
    array<array<int,3>,K+1> child_credit;
    for(int m=0;m<=K;m++)for(int d=0;d<3;d++)child_credit[m][d]=credit(v,choice[m],kn[m],d);
    for(int a=0;a<K;a++)for(int b=a+2;b<=K;b++){
        int l=kn[a],r=kn[b];
        for(int n=max(a+1,K/4);n<=min(b-1,3*K/4);n++){
            int q=kn[n];double s=1<<30,f=blend[a][b][n];for(int d=0;d<3;d++)
                s=min(s,bands[v[d]].l[q]+(1-f)*child_credit[a][d]+f*child_credit[b][d]);
            if(s>high){high=s;best={q,l,r,choice[a],choice[b]};}
        }
    }

    if(best.a>=0){
        Tree incumbent=best;
        for(int iter=0;iter<2;iter++){
            for(int side=0;side<2;side++){
                auto t=incumbent;int z=side?t.b:t.a;
                int m=find(kn.begin(),kn.end(),z)-kn.begin();
                if(m>K)continue;
                auto offer=[&](Branch br){
                    (side?t.r:t.l)=lift(br,z);
                    double val=propose_value(v,t);if(val>high){high=val;incumbent=t;}
                };
                for(int i=0;i<3;i++)offer(uni(i));
                for(int i=0;i<3;i++)for(int j=0;j<i;j++){
                    const auto& pm=pair_menu(v[i],v[j]);
                    if(pm.scores[m]<=-(1<<29))continue;
                    auto b=pm.branches[m];offer({b.i?j:i,b.j?j:i,b.a,b.b});
                }
            }
        }best=incumbent;
    }
    out.push_back(best);
    if(target>=184)for(int j=4;j<=7;j++)out.push_back(polish(v,out[j]));

    auto idx=[](int t){return int(lower_bound(p.begin(),p.end(),t)-p.begin());};
    Tree hard=best; double val=propose_value(v,hard);
    for(auto o:perm)for(int delta:{-128,0,128}){
        int q=idx(2048),l=idx(1280+delta),r=idx(2816-delta);
        Tree tr{q,l,r,lift({o[0],o[1],idx(384),idx(2816)},l),
                      lift({o[1],o[2],idx(1280),idx(3712)},r)};
        double s=propose_value(v,tr);if(s>val){val=s;hard=tr;}}
    out.push_back(hard);out.push_back(polish(v,hard));
    Tree asymmetric{idx(2304),idx(896),idx(2560),lift({2,0,idx(256),idx(1792)},idx(896)),
                    lift({0,1,idx(1280),idx(3712)},idx(2560))};

    double pick=propose_value(v,asymmetric);
    int seeds[3][7]={{2304,896,2560,256,1792,1280,3712},{2176,1024,2560,256,2048,1152,3712},
                     {1920,1408,3072,384,2560,1408,3712}};
    for(auto& seed:seeds)for(int refl:{0,1})for(auto o:perm){
        int q=idx(refl?Q-seed[0]:seed[0]),l=idx(refl?Q-seed[2]:seed[1]),r=idx(refl?Q-seed[1]:seed[2]);
        int a=idx(refl?Q-seed[6]:seed[3]),b=idx(refl?Q-seed[5]:seed[4]);
        int c=idx(refl?Q-seed[4]:seed[5]),e=idx(refl?Q-seed[3]:seed[6]);
        Tree t{q,l,r,lift({o[0],o[1],a,b},l),lift({o[1],o[2],c,e},r)};
        double value=propose_value(v,t);if(value>pick){pick=value;asymmetric=t;}
    }
    out.push_back(asymmetric);out.push_back(polish(v,asymmetric));
    if(out.size()>16)throw runtime_error("menu overflow");
    return out;
}
struct Part{int weight,order;Tree tree;};
struct Witness{int subset;vector<Part> parts{};};
void sendnode(Ids ids,const vector<Witness>& w,int d,int e){
    oct('n');for(int x:ids)word(x);oct(d);oct(e);oct(w.size());
    for(auto &b:w){
        oct(b.subset);oct(b.parts.size());
        for(auto& part:b.parts){
            word(part.weight);oct(part.order);auto t=part.tree;
            for(int x:{t.q,t.a,t.b,t.l.i,t.l.j,t.l.a,t.l.b,t.r.i,t.r.j,t.r.a,t.r.b})oct(x);
        }
    }
}
struct IdHash{size_t operator()(const Ids& x)const{return (uint64_t(unsigned(x[0]))*1000003+unsigned(x[1]))*1000033+unsigned(x[2]);}};
using Bounds=array<array<int,G>,6>;
unordered_map<Ids,Bounds,IdHash> paths;
const Bounds& ordinary_outer(Ids v){
    auto it=paths.find(v);if(it!=paths.end())return it->second;
    if(paths.size()>180000)paths.clear();
    if(roofs.size()>65000)roofs.clear();
    Bounds out;
    for(int k=0;k<6;k++){
        auto o=perm[k];const auto& f=roof(v[o[0]],v[o[1]]);const auto& h=roof(v[o[1]],v[o[2]]);
        for(int g=0;g<G;g++){
            int high=-(1<<30);for(int z=groupL[g];z<=groupR[g];z++)high=max(high,bands[v[o[0]]].h[z]+f[z]+h[z]);
            out[k][g]=high;
        }
    }return paths.emplace(v,out).first->second;
}


bool pivot_now=false;
unordered_map<uint64_t,Roof> pivots;
const Roof& pivot_term(int test,int arm){
    uint64_t key=uint64_t(unsigned(test))<<32|unsigned(arm);
    auto it=pivots.find(key);if(it!=pivots.end())return it->second;
    const auto& first=roof(arm,test);Roof y(N),result(N);
    vector<int> hull;
    for(int z=0;z<N;z++){
        y[z]=safe(2LL*first[z]+bands[arm].h[z]-bands[test].l[z]);
        while(hull.size()>1){
            int j=hull.back(),i=hull[hull.size()-2];
            if(I(y[j]-y[i])*(p[z]-p[j])>I(y[z]-y[j])*(p[j]-p[i]))break;
            hull.pop_back();
        }hull.push_back(z);
    }
    for(size_t t=1;t<hull.size();t++){
        int i=hull[t-1],j=hull[t];
        for(int z=i;z<=j;z++)result[z]=safe(up(I(p[j]-p[z])*y[i]+I(p[z]-p[i])*y[j],p[j]-p[i]));
    }return pivots.emplace(key,move(result)).first->second;
}
const Bounds& pivot_upper(Ids v){
    static unordered_map<Ids,Bounds,IdHash> cache;
    auto it=cache.find(v);if(it!=cache.end())return it->second;
    if(cache.size()>45000)cache.clear();if(pivots.size()>40000)pivots.clear();
    if(roofs.size()>65000)roofs.clear();
    Bounds bill;
    for(int k=0;k<6;k++){
        auto o=perm[k];int j=v[o[0]],i=v[o[1]],l=v[o[2]];
        const auto& a=pivot_term(j,i);const auto& b=pivot_term(j,l);
        I extra=up(3LL*bands[j].h[kn[K/2]],2*Q);
        for(int g=0;g<G;g++){
            I h=-(1LL<<60);
            for(int z=groupL[g];z<=groupR[g];z++)
                h=max(h,I(a[z])+b[z]+bands[i].h[z]+bands[l].h[z]);
            bill[k][g]=safe(up(h,2)+extra);
        }
    }return cache.emplace(v,bill).first->second;
}
bool fold_now=false;
const Bounds& outer(Ids v){
    if(pivot_now)return pivot_upper(v);if(!fold_now)return ordinary_outer(v);
    static unordered_map<Ids,Bounds,IdHash> cache;
    auto it=cache.find(v);if(it!=cache.end())return it->second;
    if(cache.size()>60000)cache.clear();if(roofs.size()>65000)roofs.clear();
    Ids thin;for(int k=0;k<3;k++)thin[k]=scale(v[k],7*A/8);
    array<Roof,6> part;
    for(int k=0;k<6;k++){
        auto o=perm[k];const auto& head=roof(v[o[0]],v[o[1]]);
        const auto& last=roof(v[o[1]],thin[o[2]]);
        part[k].resize(N);
        for(int z=0;z<N;z++)part[k][z]=safe(I(bands[v[o[0]]].h[z])+head[z]+last[z]);
    }
    Bounds bill;
    for(int k=0;k<6;k++){
        auto p=perm[k];int a=-1,b=-1;
        for(int j=0;j<6;j++){
            if(perm[j][0]==p[1]&&perm[j][1]==p[2])a=j;
            if(perm[j][0]==p[0]&&perm[j][1]==p[2])b=j;
        }
        if(a<0||b<0)throw runtime_error("priority fold");
        for(int g=0;g<G;g++){
            I best=-(1LL<<60);
            for(int z=groupL[g];z<=groupR[g];z++)
                best=max(best,I(part[k][z])+part[a][z]+part[b][z]);
            bill[k][g]=safe(up(8*best,23));
        }
    }return cache.emplace(v,bill).first->second;
}
I visits=0,leaves=0,corners=0,groups=0,cut=0;int deepest=0;
I mixed_groups=0,multi_groups=0;
constexpr int MX=26;
struct LP{
    int R=0,C=0;
    double data[MX][MX];
    double alpha[MX],beta[MX];
    double solve(){
        double a[MX+1][MX+1];int r[MX],c[MX];
        for(int i=0;i<R;i++){
            r[i]=i;for(int j=0;j<C;j++)a[i][j]=data[i][j]+4;
            a[i][C]=1;
        }
        for(int j=0;j<C;j++)a[R][j]=-1,c[j]=MX+j;
        a[R][C]=0;
        for(int it=0;it<100;it++){
            int k=min_element(a[R],a[R]+C)-a[R];
            if(a[R][k]>=-1.e-10){
                if(a[R][C]<1.e-6)return -1.e10;
                fill_n(alpha,R,0.);fill_n(beta,C,0.);
                for(int i=0;i<R;i++)if(r[i]>=MX)beta[r[i]-MX]=a[i][C]/a[R][C];
                for(int j=0;j<C;j++)if(c[j]<MX)alpha[c[j]]=a[R][j]/a[R][C];
                return 1./a[R][C]-4;
            }
            double z=1.e20;int h=-1;
            for(int i=0;i<R;i++)if(a[i][k]>1.e-10&&a[i][C]<z*a[i][k])h=i,z=a[i][C]/a[i][k];
            if(h<0)return -1.e10;
            swap(r[h],c[k]);double d=1./a[h][k];a[h][k]=1;
            for(int j=0;j<=C;j++)a[h][j]*=d;
            for(int i=0;i<=R;i++)if(i!=h){
                double u=a[i][k];a[i][k]=0;for(int j=0;j<=C;j++)a[i][j]-=u*a[h][j];
            }
        }
        return -1.e10;
    }
};
struct Corner{
    Ids v;
    int order[15][8],debit;
    array<int,4> slot;
    int count=0;
    void set(Ids x,int b,int i,int j,int k,int s){
        v=x;debit=b;slot={i,j,k,s};
        count=0;
    }
    int upper(int k,int g){
        if(k>=count){
            if(!count){
                auto &u=ordinary_outer(v);
                for(int k=0;k<6;k++)for(int g=0;g<8;g++)order[k][g]=target*(u[k][g]+debit);
                count=6;
            }
            if(k>=6&&count==6){
                auto &u=pivot_upper(v);
                for(int k=0;k<3;k++)for(int g=0;g<8;g++)order[6+k][g]=target*(u[2*k][g]+debit);
                count=9;
            }
            if(k>=9){
                fold_now=true;
                auto &u=outer(v);
                for(int k=0;k<6;k++)for(int g=0;g<8;g++)order[9+k][g]=target*(u[k][g]+debit);
                fold_now=false;count=15;
            }
        }
        return order[k][g];
    }
};
constexpr int EXTRA=1,EXTEND=5;
constexpr double boost=18;
struct Pricing {
    Corner z[81];int n=0;
    int nt=0;
    Tree trees[64];int prices[64][81];
    double dist[4][3]={};
    double worst=0;

    void add(Tree t){
        if(nt==64)return;
        for(int j=0;j<nt;j++)if(!memcmp(trees+j,&t,sizeof t))return;
        trees[nt]=t;
        fill_n(prices[nt++],n,-1);
    }
    int fee(int t,int i){
        int& x=prices[t][i];if(x==-1)x=200*inner(z[i].v,trees[t]);
        return x;
    }
    int val(int t,int o,int i,int g){return fee(t,i)-z[i].upper(o,g);}
    void setup(Ids ss,Tri st,int depth){

        for(int h=0;h<3;h++){
            auto r=st[h];
            int b=up(3LL*S*(A+r.x+r.y),2LL*Q*A);
            Ids s,t;
            for(int i=0;i<3;i++){s[i]=scale(shapes[ss[1]].ids[i],r.x);t[i]=scale(shapes[ss[2]].ids[i],r.y);}
            for(int i=0;i<3;i++)for(int j=0;j<(r.x?3:1);j++)for(int k=0;k<(r.y?3:1);k++){
                z[n++].set({shapes[ss[0]].ids[i],s[j],t[k]},b,i,j,k,h);
            }
        }
        corners+=n;
        auto center=[&](int i){return shapes[ss[i]].center;};
        Ids ids={center(0),scale(center(1),(st[0].x+st[1].x+st[2].x)/3),scale(center(2),(st[0].y+st[1].y+st[2].y)/3)};
        for(auto t:menu(ids))add(t);
    }
    bool pay(int g,vector<Witness>& w,int depth){
        int rows[MX],ord[MX],col[MX];
        LP lp;
        int &nr=lp.R,&nc=lp.C;
        int no=6;
        nc=2;col[0]=0;col[1]=n-1;
        lp.beta[0]=lp.beta[1]=.5;
        int newtr=0;

        for(int iter=0;iter<MX-1;iter++){
            double best=-1e50,small=1e50;
            int ii=-1,jj=-1;
            auto improve=[&](int a,int b){
                for(int t=a;t<b;t++){
                    double sc=0;
                    for(int j=0;j<nc;j++)if(lp.beta[j]>1e-10)sc+=lp.beta[j]*fee(t,col[j]);
                    if(sc>best){best=sc;ii=t;}
                }
            };
            auto prices=[&](int a,int b){
                for(int k=a;k<b;k++){
                    double sc=0;
                    for(int j=0;j<nc;j++)if(lp.beta[j]>1e-10)sc+=lp.beta[j]*z[col[j]].upper(k,g);
                    if(sc<small){small=sc;jj=k;}
                }
            };
            improve(0,nt);prices(0,no);
            if(best<small&&no==6&&depth>=START){prices(6,9);no=9;}
            if(best<small&&no==9&&depth>=START+2){prices(9,15);no=15;}
            if(best<small&&newtr<EXTRA&&nt<60&&depth>=EXTEND){
                int at=max_element(lp.beta,lp.beta+nc)-lp.beta;
                int prev=nt;
                auto v=z[col[at]].v;
                newtr++;
                for(auto t:menu(v))add(t);
                improve(prev,nt);
            }
            if(best<small){
                if(small-best>worst){
                    worst=small-best;
                    for(auto& row:dist)fill_n(row,3,0.);

                    for(int j=0;j<nc;j++)if(lp.beta[j]>0)
                        for(int k=0;k<4;k++)dist[k][z[col[j]].slot[k]]+=lp.beta[j];
                }
                return false;
            }
            if(ii<0||jj<0||nc>=MX||nr>=MX)return false;
            rows[nr]=ii;ord[nr]=jj;
            for(int j=0;j<nc;j++)lp.data[nr][j]=val(ii,jj,col[j],g)/double(200*S);
            ++nr;
            while(nc<MX-1){
                double s=lp.solve();if(s<-100)return false;
                if(s<0)break;
                I amt[MX]={},total=0;
                for(int j=0;j<nr;j++){amt[j]=lround(max(0.,lp.alpha[j])*(1<<21));total+=amt[j];}
                if(total<1||total>(1<<22))return false;
                int at=-1;I minv=0;
                for(int i=0;i<n;i++){
                    I u=0;
                    for(int j=0;j<nr;j++)if(amt[j])u+=amt[j]*val(rows[j],ord[j],i,g);
                    if(u<minv){minv=u;at=i;}
                }
                if(at<0){
                    Witness v{1<<g};
                    int ct=0;
                    for(int j=0;j<nr;j++)if(amt[j]){
                        int o=ord[j];
                        v.parts.push_back({int(amt[j]),o,trees[rows[j]]});
                        ct++;
                    }
                    if(ct>1)mixed_groups++;
                    groups++;w.push_back(move(v));return true;
                }
                for(int j=0;j<nc;j++)if(col[j]==at)return false;
                col[nc]=at;
                for(int j=0;j<nr;j++)lp.data[j][nc]=val(rows[j],ord[j],at,g)/double(200*S);
                nc++;
            }
            if(nc>=MX-1)return false;
        }
        return false;
    }
    int choose(array<I,4> diam){
        double best=-1;int k=0;
        for(int d=0;d<4;d++){
            double h=1.;
            for(double v:dist[d])h-=v*v;
            double x=diam[d]*(1+max(0.,h)*boost);
            if(x>best){best=x;k=d;}
        }
        return k;
    }
};
void visit(Ids ss,Tri st,int live,int dep){

    visits++;deepest=max(deepest,dep);
    vector<Witness> w;
    int left=live;
    int dim,e;
    {
        auto info=make_unique<Pricing>();
        info->setup(ss,st,dep);
        for(int g:{3,4,2,5,1,6,0,7})if(((left>>g)&1)&&info->pay(g,w,dep))left^=1<<g;
        if(!left){leaves++;sendnode(ss,w,255,255);return;}
        if(dep>=depthlim)throw runtime_error("unpaid node");
        auto edge=longest(st,true);e=edge.first;array<I,4> diam;diam[3]=edge.second;
        int r[3]={A,max({st[0].x,st[1].x,st[2].x}),max({st[0].y,st[1].y,st[2].y})};
        for(int k=0;k<3;k++)diam[k]=I((__int128(shapes[ss[k]].diam)*r[k]*r[k])/(I(A)*A));
        dim=info->choose(diam);
    }
    sendnode(ss,w,dim,dim==3?e:shapes[ss[dim]].edge);
    if(dim==3){for(auto t:split(st,e))visit(ss,t,left,dep+1);}
    else for(int child:subdiv(ss[dim])){Ids t=ss;t[dim]=child;visit(t,st,left,dep+1);}
}

int main(int argc,char** argv){try{
    ios::sync_with_stdio(false);cin.tie(nullptr);
    if(argc!=5)throw runtime_error("target first last depth");
    target=stoi(argv[1]);first=stoi(argv[2]);last=stoi(argv[3]);depthlim=stoi(argv[4]);
    if(target<=0||target>200||first<0||last>256||last<=first||depthlim<0||depthlim>96)throw runtime_error("range");
    cout.write("VERTmix1",8);
    for(int a=0;a<K;a++)for(int b=a+1;b<=K;b++)for(int n=a;n<=b;n++)blend[a][b][n]=(n-a)/double(b-a);
    read_model();Band b;b.l=b.h=vector<int>(N,0);zero=intern(b);
    array<vector<int>,2*H> section;
    for(int i=-H;i<H;i++){
        int x=i*(A/H),y=(i+1)*(A/H);
        Point l{x,even_knot[abs(i)]},r{y,even_knot[abs(i+1)]};
        if(!vertical)section[i+H].push_back(shape(Tri{{{0,A},l,r}}));
        else{
            Point top{i<0?x:y,A},other{i<0?y:x,A};
            section[i+H].push_back(shape(Tri{{other,l,r}}));
            if((i<0?l:r).y!=A)section[i+H].push_back(shape(Tri{{other,top,i<0?l:r}}));
        }
    }
    Tri st{{{0,0},{A,0},{A,A}}};
    int idx=0,closed=0,roots=0;
    for(int i=H;i<2*H;i++)for(int j=0;j<2*H;j++)for(int k=0;k<2*H;k++,idx++){
        if(idx<first||idx>=last)continue;
        if(stream_proof){oct('r');word(idx);}
        for(int a:section[i])for(int b:section[j])for(int c:section[k]){
            visit({a,b,c},st,(1<<G)-1,0);roots++;
        }closed++;
    }
    if(idx!=256||closed!=last-first||visits!=2*leaves-roots)throw runtime_error("incomplete recursive forest");
    if(stream_proof)oct('z');
    return 0;
}catch(const exception& e){cerr<<"FAIL: "<<e.what()<<'\n';return 1;}}
'''
# END INTEGER READERS AND UNTRUSTED PROPOSALS


def main():
    cli = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument("--full", action="store_true", help="both K=2 covers and all 256 K=3 sectors")
    mode.add_argument("--two", action="store_true", help="both K=2 covers only")
    mode.add_argument("--higher", action="store_true", help="only the 38 higher-price K=3 sectors")
    mode.add_argument("--sectors", nargs=2, type=int, metavar=("FIRST", "END"),
                      help="three-receiver cover only, half-open sector range")
    cli.add_argument("--original", type=Path, metavar="DIR", help="use pinned historical vertical sources")
    args = cli.parse_args()
    start, end = args.sectors or (0, 256)
    if not 0 <= start < end <= 256 or (args.original and (args.two or args.higher)):
        cli.error("invalid range or conflicting replay modes")
    check(ctypes.sizeof(ctypes.c_ulong) == 8 and ctypes.sizeof(ctypes.c_long) == 8, "64-bit ABI")
    transfers()
    rows = receipts()
    with tempfile.TemporaryDirectory(prefix="binary_", dir=os.environ.get("TMPDIR")) as place:
        work = Path(place)
        os.environ.update(TMPDIR=place, OMP_NUM_THREADS="1", OPENBLAS_NUM_THREADS="1",
                          MKL_NUM_THREADS="1", CUDA_VISIBLE_DEVICES="")
        fast = not (args.full or args.two or args.sectors or args.original or args.higher)
        if fast or args.full or args.two:
            inputs = two_inputs()
            if not fast:
                two_covers(work, inputs)
        if not args.two:
            data = three_inputs(work)
            if args.original:
                original(args.original.resolve(), rows, start, end)
            elif not fast:
                three_cover(work, data, start, end, higher=args.higher)
    if fast:
        print("PASS: numerical lemmas, transfers and index only; --full regenerates the cell proofs.")
    elif args.full:
        print("PASS: both K=2 covers and all 256 K=3 sectors; zero unpaid groups.")
    elif args.two:
        print("PASS: both K=2 covers.")
    elif args.higher:
        print("PASS: 186/200 only on [0,3), [192,195), [224,256); not a global 93% proof.")
    elif args.original:
        print(f"PASS: historical pair cover and K=3 sectors [{start},{end}).")
    else:
        print(f"PASS: K=3 sectors [{start},{end}) only; uses the two-active-receiver premise.")


if __name__ == "__main__":
    main()
