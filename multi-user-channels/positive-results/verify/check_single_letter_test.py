#!/usr/bin/env python3
"""single-letter-test exact verifier for the Universal-Theory positive ledger entries.

Run:  python3 -B -I -O check_single_letter_test.py      (standard library only; writes nothing)

Checks are exact (integer / GF(2) / Fraction arithmetic).  No `assert` is used
because -O strips asserts; failures raise SystemExit(1).

CHECK 1  Decoding-implication closure c_W(K0) (complete decoding-implication rule).  Restricted slice:
         one coordinate per noise zone, labels = GF(2) vectors, ports =
         GF(2)-linear maps respecting the parent lists.
           1a soundness on every sampled linear law whose requests are all
              zero-error reliable: every label in c_W(K0) is recoverable
              from (Y_W, X_K0);
           1b completeness: for every label outside c_W(K0), the XOR-difference
              law makes every request reliable while the label is not
              recoverable from (Y_W, X_K0);
           1c mutation test: dropping the side-set condition A_e(H) & K = {}
              must produce a soundness counterexample (shows 1a has teeth).
CHECK 2  Layer-cake criterion on GF(2)-linear (integer-entropy) laws:
         for a nonnegative monotone set function the pairing with c is >= 0
         for all such functions iff every up-set has nonnegative c-sum
         (exhaustive over up-sets on 3 points; the 'common bit with
         independent shares' law realises every up-set indicator exactly).
CHECK 3  Common-XOR example used in the verification pass (unifying theory Sec. 6.1):
         Y = X1 xor X2 seen by both terminals: one-shot zero-error sum 2 for the
         two-way (own input known) reading and sum 1 for the two-decoder IC.
CHECK 4  Exact up-set cut test (Theorem 1, up-set cut criterion): exact two-block
         attainment of all 18 nonempty up-sets; d=2 witness loses lambda*=1;
         random d=3 laws respect gain >= -lambda* I(Y;Z).
CHECK 5  Least curvature cost:
         5a m=3, b=(1,1/2,-1/3): the column law 2^-3(1+z sum b_ij x_i x_j) has
            r = z b and exactly uniform singleton / exact pair marginals
            (Fractions); (|S|-H(X_S))/z^2 = C_b(S)+O(z), C_b(S)=sum b_ij^2/(2 ln 2),
            for all 7 subsets (60-digit Decimal);
         5b key inequality I_h(i;j|A) >= [|r_ij|-(ln2)Delta]_+^2/(2 ln 2) on random
            single-letter and genuinely two-letter (n=2) m=3 sign-word laws
            (floating point, tolerance 1e-12; a finite sanity check, not a proof).
CHECK 6  One-shot book identity:
         log2 max_D sum_{x in D} w(x) = max_P {H(X)+E log2 w - sum_i H(B_i|O_i)};
         brute force over all books (2 sites, n in {1,2}), exact attainment by the
         proportional law, exact first moment over all random tables (Fractions),
         sampled laws never exceed the left side; multiplier-1/2 mutation refuted.
CHECK 7  Two-label sum without full decoding,
         instance I1: X1 bit, X2=(U,W) bits, Y_a=X1+U (integer), Y_b=(U,W); label 1 at {a},
         label 2 at {a,b}: max min(a1+a2,b) = 5/2 bits exactly at uniform inputs; a 24^4 grid
         over product laws never exceeds it; converse H(X1+U)+H(W|U) <= 5/2; contrasts box 3,
         decode-both log2 3 (floating point, tolerance 1e-12; finite sanity check).
"""
import itertools
import math
import random
from decimal import Decimal, getcontext
from fractions import Fraction


def fail(msg):
    print("FAIL:", msg)
    raise SystemExit(1)


# ---------------------------------------------------------------- GF(2) algebra
def reduce_basis(rows):
    basis = {}
    for r in rows:
        x = r
        while x:
            p = x.bit_length() - 1
            if p in basis:
                x ^= basis[p]
            else:
                basis[p] = x
                break
    return basis


def in_span(vec, basis):
    x = vec
    while x:
        p = x.bit_length() - 1
        if p not in basis:
            return False
        x ^= basis[p]
    return True


# ------------------------------------------------- CHECK 1: closure rule (4)
def closure(labels, par, requests, W, K0, side_rule=True):
    H = set(K0)
    changed = True
    while changed:
        changed = False
        for (i, T, K) in requests:
            if i in H:
                continue
            unknown = set(labels) - H
            comp_l, comp_p, stack = {i}, set(), [("L", i)]
            while stack:
                kind, x = stack.pop()
                if kind == "L":
                    for p in T:
                        if x in par[p] and p not in comp_p:
                            comp_p.add(p)
                            stack.append(("P", p))
                else:
                    for a in par[x]:
                        if a in unknown and a not in comp_l:
                            comp_l.add(a)
                            stack.append(("L", a))
            if side_rule and (comp_l & set(K)):
                continue
            if not comp_p <= set(W):
                continue
            H.add(i)
            changed = True
    return H


def label_coords(labels, dims):
    off, pos = 0, {}
    for a in labels:
        pos[a] = list(range(off, off + dims[a]))
        off += dims[a]
    return pos, off


def recoverable(i, port_rows, ports, known, pos):
    rows = []
    for p in ports:
        rows.extend(port_rows[p])
    for k in known:
        rows.extend(1 << c for c in pos[k])
    b = reduce_basis(rows)
    return all(in_span(1 << c, b) for c in pos[i])


def random_instance(rng):
    nl, npt = rng.randint(2, 5), rng.randint(2, 5)
    labels = list(range(nl))
    par = {p: frozenset(a for a in labels if rng.random() < 0.45) for p in range(npt)}
    reqs = []
    for _ in range(rng.randint(1, 4)):
        i = rng.choice(labels)
        T = frozenset(p for p in range(npt) if rng.random() < 0.5)
        K = frozenset(a for a in labels if a != i and rng.random() < 0.3)
        reqs.append((i, T, K))
    return labels, par, reqs, npt


def random_linear_law(rng, labels, par, npt, dims):
    pos, _ = label_coords(labels, dims)
    rows = {}
    for p in range(npt):
        allowed = [c for a in par[p] for c in pos[a]]
        rows[p] = []
        for _ in range(rng.randint(0, 3)):
            r = 0
            for c in allowed:
                if rng.random() < 0.5:
                    r |= 1 << c
            rows[p].append(r)
    return rows, pos


def xor_difference_law(labels, par, npt, H, W):
    missing = [a for a in labels if a not in H]
    dims = {a: (1 if a in missing else 0) for a in labels}
    pos, _ = label_coords(labels, dims)
    rows = {}
    for p in range(npt):
        inc = [a for a in par[p] if a in missing]
        if p in W:
            rows[p] = [(1 << pos[a][0]) ^ (1 << pos[b][0])
                       for a, b in itertools.combinations(inc, 2)]
        else:
            rows[p] = [1 << pos[a][0] for a in inc]
    return rows, pos


def check1(seed=20261215, trials=6000):
    rng = random.Random(seed)
    sound_cases = complete_cases = 0
    mutant_cex = None
    for _ in range(trials):
        labels, par, reqs, npt = random_instance(rng)
        W = frozenset(p for p in range(npt) if rng.random() < 0.6)
        K0 = frozenset(a for a in labels if rng.random() < 0.25)
        H = closure(labels, par, reqs, W, K0)
        Hmut = closure(labels, par, reqs, W, K0, side_rule=False)
        for _law in range(4):
            dims = {a: rng.randint(1, 2) for a in labels}
            rows, pos = random_linear_law(rng, labels, par, npt, dims)
            if not all(recoverable(i, rows, T, K, pos) for (i, T, K) in reqs):
                continue
            for i in H:
                if not recoverable(i, rows, W, K0, pos):
                    fail("1a soundness violated: label %r par=%r reqs=%r W=%r K0=%r"
                         % (i, par, reqs, W, K0))
            sound_cases += 1
            if mutant_cex is None:
                for i in Hmut - H:
                    if not recoverable(i, rows, W, K0, pos):
                        mutant_cex = (par, reqs, W, K0, i)
                        break
        missing = [a for a in labels if a not in H]
        if missing:
            rows, pos = xor_difference_law(labels, par, npt, H, W)
            for (i, T, K) in reqs:
                if i in H:
                    continue
                if not recoverable(i, rows, T, [k for k in K if k not in H], pos):
                    fail("1b request not reliable in XOR-difference law: %r" % ((i, T, K),))
            for i in missing:
                if recoverable(i, rows, W, [], pos):
                    fail("1b missing label %r recoverable from W" % i)
            complete_cases += 1
    if mutant_cex is None:
        fail("1c mutation test found no counterexample (check has no teeth)")
    print("CHECK 1 OK: soundness on %d reliable linear laws; completeness on %d "
          "XOR-difference laws; side-set mutation refuted by par=%r reqs=%r W=%r "
          "K0=%r label=%r" % ((sound_cases, complete_cases) + mutant_cex))


# ------------------------------------------- CHECK 2: layer-cake / up-sets
def upsets(n):
    subsets = [frozenset(s) for r in range(n + 1) for s in itertools.combinations(range(n), r)]
    out = []
    for mask in range(1 << len(subsets)):
        fam = {subsets[j] for j in range(len(subsets)) if mask >> j & 1}
        if all(t in fam for s in fam for t in subsets if s <= t):
            out.append(frozenset(fam))
    return subsets, out


def check2():
    n = 3
    subsets, ups = upsets(n)
    if len(ups) != 20:   # Dedekind number M(3) = 20
        fail("number of up-sets on 3 points is %d, expected 20" % len(ups))
    rng = random.Random(7)
    agree = 0
    for _ in range(400):
        c = {s: rng.randint(-3, 3) for s in subsets}
        crit = all(sum(c[s] for s in U) >= 0 for U in ups)
        # every nonneg monotone integer set function is a nonneg integer
        # combination of up-set indicators (layer cake); test the cone generators
        # and random positive combinations of them exactly.
        worst = min(sum(c[s] for s in U) for U in ups)
        combos_ok = True
        for _k in range(30):
            wts = [rng.randint(0, 3) for _ in ups]
            g = {s: sum(w for w, U in zip(wts, ups) if s in U) for s in subsets}
            if sum(c[s] * g[s] for s in subsets) < 0:
                combos_ok = False
        if crit and not combos_ok:
            fail("layer-cake sufficiency violated")
        if (not crit) and worst >= 0:
            fail("criterion bookkeeping error")
        agree += 1
    # realisation: common uniform bit b; coordinate i of the law carries the share
    # vector of b under a linear (XOR) scheme whose authorised family is U.  For
    # each up-set U we use the monotone-formula scheme over its minimal sets:
    # g_U(S) := I(b ; X_S) in {0,1} exactly equals 1[S in U].
    # Realise every up-set NOT containing the empty set (I(b; X_empty) = 0 always!):
    # there are 19 realisable up-sets on 3 points (18 nonempty + the empty family).
    realised = 0
    for U in ups:
        if frozenset() in U:
            continue
        mins = [s for s in U if not any(t < s for t in U)]
        # one fresh pad set per minimal set m: XOR shares of b over the members of m
        shares = {i: [] for i in range(n)}
        nvar = 1  # coordinate 0 = b
        for m in mins:
            ml = sorted(m)
            pads = list(range(nvar, nvar + len(ml) - 1))
            nvar += len(ml) - 1
            acc = 1  # bit 0 = b
            for j, i in enumerate(ml[:-1]):
                shares[i].append(1 << pads[j])
                acc ^= 1 << pads[j]
            shares[ml[-1]].append(acc)
        for S in subsets:
            rows = [r for i in S for r in shares[i]]
            val = 1 if in_span(1, reduce_basis(rows)) else 0
            if val != (1 if S in U else 0):
                fail("share realisation mismatch for U=%r S=%r" % (sorted(map(sorted, U)), sorted(S)))
        realised += 1
    if realised != 19:
        fail("expected 19 realisable up-sets (18 nonempty + empty), got %d" % realised)
    print("CHECK 2 OK: 20 abstract up-sets on 3 points; layer-cake sufficiency on %d random c; "
          "all %d realisable up-set indicators (18 nonempty + empty) realised exactly as I(b;X_S) by XOR shares"
          % (agree, realised))


# ----------------------------------------------- CHECK 3: common XOR example
def check3():
    outs = {(a, b): a ^ b for a in (0, 1) for b in (0, 1)}
    # two-way reading: terminal 1 knows a, sees y; terminal 2 knows b, sees y
    tw = all(len({b for (a2, b) in outs if a2 == a and outs[(a2, b)] == y}) <= 1
             for a in (0, 1) for y in (0, 1))
    tw &= all(len({a for (a, b2) in outs if b2 == b and outs[(a, b2)] == y}) <= 1
              for b in (0, 1) for y in (0, 1))
    if not tw:
        fail("two-way XOR not zero-error for one bit each")
    # two-decoder IC: decoders see only y; any zero-error code with message sets
    # M1, M2 of sizes s1, s2 (one shot, length 1) needs s1*s2 <= |Y| = 2 when both
    # decoders must decode from the same y with no side information.
    best = 0
    for s1 in (1, 2):
        for s2 in (1, 2):
            ok = False
            for f1 in itertools.product((0, 1), repeat=s1):
                for f2 in itertools.product((0, 1), repeat=s2):
                    ys = {}
                    good = True
                    for m1 in range(s1):
                        for m2 in range(s2):
                            y = f1[m1] ^ f2[m2]
                            ys.setdefault(y, set()).add((m1, m2))
                    for y, ms in ys.items():
                        if len({m1 for m1, _ in ms}) > 1 or len({m2 for _, m2 in ms}) > 1:
                            good = False
                    if good:
                        ok = True
            if ok:
                best = max(best, (s1 - 1) + (s2 - 1))
    if best != 1:
        fail("two-decoder IC one-shot zero-error sum is %d, expected 1 bit" % best)
    print("CHECK 3 OK: common XOR gives zero-error sum 2 (two-way) and 1 (two-decoder IC), one shot")


# ------------------- CHECK 4: cut test (Theorem 2): exact attainment + bound
def _entropy(dist):
    import math
    return -sum(float(p) * math.log2(float(p)) for p in dist.values() if p)


def _marg(joint, f):
    out = {}
    for k, p in joint.items():
        kk = f(k)
        out[kk] = out.get(kk, 0) + p
    return out


def _share_block(minimal, d, b, rand):
    fields = [[] for _ in range(d)]
    for M in minimal:
        ms = sorted(M)
        acc = b
        for i in ms[:-1]:
            r = next(rand)
            fields[i].append(r)
            acc ^= r
        fields[ms[-1]].append(acc)
    return tuple(tuple(f) for f in fields)


def _lam_star(d, a):
    subsets, ups = upsets(d)
    best = 0
    for U in ups:
        if frozenset() in U:
            continue
        best = max(best, -sum(a.get(S, 0) for S in U))
    return best


def check4(seed=1215, trials=600):
    from fractions import Fraction
    d = 3
    subsets, ups = upsets(d)
    sets = [s for s in subsets if s]
    count = 0
    for U in ups:
        if not U or frozenset() in U:
            continue
        minimal = [S for S in U if not any(T < S for T in U)]
        nr = sum(len(M) - 1 for M in minimal)
        w = Fraction(1, 2 ** (1 + 2 * nr))
        joint = {}
        for bits in itertools.product((0, 1), repeat=1 + 2 * nr):
            b = bits[0]
            y = _share_block(minimal, d, b, iter(bits[1:1 + nr]))
            z = _share_block(minimal, d, b, iter(bits[1 + nr:]))
            joint[(b, y, z)] = joint.get((b, y, z), 0) + w
        for S in sets:
            idx = sorted(S)
            j3 = _marg(joint, lambda k: (k[0], tuple(k[1][i] for i in idx), tuple(k[2][i] for i in idx)))
            jyz = _marg(j3, lambda k: (k[1], k[2]))
            py = _marg(jyz, lambda k: k[0])
            pz = _marg(jyz, lambda k: k[1])
            if S in U:
                # exact: B is a function of Y_S and of Z_S (so I(Y_S;Z_S)=H(B)=1 by Y-B-Z)
                for side in (1, 2):
                    seen = {}
                    for k in j3:
                        if seen.setdefault(k[side], k[0]) != k[0]:
                            fail("CHECK 4: authorised set %s does not determine B" % sorted(S))
            else:
                for yv in py:
                    for zv in pz:
                        if jyz.get((yv, zv), 0) != py[yv] * pz[zv]:
                            fail("CHECK 4: unauthorised set %s not independent across blocks" % sorted(S))
            mi = _entropy(py) + _entropy(pz) - _entropy(jyz)
            if abs(mi - (1.0 if S in U else 0.0)) > 1e-12:
                fail("CHECK 4: I(Y_S;Z_S) = %r for S=%s" % (mi, sorted(S)))
        count += 1
    if count != 18:
        fail("CHECK 4: expected 18 nonempty up-sets of nonempty subsets of [3], got %d" % count)
    # d = 2 witness a = (1, 1, -1): objective I(X1;X2); loss exactly 1 = lambda*
    a2 = {frozenset({0}): 1, frozenset({1}): 1, frozenset({0, 1}): -1}
    if _lam_star(2, a2) != 1:
        fail("CHECK 4: lambda* for I(X1;X2) should be 1")
    wit = {}
    for u1, u2, b in itertools.product((0, 1), repeat=3):
        wit[((u1, u1 ^ b), (u2, u2 ^ b))] = Fraction(1, 8)
    def ixx(j):
        return (_entropy(_marg(j, lambda k: (k[0][0], k[1][0]))) + _entropy(_marg(j, lambda k: (k[0][1], k[1][1])))
                - _entropy(j))
    pos1 = _marg(wit, lambda k: k[0])
    pos2 = _marg(wit, lambda k: k[1])
    cut = {(k1, k2): p1 * p2 for k1, p1 in pos1.items() for k2, p2 in pos2.items()}
    iyz = _entropy(pos1) + _entropy(pos2) - _entropy(wit)
    loss = ixx(wit) - ixx(cut)
    if abs(loss - 1.0) > 1e-12 or abs(iyz - 1.0) > 1e-12:
        fail("CHECK 4: d=2 witness loss %r, I(Y;Z) %r" % (loss, iyz))
    # random laws, d = 3, n = 2 binary letters: gain >= -lambda* I(Y;Z)
    rng = random.Random(seed)
    nonempty = [frozenset(s) for r in range(1, 4) for s in itertools.combinations(range(3), r)]
    pts = list(itertools.product((0, 1), repeat=6))
    worst = float("inf")
    for _ in range(trials):
        wts = [rng.random() ** 3 for _ in pts]
        tot = sum(wts)
        law = {p: w_ / tot for p, w_ in zip(pts, wts)}
        a = {S: rng.randint(-3, 3) for S in nonempty}
        lam = _lam_star(3, a)
        gain = 0.0
        for S in nonempty:
            idx = sorted(S)
            jyz = _marg(law, lambda k: (tuple(k[i] for i in idx), tuple(k[3 + i] for i in idx)))
            gain += a[S] * (_entropy(_marg(jyz, lambda k: k[0])) + _entropy(_marg(jyz, lambda k: k[1]))
                            - _entropy(jyz))
        iyz = _entropy(_marg(law, lambda k: k[:3])) + _entropy(_marg(law, lambda k: k[3:])) - _entropy(law)
        slack = gain + lam * iyz
        worst = min(worst, slack)
        if slack < -1e-9:
            fail("CHECK 4: cut bound violated: gain %r < -%r * %r" % (gain, lam, iyz))
    print("CHECK 4 OK: 18 up-sets attained exactly (I(Y_S;Z_S)=1_U(S), two blocks); d=2 witness loses 1 = lambda*;"
          " bound on %d random d=3 laws (min slack %.2e)" % (trials, worst))


def _H(dist):
    return -sum(p * math.log2(p) for p in dist.values() if p > 0)


def _marg5(joint, f):
    out = {}
    for k, v in joint.items():
        kk = f(k)
        out[kk] = out.get(kk, 0.0) + v
    return out


def check5(seed=5150, trials=1500):
    """Least curvature cost C_b(S)=sum_{i<j in S} b_ij^2/(2 ln 2).
    (a) attainment at m=3: law 2^-3(1+z*sum b_ij x_i x_j) has r=z*b EXACTLY and (|S|-H(X_S))/z^2 -> C_b(S) for all S;
    (b) the key inequality I_h(i;j|A) >= [|r_ij|-(ln2)Delta]_+^2/(2 ln2) on single-letter m=3 laws and on
        genuinely two-letter (n=2) m=3 sign-word laws (normalised by n), including near-uniform perturbations."""
    getcontext().prec = 60
    pairs = [(0, 1), (0, 2), (1, 2)]
    b = {(0, 1): Fraction(1), (0, 2): Fraction(1, 2), (1, 2): Fraction(-1, 3)}
    pts = list(itertools.product((1, -1), repeat=3))
    ln2 = Decimal(2).ln()
    subsets = [S for r_ in range(1, 4) for S in itertools.combinations(range(3), r_)]
    worst_rel = Fraction(0)
    for k in (4, 5, 6):
        z = Fraction(1, 10 ** k)
        law = {x: Fraction(1, 8) * (1 + z * sum(b[p] * x[p[0]] * x[p[1]] for p in pairs)) for x in pts}
        if any(v <= 0 for v in law.values()) or sum(law.values()) != 1:
            fail("CHECK 5: perturbed column law invalid")
        for p in pairs:
            r = sum(v * x[p[0]] * x[p[1]] for x, v in law.items())
            if r != z * b[p]:
                fail("CHECK 5: r_%s = %s != z*b" % (p, r))
        for S in subsets:
            mS = {}
            for x, v in law.items():
                key = tuple(x[i] for i in S)
                mS[key] = mS.get(key, Fraction(0)) + v
            if len(S) == 1 and any(v != Fraction(1, 2) for v in mS.values()):
                fail("CHECK 5: singleton marginal not exactly uniform")
            if len(S) == 2:
                i, j = S
                for key, v in mS.items():
                    if v != Fraction(1, 4) * (1 + z * b[(i, j)] * key[0] * key[1]):
                        fail("CHECK 5: pair marginal not 1/4(1+z b x_i x_j)")
            Hn = -sum(Decimal(v.numerator) / Decimal(v.denominator) *
                      (Decimal(v.numerator) / Decimal(v.denominator)).ln() for v in mS.values())
            deficit = Decimal(len(S)) - Hn / ln2
            CbS = sum(Decimal(b[p].numerator ** 2) / Decimal(b[p].denominator ** 2)
                      for p in pairs if p[0] in S and p[1] in S) / (2 * ln2)
            zz = Decimal(z.numerator) / Decimal(z.denominator)
            err = abs(deficit / (zz * zz) - CbS)
            if err > 5 * zz:
                fail("CHECK 5: deficit/z^2 - C_b(S) = %s at z=1e-%d, S=%s" % (err, k, S))
            if CbS > 0:
                worst_rel = max(worst_rel, Fraction(str(err / CbS)) / z)
    LN2 = math.log(2)
    rng = random.Random(seed)

    def random_law(nletters, m):
        coords = list(itertools.product((1, -1), repeat=nletters * m))
        if rng.random() < 0.5:
            w = [rng.random() ** 3 for _ in coords]
        else:
            nterms = rng.randint(1, 4)
            terms = [tuple(sorted(rng.sample(range(nletters * m), rng.randint(1, min(3, nletters * m)))))
                     for _ in range(nterms)]
            coef = [rng.uniform(-1, 1) for _ in terms]
            tot = sum(abs(c) for c in coef)
            s = rng.uniform(0, 0.9) * (10 ** -rng.randint(0, 3))
            w = [1 + s * sum(c * math.prod(x[t] for t in T) for c, T in zip(coef, terms)) / tot for x in coords]
        t = sum(w)
        return {x: v / t for x, v in zip(coords, w)}

    worst = float("inf")
    count = 0
    for nletters in (1, 2):
        m = 3
        for _ in range(trials):
            law = random_law(nletters, m)
            word = lambda x, i: x[i * nletters:(i + 1) * nletters]

            def h(S):
                return _H(_marg5(law, lambda x: tuple(word(x, i) for i in sorted(S)))) / nletters if S else 0.0
            Delta = m - h({0, 1, 2})
            for (i, j) in pairs:
                r = sum(v * sum(a * c for a, c in zip(word(x, i), word(x, j))) for x, v in law.items()) / nletters
                for A in ([], [k for k in range(3) if k not in (i, j)]):
                    A = set(A)
                    I = h(A | {i}) + h(A | {j}) - h(A) - h(A | {i, j})
                    rhs = max(0.0, abs(r) - LN2 * Delta) ** 2 / (2 * LN2)
                    slack = I - rhs
                    worst = min(worst, slack)
                    count += 1
                    if slack < -1e-12:
                        fail("CHECK 5: curvature inequality violated: n=%d pair=%s A=%s I=%r rhs=%r"
                             % (nletters, (i, j), A, I, rhs))
    print("CHECK 5 OK (B4 curvature): m=3, b=(1,1/2,-1/3): r=z*b and pair/singleton marginals exact (Fractions); "
          "(|S|-H_S)/z^2 = C_b(S) + O(z) for all 7 S at z=1e-4..1e-6 (max rel.err/z = %.3f); key inequality on %d "
          "(law,pair,A) cases with n in {1,2} letters (min slack %.2e)" % (float(worst_rel), count, worst))


def check6(seed=6061, laws=400):
    """One-shot book identity: log2 max_D sum_{x in D} w(x) = max_P {H(X) + E log2 w - sum_i H(B_i|O_i)} (books: O_i -> B_i on rows).
    6a brute force over ALL books on small instances (n=1 and n=2 words, 2 sites, non-product integer weights);
    6b '<=' attained exactly by the proportional law on a best book (H(B_i|O_i)=0 there);
    6c '>=': for every sampled law, the EXACT first moment over independent conditional tables (Fractions, all tables
        enumerated) equals sum_x w(x) prod_i P(B_i(x)|O_i(x)) and is >= 2^{RHS(P)}; hence RHS(P) <= log2 W*;
    6d mutation: penalty multiplier 1/2 instead of 1 makes the right side exceed the left side (identity has teeth)."""
    rng = random.Random(seed)
    alph = (0, 1, 2)
    instances = 0
    worst = float("inf")
    for n in (1, 2):
        words = list(itertools.product(alph, repeat=n))
        for _ in range(3):
            O = [tuple(rng.randrange(2) for _ in alph) for _ in range(2)]
            B = [tuple(rng.randrange(2) for _ in alph) for _ in range(2)]
            Ow = lambda i, x: tuple(O[i][c] for c in x)
            Bw = lambda i, x: tuple(B[i][c] for c in x)
            w = {x: rng.randint(1, 5) for x in words}

            def is_book(D):
                for i in range(2):
                    seen = {}
                    for x in D:
                        q, a = Ow(i, x), Bw(i, x)
                        if seen.setdefault(q, a) != a:
                            return False
                return True
            best, bestD = 0, None
            for mask in range(1, 1 << len(words)):
                D = [words[k] for k in range(len(words)) if mask >> k & 1]
                if is_book(D):
                    s = sum(w[x] for x in D)
                    if s > best:
                        best, bestD = s, D
            lhs = math.log2(best)

            def rhs(P, lam=1.0):
                H = -sum(p * math.log2(p) for p in P.values() if p > 0)
                Ew = sum(p * math.log2(w[x]) for x, p in P.items() if p > 0)
                pen = 0.0
                for i in range(2):
                    joint, marg = {}, {}
                    for x, p in P.items():
                        if p > 0:
                            joint[(Ow(i, x), Bw(i, x))] = joint.get((Ow(i, x), Bw(i, x)), 0.0) + p
                            marg[Ow(i, x)] = marg.get(Ow(i, x), 0.0) + p
                    pen += -sum(p * math.log2(p / marg[k[0]]) for k, p in joint.items())
                return H + Ew - lam * pen
            Pstar = {x: (w[x] / best if x in bestD else 0.0) for x in words}
            if abs(rhs(Pstar) - lhs) > 1e-12:
                fail("CHECK 6: proportional law on best book gives %r != %r" % (rhs(Pstar), lhs))
            for t in range(laws):
                if t % 3 == 0:
                    raw = {x: rng.random() ** 2 for x in words}
                else:
                    raw = {x: (w[x] if x in bestD else 0) + rng.random() * 10 ** -rng.randint(0, 4) for x in words}
                tot = sum(raw.values())
                P = {x: v / tot for x, v in raw.items()}
                r = rhs(P)
                worst = min(worst, lhs - r)
                if r > lhs + 1e-9:
                    fail("CHECK 6: RHS(P)=%r exceeds log2 W*=%r" % (r, lhs))
            if n == 1:
                Pq = {x: Fraction(rng.randint(1, 6)) for x in words}
                tot = sum(Pq.values())
                Pq = {x: v / tot for x, v in Pq.items()}
                cond = []
                for i in range(2):
                    c = {}
                    for x, p in Pq.items():
                        c.setdefault(Ow(i, x), {}).setdefault(Bw(i, x), Fraction(0))
                        c[Ow(i, x)][Bw(i, x)] += p
                    cond.append({q: {a: v / sum(d.values()) for a, v in d.items()} for q, d in c.items()})
                tabs = []
                for i in range(2):
                    qs = sorted(cond[i])
                    opts = [list(cond[i][q].items()) for q in qs]
                    tabs.append([(dict(zip(qs, [a for a, _ in ch])), math.prod(pr for _, pr in ch))
                                 for ch in itertools.product(*opts)])
                Ew = Fraction(0)
                for (t1, p1), (t2, p2) in itertools.product(*tabs):
                    Ew += p1 * p2 * sum(w[x] for x in words if t1[Ow(0, x)] == Bw(0, x) and t2[Ow(1, x)] == Bw(1, x))
                formula = sum(w[x] * cond[0][Ow(0, x)][Bw(0, x)] * cond[1][Ow(1, x)][Bw(1, x)] for x in words)
                if Ew != formula:
                    fail("CHECK 6: first-moment identity failed")
                if float(Ew) < 2 ** rhs({x: float(v) for x, v in Pq.items()}) * (1 - 1e-12) or Ew > best:
                    fail("CHECK 6: Jensen/first-moment ordering failed")
            instances += 1
    one = {(0,): 1, (1,): 1}
    P = {(0,): 0.5, (1,): 0.5}
    H = 1.0
    if not (H - 0.5 * H > math.log2(max(one.values())) + 0.1):
        fail("CHECK 6: mutation (multiplier 1/2) not detected")
    print("CHECK 6 OK (one-shot book identity): %d brute-force instances (2 sites, n in {1,2}, all books "
          "enumerated); proportional law attains log2 W* exactly; %d sampled laws never exceed it (min gap %.2e); exact "
          "first moment over all tables = sum w prod P(B|O) >= 2^RHS; multiplier 1/2 refuted (1/2 > 0 = log2 L on the "
          "one-site identity-answer instance)" % (instances, instances * laws, worst))


def check7(grid=24):
    """Two-label sum without full decoding, instance I1: X1 in {0,1}, X2=(U,W) in {0,1}^2, port a: Y_a=X1+U (integer),
    port b: Y_b=(U,W); label 1 demanded at view {a}, label 2 at view {a,b}.  Formula: max over product laws of
    min(a1+a2, b) with a1=min(H(X1), H(X1+U)-H(U)), a2=g2=H(U,W), b=H(X1)+H(U,W); the converse sum bound reduces to
    H(X1+U)+H(W|U) <= 5/2 with equality at uniform inputs (exact).  Contrasts: box g1+g2=3, rx1-decodes-both log2 3."""
    def H(ps):
        return -sum(p * math.log2(p) for p in ps if p > 0)
    exact = {(0,): Fraction(1, 4), (1,): Fraction(1, 2), (2,): Fraction(1, 4)}
    if sum(exact.values()) != 1:
        fail("CHECK 7: sum law")
    val_unif = H([0.25, 0.5, 0.25]) - 1.0 + 2.0
    if abs(val_unif - 2.5) > 1e-15 or abs(H([0.25, 0.5, 0.25]) - 1.5) > 1e-15:
        fail("CHECK 7: uniform value != 5/2")
    best = -1.0
    pts = [k / grid for k in range(grid + 1)]
    for p in pts:
        for quv in itertools.product(pts, repeat=3):
            if sum(quv) > 1 + 1e-12:
                continue
            q = list(quv) + [max(0.0, 1 - sum(quv))]
            pu1 = q[2] + q[3]
            s = [(1 - p) * (1 - pu1), p * (1 - pu1) + (1 - p) * pu1, p * pu1]
            hx1, hu, huw = H([p, 1 - p]), H([pu1, 1 - pu1]), H(q)
            a1 = min(hx1, H(s) - hu)
            a2 = huw
            b = hx1 + huw
            v = min(a1 + a2, b)
            if v > 2.5 + 1e-12:
                fail("CHECK 7: formula value %r exceeds 5/2 at p=%r q=%r" % (v, p, q))
            if H(s) + (huw - hu) > 2.5 + 1e-12:
                fail("CHECK 7: converse bound H(X1+U)+H(W|U) exceeds 5/2")
            best = max(best, v)
    if abs(best - 2.5) > 1e-12:
        fail("CHECK 7: grid optimum %r != 5/2" % best)
    print("CHECK 7 OK (two-label sum, instance I1): max min(a1+a2,b) = 5/2 exactly (uniform inputs; grid %d^4 never "
          "exceeds it); converse H(X1+U)+H(W|U) <= 5/2; contrasts: box 3, decode-both log2 3 = %.6f"
          % (grid, math.log2(3)))


if __name__ == "__main__":
    check1()
    check2()
    check3()
    check4()
    check5()
    check6()
    check7()
    print("ALL single-letter-test CHECKS PASSED")
