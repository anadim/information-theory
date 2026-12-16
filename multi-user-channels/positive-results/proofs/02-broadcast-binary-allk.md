# Binary-input broadcast: a guarantee from one receiver

**When private sum capacity is positive, sending only to the best receiver
achieves more than 71.58% of it, for any finite number of receivers.** If *each* receiver's
mutual information is unchanged by reflecting the input prior, the
guarantee exceeds **93.45%**. Neither percentage is claimed sharp.

Consider a discrete memoryless broadcast channel with binary input, any
finite $`K\ge1`$ and arbitrary finite output alphabets, including transition
probabilities equal to zero. There is one encoder, independent uniform
private messages, no feedback, assistance, secrecy or input cost, and
vanishing average error. $K$ is fixed while taking the coding limit but
unbounded across channels. Zero rates are allowed. In bits per physical
use, put

```math
f_i(p)=I(X;Y_i)\quad(X\sim{\rm Bern}(p)),\qquad
 L_i=\max_{0\le p\le1} f_i(p),\qquad L=\max_i L_i .
```

Write $`C_\Sigma`$ for operational sum capacity and $`M_1`$ for the supremum
of sums in the one-letter Marton-type region with exhaustive message
splitting over all nonempty decoding subsets [3,4]. We use only that it
is achievable and contains unicast and the unbinned superposition laws
below. Unicast gives $`L\le M_1\le C_\Sigma`$ [1–4]. A one-letter law specifies
rates achievable in the coding limit, not one-symbol error-free messages.

**Theorem (computer-assisted).** For $L>0$, the following are bounds
against all codes, with the indicated fraction achievable by unicast alone:

| Scope | All-code converse | Achievable fraction of $`C_\Sigma`$ |
|---|---|---|
| All binary-input channels above | $`C_\Sigma<1.397L`$ | $`M_1/C_\Sigma\ge L/C_\Sigma>1000/1397>0.7158`$ |
| $`f_i(p)=f_i(1-p)`$ for **every** $i,p$ | $`C_\Sigma\le1.07L`$ | $`M_1/C_\Sigma\ge L/C_\Sigma\ge100/107>0.9345`$ |

If $L=0$, each receiver's rows coincide and $`C_\Sigma=M_1=0`$; do not take ratios.
The inequalities need no rationality assumption on the channel.

**Separate refinements (computer-assisted, pending independent review).**
The proof below uses a finer envelope on one strength interval and a new
chord certificate for the symmetric case. They give, respectively,

```math
\begin{aligned}
C_\Sigma/L&\le1.396232, & L/C_\Sigma&\ge125000/174529>0.7162,\\
C_\Sigma/L&\le1.049,    & L/C_\Sigma&\ge1000/1049>0.9532 .
\end{aligned}
```

The second line still requires **individual** symmetry. The companion
checker gives two different continuum calculations for the strengthened
steps (Section 6). The theorem above is stated at the separately
replayed, coarser constants.

The positive result is a uniform **comparison to operational capacity**,
not a new coding theorem for a single receiver and not a formula for
$`C_\Sigma`$. The selection of an achievable rate and a separate numerical
estimator are given below. The finite certificates are integer/rational
computations with proved log enclosures, not a Lean 4 formalization.

## 1. The comparison for arbitrary blocklengths

Delete columns with two zero entries. For a remaining column
$`(a,b)=(W_i(y\mid0),W_i(y\mid1))`$, let
$`m=(a+b)/2`$, $`z=(b-a)/(a+b)`$. Thus $`\sum m=1`$ and $`\sum mz=0`$.
With $`h(x)=x\log_2 x`$, $`h(0)=0`$, and $c=1-2p$, define

```math
j_z(p)=(1-p)h(1-z)+p h(1+z)-h(1-cz),\qquad
 k(c,z)=\frac{z^2(1-c^2)}{1-cz}.
```

Direct substitution and differentiation give

```math
f_i(p)=\sum m j_z(p),\qquad
 g_i(c)=-(\ln 2)p(1-p) f_i''(p)=\sum m k(c,z),\quad -1<c<1.
```

If $`g_V\ge g_W`$ then $`f_V-f_W`$ is concave, including the endpoints by
continuity. For any $`U-X-(V,W)`$ the information difference
$`I(U;V)-I(U;W)`$ is the Jensen gap of this concave difference at the
conditional input priors. Thus $V$ is **less noisy** than $W$ [5];
compare the $`\chi^2`$ criterion in [7].
The comparison holds for words, even with dependent input coordinates:
replace one observation at a time, conditioning on all unchanged
observations. Given this history the current output still uses its own
channel from the current input. This uses memorylessness and no feedback.

Now let $`V_0,\ldots,V_m`$ be channels with profiles $`F_0,\ldots,F_m`$.
An edge is a mixture of consecutive channels with a selector independent
of the input, redrawn on each use and included in the output. Profiles
and curvatures therefore interpolate linearly. Suppose each receiver is
less-noisy dominated by **one fixed point** of this path. Write
$`\operatorname{cav}`$ for the least concave majorant on $[0,1]$ [8].
For any length $n$ encoder and its independent messages $`S_i`$, put
$`q=n^{-1}\sum_t\Pr(X_t=1)`$. Then

```math
\frac1n\sum_i I(S_i;Y_i^n)
 \le B(q):=F_0(q)+\sum_{s=0}^{m-1}
       \operatorname{cav}(F_{s+1}-F_s)(q).                 \tag{1}
```

Indeed, enhance the receivers as above, insert constant messages at
all knots including both ends, and sort along the path. For receiver $j$
in this order let $`Z_j^n`$ be its enhanced output and $`P_j`$ the prefix
of messages through $j$. Independence and the chain rule give

```math
I(S_j;Z_j^n)\le I(S_j;Z_j^n\mid P_{j-1})
 =I(X^n;Z_j^n\mid P_{j-1})-I(X^n;Z_j^n\mid P_j).
```

Summing leaves the initial information, at most $`nF_0(q)`$ by
memorylessness and concavity, a nonpositive terminal term, and switches
$`I(X^n;Z_{j+1}^n\mid P_j)-I(X^n;Z_j^n\mid P_j)`$ at the **same prefix**.
Switch the sites successively [6]. If $H$ comprises that prefix and the
off-site hybrid observations, then
$`I(X^n;Z_t\mid H)=I(X_t;Z_t\mid H)`$ by memorylessness. Thus a switch
contributes the expected difference of one-site profiles at the posterior
input prior $`\Pr(X_t=1\mid H)`$. These priors average
to $q$ over histories and a uniform site. If the two points differ by
fraction $`\delta`$ of edge $s$, the switch costs at most
$`n\delta\operatorname{cav}(F_{s+1}-F_s)(q)`$. The fractions sum to one
on each edge, regardless of $K$. This proves (1).

The reverse order gives a second bound at the **same** $q$. On a fully
reflected path $`F_{m-s}(p)=F_s(1-p)`$, it is $`B(1-q)`$, so the smaller
bound is at most $`B(1/2)`$ by concavity. This midpoint argument need not
hold for a truncated path. Fano's inequality converts the uniform
information bound to a capacity upper bound [1]. Independently, a pooled
decoder and the input entropy bound give $`C_\Sigma\le1`$. Only marginal
channels are needed: changing the output coupling preserves each
individual error probability, hence vanishing union error for fixed $K$.

## 2. A path that covers all binary-input receivers

Use knots $`t_s=(s-5)/5`$, $`0\le s\le10`$, and the signed tag

```math
h_i=\frac{f_i(1/5)-f_i(4/5)}{(39/100)L}.
```

The column test below proves
$`j_z(1/5)-j_z(4/5)\le(39/100)j_z(37/100)`$ for **all** $`z\in[-1,1]`$.
Summing and using $`j_{-z}(p)=j_z(1-p)`$ gives $`|h_i|\le L_i/L\le1`$.
No clipping or change of tag with the input prior is needed.

### The finite certificate and its implication

Each strength band $`[\ell,U]`$ has eleven reflected reference channels
$`V_s`$ at strength parameter $u$. On the first band take $`0<L\le U`$.
For $`r=0,\ldots,49`$ partition the negative half of the $c$ axis into
$`[(r-50)/50,(r-49)/50]`$. For each such panel and each tag edge $s$,
the certificate supplies $A,B,Z,D$ and
$`J(z)=\sum_\nu w_\nu j_z(p_\nu)`$, where $`w_\nu\ge0`$, $`\sum w_\nu=1`$.
The same priors and weights apply to **all columns** of a receiver.
It verifies $`A\ge(2/5)|B|`$, $`D\ge0`$ and

```math
k(c,z)\le A J(z)+B\frac{j_z(1/5)-j_z(4/5)}{39/100}
                + Zz+D\ell,                                    \tag{2}
```

and at both panel endpoints, for both $k=s,s+1$,

```math
g_{V_k}(c)/u\ \ge\ A+D+B t_k.                                  \tag{3}
```

The kernel is concave in $c$:
$`\partial_c^2 k=-2z^2(1-z^2)/(1-cz)^3`$. At $`|z|=1`$ use $1+cz$,
including the one-sided limits. Thus (3) holds throughout the panel
and then along the edge by interpolation in the tag. On the positive
half reflect $`(c,z,h_i)`$ to $`(-c,-z,-h_i)`$; this reflects the priors
in $J$ as well. There is no concavity assumption across tag edges.

Sum (2) against $m$ and divide by $L$. The gauge term vanishes, the
prior mixture costs at most $`A L_i/L`$, and $`D\ell/L\le D`$. Hence
$`g_i(c)/L\le A+D+B h_i`$ on the relevant edge, with the signed
coefficient reflected on the other half. Together with (3) this is
the desired comparison after physical scaling.

**Optional inward shift.** Let $`v_i=\sum mJ(z)/L`$ separately for each
panel and edge, including reflections. Moving $`h_i`$ toward zero by any
distance up to

```math
\min\left\{|h_i|,
 \min_{B\ne0}\frac{A(1-v_i)+D(1-\ell/L)}{|B|}\right\}
```

is valid, taking an empty inner minimum as infinity. The lost signed term
is at most $`|B|`$ times the distance; the displayed savings pay it on
every edge, even if a knot is crossed. This budget already includes
$`\min\{|h_i|,(2/5)(1-L_i/L)\}`$, not an additional shift of that size.
One tag still serves the entire receiver. The uniform bound pays for
the full path and **does not require** this optimization.

**Physical scaling.** Usually $U=u$. To extend the $u=19/100$ path to
$U=23/100$, set $`\rho=U/u`$, $`d=(b-a)/2`$. Drop equal columns and choose
$`|d|\le m'\le m`$ with $`\sum m'\le1/\rho`$. The checker uses $m'=m$
if possible, otherwise $`m'=\min(m,\lambda|d|)`$, choosing $`\lambda\ge1`$
by sorting $`m/|d|`$ and filling the mass constraint. It checks feasibility
at every vertex. Use columns $`\rho(m'-d),\rho(m'+d)`$ and a common blank
of mass $`1-\rho\sum m'`$. Both rows sum to one since $`\sum d=0`$. Then

```math
\frac{g_{V'_s}(c)}{U}=
 \frac1u\sum_{d\ne0}\frac{(1-c^2)d^2}{m'-cd}\ \ge\
 \frac{g_{V_s}(c)}u.                                             \tag{4}
```

Keep this channel with probability $L/U$, otherwise output a visible
blank. Its curvature is multiplied by $L/U$, as is its profile.
Consequently (2)–(4) enhance every actual receiver. All first-band
inequalities have $Z=D=0$, so that band reaches arbitrarily small
positive strengths. The middle-band extension uses (4), **not** any
gain from a multi-receiver code.

### Continuum checks, not point sampling

For convex $f$ on $[a,b]$ with midpoint $`m_0`$, its chord minus $f$ is
nonnegative concave with zero endpoints. Its maximum is at most twice
its midpoint value: interpolate the maximizer with the opposite endpoint.
Thus the line with endpoint heights $`2f(m_0)-f(b),2f(m_0)-f(a)`$ is a
minorant. The chord is a majorant. Negate for concave functions.

Both $`j_z(p)`$ and $`j_z(p)/z^2`$ are convex in $z$. Indeed

```math
\frac{j_z(p)}{z^2}=\frac4{\ln2}\int_0^1
 \frac{\min(p,x)(1-\max(p,x))}{1+(2x-1)z}\,dx .
```

The second derivative in $p$ and the zero boundary values prove the
identity; at $z=0$ the limit is $`2p(1-p)/\ln2`$. The reciprocal affine
kernel and its product by $z^2$ are convex; use continuity at pure
columns. In (2) with $D=Z=0$ divide both sides by $z^2$ and include
the limit. The tag test uses this normalization too.

On a dyadic tilt interval apply the minorant to positive coefficients
on the right of (2) and the chord to negative ones. At either endpoint
$z$ let $P$ be the resulting lower price. Put $`k_0=1`$ in normalized
mode and $`k_0=z^2`$ otherwise. Check $`P\ge0`$ and minimize

```math
k_0c^2-Pzc+P-k_0
```

on the entire $c$ panel by clamping the quadratic vertex, testing the
constant case directly. Nonnegativity gives (2) at that tilt endpoint for
all interior $c$. The left side in either normalization is convex in $z$,
so both endpoint checks against the same line cover the whole interval.
Subdivide if necessary. The tag test is the same calculation with zero
left side. This treats vanishing tilts and pure columns without cutoffs.

For (1), use the mesh $`p_j=j^2/(2N^2)`$, $`0\le j\le N`$, and its reflection.
On each prior interval majorize $`F_{s+1}`$ by the shifted chord for a
concave function and subtract the chord of $`F_s`$. Take the larger
incident upper height at each node. A single affine majorant of these
heights dominates the difference everywhere and therefore its concave
majorant. The checker chooses a slope by a hull calculation and recomputes
the necessary intercept against **every** node. It uses the physical
profiles of $`V'_s`$, divides the resulting bill by $U$, and rounds up.

| Strength $L$ | Reference $u$ | $N$ | Upper on $`C_\Sigma/L`$ |
|---|---:|---:|---:|
| $(0,0.08]$ | 0.08 | 144 | 1.387901 |
| $[0.08,0.13]$ | 0.13 | 384 | 1.396232 |
| $[0.13,0.23]$ | 0.19 | 144 | 1.385957 |
| $[0.23,0.27]$ | 0.27 | 144 | 1.378022 |
| $[0.27,0.37]$ | 0.37 | 144 | 1.358031 |
| $[0.37,0.48]$ | 0.48 | 144 | 1.331824 |
| $[0.48,0.58]$ | 0.58 | 144 | 1.339370 |
| $[0.58,0.68]$ | 0.68 | 144 | 1.301525 |
| $[0.68,0.75]$ | 0.75 | 144 | 1.249187 |
| $[0.75,1]$ | input entropy | — | $4/3$ |

## 3. Individually reflection-symmetric profiles

The hypothesis is $`f_i(p)=f_i(1-p)`$ for **each fixed receiver** and all
$p$. It is not invariance of the list under a permutation of receivers.
It can be checked exactly on rational inputs: for every $z>0$ require
equal total column mass at $z$ and $-z$ after grouping equal tilts.
Sufficiency follows by reflection. Conversely, evenness of $`g_i`$ implies

```math
\sum_{z>0}\frac{(m_z-m_{-z})z^3}{1-c^2z^2}=0 ,
```

where the sum ranges over distinct nonzero magnitudes and missing masses
are zero. Clear denominators and evaluate the polynomial identity at
$c^2=1/z^2$ for each magnitude. This proves necessity.

Put $`\Phi(v)=1-h_2((1+v)/2)`$ with $`h_2`$ binary entropy,
$t=z^2$ and $`\phi(t)=\Phi(\sqrt t)`$. Under the column masses,
$`\mathbb E\phi(t)=f_i(1/2)=L_i\le L`$ by symmetry and concavity.
The signed tilt pair has curvature $`k_t=t(1-c^2)/(1-tc^2)`$.

Fix $0<b<1$, $`e=\phi(b)`$, $`y=(1-c^2)/(1-bc^2)`$. A binary erasure
channel (BEC) revealing with probability $e$ and a binary symmetric
channel (BSC) of crossover $`(1-\sqrt b)/2`$ have equal capacity $e$ and
curvatures $e$ and $by$. The positive series

```math
\Phi(v)=\sum_{r\ge1}\frac{v^{2r}}{(2r)(2r-1)\ln2}
```

follows by integrating the log series, with coefficients summing to one
at $v=1$; in particular $0<e<b$. Write

```math
k_t=\frac{t(1-b)y}{1-t+(t-b)y}.
```

For $`t\le b`$ this is convex in $y$, so use the upper chord $ty$.
For $b<t<1$ it is increasing and concave, so use its tangent at $y=e/b$;
for $t=1$ use the constant one. All these lines have nonnegative slope
and intercept. Their values at $e/b$ are

```math
H_e(t)=
 \begin{cases}
 te/b,&t\le b,\\
 t(1-b)e/((1-t)b+(t-b)e),&t>b .
 \end{cases}                                                   \tag{5}
```

If $`\mathbb E H_e(t)\le E\le e`$ for every receiver, its averaged upper
line $`a_0+a_1 y`$ satisfies $`a_0/e+a_1/b\le E/e`$. Give this receiver
unconditional BEC and BSC probabilities at least $`a_0/e`$ and $`a_1/b`$,
respectively, summing to $E/e$; the remaining probability gives a blank.
These are less-noisy enhancements on one edge thinned by $E/e$.
**The mixture may differ between receivers.**

The BEC profile $`e h_2(p)`$ dominates the BSC profile
$`e-\Phi(\sqrt b\,c)`$ pointwise [9]; see also the information-combining
extremes [14]. Indeed $b^r$ and $c^{2r}$ are
both nonincreasing in $r$, so their covariance under the series weights
is nonnegative: $`\Phi(\sqrt b\,c)\ge e\Phi(c)`$. Traverse from BEC to
BSC. The successor difference is nonpositive and zero at the endpoints;
its least concave majorant is zero. Thus (1) costs at most $E$.
This last **more-capable** comparison is only for input information
at a switch, not a less-noisy comparison for arbitrary upstream messages.

### A finite certificate at $`\alpha=1049/1000`$

Use $`z=\sqrt t\in[0,1]`$ and the 512 equal intervals in $z$. Both
$`H_e(z^2)`$ and $`H_e(z^2)/z^2`$ are convex: as a function of $t$ the
quotient is constant up to $b$ and then
$`(1-b)e/[b(1-e)-(b-e)t]`$, increasing and convex with a nonnegative
derivative jump. Multiplying by $t$ preserves convexity here, and composing
with $z^2$ does too. Both functions increase weakly in $e$ at fixed $b$.
Use their upper chords with $e$ rounded up. For $`\Phi(z)`$ and
$`\Phi(z)/z^2`$ use the shifted lower chords of Section 2 and take the
smaller incident lower height at each node. Values at zero are limits.

1. Start with $`\sqrt b=261/512`$. At every node the normalized upper
   height is at most $`\alpha`$ times the normalized lower height. Thus
   $`H_e(t)\le\alpha\phi(t)`$ on the **whole interval**, and $`E=\alpha L`$
   works up to $`L=e/\alpha`$. Initialize the covered strength $r$ by
   rounding $`e_-/\alpha`$ down, where $`e_-\le e\le e_+`$.
2. For a new anchor $`\sqrt b=i/16384`$ with $`e_+\le\alpha r`$, let
   $`(X_j,Y_j)`$ be the unnormalized upper and lower heights, respectively.
   Choose a positive slope $s$ by the lower hull of these pairs at $`e_-`$.
   Round $`r'=\min_j\{Y_j+s(e_- - X_j)\}`$ down. The chords give
   $`\phi(t)\ge r'+s(H_e(t)-e)`$ throughout. Hence for $`L\le r'`$,
   taking expectations gives $`\mathbb E H_e(t)\le e`$. This covers
   $`[e/\alpha,r']`$ with $E=e$.
3. Use the largest eligible $i<16384$ at each step, explicitly checking
   overlap, positive slope and strict progress. After 502 extensions the
   certified reach is at least $`0.988241>1/\alpha`$; $`C_\Sigma\le1`$
   covers the rest. No positive minimum signal is assumed.

## 4. Choosing a rate versus estimating a value

For explicit rational marginal lists, set
$`\beta=\max_i\sum_y m_{iy}z_{iy}^2/2\le L`$ by the first term of the
series for $`\Phi`$. If $`\beta=0`$ return zero. Otherwise, evaluate each
$`f_i(j/N)`$, $`0\le j\le N=2^{18}`$, by a lower endpoint within
$`\delta=\beta/2^{20}`$ of its true value. Select the largest such lower
endpoint and subtract another $`\delta`$ to obtain a rate $R$ strictly
below the selected mutual information. From a maximizing prior, the
nearest grid point toward the farther endpoint retains at least
$1-2/N$ of the maximum by concavity. Therefore

```math
R\ge (1-2/N)L-2\delta\ge(1-10/2^{20})L .
```

Even with this slack, for $L>0$ the theorem gives $`R/C_\Sigma>0.7158`$
generally and $>0.9345$ on the symmetric slice. The separate refinements
give $`R/C_\Sigma>0.7162`$ and $>0.9532$, respectively, and imply
$`C_\Sigma<1.397R`$ and $`C_\Sigma<1.05R`$ on the respective classes.
The grid is fixed; the positive rational $`\beta`$
has polynomial bit length, and rational log enclosures to the required
precision take polynomial time by range reduction and a geometric tail.
This is a deterministic polynomial-time choice of receiver, input law
and achievable rate, **not** a polynomial-time construction of a finite
codebook. Single-user capacity computation itself is classical [10].

For a **two-sided estimate only**, take $`|x-L|\le10^{-4}`$, clipped to
$[0,1]$ (the preceding $R$ suffices), and return
$`(x+\min(1,1.397x))/2`$. At $x=L$ the largest half-width is $397/2794$,
at $L=1000/1397$. The map is $2397/2000$-Lipschitz, so the total
error is at most $397/2794+2397/20000000<1/7$ bit/use. The midpoint
need not be achievable: for a single BEC of capacity $x=L=1/2$,
it returns $0.59925$. This fixed tolerance neither computes capacity
to arbitrary precision nor decides exact interior thresholds.

## 5. Why unicast is not an exact solution

**A reflected list is not enough.** Give three receivers the probabilities
of printing one on the two inputs

```math
W_i=(0,87/65536),\qquad W_j=(87/65536,0),\qquad
 W_k=(31/64,33/64).
```

Reflection exchanges the two click profiles and preserves the third.
But $`f_i(1/5)>f_i(4/5)`$. In fact a code here exceeds $1.14L$, so even
the coarser $1.07L$ upper bound would be false under list symmetry alone.

For a decoder set $S$ put

```math
D_S(w;x,y)=\min_{u\in S}
 \{f_u(wx+(1-w)y)-wf_u(x)-(1-w)f_u(y)\}.
```

An unbinned binary cloud of split $w$ carries this common rate, credited
**once** to one member's private payload. Satellites carry their own
rates on active branches [2,4]. Let $`T_2`$ be the maximum over distinct
ordered owners $o,l$ of
$`D_{\{o,l\}}(1/2;1/5,4/5)+(f_o(1/5)+f_l(4/5))/2`$.
For $w=17/20$, $a=2/15$, $b=23/30$, $`v=wa+(1-w)b`$, set

```math
\begin{aligned}
 B(o;x,y)&=D_{\{o,k\}}(w;x,y)+wf_o(x)+(1-w)f_k(y),\\
 R_3&=D_{\{i,j,k\}}(1/2;v,1-v)
       +\tfrac12 B(i;a,b)+\tfrac12 B(j;1-a,1-b).
 \end{aligned}
```

All decode the root. The two pair layers are constant off their respective
branches; each private satellite is constant off its leaves. Receiver
$k$ decodes both pair layers on disjoint branches and one private layer
spanning its two leaves. Successive decoding gives exactly the displayed
credits in closure. All private layers have positive rate. The checker
finds $`R_3>0.00080659`$, $`T_2<0.00080138`$, $`R_3>1.14L`$,
$`R_3>1.006\max(L,T_2)`$ and, by (1) on the physical path $`j,k,i`$,
$`C_\Sigma<1.061R_3`$. This beats the **specified** pairs, not necessarily
the optimum over all two-receiver codes. Trying these triples and pairs
alongside unicast requires only $`O(K^3)`$ candidates. Their maximum $A$
(omitting unavailable arities) satisfies $`L\le A\le M_1\le C_\Sigma`$.

**Larger rational examples (separate refinements, pending independent
review).** Five binary-input, five-output-per-receiver channels in the
certificate have the following strict lower bounds for specific
superposition rates $`R\le M_1`$:

| $K$ | 4 | 5 | 6 | 8 | 12 |
|---|---:|---:|---:|---:|---:|
| $R/L>$ | 1.1528323104 | 1.1528444681 | 1.1551656395 | 1.1562846039 | 1.1568890983 |
| Receiver suffix inequalities | 12 | 17 | 22 | 34 | 64 |

A different five-receiver example with output sizes $`(7,5,7,7,7)`$
gives $R/L>1.1531659954$ with 17 strict suffix inequalities.

Here is the full packing test. A binary tree has receiver leaves with
input priors $`p_i`$. Internal node $v$ selects children $a,b$ with
probabilities $`w_v,1-w_v`$; put $`p_v=w_vp_a+(1-w_v)p_b`$.
All inactive nodes are constant; an active leaf draws its input bit.
Let $`\pi_v`$ be the probability of reaching $v$. Assign each node message
privately to one leaf below it; every such leaf decodes it. Generate
conditional codebooks down the tree indexed by **all ancestor indices**.
For receiver $i$, the individual chain-rule credits are

```math
d_{i,i}=\pi_i f_i(p_i),\qquad
 d_{i,v}=\pi_v[f_i(p_v)-w_v f_i(p_a)-(1-w_v) f_i(p_b)].
```

For every suffix from a node through leaf $i$, the sum of its rates must
be strictly less than the sum of its credits. Indeed a competing path
first differing at that node has an independently generated suffix
given the common ancestors. Conditional joint typicality gives the
packing exponent $`I(U_{\rm suffix};Y_i\mid U_{\rm ancestors})`$, exactly
the sum of those credits. The union bound over suffixes and receivers
proves achievability. This is the unbinned case of subset superposition
[4], not an inference from a numerical optimization over codebooks.

For all examples any positive output law $`Q_0`$ gives
$`L_i\le\max_x D_{\rm KL}(W_i(\cdot\mid x)\Vert Q_0)`$: the average divergence
in bits equals mutual information plus $`D_{\rm KL}(P_Y\Vert Q_0)`$.
For the triple use the output laws at priors $46/125,79/125,1/2$.
For each larger example
also try 48 bisection steps on the input prior, moving toward the row
with higher divergence. No optimality or rounding of a maximizing prior
is needed: each trial upper bound is valid separately.
In particular,

```math
1.1568890983<\sup_{K,W:L>0} C_\Sigma/L\le1.396232 .
```

This is a bracket for **unicast**, not a separation of $`M_1`$ from
capacity or an upper bound on an optimized independent-label scheme.

## 6. Reproduction and prior work

Run the companion Python 3.9+ checker with `python3 -B -I -O` followed by
its filename. It uses only the standard library and embedded integer
witnesses. No assertions are required. Base64 decoding and zlib
decompression give JSON with SHA-256
`7d15d5b1a27b977e193c529252fa0ac4ee68c52c744decb35e6b8b9f9ef64ff1`:

* Prior lists are pairs of numerators with denominators $1000,20$
  for the prior and weight. The nine charts contain channel columns
  with denominator $10^9$ and $`50\times10`$ records
  $`(\mathrm{mode},10^6 A,\mathrm{index},100B,100Z,100D)`$ in panel,
  edge order; indices start at zero. Mode 0 is normalized, mode 2
  unnormalized. The checker covers all 4,500 rectangles, 2,721 distinct
  dual tests and 78,304 accepted dyadic intervals including the tag test.
* Each of the five packed trees lists child pairs, leaf priors, split
  weights, rates, two channel rows per receiver and output test laws. Leaves are numbered
  from zero, then internal nodes in merge order. Denominators are
  $10^9$ for priors and splits, $10^{16}$ for rates and $10^{18}$
  for channel and test probabilities. The different five-receiver tree
  is listed directly in `mixed_width_tree`, with channel columns of
  denominator $10^{10}$ and the fair-prior output as its initial test law.

For logs the tick denominator is $Q=2^{104}$. Factor out a power of
two to get $`x\in[1,2]`$ and write $`t=(x-1)/(x+1)\le1/3`$. Compute
$`2\sum_{j=0}^{35} t^{2j+1}/(2j+1)`$ downward. Start at $`\lfloor Qt\rfloor`$
and multiply by $`\lfloor Qt^2\rfloor/Q`$ rounding down. The power error
in ticks stays below $2$ since the next error is bounded by
$2/9+1/3+1<2$. Each term before doubling loses less than three ticks,
and the remaining tail is at most $`(9/4)3^{-73}<1/Q`$. Adding
$`6\cdot36+1`$ ticks suffices. Enclose $`\ln2`$ the same way and divide
outward. All final comparisons use integers or exact fractions.

### Alternative checks of the strengthened steps

The checker also uses a separate binary logarithm calculation. Normalize
the rational to $`[1,2)`$, round down to 84 fractional bits, then square
80 times. Each time, record whether the square is at least two, divide
by two if so and round down again. This builds a binary lower approximation:
$`2\log_2 x=b+\log_2(x^2/2^b)`$ with $`b\in\{0,1\}`$. Each rounding loses
less than $`2\cdot2^{-84}`$ in log units since the log derivative is
below two. Errors pull back with weights $`1,1/2,1/4,\ldots`$; the final
unexpanded log contributes less than $2^{-80}$. Thus adding two ticks
of $2^{-80}$ to the lower log suffices.

* **Critical band $[0.08,0.13]$.** Recompute mutual information directly
  from the two row likelihood ratios at $N=1024$. For any profile $F$,
  $`\Phi(z)\ge z^2/(2\ln2)`$ and $`1-cz\ge2\min(p,1-p)`$ imply
  $`-F''(p)\le4F(1/2)/\min(p,1-p)`$. On a left mesh interval starting at
  $`j^2/(2N^2)`$ with $`j\ge1`$, the chord error is at most the curvature
  bound times the squared width divided by eight, hence at most
  $`9F(1/2)/(4N^2)`$. On the first interval the chord error of
  $`-4F(1/2)p\ln p`$ dominates it by concavity of the difference and is
  at most $`2F(1/2)/N^2`$. Reflect for the right half. Charge this error
  only to the positive profile of each switch. At $1/2$ the concave
  envelope of the linear interpolation is the upper hull: take the
  larger of the center height and all chords straddling the center
  (the maximization over node weights has just mass and mean constraints).
  This second calculation rounds up to $1.396187$, below $1.396232$.
* **Symmetry.** At the same first anchor use 8,192 equal weak tiles:
  compare $`H_e(z^2)/z^2`$ on the right with $`\alpha\Phi(z)/z^2`$ on
  the left by monotonicity. At zero, $`2^{29}\log_2(1+2^{-30})`$
  lower-bounds $`1/(2\ln2)`$. Then set $`e_i=\Phi(i/16384)`$ for
  $`8352\le i\le16384`$. For each $i<16384$ certify
  $`\phi(t)\ge e_{i+1}/\alpha+s(H_{e_i}(t)-e_i)`$ at one common
  $s>0$. On 256 equal $z$ intervals use upper cost chords and lower
  midpoint tangents to $`\Phi`$ with derivative
  $`\tfrac12\log_2((1+z)/(1-z))`$. Each endpoint gives a linear
  constraint on $2^{40}s$; intersect their integer bounds. All 8,032
  intersections are nonempty. This covers each consecutive interval
  $`[e_i/\alpha,e_{i+1}/\alpha]`$, ending at $`1/\alpha`$, without a
  greedy step or hull slope.

**Attribution.** Unicast, superposition, rate splitting, less-noisy and
more-capable orders, past/future switching, concave envelopes, and the
equal-capacity BEC/BSC comparison are classical. The bounds here use
an ordered path of separately enhanced receivers with a total switching
cost independent of $K$, physical amplification of a comparison path,
and an arm-dependent zero-switch construction on the even slice.
Two-receiver time-division optimality [11], two-receiver Marton evaluation
[12] and other auxiliary-receiver converses [13] address different
questions; none is assumed to identify the operational sum here.

1. C. E. Shannon, “A mathematical theory of communication,” *Bell System Technical Journal* **27**, 379–423 and 623–656 (1948), [I](https://doi.org/10.1002/j.1538-7305.1948.tb01338.x), [II](https://doi.org/10.1002/j.1538-7305.1948.tb00917.x). A. El Gamal and Y.-H. Kim, [*Network Information Theory*](https://doi.org/10.1017/CBO9781139030687), Cambridge University Press (2011).
2. T. M. Cover, [“Broadcast channels,”](https://doi.org/10.1109/TIT.1972.1054727) *IEEE Trans. Inf. Theory* **18**, 2–14 (1972). P. P. Bergmans, [“Random coding theorem for broadcast channels with degraded components,”](https://doi.org/10.1109/TIT.1973.1054980) **19**, 197–207 (1973).
3. K. Marton, [“A coding theorem for the discrete memoryless broadcast channel,”](https://doi.org/10.1109/TIT.1979.1056046) *IEEE Trans. Inf. Theory* **25**, 306–311 (1979). A. El Gamal and E. C. van der Meulen, [“A proof of Marton's coding theorem for the discrete memoryless broadcast channel,”](https://doi.org/10.1109/TIT.1981.1056302) **27**, 120–122 (1981).
4. H. Romero and M. K. Varanasi, [“Rate Splitting, Superposition Coding and Binning for Groupcasting over the Broadcast Channel: A General Framework,”](https://arxiv.org/abs/2011.04745) arXiv:2011.04745 (2020), especially Theorem 1. R. Tang, S. Xie and Y. Wu, [“On the achievable rate region of the K-receiver broadcast channels via exhaustive message splitting,”](https://doi.org/10.3390/e23111408) *Entropy* **23**, 1408 (2021).
5. J. Körner and K. Marton, “Comparison of two noisy channels,” in I. Csiszár and P. Elias, eds., [*Topics in Information Theory*](https://ci.nii.ac.jp/ncid/BA04585136) (Keszthely, 1975), Colloq. Math. Soc. János Bolyai **16**, North-Holland (1977). M. van Dijk, [“On a special class of broadcast channels with confidential messages,”](https://doi.org/10.1109/18.556128) *IEEE Trans. Inf. Theory* **43**, 712–714 (1997). A. El Gamal, [“The capacity of a class of broadcast channels,”](https://doi.org/10.1109/TIT.1979.1056029) **25**, 166–169 (1979).
6. I. Csiszár and J. Körner, [“Broadcast channels with confidential messages,”](https://doi.org/10.1109/TIT.1978.1055892) *IEEE Trans. Inf. Theory* **24**, 339–348 (1978).
7. A. Makur and Y. Polyanskiy, [“Comparison of channels: Criteria for domination by a symmetric channel,”](https://doi.org/10.1109/TIT.2018.2839743) *IEEE Trans. Inf. Theory* **64**, 5704–5725 (2018); [preprint](https://arxiv.org/abs/1609.06877). D. Kougang-Yombi and J. Hązła, [“A Quantitative Version of More Capable Channel Comparison,”](https://arxiv.org/abs/2401.14214) arXiv:2401.14214 (2024).
8. C. Nair, [“Upper concave envelopes and auxiliary random variables,”](https://doi.org/10.1007/s12572-013-0081-7) *Int. J. Adv. Eng. Sci. Appl. Math.* **5**, 12–20 (2013).
9. C. Nair, [“Capacity regions of two new classes of two-receiver broadcast channels,”](https://doi.org/10.1109/TIT.2010.2054310) *IEEE Trans. Inf. Theory* **56**, 4207–4214 (2010). Y. Geng, C. Nair, S. Shamai (Shitz) and Z. V. Wang, [“On broadcast channels with binary inputs and symmetric outputs,”](https://doi.org/10.1109/TIT.2013.2279392) **59**, 6980–6989 (2013); [conference version](https://doi.org/10.1109/ISIT.2010.5513518), *ISIT*, 545–549 (2010); [preprint](https://arxiv.org/abs/1001.2062), Corollaries 1–2.
10. S. Arimoto, [“An algorithm for computing the capacity of arbitrary discrete memoryless channels,”](https://doi.org/10.1109/TIT.1972.1054753) *IEEE Trans. Inf. Theory* **18**, 14–20 (1972). R. Blahut, [“Computation of channel capacity and rate-distortion functions,”](https://doi.org/10.1109/TIT.1972.1054855) **18**, 460–473 (1972).
11. S. Beigi, [“On the Optimality of Time Division for Broadcast Channels,”](https://arxiv.org/abs/1605.08874) arXiv:1605.08874 (2016).
12. A. A. Gohari and V. Anantharam, [“Evaluation of Marton's inner bound for the general broadcast channel,”](https://doi.org/10.1109/TIT.2011.2169537) *IEEE Trans. Inf. Theory* **58**, 608–619 (2012). Y. Geng, V. Jog, C. Nair and Z. V. Wang, [“An information inequality and evaluation of Marton's inner bound for binary input broadcast channels,”](https://doi.org/10.1109/TIT.2013.2253511) **59**, 4095–4105 (2013). V. Anantharam, A. Gohari and C. Nair, [“On the evaluation of Marton's inner bound for two-receiver broadcast channels,”](https://doi.org/10.1109/TIT.2018.2880241) **65**, 1361–1371 (2019).
13. C. Nair and A. El Gamal, [“An outer bound to the capacity region of the broadcast channel,”](https://doi.org/10.1109/TIT.2006.887492) *IEEE Trans. Inf. Theory* **53**, 350–355 (2007). A. Gohari and C. Nair, [“Outer bounds for multiuser settings: The auxiliary receiver approach,”](https://doi.org/10.1109/TIT.2021.3128136) **68**, 701–736 (2022).
14. I. Sutskover, S. Shamai and J. Ziv, [“Extremes of information combining,”](https://doi.org/10.1109/TIT.2005.844077) *IEEE Trans. Inf. Theory* **51**, 1313–1325 (2005).
