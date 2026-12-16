# When one use suffices: two sharp binary broadcast cutoffs and the half-skew channel

**What can we achieve?** For two private messages, a sufficiently large
imbalance between the two single-user capacities makes the **whole**
one-use Marton region exact. A less extreme imbalance already makes
transmission to the stronger receiver alone optimal **for the sum**.
Neither test applies to the half-skew channel: its two single-user
capacities are equal. There we can bound the operational sum and certify
that several finite powers do not improve the coding bound.

**Model and units.** A memoryless broadcast channel has binary input,
two arbitrary finite output alphabets (zero entries allowed), independent
private demands, no feedback or assistance, and vanishing average error.
Only the two marginal channels matter. Write $`C_Y,C_Z`$ for their
capacities, $`C_-=\min(C_Y,C_Z)`$, $`C_+=\max(C_Y,C_Z)`$,
$`\mathcal C`$ for the private capacity region and $`C_\Sigma`$ for its
maximum sum. $`\mathcal M_n`$ and $`M_n`$ denote the private Marton region
and its maximum sum **per block of $`n`$ uses**, with the common cloud
included. The cloud is a coding variable, not a third demand. Rates in
the table are in bits per use after division by $`n`$; the two cutoffs are
dimensionless.

| Scope | Achievable value or certified conclusion | Limit of the conclusion |
|---|---|---|
| Every such channel with $`C_-\le\kappa C_+`$ | $`\mathcal M_n/n=\mathcal C=\mathcal O_{\rm UV}`$ for every $`n`$; $`C_\Sigma=C_+`$. Here $`0.54701551219137671<\kappa<0.54701551219137672`$. | Sharp for the **full private UV outer region versus one-use Marton**. Examples just above it separate an outer bound from an inner bound, not capacity from the code. |
| Every such channel with $`C_-\le c_{\ast} C_+`$ | $`M_n/n=C_\Sigma=C_+`$ for every $`n`$; $`0.57816359811670<c_{\ast}<0.57816359811671`$. | Sharp for **stronger-receiver unicast**: just above the cutoff a one-use clouded code can beat both axes. No full-region conclusion from this larger cutoff. |
| Half binary skew-symmetric broadcast channel (half-BSSC) | $`0.361642884421954615<M_1\le C_\Sigma<745122693/2032000000<0.366695`$. | The lower endpoint is the classical achievable Marton sum, not the known capacity. The strict upper bound is a converse, not a rate. |
| Half-BSSC, finite powers | $`\mathcal M_2=2\mathcal M_1`$; $`M_j=jM_1`$ for $`j=2,3,4`$. | Full **private region** at two uses; the three- and four-use assertions here are **sum only**. No unrestricted all-length conclusion. |
| Opposing exclusive clicks, strengths $`(a,b)\in[0,1]^2`$ | For two identical uses, $`M_2(\bar p)=2M_1(\bar p)`$ at every fixed aggregate average input mean, hence also without an input constraint. | Sum only. Equal strengths are the skew-symmetric line. The three-use extension on that line has a separate proof and data (Section 9). |
| Half-BSSC, private weights $`(1,t)`$ or $`(t,1)`$, $`0<t\le1/4`$ | The operational support equals one-use Marton, strictly between the stronger-weight unicast support and the simultaneous UV support. | All lengths, but **only these directions**. In particular this does not include $`(1,1)`$. |

Both exact thresholds include equality. For a short sufficient test one
may use $`0.547015512`$ and $`0.578163598`$, respectively, **rounding down**.
The second test must not be rounded up to $`0.5781636`$. A blind arm is
immediate, including the all-zero case without forming a ratio. The
half-BSSC interval has width below $`0.0050514`$. In particular the
classical code attains more than $`98.62246\%`$ of the operational sum;
the rounded midpoint $`0.36416856`$ estimates the sum to within
$`0.00252568`$ bit/use, but is **not** certified achievable.

The new results are the uniform sharp cutoffs, the improved operational
upper bound, the finite-power comparisons and the operational edge
interval. Their proofs combine
analytic reductions and computer-assisted inequalities; they are not
Lean 4 formalizations. The coding theorem, the UV outer bound, the
one-use reductions, and the half-BSSC lower endpoint are prior work.
The finite-power equalities concern superletter inner bounds, not
finite-error coding theorems at the indicated blocklengths.

## 1. The two regions being compared

Use nats in Sections 1-3. Put $`p=\Pr(X=1)`$,
$`y(p)=I_p(X;Y)`$, $`z(p)=I_p(X;Z)`$, $`d=y-z`$. Write $`i_R`$ for
$`I(X^n;R^n)`$ in the current law. Within a cloud cell let

```math
K_t=I(U;Y^n)+t\{I(V;Z^n)-I(U;V)\},\qquad 0\le t\le1 .
```

For the support in direction $`(1,t)`$ use the global supremum of

```math
\mathbb E_W K_t+(1-t)I(W;Y^n)
        +t\min\{I(W;Y^n),I(W;Z^n)\}.                         \tag{1}
```

The auxiliaries may be dependent, and the encoder stochastic. Indeed,
in the private polytope let $`A=I(W,U;Y^n)`$ and $`S`$ be the sum bound.
If $`S\ge A`$ the corner pays $`(1-t)A+tS`$; otherwise this expression
is at most $`nC_Y`$, already achievable. This explains why (1) is a
**global** support formula. At a price $`b\in[0,t]`$ replace the cloud
terms by $`(1-b)I(W;Y^n)+bI(W;Z^n)`$; minimizing over $`b`$ restores
the smaller bill. The two endpoint payoffs have convex downward hull
by appending a selector to $`W`$, so compact minimax applies. These are
the usual Marton reduction and concave-envelope conventions [1-6].
Products of whole clouded laws and superletter achievability give

```math
\mathcal M_1\subseteq\mathcal M_n/n\subseteq\mathcal C
                     \subseteq\mathcal O_{\rm UV}.             \tag{2}
```

At one use the classical binary inequality is
$`K_1\le\max(y,z)`$ at every prior [4,5]. If $`K_1\le y`$, replace
the cell by $`U=X`$ alone, using $`I(U;Y)\le y`$. Otherwise promote $`U`$
to the cloud and route $`X`$ to $`Z`$. The two new conditional payoffs
are $`I(U;Y)+tI(X;Z\mid U)`$ and $`(1-t)I(U;Y)+tz`$; both dominate
the old $`K_t`$ by the chain rule and $`K_1\le z`$. Thus the global
one-use support is

```math
H_1(t)=\max_{\mu,\ p=\int x\,d\mu}
 \{y(p)+\mu(tz-y)_+-t[d(p)-\mu d]_+\},                         \tag{3}
```

where $`\mu f=\int f\,d\mu`$. This is randomized time division with
an actual cloud, not ordinary time sharing of the two unicast points.
It does **not** assume $`K_t\le\max(y,tz)`$ at a fixed prior for an
arbitrary binary channel. That stronger statement fails in general
[6]. All maximizations over scalar splits use compact finite-dimensional
moment hulls.

In the private UV formulation [7] the two auxiliaries can equivalently
be specified by two posterior splits $`\mu,\nu`$ of the **same** $`p`$:

```math
\begin{aligned}
R_Y&\le y(p)-\mu y,& R_Z&\le z(p)-\nu z,\\
R_Y+R_Z&\le y(p)-\mu y+\mu z,&
R_Y+R_Z&\le z(p)-\nu z+\nu y .
\end{aligned}                                                   \tag{4}
```

Any two such splits can be coupled independently conditional on $`X`$.
We use both rows when proving strict separation; exceeding just one
directional relaxation would not suffice.

## 2. Sharp cutoff for matching the full UV region

### 2.1. The optimizing split and the exact constant

Orient $`C_Y\le\kappa C_Z`$, assuming both positive. For $`0<t\le1`$
combine the $`Y`$ individual bound and the sum bound using the same
split in (4), with weights $`1-t,t`$. This gives the forward upper

```math
F_t=\max_{\mu,\ p=\mu x}\{y(p)+\mu(tz-y)\}.
```

At fixed mean an upper chord suffices. A single atom is paid by $`Z`$
unicast. Otherwise write its knots $`a<p<r`$ and put

```math
W_i=\frac{i(p)-\mu i}{(p-a)(r-p)},\quad
D_i(x,v)=i(v)+(x-v)i'(v)-i(x),\quad J_i=-i''.
```

For information profiles $`D_i`$ is output-mixture KL. We will show
$`W_y\le W_z`$ at an optimizing chord. Then the split is at least as
readable by $`Z`$ as by $`Y`$, so a cloud carrying the $`Y`$ rate and a
private $`Z`$ child attain $`F_t`$. At $`t=1`$ its sum is at most $`z(p)`$.
This closes all opposite priorities too, by $`Z`$ unicast. The axes
and (2) finish the region statement.

Write

```math
\begin{gathered}
A=\exp(-1),\quad L(x)=-x\ln x,\quad R(x)=L(1-x),\\
F(x)=-\ln(1-x)/x-1,\quad q_0(r)=r-(1-r)/F(r),\quad p_0(r)=r e^{-q_0(r)},\\
D(r,q)=\frac{R(p)/p-R(r)/r}{q}
       =\int_0^1 F(r e^{-u q})\,du,\qquad p=r e^{-q},\\
\boxed{\displaystyle\kappa=\min_{.70\le r\le .76}D(r,q_0(r)).}     \tag{5}
\end{gathered}
```

Here $`F`$ without a subscript is a scalar function, not a support.
The interval in (5) is sufficient because the entire complementary
chord domain is covered below. We give the proof with a residual
used on **both** arms [A,B].

For output-column entries $`m_0,m_1`$, the contribution to $`J_i(u)`$ is
$`(m_1-m_0)^2/((1-u)m_0+um_1)`$; omit identically zero columns.
Thus $`uJ_i`$ increases weakly, $`(1-u)J_i`$ decreases weakly, and
$`u(1-u)J_i`$ is nonnegative concave. In particular each unicast
maximizer lies in $`[A,1-A]`$: the endpoint divergences agree at a maximizer,
whereas below $`A`$,
$`D_i(0,p)\le p^2J_i(p)<pJ_i(p)(-\ln p-1+p)\le D_i(1,p)`$.
Reflect for the other side.

The same central restriction holds for the forward optimizer. Variation
toward a new atom $`x`$ gives $`D_y(x,p)+tz(x)\le F_t`$, with equality
at both contacts. An interior contact $`v`$ satisfies
$`tz'(v)=y'(v)-y'(p)`$, so $`s=\arg\max z`$ lies in $`(a,r)`$. If $`p<A`$
and $`a=0`$, $`F_t=D_y(0,p)\le p^2J_y(p)`$. For $`a>0`$ put
$`h=-1-\ln a>0`$. Since $`D_z(0,u)/u`$ is increasing, integration of
$`-(z(u)/u)'=D_z(0,u)/u^2`$ yields $`z(a)\ge-\ln(a)D_z(0,a)`$.
Use the tangent at $`a`$ to obtain

```math
F_t\le\int_a^p(u+a/h)J_y(u)\,du
 \le pJ_y(p)[p-a+(a/h)\ln(p/a)]\le p^2J_y(p).
```

Insertion at 1 contradicts either bound. Reflect at 1.

Put $`K_x(u)=\min(x,u)-xu`$. Then $`i(x)=\int K_xJ_i`$ and
$`W_i=\int TJ_i`$, where $`T`$ is zero off $`[a,r]`$, equals
$`(u-a)/[(p-a)(r-a)]`$ on $`[a,p]`$ and
$`(r-u)/[(r-p)(r-a)]`$ on $`[p,r]`$. Twice $`T`$ is the density of a
uniform simplex combination of $`a,p,r`$ (slice the barycentric
triangle). Consequently $`\ell=W_L`$ decreases and $`d_R=W_R`$ increases
in each knot. Reflect the inputs so $`\ell\ge d_R`$; then $`\ell\ge1`$
since $`1/u+1/(1-u)\ge4`$. Set
$`w=\ln(r/p)/(r-p)=W_L(0,p,r)`$, with diagonal values by continuity.

### 2.2. Two sufficient inequalities on a closed box of knots

For $`r<1`$, equality of the contact values and tangency at $`r`$ give

```math
D_y(a,r)=tD_z(a,r),\quad
E_y:=\int_p^r J_y-cD_y(a,r)=tG_z,\quad
G_i=-i'(r)-cD_i(a,r).                                         \tag{6}
```

The ordinary choice is $`c=\min(\ln(r/p)/D_L(a,r),1/(r-a))`$.
Then $`E_y\ge0`$: on $`[a,r]`$ the weight
$`{\bf1}_{u>p}-c(u-a)`$ has nonnegative integral against $`1/u`$
and can switch only from negative to positive. Multiply by increasing
$`uJ_y`$. For the near-contact test put $`q=\ln(r/p)`$, $`c_0=q/r`$ and
$`c=\min(c_0D_R(0,r)/D_R(a,r),1/(r-a))`$. In this case, columnwise,

```math
E_i\ge \int_p^r J_i-c_0D_i(0,r)\ge0.                          \tag{7}
```

Indeed under weight $`u/(1-u)`$ on $`(0,r)`$, the functions
$`(u-a)_+/u`$ and $`(1-u)J_i(u)`$ have opposite monotonicity, so
$`D_i(a,r)/D_i(0,r)\le D_R(a,r)/D_R(0,r)`$. Apply the preceding sign
argument at $`a=0`$, using $`q\le1`$.

**Weak arm.** Seek $`W_y\le M C_Y+\lambda E_y`$. Always available
is $`M=4\ell,\lambda=0`$. Normalize a nonconstant column curvature
at $`1/2`$ to $`1/(1+\theta(2u-1))`$, $`|\theta|\le1`$.
Convex interpolation between $`\theta=0`$ and its same-sign endpoint
bounds its $`T`$ integral by $`\ell/2`$; Jensen bounds its $`K_{1/2}`$
integral below by $`1/8`$. Alternatively, for a **common** $`0<x<1`$ put
$`g_x=(1-2x)_+/3`$. One may take

```math
M=\max\left\{\frac{w}{L(x)},
 \frac{\max(1,d_R+g_x\max(1,d_R))}{x(1-x)}\right\},
\qquad \lambda\ge0,\quad
\lambda c_0\ge (1-x)w/L(x)-1/(pr).                             \tag{8}
```

For increasing curvature ($`\theta=-v`$), interpolation bounds the top
by $`(1+v(d_R-1))/2`$, and Jensen at the $`K_x`$ mean $`(1+x)/3`$
bounds the bottom below by $`x(1-x)/(2(1+vg_x))`$. For decreasing
curvature replace $`a`$ by 0, increasing $`W_i`$. The kernel

```math
T_{0,p,r}-(w/L(x))K_x-\lambda
    ({\bf1}_{p<u<r}-c_0u{\bf1}_{0<u<r})
```

integrates to zero against $`1/u`$, is nonnegative below $`p`$ by (8),
and is convex between $`p,r`$ with nonpositive limit at $`r`$; beyond
$`r`$ it is nonpositive. Its signs can therefore only go from plus to
minus. Multiply by increasing $`uJ_i$` and use (7) when `$\lambda>0`$.
Sum at the **same** anchor and use $`y(x)\le C_Y`$.

**Strong arm.** With $`0\le h\le1`$ it suffices that

```math
\lambda\le\kappa M h A,\quad
\ell\ge\kappa M A\exp(hf),\quad
d_R\ge\kappa M(hj+A\exp(-hj)),\qquad f\ge G_L,\quad j\ge G_R.   \tag{9}
```

Use $`h=\lambda=0`$ and omit all residuals if $`r=1`$.
For $`L,R`$, the last two right sides majorize
$`\kappa M[i(s)+hsG_i]`$ by maximizing the corresponding log functions.
For every column, the kernel for $`W_i-\kappa M[i(s)+hsG_i]`$ is
$`T-\kappa M(K_s+hsQ)`$, with
$`Q=u-c(u-a)_+`$ below $`r`$ and $`Q=-(1-u)`$ above. It is nonpositive
outside $`[a,r]`$ and at the inner one-sided endpoints, and convex on
each of $`[a,p],[p,r]`$. Its signs are thus minus, plus, minus, allowing
empty pieces. The secant of the concave $`u(1-u)J_i`$ through the sign
changes lies below inside and above outside, with nonnegative values
at 0 and 1. Replacing by this secant can only decrease the integral,
reducing it to a nonnegative combination of the two tested poles.
Use limits for boundary switches; a one-signed kernel is immediate.
Hence $`W_z\ge\kappa M(C_Z+hsG_z)$`. By (6), `$s\ge A`$, $`t\le1`$,
and $`C_Y\le\kappa C_Z`$ this pays the weak arm.

For the ordinary test let $`[a,r]_L`$ be the secant slope of $`L`$ and set

```math
f=\max(0,1+\ln p,-[a,r]_L),\qquad
j=\max\{[1-r,1-a]_L,\ j_0\},\quad
j_0=-1-\ln(1-r)-q F(r).
```

The secants correspond to the cap $`1/(r-a)`$; for the other branch
use $`D_R(a,r)/D_L(a,r)\ge D_R(0,r)/r`$ by averaging $`u/(1-u)`$
with weights $`(u-a)_+/u`$. For the near-contact choice of $`c`$,
the same $`j`$ works directly and $`f=1+\ln r`$ suffices.

### 2.3. Paying the zero-margin curve exactly

On $`[.695,.78]`$, $`q_0 F=-1-\ln(1-r)`$. With dots denoting
derivatives in $`\ln r`$ and $`P=r/(1-r)`$,
$`\dot F=P-F`$, $`\ddot F=P^2+F`$. Differentiating the identity twice
and enclosing on 850 rational intervals gives $`F>\kappa`$ (indeed
above the displayed upper endpoint), $`0<q_0<1`$, $`\dot q_0>1`$ and
$`\ddot q_0<0`$. The function $`D_0(r)=D(r,q_0(r))`$ is strictly
convex in $`\ln r`$ by the positive series $`F(x)=\sum_{n\ge1}x^n/(n+1)`$.
The derivative satisfies

```math
q_0\dot D_0=F(r)-F(p_0)-\dot q_0(D_0-F(p_0)).
```

Its signs at $`.70,.76`$ are minus, plus. A supporting line at the
rational $`.729721081012477611172`$, evaluated out to both endpoints,
and the value there give the strict bracket in the table. This
isolates the minimum without treating that decimal as an exact root.

For the difficult boxes require $`.70\le r\le.76`$, $`|j_0|\le.08`$
and $`[1-r,1-a]_L\le j_0`$. Use $`x=A`$, $`M=w/A`$,
$`\lambda=\kappa wh`$, and $`h=.45`$ for $`j_0\ge0`$, $`.82`$ otherwise.
Test that the second entry in (8) is at most $`w/A`$, that
$`h\kappa c_0\ge\exp(1)-1-1/(prw)`$, and that
$`\ell\ge\kappa w\exp(h(1+\ln r))`$. The remaining part of (9)
cannot be proved by rounding $`\kappa`$ up at a contact. Instead,
$`j_0=F(r)(q_0-q)`$, and convexity of $`D`$ in $`q`$ gives

```math
\frac{d_R}{w}\ge D(r,q)\ge D_0+m j_0\ge\kappa+m j_0,\qquad
m=\frac{D_0-F(p_0)}{q_0 F(r)} .
```

On this interval $`.44<m<.68`$. The respective inequalities
$`\kappa[(\exp(1)-1)h+.08h^2]<.44`$ and
$`\kappa[(\exp(1)-1)h-.08h^2]>.68`$ prove
$`\kappa+m j_0\ge\kappa(\exp(1)h j_0+\exp(-h j_0))`$ by
$`\exp(v)\le1+v+v^2`$ for $`|v|\le1`$. This includes **zero** residual.

The finite cover starts at $`0\le a\le p\le r\le1`$,
$`.36787\le p\le.63213`$. Intersect with the order constraints,
discard only the reflected orientation $`\ell_{\rm hi}<(d_R)_{\rm lo}`$,
and try (8)-(9) with $`\lambda=0`$ before the signed test.
$`w`$ decreases and $`prw`$ increases in both arguments by integrating
the reciprocal of the linear interpolation. Secants of $`L`$ decrease
in both arguments; $`j_0`$ increases in both since
$`\partial_r j_0=F'(r)(1-q)\ge0`$ on the relevant domain. Enclose
using outer endpoints, bisect a longest side if no test succeeds.
Only the ordinary test rounds $`\kappa`$ up throughout. The verifier's
finite lists of anchors and multipliers are sufficient choices, not
discretizations of possible optimizers.

### 2.4. Why no larger uniform full-UV cutoff works

Take a minimizer $`r`$ in (5), $`p=p_0(r)`$ and limiting profiles
$`y=\rho L,\ z=R`$ with $`\rho>\kappa`$ sufficiently close. Set
$`t=\rho/F(r)<1`$. The derivative of $`(tz-y)(x)/x`$ has the sign of
$`\rho-tF(x)`$, so the maximum is positive and unique at $`r`$.
The line from zero with this slope supports even $`(tz-y)_+`$,
touching only at $`0,r`$. Adding it to $`y`$ gives a strictly concave
function stationary at $`p`$. The unique maximizing split $`\mu`$ has
these contacts and mean $`p`$. Its excess of $`Y`$ over $`Z`$ cloud
information equals $`p\ln(r/p)(\rho-\kappa)>0`$. By (3) and
compactness the one-use support is **strictly** below the forward
upper.

The forward point $`(y(p)-\mu y,\mu z)`$ satisfies the other two UV
caps as well. At $`\rho=\kappa`$ its sum is $`z(p)`$. Take $`\nu`$ on
$`u,1`$ with mean $`p`$ for small fixed $`u>0`$. Then $`\nu z`$ tends to
zero while $`\mu z<z(p)`$, and $`\nu(\kappa L-R)>0`$ for small $`u`$.
Both reverse inequalities have strict reserve, hence persist just
above $`\kappa`$. Finally use actual binary output-one probabilities
$`(\delta^2,\rho\delta)`$ and $`(\delta,\delta^2)`$ in input order.
After division by $`\delta`$ the profiles converge uniformly to the
two limiting functions: the blank expansion costs $`O(\delta)`$ and
the false clicks cost at most $`2h(\delta^2)/\delta`$, with $`h`$ binary
entropy. Maxima and both cloud bills are continuous in uniform norm.
Rational $`\rho\downarrow\kappa`$ and sufficiently small rational
$`\delta>0`$ give positive rational examples approaching the cutoff
from above. The strict outer gap is **not an achievable gain**.

**Finite check on the distinction.** Use binary output-one rows
$`(0,a)`$ and $`(b,0)`$ with $`a=54702/10^{11}`$ and $`b=10^{-6}`$.
The capacity ratio lies in $`(.54701992,.54701993)`$, between the
two cutoffs. Put $`p=.49467366279969346631,\ r=.72968452465871506265`$.
Use $`\mu`$ supported on $`0,r`$ and $`\nu`$ with mass $`.1`$ at $`.1`$ and
the rest at $`0,1`$, both of mean $`p`$. The point
$`(y(p)-p y(r)/r,p z(r)/r)`$ passes **all four** inequalities (4).
At $`t=.69`$ it exceeds the one-use support by more than
$`6.9\cdot10^{-18}`$ nats. Here is a reproducible upper on the latter:
take price $`\beta=.00002`$ and let $`o+s x`$ be the tangent to
$`(1-\beta)y+\beta z`$ at $`.49467668709287797902`$. Maximize the two
functions $`o+s x+\beta d(x)`$ and $`o+s x+(t-\beta)z(x)-(1-\beta)y(x)`$.
For the first use $`y(x)\le ax(1-\ln x)`$: to the right of $`2^{-80}`$
the linear loss already pays this term, and to the left use its
value at $`2^{-80}`$. The second has second derivative
$`(1-\beta)a/[x(1-ax)]-(t-\beta)b/[(1-x)(1-b(1-x))]`$,
strictly decreasing, negative at $`1/2`$; the first derivative there
is positive. So check zero and a concave maximum on $`[1/2,1]`$.
For this and both unicast capacities a feasible value and its
tangent upper suffice; bisection merely chooses a trial point.

## 3. A larger sharp cutoff for sum capacity

Orient now with $`Y`$ stronger. Put $`B=1-A`$ and define for
$`-1\le s\le1`$

```math
\begin{aligned}
k_s(u)&=2/[1+(2u-1)s],&
i_s(v)&=\int_0^1 K_v(u)k_s(u)\,du,\\
D_s(x,p)&=\int_x^p(u-x)k_s(u)\,du,& C_s&=\max_v i_s(v),\\
K_*&=\max_s D_s(0,B)/C_s,& c_*&=1/K_* .                       \tag{10}
\end{aligned}
```

Use oriented integrals and continuous endpoint limits. Each column
contributes $`k_s`$ with weight $`(m_1-m_0)^2/(m_1+m_0)`$ and
$`s=(m_1-m_0)/(m_1+m_0)`$. For $`p=\arg\max y`$ the key bound [C] is

```math
\frac{D_z(x,p)}{C_Z}\le K_*\frac{D_y(x,p)}{C_Y}\quad(0\le x\le1).
                                                                    \tag{11}
```

Then for any reverse split $`\nu`$ of mean $`v`$,

```math
z(v)-\nu z+\nu y=C_Y+\nu[D_z(\cdot,p)-D_y(\cdot,p)]-D_z(v,p)
\le C_Y
```

when $`C_Z\le c_{\ast} C_Y`$. This is the reverse sum cut in (4);
unicast attains it. No assertion about the other private supports
is needed.

**Denominator.** Reflect to $`x\le p`$. Write $`P(u)=1/u`$,
$`Q(u)=1/(1-u)`$, $`a=-\ln(1-p)-p`$, $`b=-\ln p-(1-p)`$ and
$`\gamma=p(1-p-a)/(p(1-p)-ab)`$. The two-pole kernel
$`\gamma P/p+(1-\gamma)Q/a`$ has both endpoint divergences one, as
does $`J_y/C_Y`$. Indeed the pole endpoint pairs are $`(p,b)`$ and
$`(a,1-p)`$ and $`0\le\gamma\le1`$ for $`A\le p\le B`$. Multiplication
of the kernel difference by $`u(1-u)`$ gives a concave function.
Unless the difference vanishes, the zero integrals on the two sides
force signs minus, plus, minus, positive at $`p`$. On the left,
reweight $`u`$ by the increasing factor $`(1-x/u)_+`$. This proves

```math
D_y(x,p)/C_Y\ge H(x,p):=
 \gamma D_P(x,p)/p+(1-\gamma)D_Q(x,p)/a .                       \tag{12}
```

The ratios $`D_s/D_Q`$ and $`D_s/D_P`$ respectively decrease and
increase with $`x`$, by averaging monotone kernel ratios with weights
shifting right.

**A common prior for the endpoint.** We need the same $`v`$ for every
column in $`D_s(0,B)\le K_{\ast} i_s(v)`$. For trial $`K,v,b'`$ put
$`T(s)=K i_s(v)-D_s(0,b')`$. The weight in this integral is
$`K K_v(u)-u{\bf1}_{u\le b'}`$. At a maximizing column $`s_0`$ in (10)
take $`v=\arg\max i_{s_0}`$, $`K=K_{\ast}`$ and $`b'=B`$. This column is
interior: the ratios at $`1,-1,0`$ are $`\exp(1)-1,1,4B^2`$,
all below the certified lower bound. Uniqueness of $`v`$ and
stationarity give $`T(s_0)=T'(s_0)=0`$. The weight must change signs
twice, since the logarithmic derivative of $`k_{s_0}`$ is strictly
monotone; the only possibility is plus, minus, plus. With $`u' =2u-1`$,
interpolate the convex function $`(1+s_0u')^2/(1+su')`$ at those two
switches by $`\alpha(1+s_0u')+\beta u'`$. The residual has the signs
of the weight. Dividing by $`(1+s_0u')^2`$ and integrating gives
$`T(s)\ge\alpha T(s_0)-\beta T'(s_0)=0`$, also at endpoints by limits.

For a numerical upper take $`K=1.72961425322759`$,
$`v=.403359127810385526`$, $`s_0=.892460054197561755`$ and an upper
bound for $`B`$. The switch locations in $`u'`$ are below $`-.1`$ and
above $`1/4`$, respectively, so positivity at them gives
$`\alpha>0,\ |\beta|<10\alpha`$. The verifier establishes
$`T(s_0)>10|T'(s_0)|`$. For the lower take
$`s=.892460054197571556`$, a lower bound for $`B`$ and
$`C_s\le i_s(v)+|i_s'(v)|`$ by concavity in $`v`$. Thus
$`1.72961425322758<K_{\ast}<1.72961425322759`$, giving the stated reciprocal
bracket. This checks a global maximum, not just a stationary value.

**Exterior strip.** For $`x/p\le1/21`$,
$`(D_P/p)/(D_Q/a)\ge1-\ln(21)/20`$: writing $`v'=x/p`$, the numerator
is $`1-v'+v'\ln v'`$ and the denominator at most $`1-v'`$.
The power series gives $`a\le p^2,\ b\le(1-p)^2`$ by checking at $`B`$.
Hence $`\gamma\le(4\exp(2)/3)(B-p)\le10(B-p)`$, using
$`1+\ln(1-p)\le\exp(1)(B-p)`$.
Since $`10B\ln(21)<20`$, $`H\ge(p/B)D_Q/a`$.
Now $`D_s(0,p)/p`$ increases, since $`uk_s(u)`$ does. Consequently
$`D_s(x,p)\le D_s(0,B)H\le K_{\ast} i_s(v)H`$.

**Interior.** For $`j\le x/p\le k`$ put, with a common $`v=.41`$,

```math
U=\sup_s\frac{a D_s(jp,p)}{D_Q(jp,p)i_s(v)},\qquad
V=\sup_s\frac{p D_s(kp,p)}{D_P(kp,p)i_s(v)} .
```

At $`k=1`$ use $`p^2k_s(p)/i_s(v)`$. By monotonicity
$`D_s/(i_s(v)H)\le[\gamma/V+(1-\gamma)/U]^{-1}`$.
The verifier bounds this by $`1.72`$ on adjoining bands with endpoints
$`1/21,1/4,1/2,1`$. It covers $`[.3678,.6322]`$ by 48 intervals.
$`D_s(jp,p)`$ increases with $`p`$ since $`p^2k_s(pu)`$ does;
$`D_Q(jp,p)/a`$ increases by the rightward shift of the weights
$`u/(1-pu)`$, while $`D_P(kp,p)/p`$ is constant. Test both extreme
$`\gamma`$ values; the odds $`(1-\gamma)/\gamma`$ increase as
$`(a/p)(1+\ln p)/(1+\ln(1-p))`$ on the central interval.
In each of 24 $`s`$ intervals bound the convex numerator by a secant
and $`i_s(v)`$ below by a positive midpoint tangent in $`s`$. The
linear-fractional bound is maximized at an endpoint. Summing the
column bounds uses $`z(v)\le C_Z`$, **not** the sum of the column
capacities. This completes (11).

**Operational sharpness.** Let $`Y`$ report only on zero with small
probability $`\epsilon`$, and use rare $`Z`$ reports of probabilities
$`g(1-s_0),g(1+s_0)`$ with $`g`$ proportional to $`\epsilon`$.
The leading curvatures are proportional to $`Q,k_{s_0}`$; the
complementary columns contribute only quadratically. The scaled
profiles converge uniformly and the $`Y`$ center tends to $`B`$.
Choose the relative strength to put the limiting ratio strictly
between $`c_{\ast}`$ and any proposed larger cutoff, below 1. Then
$`D_z(0,p)>C_Y`$ for small $`\epsilon`$. Add an arbitrarily small
tagged exclusive $`Z`$ report on one if needed so $`z>y`$ near zero,
preserving the strict inequalities. A small cloud atom at zero,
compensated to mean $`p`$, gives $`Z`$ strictly more cloud information
than $`Y`$: the compensator divergences are quadratic. Route the
children to $`Y`$, then mix in a small same-mean split using a $`Z`$
child where $`z>y`$, filling with endpoints. In (3) the first payoff
increases strictly and the other retains reserve. Both axes are
beaten by **one-use** Marton coding. Strictness permits rational
perturbations. This proves sharpness by a limiting family, not by
a claim of strict failure at equality or a multiletter separation.

For a finite check, set $`\epsilon=2^{-20}`$ and take binary
output-one probabilities $`(\epsilon,0)`$ and
$`(.0473\epsilon,.8127\epsilon)`$. Here
$`.5806023<C_Z/C_Y<.5806024`$. Give mass $`.999`$ to a $`Y`$ child
at $`p=.63275`$ and $`.001`$ to a $`Z`$ child at $`r=.0003`$.
At $`v=.999p+.001r`$ the **smaller** of
$`y(v)-.001d(r)`$ and $`z(v)+.999d(p)`$ exceeds
$`C_Y+1.55\cdot10^{-13}`$ nats. Unlike the previous witness this
is a code. The family, not either finite check, proves sharpness.

## 4. Half-BSSC: one achievable number and a different converse

Use **bits** in Sections 4-5. In $`B_e`$, $`Y`$ clicks only on input 1
and $`Z`$ only on 0, with probability $`e`$ when active and a blank
otherwise. This is a click probability, not the miss probability.
At $`e=1/2`$ put

```math
y(p)=h_2(p/2)-p,\quad z(p)=y(1-p),\quad d=y-z,\quad
q=\tfrac12(1-\sqrt{7/15}),\quad C=d(q)/2,\quad m=y(1/2).
```

**Classical lower endpoint [2-6].** The derivative
$`d'=\tfrac12\log_2(1+2/[p(1-p)])-2`$ gives $`\max |d|=d(q)`$.
For any word law in a cell put

```math
J_n=K_1-(i_Y+i_Z)/2,\qquad L_n=nC-J_n .
```

Here $`K_1`$ means $`K_t`$ at weight $`t=1`$ on the current block.
The binary inequality gives $`J_1\le |d|/2`$. Averaging the two
common receipts instead of taking their minimum bounds the aggregate
part by $`nm`$ by output subadditivity and symmetry-concavity.
The equiprobable split $`q,1-q`$ with the first child sent privately to
$`Y`$ and the other to $`Z`$ ties the common receipts. Therefore

```math
M_1=m+C,\qquad .361642884421954615<M_1<.361642884421954616.
```

In particular $`L_n\ge0`$ on every cell suffices for $`M_n=nM_1`$,
with the lower bound attained by products of the complete one-use
laws. The single-use satellite theorem alone does not give this
inequality on words.

### 4.1. A conditional transport inequality

The following converse [D] uses auxiliary experiments in the spirit
of [9], but preserves a whole marginal law rather than
identifying two receivers' posteriors. For a word of length $`N`$ write
$`D_R^H=I(X^N;R^N\mid H)/N`$, omitting the superscript when unconditional,
$`j=I(U;V)/N`$, $`\bar p=N^{-1}\sum_i\Pr(X_i=1)`$.
Fresh auxiliary experiments are used only in the proof.

Let $`D`$ be a binary comparison read with probabilities $`r,b`$ of
output 1 in input order, $`0\le b<r<1`$. Denote its information curve
by $`u`$, put $`w_s=(1-s)r+sb`$, and let $`k`$ be binary KL in bits.
For a pivot experiment $`P`$ with curve $`i_P`$ suppose
$`u(p)-i_P(p)\le\eta+\epsilon p`$ everywhere. On a modified step also
require $`b<c<r`$ and $`k(b,c)\le\epsilon`$. Define

```math
\Psi(s)=s\,k(b,c)-
 \min_{\substack{(1-s)l+s v=w_s\\0\le l\le r,\ b\le v\le1}}
       [(1-s)k(l,r)+s k(v,c)] .                                \tag{13}
```

The old rows are feasible; $`\Psi\ge0`$ is concave by mixing
subprobability rows and using the convex perspective of KL.
It vanishes at both endpoints. Use $`\Psi=0`$ on unmodified steps.

Give the sites independent uniform priorities in $`[0,1]`$ and process
in **decreasing** order. The rule at priority $`t`$ is fixed in advance.
Let $`M`$ be the visibly tagged mixture of pivots, and let
$`R_t`$ denote the tagged choice of raw input with probability $`t`$ and
$`D`$ otherwise. At a uniform mark let $`s_t`$ be the forecast of its bit
given $`V`$, its index, and independent $`R_t`$ reads on the other sites.
Then

```math
\frac{I(V;D^N)}N-j-D_M^U+
\int_0^1\mathbb E\Psi_t(s_t)\,dt
\le\int_0^1(\eta_t+\epsilon_t\bar p)\,dt,\qquad
\frac{dD_{R_t}^V}{dt}=\mathbb E[h_2(s_t)-u(s_t)].              \tag{14}
```

To prove the first inequality, fix the order and generate $`O`$ one
coordinate at a time. At step $`i`$ use the rows $`l,v`$ in (13) for
$`s=\Pr(X_i=1\mid V,O_{<i},X_{>i})`$. The exact mean constraint
preserves the law of $`(V,O_{<i},X_{\ge i})`$ as that of
$`(V,D_{<i},X_{\ge i})`$ by induction. In particular $`(V,O^N)`$ has
the correct joint law. This does **not** preserve the posterior
given $`U`$. Generate the pivot coins independently given the word.
By the chain rule,

```math
I(V;D^N)-I(U;V)
= I(V,X^N;O^N\mid U)-I(U;V\mid O^N)-I(X^N;O^N\mid U,V).
```

Drop the last two costs and switch the pivot word to $`O^N`$ in
order. At $`H_i=(U,O_{<i},P_{>i})`$ let $`p=\Pr(X_i=1\mid H_i)`$.
The removed information is $`i_{P_i}(p)`$ by freshness, and the
new one is bounded by the expected row KL to $`a=\max(w_p,c)`$.
For the old rows the resulting cost is at most
$`i_{P_i}(p)+\eta+\epsilon p`$: below clipping use the assumed
inequality, and on the clipped interval compare an affine function
with a concave one at its endpoints, including $`k(b,c)`$ at 1.
Pointwise,

```math
k(l,a)-k(r,a)\le k(l,r),\qquad
k(v,a)-k(b,a)\le k(v,c)-k(b,c).
```

These follow by subtracting log odds, since $`c\le a\le r`$,
$`l\le r`$ and $`v\ge b`$. Now average the changes using the **other**
history $`(V,O_{<i},X_{>i})`$, which gives exactly the negative
refund in (13). On unchanged steps use the original mixture.
Averaging priorities makes the pivot information $`ND_M^U`$.
The raw fraction among exterior sites at priority $`t`$ is $`t`$,
giving the first part of (14). Differentiating the finite selector
polynomial one site at a time gives the second part.

### 4.2. Eight scalar concave-majorant bounds

Concatenate a cell with an independent complemented copy exchanging
the labels, making $`N=2n`$. Then $`\bar p=1/2`$ but the individual means
need not be fair. For reflection $`\bar R`$ we have
$`D_R=D_{\bar R}`$ and $`D_R^V=D_{\bar R}^U`$. With
$`S=K_1/N=2(D_Y-D_Y^U)-j`$, the quantity $`L=S-D_Y`$ equals the
original cell's $`J_n/n`$. Use a read $`G`$, a garbling $`F`$ of $`G`$,
$`D=\bar F`$, and two pivots. A pair $`x:w`$ denotes the column
$`(2w(1-x),2wx)`$; all decimals below are rational.

```text
F   .29:2/3          .92:1/3
G   0:26/909         .303:580/909    .92:1/3
P0  0:.09088456      .32:.00013957   .33:.54972958  .88:.11846219  .89:.24078410
P1  .29:.07798769    .30:.61915345   .96:.21355593  .97:.08930293
```

Merge the first two columns of $`G`$ to get $`F`$. Take
$`r=46/75,\ b=4/75,\ c=384/3125`$, $`\eta=.0000005`$,
$`(\epsilon_0,\epsilon_1)=(.001214,.040001)`$.
Use $`P_1`$ with clipping through $`T=.30`$, then unmodified $`P_0`$ at
priorities above $`T`$; $`M`$ has tagged weights $`.7,.3`$ in order
$`P_0,P_1`$. Set $`(t_0,t_1,t_2,t_3)=(0,.15,.225,.30)`$ and
$`(\alpha_1,\alpha_2,\alpha_3,\alpha_4)=(.016,.0125,.009,0)`$,
$`\alpha=\alpha_1`$. Define

```math
B_{\rm end}=I(V;D^N)/N-j-D_M^U,\qquad
Z_0=D_Y-D_Y^U-j-D_F^U\le D_Y^V-D_D^V .
```

The inequality follows from $`I(X^N;Y^N\mid V)\ge I(U;Y^N)-I(U;V)`$.
Expanding the definitions gives

```math
\begin{aligned}
(1+\alpha)L={}&D_Y-D_F+(2+\alpha)(D_G^U-D_Y^U)\\
 &+(1+\alpha)(D_F^U-D_M^U)+(2+\alpha)(D_M^U-D_G^U)
     +B_{\rm end}+\alpha Z_0 .                                  \tag{15}
\end{aligned}
```

Write $`\widehat f`$ for least concave majorant, $`[f]=\widehat f(1/2)`$,
and $`f,g,m_P`$ for the profiles of $`F,G,M`$. Define

```math
\begin{aligned}
C_i&=[y-(1-t_i)u-t_i h_2], & B_i&=[\alpha_i(h_2-u)-\Psi],\\
P&=[y-f+\widehat{(2+\alpha)(g-y)}],&
Q&=[(1+\alpha)(f-m_P)+\widehat{(2+\alpha)(m_P-g)}].
\end{aligned}
```

Integrate (14) on each active interval: its refund is at least
$`\alpha_i(D_{R_{t_i}}^V-D_{R_{t_{i-1}}}^V)-(t_i-t_{i-1})B_i`$.
One-coordinate replacement gives $`D_Y^V-D_{R_{t_i}}^V\le C_i`$
by the mean at a uniform mark. Summing by parts, using $`R_0=D`$,
therefore gives

```math
B_{\rm end}+\alpha Z_0\le
\eta+\tfrac12[(1-T)\epsilon_0+T\epsilon_1]+
\sum_{i=1}^3[(\alpha_i-\alpha_{i+1})C_i+(t_i-t_{i-1})B_i].       \tag{16}
```

The first two differences in (15) cost at most $`P`$. Switch one
site at a time, using common $`Y`$ past, $`F`$ future for the first
difference and $`G`$ future plus $`U`$ for the second. The first
forecast is the conditional mean of the second by garbling.
Conditional Jensen and then Jensen at the marked mean give $`P`$.
For the next two differences use common $`M`$ past, $`F,G`$ futures
respectively, and $`U`$ on both, obtaining $`Q`$. These are fresh
experiments, not the modified word $`O`$.

In units $`10^{-9}`$ the certified upper bounds are

| $`m`$ (strict) | $`P`$ | $`Q`$ | $`C_1`$ | $`C_2`$ | $`C_3`$ | $`B_1`$ | $`B_2`$ | $`B_3`$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 311278125 | 48333500 | 1189600 | 20112000 | 8421000 | 2184000 | 1215000 | 543000 | 155000 |

For reproducibility the common knot mesh is $`j^2/(2m_0^2)`$ and its
reflection for $`0\le j\le m_0=3200`$. A positive information term on
a panel is bounded by the affine row KL to the midpoint output
mixture. Its endpoint surplus is bounded by the raw-bit KL to the
midpoint by data processing. A negative term uses the information
secant. Keep the larger incident upper value at each knot. For (13)
use a feasible rational shift $`(l,v)=(r-s\delta,b+(1-s)\delta)`$,
checking the signs and mean exactly, and lower-bound the concave
refund by its chord. The shift search need not be optimal. Upper
polygonal hulls at the common knots pay the inner majorants, then
the outer ones. The same panels check both pivot inequalities
and the clipped endpoint. Thus the bounds cover real priors,
including the two singular ends.

Average over the original cloud and use the smaller common
information at most its mean. The aggregate term is at most $`m`$
per use. Equations (15)-(16) give the native cap plus
$`(P+Q+\mathrm{RHS}(16))/(1+\alpha)`$ with the displayed caps,
exactly $`745122693/2032000000`$. Strictness follows from the native
cap. For a code use the independent message labels and a constant
cloud; Fano's inequality gives the **operational** bound. No
convergence rate for a regularized inner bound was assumed.

## 5. Half-BSSC: why four uses do not improve the sum

### 5.1. A conditional comparison retaining all children

The following finite proof [E] covers every prior, not only
exchangeable priors or laws uniform on a support. At a cell on $`s`$
sites choose a mark $`i`$ and a fresh experiment $`A`$ on its bit
**before** seeing either exterior or the experiment outcome.
For $`R=Y,Z`$ write $`g_R=i_A-i_R`$ for the scalar profile difference,
$`p_R=\Pr(X_i=1\mid R_{-i})`$, $`p_R^{\ast}=\Pr(X_i=1\mid R_{-i},U_R)`$
where $`U_Y=U,U_Z=V`$. Replacing both marked reads by $`A`$, expanding
that common read first and restoring each original arm gives

```math
-L_s=-\mathbb E_A L_{s-1}-I(X_i;A\mid U,V)
 +\sum_R\mathbb E[g_R(p_R^*)-g_R(p_R)/2-c_R].                   \tag{17}
```

Indeed the common read contributes $`I(U,V;A)-I(X_i;A)`$ after
the conditional cell is removed. The restoration differences are
evaluated with each arm's own exterior. Charge $`C/2`$ per arm, or
$`C`$ on the other arm and zero on the identical one for a native
experiment. Jensen bounds each fine term by $`\widehat g_R(p_R)`$.
Crucially, the child is the **whole joint law conditional on the
chosen outcome**, including blanks. No label independence is used.

Take scale $`B=10^8`$ and smaller charge $`C_0=5036475/B`$;
$`C-C_0>10^{-10}`$. The terminal bound is
$`-L_1\le |d|/2-C\le0`$. For the native $`Y`$ experiment with
$`Z`$ exterior, $`\widehat d-d/2-C\le0`$ through $`7/20`$,
and the reflected rule holds at the other end. In fact $`d`$ is
concave then convex and the tangent at $`1/5`$ passes through $`(1,0)`$.
The roof follows $`d`$ to this contact and the line thereafter.
On $`[1/5,7/20]`$ check the endpoints of a convex function, even
with the smaller charge. Numerical upper tariffs on the $`j/200`$
mesh are certified on **all** 8,000 fine panels by midpoint KL
and secants as in Section 4, majorizing the upper difference
before subtracting half the lower. The full experiment, not a
separately chosen output column, is priced.

### 5.2. How the exact finite proof covers the simplex

The supplied compressed instructions contain 11 channels with rows
in hundredths, tariff polygons and 20 signed continuation bounds.
For $`s=2,3`$ first prove a nonnegative piecewise affine lower bound
on $`B L_s`$ in $`200\min(p,1-p)`$ at **any one** marginal. Test each
segment as an affine word vector, rounding its extrapolated endpoint
values upwards. For later use round the obtained lower bounds down.
This gives a uniform stop at zero too. The subsequent signed bounds
are of the form

```math
B L_s\ge\mathbb E f_{d_H(X,u)},\qquad
200\,\mathbb E d_H(X,u)\le sk\quad\text{when }k>0 .
```

They are proved in order, never assuming the current bound. Only
positive targets need work. Permute coordinates and complement
**all** bits and the center together while exchanging receivers;
there is no individual bit-flip symmetry. At $`s=4`$ the target is
zero. Normalize by

```math
\mathbb E(2^{4-|X|}-2^{|X|})\ge0,\qquad
\mathbb E(2^{4-|X|}X_i)\le\mathbb E(2^{4-|X|}X_{i+1}),\quad 0\le i<3 .
```

Reflection chooses the sign, permutation sorts. This keeps all
sixteen masses free subject to the stated normalizations.

Each tariff is used only on its proved posterior interval.
For event mass $`w`$ and marked one-mass $`v`$, a line of slope token
$`a`$ on knots $`l,\ldots,h`$ costs
$`w\max_{l\le j\le h}(U_j-ja)+200av`$ in the tariff scale.
It dominates the entire interpolant; dead events cost zero.
Likelihoods are multiplied exactly and cleared by $`100^{n-1}`$.
Analogous rows use the mean mismatch fraction for a distance test.
The reader constructs vectors indexed by physical words:

- A policy adds the target to the upper bound on $`-B L_s`$ from
  (17), checking every exterior and every child. Four sites allow
  just one comparison before a proved stop.
- A guard deduces a posterior cut from a positive integer combination
  of prior rows dominated componentwise by a positive multiple of
  the cut. A branch covers opposite closed cuts with separate
  environments. Earlier sibling rows cannot be reused.
- A terminal record requires a nonempty positive combination of
  available rows componentwise at most zero.

For a generic prior all proper domain and chosen branch rows are
strict. If every policy failed, their rows would be strictly positive
in expectation, as would every deduced guard. The terminal combination
contradicts this. For a boundary prior approximate within the segment
or distance cap, retaining a positive signed target when needed.
Along a subsequence use the same normalization, finite path and
paying policy. Bands and payments are closed, so this policy works
on the actual boundary law. The reader reconstructs the following
census from the inequalities, not from recorded success flags:

| Power | Terminal combinations | Policies | Implied guards |
|---:|---:|---:|---:|
| 2 | 78 | 523 | 1,130 |
| 3 | 3,200 | 39,888 | 125,888 |
| 4 | 1,861 | 45,859 | 127,222 |

Thus $`L_s\ge0`$ through four uses, proving the sum equalities by
Section 4. This proof provides no induction step beyond the paid
continuations.

### 5.3. Equality and a neighborhood of the sum direction

Here is additional information from the same finite proof [E]. In
every nonempty cell with $`s\le4`$ some bit, oriented so that its
owner is $`Y`$ and its rare value is 1, satisfies

```math
L_s\ge\epsilon\,\mathbb E(p^*-q)^2,\qquad
 p^*=\Pr(X_i=1\mid V,Z_{-i}),\qquad \epsilon=10^{-10}.             \tag{18}
```

Use the **first action** of a paying policy. A numerical first
comparison has reserve $`C-C_0`$ after summing its two charges,
or the corresponding fraction on each event of a native comparison.
For an analytic native charge use the strict wing bound starting at
$`1/5`$. Below $`1/5`$ put $`D=2C`$. Conditional on $`Z_{-i}`$, Jensen
gives $`\mathbb E d(p^{\ast})\le d(p_Z)`$, so the saving is at least
$`(D-\mathbb E d(p^{\ast}))/2`$. Through $`1/5`$, $`-d''>1`$; beyond it,
$`D-d`$ stays at least $`(1/5-q)^2/2`$. These margins pay (18).
At one site orient the prior to the left: $`K_1-z\le\mathbb E_V d(p_V)`$
by the chain rule, and $`L_1\ge(D-d(p))/2`$ gives the same conclusion.

Delete the marked bit **without conditioning** the remaining word
or forgetting its labels. For $`T_R=I(R_i;R_{-i})`$ the chain rule gives

```math
L_{s-1}+I(X_i;Y_i\mid U,Y_{-i})
 =L_s+(d(p)-D)/2+I(V;Z_i\mid Z_{-i})-(T_Y-T_Z)/2
 \le A L_s,\qquad A=1+12/\epsilon .
```

Indeed the positive information terms are bounded by
$`I(X_i;V,Z_{-i})\le\mathbb E D_2(p^{\ast}\Vert q)\le12\mathbb E(p^{\ast}-q)^2`$
by the chi-square bound. Undoing the opposite exterior reads costs
at most $`3^{s-1}`$ in total variation, by the column one-norm of
the inverse stochastic map. Iterate on the marginals. For some
product $`P_o`$ of oriented $`q,1-q`$ contacts,

```math
\|P_X-P_o\|_{\rm TV}\le40 A^{(s-1)/2}\sqrt{L_s/\epsilon}.
```

At equality the labels are independent within that cell since the
empty-word loss is $`I(U;V)`$. Each bit is determined by its owner:
the zero conditional information above and the common all-blank
exterior suffice. Equality of the aggregate bound requires fair
independent inputs, by strict concavity, output independence and
invertibility. Inverting the tensor product of the two contact
distributions forces **uniform** cloud mass on the $`2^s`$ orientations
after equivalent letters are merged.

This also gives a small open-family statement. For up to four
independent sites let both unary information profiles differ in
sup norm from the corresponding half profiles by at most
$`r=10^{-180}`$ bits. Take $`1-r\le t\le1`$. With free means, or
separately prescribed means within $`r`$ of $`1/2`$, the exact support is

```math
\min_{0\le b\le t}\sum_i\max_{\pi_i}
 \{S_i(\bar p_i)+\mathbb E_{\pi_i}g_{i,R}(p)\},\quad
 S_i=(1-b)y_i+bz_i,\quad
 g_{i,Y}=b(y_i-z_i),\quad g_{i,Z}=(t-b)z_i-(1-b)y_i .              \tag{19}
```

Here $`\pi_i`$ mixes biases and owners $`R`$, with $`\bar p_i=\mathbb E p`$.
There is **one** minimization after summing. In particular identical
free sites give $`sH_1(t)`$, not a claim about the entire boundary
when $`s=3,4`$.

To see why the prices localize, express each summand as a minimum
over $`\sigma_i`$ of
$`\max_{\bar p_i}(S_i(\bar p_i)-\sigma_i\bar p_i) +\max_{p,R}(g_{i,R}(p)+\sigma_i p)`$ by supporting lines.
One can take $`|\sigma_i|\le3`$ by testing both endpoints against
the zero-price value. With $`l=b-1/2`$, testing the two center
contacts gives a lower bound
$`m+C+|Dl-(1/2-q)\sigma_i|-20r`$.
Also test $`q+l/100,1-q+l/100`$ with first mass
$`1/2+l/[100(1-2q)]`$. Their mean is fair. The gain is
$`2Dl^2/[100(1-2q)]`$ before a loss at most $`5(l/100)^2`$
by curvature. This gives $`m+C+l^2/1000-20r`$.
The central trial $`b=1/2,\sigma_i=0`$ costs at most
$`s(m+C+4r)`$. Hence $`l^2\le96000r`$ and
$`|Dl-(1/2-q)\sigma_i|\le96r`$. Both $`|l|`$ and $`|\sigma_i|/t`$
are below $`\delta=10^{-80}`$.

It remains to bound each cell's
$`(K_t-(1-b)i_Y-bi_Z+\sum_i\sigma_i p_i)/t`$
by the sum of the second maxima divided by $`t`$. Before the affine
terms this is $`K_1-(1-v)i_Y-vi_Z-\theta I(X;Y^s\mid U)`$, with
$`v=b/t,\ \theta=(1-t)/t`$. Switching sites one at a time costs
at most $`\delta`$ per site for input information and $`2\delta`$ for
label information, by conditioning on the unchanged exterior.
The change from the centered score including input prices is
at most $`11s\delta`$, and each benchmark changes by at most
$`8\delta`$. A violation would give $`L_s<100\delta`$ at the center
with the **same law**. The variation bound then puts every oriented
raw conditional bias within $`10^{-7}`$ of $`q`$: the conditioning
mass at the product is at least $`.15^3`$. Exterior experiments
only average these conditionals.

At an oriented site with owner $`D'`$ and other port $`E'`$, put
$`d_i=i_{D'}-i_{E'}`$ in that orientation and
$`h=d_i-\theta{\bf1}_{E'=Y} i_{E'}`$. Every tangent to $`h`$ in that
small interval majorizes it globally. Indeed $`1<-d''<10`$ on
$`[.12,.20]`$ and $`q\in(.15,.16)`$. A binary-input information
profile has third derivative bounded by 1500 on $`[.1,.9]`$ by
the column formula. For $`h-d`$ use sup error $`4\delta`$ and
third derivative bound 7500. Centered differences at step
$`10^{-8}`$ give second and first derivative errors below $`1/2`$
and $`10^{-7}`$. Outside $`[.12,.20]`$ the center loses at least
$`.03^2/2`$, more than the displaced tangent error.

Use the owner's actual read in (17), with the changed coefficients.
For the opposite exterior forecasts $`Q,Q'`$ before and after adding
its label, the increment is at most
$`\mathbb E[h(Q')-(1-v_D)d_i(Q)]`$ where $`v_D=v`$ for owner $`Y`$
and $`1-v`$ otherwise. Indeed the conditional heavy information
decreases by
$`I(D'_i;Y_{-i}\mid U)+I(X_i;Y_i\mid U,Y_{-i})`$; retain the second
cost when $`E'=Y`$. The global tangent replaces $`h(Q')`$ by $`h(Q)`$
in expectation, giving the owner's $`g_{i,R}/t`$. Restore the affine
term and induct on the conditional child, ending at $`-I(U;V)`$.
Aggregate subadditivity gives the upper in (19); compact minimax
and independent whole routed clouds attain it, since an interior
common price ties the two total bills.

## 6. Half-BSSC: the whole two-use private region

Return to nats. Write $`y(p)=h(p/2)-p\ln2`$, $`z(p)=y(1-p)`$,
$`d=y-z`$, $`g=tz-y`$, $`G=\max g`$. Let $`H_n(t)`$ be the unnormalized
support (1). It suffices to consider $`0<t\le1`$ by reflection,
with the axes given by unicast. Here, **only for this half channel**,
we use the fixed-prior weighted inequality $`K_t\le\max(y,tz)`$
of [6, Section II-A and Appendix A], with its weight $`1/t`$.
The proof below [F] compares against the curved boundary, not the
unicast triangle.

### 6.1. The same price and two conditional comparisons

At an interior minimizing price $`0<b<t`$, let $`p_0`$ be the maximizing
aggregate mean. The aggregate profile $`s=(1-b)y+bz`$ is strictly
concave; the inner branches are $`bd,bd+g`$. A common affine
majorant of slope $`-s'(p_0)`$ touches them at $`a,c`$, respectively,
when both are used. The first branch is concave then convex
and the second convex then concave, since
$`y''=-1/[p(2-p)]`$, $`z''=-1/(1-p^2)`$. Both endpoints are excluded
by the infinite inward derivatives of the appropriate branch.
Thus there is at most one contact of each kind. Put
$`T_a(p)=d(a)+(p-a)d'(a)`$ and $`S_a=T_a-d`$. Then

```math
S_a\ge0,\quad g\le b S_a,\qquad
 K_t-i_Y\ \le\ b\{\mathbb E S_a(p_{1|Z_2})
                         +\mathbb E S_a(p_{2|Y_1})\}.              \tag{20}
```

The first two inequalities follow from the common majorant; the
last is the **test to prove**. Here $`p_{i|H}=\Pr(X_i=1\mid H)`$.
The two conditional means of $`d`$ sum to $`i_Y-i_Z`$ by inserting
the hybrid $`(Y_1,Z_2)`$. Consequently the right side is unchanged
by exchanging sites. Averaging the test over the cloud and applying
output subadditivity gives $`H_2(t)\le2H_1(t)`$ at this price.
The opposite inequality uses independent whole clouds.

For arbitrary labels, expanding the two outputs in opposite orders
gives

```math
\begin{aligned}
 K_t-i_Y={}&\mathbb E_{Z_2}[K_{t,1|Z_2}-y(p_{1|Z_2})]
       +\mathbb E_{U,Y_1} g(p_{2|U,Y_1})\\
 &-(1-t)I(Y_1;Z_2\mid U)-t I(X_2;Z_2\mid U,V).
\end{aligned}                                                     \tag{21}
```

Use $`I(V;Z_2)-I(U;V)+I(U;V\mid Z_2)=I(V;Z_2\mid U)`$.
The first term costs at most $`\mathbb E g_+(p_{1|Z_2})`$ and
the second at most $`\mathbb E\widehat g(p_{2|Y_1})`$.
The roof $`\widehat g`$ is $`mp`$ up to its contact $`v>1/2`$, then $`g`$,
where $`m=\max_{p>0}g(p)/p`$. This follows from the one curvature
change and $`g>0`$ just below one. The entire interval $`p\ge1-a`$
satisfies $`\widehat g\le b S_a`$: $`S_a`$ decreases there up to
$`v`$ if $`v>1-a`$, and the majorant pays $`g`$ thereafter.

### 6.2. The singular end, without a mesh approaching zero weight

Here is a direct two-site proof for $`0<t\le1/12`$, independent of
the all-length edge argument in Section 8. Put $`\Delta=2^{-21}`$,
$`C_Y=y(2/5)=\ln(5/4)`$. For $`g(1-u)>0`$ one must have $`u<\Delta`$:
on $`[1/64,1/2]`$ use $`y(1-u)\ge 2y(1/2)u>.43u`$ and
$`y(u)\le u(1-\ln u)/2`$; below $`1/64`$ use $`y(1-u)\ge.67u`$
by the derivative. For $`u\ge1/2`$ use $`d(1-u)\ge0`$.
Thus $`G<\Delta`$ and $`|d(1-u)|<16\Delta`$ on the improving interval.
At a maximizer of $`g`$ send a $`Z`$ child there with mass $`1/4`$
and compensate to mean $`2/5`$ by a $`Y`$ child at $`1/5+u/3`$.
The cloud reserve at $`u=0`$ is $`3d(1/5)/4-d(2/5)>.0228`$;
the shift costs at most $`\Delta/4+2\Delta`$. This gives
$`H_1(t)\ge C_Y+G/4`$.

At price zero the optimum splits at $`0,v`$, with mean near
$`2/5`$ by $`y''\le-1`$ and $`G<\Delta`$. Every such split has
$`\mu d-d(p_0)<0`$. At price $`t`$ the second branch is
$`-(1-t)y`$, so the optimum uses the roof of $`td`$. Its value
exceeds $`C_Y`$, hence $`\mu d-d(p_0)>0`$. The one-sided derivatives
exclude both prices. At an interior saddle the actual cloud bills
tie. Both contacts must be present, and the $`Z`$ contact must have
mass at least $`1/4`$ by (3). Therefore
$`|p_0-2/5|<2^{-10}`$, $`c>1-\Delta`$, $`a<.202`$.

The tie equates $`(d(p)-d(c))/(c-p)`$ at $`a,p_0`$.
Replacing these ratios by $`d(p)/(1-p)`$ costs less than $`2^{-16}`$
each. The new ratio increases to $`1/5`$, then decreases. Its
values at $`1/32`$ and at both $`1/16,.202`$ are respectively below
and above the value at $`2/5`$ by more than $`.006`$, exceeding the
errors including displacement of the mean. Thus $`1/32<a<1/16`$.
At any improving point $`S_a\le S_a(1)+16\Delta`$;
$`S_a(1)\le S_{1/32}(1)<.732`$. It follows that $`b>G`$ and
$`m/b<S_a(1)+2^{-15}`$. Direct tangent comparisons give

```math
S_{1/32}(1/128)>(S_{1/32}(1)+2^{-15})/128,\qquad
 2S_a(1/2)-S_a(1)=T_a(0)>.015 .
```

Using $`\partial_a S_a(p)=(p-a)d''(a)`$ and concavity of $`S_a`$
on the right half up to the roof contact proves
$`\widehat g\le b S_a`$ on $`[0,1/128]\cup[1/2,1]`$.
If at one site both posteriors given the other $`Y`$ read lie
in these intervals, (21) proves the test.

For the remaining priors use this trimming bound. Given any guess
$`\hat X(U)`$ of the word and an experiment $`T`$ with common output
mass $`\eta`$ in every row, let $`\pi`$ be its actual output law.
Then

```math
I(V;T)-I(U;V)\le
 \mathbb E\,{\bf1}_{X\ne\hat X(U)}
       [1+\ln(1/\eta)+D(T_X\Vert\pi)].                           \tag{22}
```

Indeed for error event $`E`$ of probability $`e`$,
$`(1-\eta)(1-e)I(U;V\mid E=0)\le I(U;V)+e\ln(1/\eta)`$.
Integrate $`(1-\eta)f(s)\le f(t')+(t'-s)\ln(1/\eta)`$,
$`0\le s\le t'`$, $`f(v)=v\ln v-v+1`$, at the densities of the
correct and full label masses relative to $`P_U P_V`$.
It suffices by convexity to check $`s=0,t'`$. On correct guesses
reveal the common-symbol selector, and on errors use row KL
to $`\pi`$; the divergence of the correct output contributes at
most $`-(1-e)\ln(1-e)\le e`$. This proves (22) without a binary
entropy penalty. Also $`i_Y(P)\ge.43(1-\max_x P(x))`$:
on a fixed-mode simplex this follows by concavity from the eleven
nonsingleton uniform subsets of the four words.

Write $`p_{ij}`$ for word masses, $`H=1/32`$ and $`h_0=1/600`$.

1. If $`p_{00}\ge H`$, every output of $`Z^2`$ has probability
   at least $`H/4`$, the double blank at least $`1/4`$. The maximum
   cost in (22) with $`\eta=1/4`$ is at most
   $`1+\ln4+(3/4)\ln(1/H)`$ by the four rows. Times $`t`$ this is
   below $`.43`$, so conditional mode guessing gives $`K_t\le i_Y`$.
2. If $`p_{00}<H,\ p_{01}<h_0`$ (or the swapped case), then
   $`\Pr(X_2=1)\ge2h_0`$ puts both first-site posteriors on the
   high wing: the complementary probabilities are at most
   $`1/2,2(H+h_0)`$. Otherwise both second-site posteriors are
   below $`4h_0/(1-H-h_0)<1/128`$. If both mixed masses are
   below $`1/8`$, the first site is high by the analogous bounds
   $`(1/8)/(1-H-1/8),2(H+1/8)`$.
3. Otherwise both mixed masses are at least $`h_0`$ and one is
   at least $`1/8`$. Extract from $`Z^2`$ a component of weight
   $`1/4`$ reporting the flag $`00`$. The normalized remainder has
   common blank mass $`1/3`$ and single-click probabilities at
   least $`2p_{01}/3,2p_{10}/3`$ in some order. Its row costs in
   (22) are bounded by $`L_0=1+\ln3+\ln(2/h_0)/3`$ on $`00`$
   and $`L_m=1+\ln3+2\ln(1/h_0)/3`$ elsewhere.

In the last case put $`r=\Pr(00\mid U)`$ and $`k=3t/4`$. Exactly one
$`Y`$ click has probability $`1/2`$ on each nonzero word and zero
on $`00`$, so the flag earns at least $`y(1-r)`$ on the heavy side.
When $`r\le1/2`$ guess the conditional nonzero mode; $`kL_m<.43`$
pays errors within that sublaw. Otherwise guess $`00`$.
Revealing the selector, the flag's light gain costs at most
$`h(r)`$ in conditional expectation. Thus $`K_t-i_Y`$ is bounded by
the mean of

```math
t h(r)/4-y(1-r)+k
 \begin{cases}rL_0&r\le1/2,\\(1-r)L_m&r>1/2.\end{cases}
```

On $`[1/64,1/2]`$ use $`h(r)\le r(1+\ln64)`$ and the chord of
$`y(1-r)`$; on $`[1/2,1]`$ use the chord of the concave
$`y(1-r)-t h(r)/4`$. Both bounds are nonpositive. Below $`1/64`$
the maximum is at most $`(t/4)\exp[-4(.67-k L_0)/t]<G/4`$,
using $`G\ge(t/6)4^{-1/t}`$ from $`u=4^{-1/t}/2`$.
But the sum of the means is at least $`1-H`$, so the sum of the
two expected $`S_a`$ in (20) is at least
$`.03+(1-H)d'(1/16)-(1+H)d(1/5)/(.8)>1/4`$,
using the global tangent $`d(p)\le(1-p)d(1/5)/(.8)`$.
This finishes the singular end, including $`p_{00}=0`$.

### 6.3. Certifying all the remaining prices

On $`[1/12,1]`$ the argument does not assume an optimizer. Partition
the weight range into eight slabs of width $`1/48`$ and then twelve of
width $`1/16`$, each with 32 closed panels. On each panel solve for
$`(a,c,p_0,b)`$: equate both endpoints of the tangents to $`bd`$ at $`a`$
and $`bd+g`$ at $`c`$, and impose

```math
s'(p_0)+bd'(a)=0,\qquad
 (c-a)d(p_0)=(c-p_0)d(a)+(p_0-a)d(c).
```

For the residual vector $`F`$ and rational preconditioner $`P`$ the
reader bounds $`x-PF(x)`$ about a proposed center, using the residual
at both ends in $`t`$ (affine) and the interval Jacobian. The
componentwise displacement plus $`|I-PF'|`$ times the radii is
strictly inside the radii. This proves contraction and invertibility
of $`P`$, hence a true zero for **each** weight. It checks
$`a<1/2,\ a<p_0<c,\ 0<b<t`$, strict concavity at both contacts
and positivity of the line at 0 and 1. The curvature changes then
give global majorization. The tied split and aggregate stationarity
prove optimality. No rounding of a proposed contact proves a price.

Here are the tests that can certify a whole box of physical priors
before using stationarity.

- For (21) use either order. A lower bound $`v_l\ge3/5`$ on $`v`$
  follows by solving $`\ln(1-v/2)-(t/2)\ln(1-v^2)=0`$ at the
  upper weight. With lower contact bound $`a_l`$,
  $`m/b\le d'(a_l)+(T_{a_l}(0)+z(v_l))/v_l`$ by (20).
  Also use the maximum slope at the upper weight divided by the
  lower price. Prove low and high wings as before. On each of
  256 posterior intervals subtract a lower bound for $`S_a`$
  from the two normalized costs: use zero for $`g_+/b`$ where
  $`g\le0`$, otherwise use $`S_a`$; use $`p\,\sup(m/b)`$ for the roof
  and cap the difference at zero on a proved wing. Sum using
  lower outcome masses on negative costs and upper ones on positive.
- If both posteriors given $`Z_j`$ are at most $`1/5`$, replace
  $`Z_i`$ by $`Y_i`$ for the light label. Its information cannot
  decrease since $`\widehat d=d`$ there. The shared read contributes
  $`I(U;Y_i)+t I(V;Y_i\mid U)\le i_{Y_i}`$; the other site uses
  $`g_+`$ given $`Y_i`$, paid by (20).
- With $`k=\lfloor1/t_{\rm hi}\rfloor`$ use the OR of $`k`$ fresh
  heavy reads, a sufficient statistic $`S_i`$ with strength
  $`s'=1-2^{-k}`$. The second derivative of $`i_{S_i}-z`$ has the
  sign of $`p-s'`$. Its roof agrees with it up to the nontrivial
  root of
  $`-s'\ln p+(1-s')\ln((1-s')/(1-s'p))+\ln((1+p)/2)=0`$.
  If both posteriors given $`Z_j`$ lie there, switch to $`S_i`$.
  Use $`t I(V;S_i\mid U)\le tk\,i_{Y_i|U}`$ and
  $`i_{Y_j|U,Y_i}\ge i_{Y_j|U,S_i}`$; it suffices that $`g_+`$
  vanish on both companion posteriors given $`S_i`$.
- Alternatively certify $`D(P'_{S^2}\Vert P_{S^2})\ge D(P'_{Z^2}\Vert P_{Z^2})`$for \ast \ast every\ast \ast$`P'\ll P`$.
  Averaging over $`V`$ and using $`tk\le1`$ gives $`K_t\le i_Y`$.
  Write each divergence summand, after cancellation of linear
  terms, as $`(x-q)^2\int_0^1(1-u)/[(1-u)q+ux]\,du`$.
  The coefficient decreases in both masses. Round four physical
  lower bounds down to multiples of $`1/32`$; optimize each base
  output mass over that sector, rounding outward to $`1/512`$,
  and each alternative mass over the full simplex. Use maxima
  for the clones, minima for the subtracted outputs, declining
  an infinite upper coefficient. Check strict positivity of all
  leading minors on the three free coordinates of $`P'-P`$.

### 6.4. Free maxima and the two-use cover

Maximize the difference in (20), equivalently
$`K_t-(1-b)i_Y-bi_Z-b\sum_i T_a(p_i)`$. The same reduction works
with arbitrary affine charges. At fixed label law this is convex
in the encoder, so take a deterministic one. If the table has
$`r,c'`$ live rows and columns and $`k`$ used words with $`r+c'>k+1`$,
there exist centered row and column tilts with the same input change,
not both zero. This is a dimension count in the $`(k-1)`$-dimensional
tangent space. Tilt each mass by $`1+\epsilon f(U)`$ or
$`1+\epsilon h(V)`$, respectively. At a maximum the linear terms
vanish. Write $`D_T`$ for divergence from the unperturbed marginal
under the indicated tilt; $`D_Y,D_Z`$ agree across tilts. The
two changes by the entropy chain rule are

```math
\begin{aligned}
 tD_{VZ}^{f}-bD_Y-(t-b)D_Z&\ge b(D_Z-D_Y),\\
 D_{UY}^{h}-(1-t)D_U^{h}-bD_Y-(t-b)D_Z&\ge(t-b)(D_Y-D_Z).
\end{aligned}
```

Both are nonpositive, hence both zero through a first deletion
endpoint. This reduction applies before taking a supremum by
maximizing first on each finite alphabet. It need not preserve
a prescribed physical word law. Unilateral tables satisfy (20)
by the same hybrid expansion: for the light-only table the common
extra information $`I(Y_1;Z_2)`$ has coefficient $`t-1`$. A bit
fixed by $`U`$ is covered by (21), and duplicate columns merge by
data processing given $`U`$. Complete zero cells arbitrarily.
Enumerating the remaining $`2\times2,2\times3,3\times2`$ maps
modulo row, column and site permutations leaves **140** tables;
one may not swap the auxiliaries at a fixed unequal weight.

For an active cell of mass $`w`$, word of weight $`j`$, row mass $`w_U`$,
write $`A_o,B_o`$ for the row $`Y`$ and column $`Z`$ output masses and
$`P_o,Q_o`$ for the totals. Expectations use the cell's physical row.
Differentiate the homogeneous extension of the score and divide
by $`t`$. The result is

```math
\begin{aligned}
 &(1/t-1)D_0+(1-b/t)D_L+(b/t)D_R,\\
 D_0&=j\ln2+\mathbb E_Y\ln(A_o/w_U)\le0,\\
 D_L&=j\ln2+\mathbb E_Y\ln(A_o/w)+\mathbb E_Z\ln(B_o/Q_o),\\
 D_R&=j\ln2+\mathbb E_Y\ln(A_o/P_o)+\mathbb E_Z\ln(B_o/w)
       -(2-j)(T_a(0)-\ln2)-j(T_a(1)+\ln2).
\end{aligned}
```

At a relative-interior optimum of any face every active derivative
equals the normalized score. Thus a strictly negative upper on
**one active cell** excludes a positive maximum. The reader uses
ordinary masses or, for a two-cell exceptional group, a total mass
and a fraction. Normalize a largest mass or group total to 1;
there are 784 roots per slab. For positive lower mass bound
$`A_o/w`$ by the cell likelihood plus upper outside-cell row
contributions over the lower cell mass. Bound a posterior by the
upper group mass divided by that upper plus the lower outside mass.
For a split group cancel the log of the live group total first.
With group likelihood $`\theta`$, the resulting ratio is bounded by
$`\theta_{\rm hi}/(w_{\rm group,lo}\theta_{\rm hi}+{\rm outside}_{\rm lo})`$.
For a largest member in a live group of size $`m'`$ use its fraction
at least $`1/m'`$ and $`\theta\le(k_x(o)+(m'-1)\max k_{x'}(o))/m'`$.
**Every** candidate largest member must be excluded in this test.
Absent groups were already reduced; ordinary zero cells are never
differentiated.

The integer cover bisects a longest axis, checking the dyadic
volume at every root. The split fractions and mass endpoints use
22 fractional bits each, so products are exact on scale $`2^{44}`$.
The reader covers 640 real weight panels, visiting 111,486,276
nodes and 55,750,978 leaves. Together with Section 6.2 this gives
$`H_2(t)=2H_1(t)`$ on every private normal. Convexity, downward
closure and reflection yield $`\mathcal M_2=2\mathcal M_1`$.
This is not a statement about a third, common-message demand.

## 7. Two-use sums on the full opposing-click square

In this section reverse the bit names: $`Y`$ clicks on 0 with
probability $`a=1-r`$, $`Z`$ on 1 with probability $`b=1-t`$.
**Here $`r,t`$ denote misses**, not weights. The same channel is
used twice. We give the stronger separate-affine comparison [G];
it avoids extrapolating the equal-strength result by continuity
off the diagonal.

### 7.1. Why the cell statement suffices

Let $`d=y-z`$, $`g_\lambda=d_+-\lambda d`$,
$`S_\lambda=\lambda y+(1-\lambda)z`$,
$`B_\lambda=S_\lambda+\widehat g_\lambda`$. In a cell put
$`E=K_1-i_Z,\ D=i_Y-i_Z`$. For $`0\le\lambda\le1`$ we claim

```math
E-\lambda D\le\ell_1(p_1)+\ell_2(p_2)
 \quad\text{whenever }\ell_i\text{ is affine and }\ell_i\ge g_\lambda .
                                                                    \tag{23}
```

For separately prescribed aggregate means $`q_1,q_2`$ this gives
$`M_2(q_1,q_2)\le\min_\lambda[B_\lambda(q_1)+B_\lambda(q_2)]`$
by pricing the common information and using output subadditivity.
For the reverse, at each mean mix biases with a choice of private
owner. The two end-price payoffs have a compact convex set of
achievable pairs; their support at $`\lambda`$ is exactly
$`B_\lambda(q_i)`$ by [4,5]. Maximize their summed smaller bill
by minimax and use product clouds. Thus equality holds, even at
prescribed product aggregate. With only the average specified,
concavity at each price gives $`M_2(\bar p)=2M_1(\bar p)`$ by taking
$`q_1=q_2=\bar p`$. **Do not** minimize the two prices separately.

### 7.2. Reduction to three tables

Take $`0<r,t,\lambda<1`$. For unnormalized masses use

```math
B(x,y)=x\ln(1+y/x)+y\ln(1+x/y),\quad H(v)=B(1,v),\quad
 d(x,y)=B(x,ty)-B(rx,y),\quad G(v)=d(1,v).
```

These are the homogeneous entropy and skew; use continuous endpoint
values. For word masses $`(f,u,m,n)`$ in order $`00,01,10,11`$, set

```math
A=b\,d(u,n)+d(f+tu,m+tn),\qquad
 T=a\,d(f,u)+d(m+rf,n+ru).
```

Insertion of $`(Y_1,Z_2)`$ gives $`D=A+T`$. Write $`A_+,T_\pm`$ for
**termwise** positive or negative parts. Then $`E\le A_++T_+`$
pays (23), evaluating each affine majorant at its own conditional
means. For deterministic encoding,
$`E=H(U\mid V,Z^2)-H(U\mid Y^2)`$. Either test

```math
\sum_v A(P_v)\le A_+(P),\qquad -\sum_u T(P_u)\le T_-(P)           \tag{24}
```

suffices, in either site order. Here $`P_v,P_u`$ are unnormalized
column and row laws. For the first replace $`Z_1`$ by $`Y_1`$ in
the first entropy. The change is the column sum, leaving the
one-bit excess on site 2 given $`Y_1`$, paid by [5]. Apply the
reflected argument to $`E-D`$ for the second. A bit fixed by
either label gives a zero fine sum in an appropriate order.

We record four scalar facts used below:

```math
G'=t\ln(1+1/(tv))-\ln(1+r/v),\quad
 G''=\frac{rb-ta v}{v(r+v)(1+tv)},\quad
 \eta=\frac{rb}{ta},\qquad G(z_0)=0,\quad z_0>0.
```

The derivative rises from $`-\infty`$ then decreases to $`0^+`$,
and $`G`$ tends to infinity. Thus the positive zero is unique,
$`d_+`$ increases in one-mass and $`d_-`$ in zero-mass.
Also $`G`$ is convex in $`\ln(v+r)`$ with slope at most $`a`$:
integrate $`1/(v+s)`$ with weights $`t-1`$ on $`[0,r]`$, $`t`$ on
$`[r,1/t]`$ to get $`G'`$, then differentiate $`(v+r)G'`$.
For $`r\ge t`$, $`z_0\ge\eta\ge1`$, reversed for $`r<t`$.
Indeed integrate $`G''`$ in
$`G(\eta)=-\eta\int_\eta^\infty G''-\int_0^\eta sG''(s)\,ds`$.
After $`s=\eta/v,\eta v`$, respectively, the opposite terms
have the same numerator and the first denominator exceeds the
second by $`(t\eta^2-r)(1-v^2)`$.

Now maximize the excess in (23) **freely**, using the matched
tilts of Section 6.4 at weight one. At a smallest positive maximum
every live cell is occupied: fill a hole with mass $`\epsilon`$
on a word already in its row. The $`H(U,V)`$ gain has leading
coefficient one on $`\epsilon\ln(1/\epsilon)`$; the row gains no
new output and the column's new outputs have coefficient less
than one because its blank already occurs. A bijective
$`2\times2`$ determines a bit (only one of the three partitions
into pairs is parity). Up to row/column permutations, site exchange
and transposition **with** complement, receiver, strength and
price exchange, enumerate $`2\times j`$ on $`j+1`$ words for $`j=2,3`$.
The enumeration removes determined bits and duplicate columns.

Here is how the reader reduces its 59 canonical strings. For column
words $`(x_i,y_i)`$ let $`c_{ij}`$ count their common ones in
$`(x_i,y_j)`$, and let $`s_i`$ be the top share after weighting the
two cells by $`t^{|x_i|},t^{|y_i|}`$. At fixed row-word law the
variable entropy is the sum of $`t^{-c_{ii}} B`$ on these blank
masses. Sending portions of top $`i`$, bottom $`j`$ to a new column
and testing its entropy against the two donor derivatives requires

```math
s_i^{\,t^{c_{ij}-c_{ii}}}+(1-s_j)^{\,t^{c_{ij}-c_{jj}}}\le1 .    \tag{25}
```

This is $`B(x,y)\le Ax+By`$ for all $`x,y`$ iff $`e^{-A}+e^{-B}\le1`$.
Overlaps at least both diagonals order the shares, strictly if
either improves. Discard strict cycles. Two further exclusions are:

- Extract proportional pieces of both rows, with scales proportional
  to sums of the opposite row's $`Y`$ blank masses on nonempty subsets.
  Exchange a proper set of columns in the pieces. At fixed column-word
  law the variable term is $`H(V\mid U,Y^2)`$. For each $`Y`$ click mask,
  split the row-total difference into $`X,Y'`$ on and off the exchanged
  set; it becomes $`Y'-X`$. The cell terms cancel, so strict convexity
  of $`x\ln x`$ gives improvement if $`XY'\le0`$ always and $`<0`$ somewhere.
  The reader tests bilinear coefficient arrays on the blank masses:
  zero, negatives of one another, or opposite one-signed arrays;
  at least one mask must give a strict sign.
- On a cycle $`c_{ij}\ge c_{jj}`$ extract equal top blank amounts
  with their proportional bottom partners and rotate only the tops.
  Any strict increase improves the entropy. Neutral cycles allow all
  new pairs to coexist with the old ones. Iterate in both directions.
  A spanning forest on the two rows' word copies gives as many
  independent column vectors as edges, by leaf deletion. Projection
  to physical masses must be injective on their span: a kernel tilt
  fixes the word law but changes $`P_{U,Y^2}`$ by invertibility,
  giving strict convexity of $`-H(U\mid Y^2)`$. If rank reaches the
  number of used words, match a tilt deleting one row by a column
  tilt locally. Both changes vanish as in Section 6.4. Analyticity
  extends the constant row score to its deletion endpoint by
  continuity, giving a unilateral maximum, a contradiction.

Writing the words as $`0,1,2,3`$, the survivors are

```text
00/12   000/123   003/123   012/033   012/333
013/032 013/212   013/222   013/223   013/232
```

For the first two use $`-d(m,n+ru)\le d_-(m+rf,n+ru)`$ in (24).
In `013/222` the added bottom mass only increases the blank
negative part. In `003/123` and `013/223` delete the constant
$`3,3`$ column to get previously paid cases. Restoring it adds
its entropy to the first term in $`E`$ and at least as much to
the second by superadditivity at the blank, while $`A_++T_+`$
cannot decrease. For `013/032` and `013/232` use (25) on pairs
$`(1,3),(3,2)`$ with overlaps $`1,1`$ and crosses $`0,2`$.
It requires $`p+q\le1`$ and $`F(p)+F(q)\le1`$ for
$`p=s_2^t,\ q=(1-s_1)^t,\ F(v)=(1-v^{1/t})^{1/t}`$, indexing
these two columns locally. But $`F(v)+F(1-v)>1`$ inside: differentiate
on $`v<1/2`$ using the increasing divided difference
$`(1-v^{1/t})/(1-v)`$, and reflect.

### 7.3. Two scalar tools for the remaining tables

First, $`H(ys)/H(s)`$ decreases in $`s`$ for $`y>1`$. The elasticity
$`j(s)/H(s)`$, $`j(s)=s\ln(1+1/s)`$, decreases by differentiation
of $`j(s)/\ln(1+s)`$, using $`1/\ln(1+1/s)+s/\ln(1+s)>s+1`$.
Thus $`G(yz)/G(z)\ge H(tyz)/H(tz)`$ for $`G(z)>0`$.

Second, if $`X\ge x>0,\ d(x,y)>0`$ and $`d(X,Y)<d(x,y)`$, then

```math
Y-y<(X-x)\min(y/x,Z),\qquad Z=\max(\eta,z_0).                  \tag{26}
```

Use monotonicity on the positive branch, and concavity of $`G`$
above $`Z`$ to mix the old ratio with $`Z`$ when the old ratio exceeds
$`Z`$. For $`r\le t^2`$ sharpen $`Z`$ to
$`\beta=-h(\eta)/G'(\eta)`$, $`h(v)=G(v)-vG'(v)`$.
Indeed a positive level curve has decreasing odds and slope
$`v-G/G'`$, whose derivative $`GG''/(G')^2`$ puts its maximum at
$`\eta`$. The following bounds are used:

```math
0<\theta=\beta/\eta\le\min(1/2,b/a),\qquad
 \theta\le3/7\quad(t\ge2/5).                                    \tag{27}
```

For $`I_r(t)=\int_t^1(1-v)/[v(1-rv)]\,dv`$ direct substitution
gives $`\theta=a I_r(t)/(b I_t(r))`$. Scaling the two intervals
to $`[0,1]`$ gives $`b/a`$ times the ratio of the integrals of
$`x/[(1-bx)(a+rbx)]`$ and $`x/[(1-ax)(b+tax)]`$, at most $`b/a`$.
At fixed $`t`$, $`I_r(t)`$ increases and $`I_t(r)/a`$ decreases, so
test $`r=t^2`$. With $`L(v)=\ln(1+v)/v,\ F=-\ln t/(1-t)`$,
$`v=t^2/(1+t),\ w=t(1+t)`$, the ratio there is
$`(1+t)(F-L(v))/(2F-(1+t)L(w))`$. Use $`2tF\le2\sqrt t\le1+t`$
and $`2L(v)-L(w)\ge1`$ (integrate the reciprocal kernels, using
$`w-2v-vw\ge0$`). For `$3/7`$ test
$`(1+7t)F\le(1+t)(7L(v)-3L(w))`$ by decreasing $`F,L`$ on
closed panels through 1. Removable endpoint values are one.

### 7.4. Table `012/333`

Scale the top masses to $`(f,1,m)`$, $`m\ge1`$, by site exchange.
Optimizing the bottom split at fixed sum gives $`(fh_0/t,z,mz)`$
from equal derivatives of $`B(f,t^2 n_0), B(1,t n_1),B(m,t n_2)`$,
where $`h_0=1/\{t[(1+1/(tz))^{1/t}-1]\}\le tz`$.
The column test asks
$`fG(h_0)+G(z)\le bG_+(n)+(f+t)G_+((m+tn)/(f+t))`$.
Decrease $`m`$ to one on the right, $`n=2z+fh_0/t`$.
Since $`Q=(1+tn)/(f+t)>h_0`$, the first $`f`$ units at $`Q`$
cover $`fG(h_0)`$. For the remaining weights $`t,b`$ use convexity
of $`G_+`$ in shifted log and of $`v\mapsto\ln(e^v+r)`$.
It suffices that

```math
q y^c\ge1,\quad c=b/t,\quad x=1/(tz),\quad y=n/z,\qquad
 q=Q/z=\frac{x+y}{1+(y-2)((1+x)^{1+c}-1)/x}.
```

If $`x\le1`$, or $`c\le1,\ y\ge1+x`$, majorize the power divided
difference by $`(1+x)^c/t`$ and use $`e^v\ge1+v`$. It suffices that
$`b(1-\ln(y/(1+x)))(x+y)\le x+1+b`$, checked at the smallest $`y`$
since the left decreases. For $`c\le1,\ y\le1+x`$ the expression
$`(y-2)(1+x)((1+x)/y)^c+(x-y+2)y^{-c}`$ is convex in $`c`$
and at both ends at most $`x(x+y)`$. For $`x,c\ge1,\ y\ge1+x`$
the cleared surplus is at least
$`(1+x)^{c-1}[xy(y-2)-y+2(1+x)^2]-1>0`$.

In the remaining prism $`x,c\ge1,\ 2\le y\le1+x`$, failure
requires $`G(z)>bG(n)>0`$, hence $`H(1/x)>bH(y/x)`$. In particular
$`c<3`$ since $`3H(2)>4H(1)`$. For $`x\le256`$, on a box with lower
ends $`l,u`$ use
$`c\le\min(3,H(1/l)/(H(u/l)-H(1/l)))`$ from the ratio monotonicity.
At the upper power divided difference the reader proves
$`2(x+y)\ge1+(y-2)((1+x)^{1+c}-1)/x`$ throughout.
For $`x\ge256`$ set $`M=\ln(1+x)>5.5`$. Integration of $`H'`$ gives
$`y<3`$ (otherwise $`2(M-\ln3)>1+M`$) and
$`c(y-1)(M-\ln3)<1+M`$. Thus with $`u=y-2,\ d'=c-1`$,
$`u+d'<(1+\ln3)/(M-\ln3)`$ and
$`u e^{d'M}\le\exp[M(1+\ln3)/(M-\ln3)-1]/M<1`$.
The denominator of $`q`$ is below $`1+(1+x)^2/x<2(x+y)`$.
This proves the test without using a lower bound on $`r`$.

### 7.5. Table `012/033`

The optimized masses are $`(A_0,1,m)/(D_1,z,mz)`$, $`m\ge1`$,
again by equal derivatives. Put $`f=A_0+D_1,\ n=(1+m)z`$,
$`P=rA_0,\ S=rf,\ T_0=tz,\ l=S-P`$. The fine column sum is
$`G(z)`$. On the $`Y_1`$ click the unary excess is
$`-J=-a[H(S)-H(P)]`$. On the blank, the two entropies to subtract
are $`B(P,l)+B(m,tmz)+B(r,z)`$ and
$`a B(P+m,l)+B(r(P+m)+r,rl+n)`$. Separate $`B(r,z)`$ by
superadditivity in the last term. Grouping the other masses gives
an upper $`d_+(S+m,n+r)-M_m`$, where
$`M_m=B(P+m,l+tmz)-B(P,l)-B(m,tmz)\ge M_1^{\rm debit}`$
(the value at $`m=1`$). Thus it suffices, for $`G(z)>0`$ and
$`w=G(z)-bG(2z)>0`$, that

```math
w\le d_+(f+t,1+2T_0)+J+M_1^{\rm debit}.                        \tag{28}
```

**When $`r\ge t`$.** Put $`k=1/z_0,\ x=kz>1`$. Compare the two
successive secants at $`z_0,z,2z`$ in the shifted log coordinate,
using slope at most $`a`$. Then $`t\ln x>b\ln2`$ (also use the
unshifted log convexity on this branch) and

```math
w/a\le U=t\ln((x+tk)/(1+tk))-b\ln((2x+1)/(x+1)).
```

At fixed $`A_0/f`$ the last two terms in (28) are nonnegative
concave along the ray, hence nondecreasing. The first is concave
up to its zero $`f_{\ast}=k+2tx-t`$; at zero it pays $`tG(z)\ge w`$.
Test $`f_{\ast}`$. Use
$`M_1^{\rm debit}=B(S,1+T_0)-B(P,1)-B(S-P,T_0)`$.
Tangent-majorize the last entropy at $`P_0=S/(1+T_0)`$ and
minimize $`P\ln(1+1/P_0)-2B(P,1)`$. This gives
$`(J+M_1^{\rm debit})/a\ge H(S)-2\operatorname{asinh}\sqrt{P_0}`$.
It increases in $`T_0`$ and in $`S`$ for $`ST_0\ge1/4`$, by
$`S H'(S)\ge S/(S+1/2)`$. Substitute $`S=t(k+t(2x-1))`$,
$`T_0=tx/k`$; $`ST_0\ge t^3x^2\ge1/4`$ by $`t\ln x>b\ln2`$
and minimizing $`e^{4c/3}/(1+c)^3`$ at $`c=5/4`$.

The reader bounds this last lower function against $`U`$ on
$`[1/16,1]\times[1,256]\times[0,1]`$ in $`t,x,k`$.
Use lower $`S,T_0`$ when their product suffices; otherwise use
the upper $`P_0`$ (increasing in all three variables).
For $`x\ge256`$ use $`P_0\le2tk`$ and monotonicity of
$`-2\operatorname{asinh}\sqrt{2v}+t\ln(1+v)`$ on $`[0,1]`$.
With $`s=511t^2`$ the remaining sufficient sign is
$`b\ln256+2\ln t+\ln(511/256)+s/(s+1/2) -2\operatorname{asinh}\sqrt{2t}+t\ln(1+t)-1/256>0`$.
Below $`t=1/16`$ already $`b^2\ln(2)/t+2\ln t>2\sqrt{2t}`$
by differentiation and the endpoint.

**When $`t^2\le r<t`$.** At a free maximum $`P>tn`$. Vary the
two middle masses as $`v+s,v-s`$, keeping opposite masses
proportional. Half the score derivative is, up to a constant,
$`a\operatorname{atanh}(s/(v+P))-(1-\lambda)a\operatorname{atanh} (s/(v+S))-\lambda b\operatorname{atanh}(s/(v+tn))`$.
If $`P\le tn`$ its derivative is positive since $`a>b,\ S>P`$
and $`x/(x^2-s^2)`$ decreases in $`x>|s|`$. This is a **second**
derivative exclusion, valid even with different affine slopes.
Equation (25) gives $`P/S\le1-h`$ for
$`h=(T_0/(1+T_0))^{1/t}`$, hence
$`J/a\ge H(2T_0/(1-h))-H(2T_0)`$.

Write $`c=1/t,\ F(s)=H(s)-bH(2s)`$. We have $`F(T_0)>0`$.
Both $`H(2s)/H(s)`$ and $`j(2s)/j(s)`$ decrease, the latter
smaller, by the elasticities in Section 7.3 and differentiation
of $`(1+s)\ln(1+1/s)`$. Thus $`s F'(s)`$ is positive increasing
above $`T_0`$. For $`f_0(v)=vF(z/v)`$,
$`f'_0(v)=\ln(1+z/v)-b\ln(1+2z/v)`$ first decreases and, if it
turns, increases to zero from below. Since
$`f_0(1)>F(T_0)>f_0(r)`$, its tangent at each $`v\le r`$ dominates
the secant to 1. Hence $`(F(T_0)-f_0(v))/(1-v)`$ decreases
through $`r`$. Use $`v=t^2`$ and then a lower left sum in log scale:

```math
\frac wa\le F(T_0)-\frac{\ln c}{c^2-1}
 \sum_{i=0}^2[j(T_0 c^i)-b j(2T_0 c^i)] .                       \tag{29}
```

Through $`T_0=1/256`$ positivity forces $`c<3`$; the same sum
with $`b=0`$ at $`1/256`$ proves $`H(T_0)-t^2H(T_0c^3)<0`$
there, excluding smaller $`T_0`$ by the single zero. Up to 256
positivity forces $`c<16`$. The reader proves (29) at most the
lower on $`J/a`$ on the intervening rectangle. Upper-bound $`F`$
at high $`T_0`$, low $`c`$ when positive; take positive parts of
the lower summands and use decreasing $`\ln c/(c^2-1)`$.
For $`T_0\ge256`$ use
$`J/a\ge\ln(tT_0)-1/(2T_0)`$ from $`1-h\le1/(t(1+T_0))`$.
With $`F(T_0)\le t(\ln T_0+1+1/T_0)`$ and
$`j(T_0)-bj(2T_0)\ge t-1/(2T_0)`$ it suffices that
$`b\ln256+\ln t-t-3/512+3t^2(t-1/512)/(1+t)>0`$
for $`t\ge1/16`$. Below this, $`H(2T_0)-H(T_0)>2/3`$
forces $`t\ln T_0>1/2`$, and $`b/(2t)+\ln t-t-3/512>0`$.

**When $`r<t^2`$.** Failure of (24) would give
$`G(z)>bG_+(n)+d_+(f+t,m+tn)`$, so
$`d(f+t,m+tn)<tG(z)`$. By (26), $`S>(r/\beta)m(1+T_0)`$.
Put $`M=1+m`$. In fact $`E<d_+(S+M,n)`$: the first entropy in
$`E`$ is $`B(A_0,D_1)+B(M,tn)`$; subtracting $`B(A_0,D_1)`$ from
the second leaves

```math
a[B(P+1,l)+B(P+m,l)-2B(P,l)]+B(r(P+M),rl+n)-B(rP,rl).
```

Strict concavity in the first mass bounds the bracket below by
$`B(P+M,l)-B(P,l)`$. Grouping gives
$`E<d(S+M,n)-d(l,n)-[B(P+M,l+tn)-B(P,l)-B(M,tn)]`$.
Use superadditivity and monotonicity of $`d_-`$.
Increasing $`S+m`$ by one costs at most $`h_+(v)`$ for
$`v=n/(S+m)`$ since $`\partial_x d(x,n)=h(n/x)`$ and
$`h'(v)=(tav-rb)/[(1+tv)(r+v)]`$.
We show $`h_+(v)\le bG_+(n)`$, completing the payment by (24)'s
coarse budget.

By (27) either $`\theta\le rt`$ or $`\theta\le a`$
(split at $`2/5,3/4`$ and use $`\max(1-r,rt)\ge t/(1+t)`$).
In the former case $`v<2\beta/(rt)\le2\eta`$; pair points
about $`\eta`$ in the integral of $`h'`$ to get $`h\le0`$ there.
Otherwise $`d_0=r/\beta\ge t/b`$. If $`h(v)>0`$ then
$`v>\eta>z_0`$, and the elasticity comparisons give
$`h(v)/G(n)\le\ln(1+tv)/H(tn)`$. But
$`tv\le2T_0/[1+d_0(1+T_0)]`$, so for $`s=T_0/(1+T_0)`$

```math
\ln(1+tv)\le2\operatorname{atanh}(s/(1+d_0))
 \le\ln(1+2T_0)/(1+d_0)\le b H(tn).
```

### 7.6. Table `013/212`: eliminate the cell masses

Write the positive masses as $`(1,h_0,w)/(p,e_0,qw)`$,
$`m=p+qw,\ u=h_0+e_0`$. Transfer either duplicated word between
its two cells. Differentiating $`E`$ at fixed word law gives

```math
q=q(p)=\frac{t}{(1+1/(tp))^t-1},\qquad
 1+m/e_0=(1+r/h_0)^{a/r}(1+(r^2+w)/(rh_0)).
```

Both column tests must fail. In particular
$`G(p)>d_+(1+tu,m+tw)`$ and
$`d(qw,w)>d_+(1+tm,u+tw)`$, giving $`p>z_0,\ qz_0<1`$.
Equation (25) also gives $`h_0\le u/(1+tp)^t`$.
Extract a new row on words $`2,1,3`$ from the bottom, bottom and
top respectively. Only the $`Y`$ blank can confuse their columns.
Comparing that ternary entropy with its three donor prices as
in (25) requires

```math
(p/m)^{1/r}\frac{m}{m+e_0}+\frac{e_0}{m+e_0}
               +\frac{w}{r^2+rh_0+w}\le1.
```

With $`J_r(s)=r+s[1-(1+r/s)^{-a/r}]`$, substitution yields
$`1+qw/p\ge(1+w/(rJ_r(h_0)))^r`$. Jensen on the derivative of
this power at the midpoint and $`(1+x)^a\le1+ax`$ give

```math
1\le(q/p)[J_r(h_0)+aw/(2r)].                                    \tag{30}
```

Set $`Z_1=\min(p,Z),\ Z_2=\min(1/q,Z)$` using (26), with `$Z=\beta`$
when $`r\le t^2`$. The first column forces $`u>(q+t)w/(t Z_1)`$.
The reversed row test forces $`e_0<rm/\eta`$: otherwise the second
stationarity equation gives $`h_0/w\ge1/\eta`$, so both ratios
in $`-d(r+h_0,w)-d(e_0,rm)`$ lie in the concave range of the
reflected skew and Jensen pays them by $`-d(r+u,w+rm)`$.
Also $`h_0<a+(r+w)/\eta`$ using
$`(1+r/h_0)^{a/r}\le(1-a/h_0)^{-1}`$ if $`h_0>a`$.

By Bernoulli and the integral of the power derivative,
$`tp\le q\le tp+b/2`$. Also $`\eta/Z_1\ge(t+rq)/(t+q)`$:
this is immediate for $`r\le t`$; otherwise $`Z_1=z_0`$,
$`q\ge t z_0,\ z_0<1/\sqrt t`$, so
$`Z_1(t+rq)/(t+q)\le(1+r/\sqrt t)/(1+\sqrt t)\le r/t`$.
Combining the upper and lower on $`u`$ gives
$`(rbq/t)w<r(1+tp)/t`$, hence $`qw<1+tm`$.
Apply (26) now to the second column. Thus

```math
u<Z_2(1+tp)+bw(1-qZ_2),\qquad
 w<W=\frac{tZ_1Z_2(1+tp)}{q+t-btZ_1(1-qZ_2)}.                    \tag{31}
```

**Small $`r`$, $`r\le t^2`$.** Here $`qW/(tp)\le\beta`$.
When $`q\beta\le1`$ multiply out using
$`qZ_1/p\le q`$ and $`Z_1[q+b(1-q\beta)]\le1`$;
otherwise $`q>1,\ p>1`$ and $`Z_2=1/q`$.
Thus $`aqw/(2rp)<b\theta/2\le b/4`$, and $`p\ge2/3`$ is
excluded by (30), $`J_r\le1,\ q/p\le t+b/(2p)`$.
For smaller $`p`$, $`q<1,\ w<p\beta`$ and
$`h_0<\beta(1+p)/(1+tp)^t\le\beta C(t)`$,
$`C(t)=1+2(1-t^2)/3`$ by the derivative bound at zero.

Put $`v=z_0/r,\ x=tz_0`$. At the zero

```math
G'(z_0)=\int_0^1\frac{b-tav s}{(1+vs)(1+xs)}\,ds
       \ge\frac b{2(1+v)(1+x)} .
```

Use $`z_0\le\eta,\ x\le t^2/(1+t)\le1/2`$. Since $`q(p)/p`$
decreases by power concavity, exponentiating the derivative gives
$`q(p)/p\le(t/r)/(1+b/3)`$. We need only $`tJ_r(h_0)\le r`$:
(30) would then give $`1<1/(1+b/3)+b/4\le1`$.
For $`t\le2/5`$, $`t[J_r(h_0)-r]/(rb)\le5/(6a)\le125/126`$
by (27). Otherwise put $`k=b/a,\ V=C(t)\min(k,3/7)`$,
$`L_0=\ln(1+t/(kV))`$. Using $`h_0/r\le kV/t`$ and
$`1-e^{-u}\le u/(1+u/2)`$ gives

```math
t[J_r(h_0)-r]/(rb)\le\min\{V/a,V/(a/2+r/L_0)\}\le1 .
```

For $`k\le1/16`$, $`V\le1/8`$ and
$`VL_0\le2k\ln(1+1/(2k^2))\le\ln(129)/8<1`$.
For $`k\in[1/16,1]`$ use $`a=b/k\ge1-t^2`$ and test the second
bound at both ends of the $`a`$ range if the first does not pay.
This is valid with an upper $`V`$ since $`V\ln(1+t/(kV))`$ increases
in $`V`$.

**Remaining orientations.** When $`t<r^2`$ already
$`z_0\ge\eta\ge r/t>1/\sqrt t`$ contradicts $`qz_0<1`$.
In the lens $`t^2\le r,\ r^2\le t`$ put $`z=z_0,\ q_0=q(z)`$.
For $`r\le t`$ the same cleared inequality in (31) gives
$`qW/(tp)\le Z_2\le\eta`$ (if $`Z_1>Z_2`$, use $`Z_2=1/q`$ and
$`p\ge q>1$`). Thus `$p\ge1`$ fails (30), excluding the diagonal.
Otherwise $`q<1,\ W\le p\eta,\ u<\eta(1+p)`$ and failure requires
the **strict reverse** of the first inequality below. For $`r>t`$
it requires the strict reverse of the second:

```math
\begin{aligned}
 r<t:\quad &\frac{q_0}z J_r\left(\eta\frac{1+z}{(1+tz)^t}\right)
                           \le(1+t)/2,\\
 r>t,\ q_0z<1:\quad &\frac{q_0}z(1+aW_0/(2r))\le1,\qquad
 W_0=\frac{tz^2(1+tz)}{q_0+t-btz(1-q_0z)} .                    \tag{32}
\end{aligned}
```

Here are details of the endpoint reduction. For $`r<t`$,
$`sJ_r'(s)\le a/3`$: put $`v=1/s`$ and compare
$`1-(1+v)(1+rv)^{-1/r}`$ with $`av/3`$. When $`av<3`$ differentiate
the log comparison; its sign reduces to $`1-(2-r)v+v^2\ge0`$.
With $`s=\eta(1+p)/(1+tp)^t`$, $`s\ge\eta`$ and
$`s'\le\eta(1-t^2)`$, so $`J_r(s)`$ has derivative at most
$`(1-t^2)^2/3`$. The derivative of $`(1+t)p/(2q(p))`$ through 1
is at least $`((1+1/t)^t-1-t)/(2t)`$ by concavity. This is at least
$`(1+t)b/[4(t+1/3)(1+t/3)]`$ by $`e^u\ge1+u`$ and Jensen in
$`\ln(1+1/t)-\ln(1+t)/t=b\int_0^1(1-s)/[(t+s)(1+ts)]\,ds`$.
It dominates the previous upper since
$`15-40t+40t^3+12t^4\ge3/4-4v+46v^2>0`$ for $`v=t-1/2`$.
For $`r>t`$, $`Z_1=Z_2=z`$; bound $`J_r\le1`$. Both $`q/p`$ and
$`Wq/p`$ decrease. For the latter discard a positive constant to get
$`(1+tp)/[p(1+btz^2)+t(1-bz)p/q]`$; divide by $`p`$ if $`bz\ge1`$,
otherwise differentiate using $`q\ge tp`$ and increasing $`p/q`$.
This proves the two reductions.

### 7.7. Certifying the two inequalities in (32)

Let $`\rho=r/t,\ k=a/b,\ x=tz`$, and

```math
Q(t,x)=\frac t{(1+1/x)^t-1},\quad
 I_t(x)=\int_0^1\frac{1-(1+v/x)^{-b}}b\,dv,\quad
 A_r(s)=\int_0^1[1-(1+rv/s)^{-1/r}]\,dv .
```

Here $`q_0=Q(t,x)`$, $`tz/q_0=1-b I_t(x)`$,
$`J_r(s)=1-aA_r(s)`$. After multiplying the gaps in (32) by
$`z/q_0`$ the signs to check are
$`1-(1+t)I_t(x)+2tk A_r(s)\ge0`$ and
$`2(1-I_t(x))\ge W_0/\eta`$, respectively. This removes a
vanishing factor. $`I_t`$ increases in $`t`$ and decreases in $`x`$;
$`A_r`$ decreases in both arguments by the integral forms. At 1
use $`I_1(x)=(1+x)\ln(1+1/x)-1,\ A_1(s)=1-s\ln(1+1/s)`$.

For $`t\le2^{-12}`$ write $`L=\ln(1/t)>8`$ and use
$`1+\ln v\le H(v)\le1+\ln(1+v)`$. In the first orientation
$`G(\rho/3)/r=H(3/r)/3-H(1/(3t))<0`$ since $`r\ge t^2`$.
Thus $`z>\rho/3`$, $`q_0\le1/L,\ s\le\rho(1+z)`$, giving
$`q_0 J_r(s)/z\le(4+3t)/L<(1+t)/2`$.
In the second, $`z\ge1`$ and $`v=t\ln(1+1/x)\le t(L+1)<1/256`$,
so $`z<1/q_0\le(L+1)/(1-v)<2L`$.
Therefore $`x<1/128,\ x/q_0<1/20`$ using decreasing
$`e^{-L}L(L+1)`$. Also $`r>5x/8`$: otherwise the zero gives
$`1+L-\ln(2L)\le H(1/x)\le(5/8)(1+L+\ln2)`$,
impossible from $`L=8`$ onward. Using $`q_0/z\le1/L`$ and the
denominator of $`W_0`$ at least $`q_0-x`$ bounds the second left
side by $`1/8+(4/5)(1+1/128)/(1-1/20)<1`$.

For $`t\in[l,h]\subset[2^{-12},1]`$ the following are the
closed-box tests. In the first orientation subdivide
$`\eta\in[2^{-13},1]`$, intersecting with $`\eta\ge l/(1+l)`$.
Use $`\rho=\eta/(1-t+t\eta)`$, $`k=1/(1-t+t\eta)\le1+t`$.
Certify a lower $`p>0`$ on $`z`$ by an upper bound of zero on
either expression

```math
G(p)/t=pH(1/(tp))-\rho H(p/(t\rho)),\qquad
 G(p)/b=k\frac{H(p)-rH(p/r)}{1-r}-\frac{H(p)-H(tp)}{1-t}.
```

The two secants decrease in their subscript by averaging
$`\ln(1+p/v)`$ and $`p\ln(1+1/(vp))`$ up to 1. Use
$`s\le S=\eta_+(1+\eta_+)/(1+l\eta_+)^l`$.
For $`h\le1/2`$ check $`2Q(l,hp)J_{r_+}(S)\le(1+l)p`$ using
decreasing $`q(z)/z`$ and decreasing $`Q`$ in its first argument;
otherwise use $`1+2lk_- A_{r_+}(S)\ge(1+h)I_h(lp)`$.

In the other orientation $`tz^2<1`$ permits $`z\in[u,v]\subset[1,64]`$.
Set $`M(y)=(1+1/(hy))^h-1`$, $`B=lu/M(u)`$ and
$`m=\max(0,1/(vM(v))-1)`$. These respectively lower-bound $`q_0z`$
and $`q_0/(tz)-1`$, since $`t\ln(1+1/(ty))`$ increases in $`t`$ and
$`yM(y)`$ increases. Discard $`B\ge1`$ or $`lu^2\ge1`$.
By rearrangement

```math
W_0=\frac{z^2}{1+\frac z{1+tz}(q_0/(tz)-1+bq_0z)}
 \le W_+=\frac{v^2}{1+\frac u{1+hu}(m+(1-h)B)} .
```

Require $`P=2(1-I_h(lu))>0`$. If $`W_+\le P`$ use $`\eta\ge1`$.
Otherwise it suffices that $`\rho\ge c=W_+/[P+l(W_+-P)]`$.
Test $`uH(1/(hu))\ge cH(v/(lc))`$ at the zero, using the
increasing perspective $`\rho H(y/(t\rho))`$. Failure of any
test means subdivision, never acceptance.

The reader closes respectively 168 boxes for Section 7.4,
$`(2764,12,16,6,6851)`$ for the two sides and tails in Section 7.5,
$`(115,41)`$ for (27) and the small $`r`$ test, and $`(1621,2079)`$
for (32). Thus no positive maximum of (23) exists. Extend to the
closed strength and price cube by continuity, increasing each line
by the uniform change in $`g_\lambda`$ before taking the limit.
