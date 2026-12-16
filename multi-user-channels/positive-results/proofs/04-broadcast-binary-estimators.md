# Binary-input broadcast channels: a rate and two estimates

For a binary-input broadcast channel with two independent private
messages and arbitrary finite outputs, **one-use Marton coding loses
less than 0.00999 bit/use** from the operational sum capacity. On
rational channel tables, a **sum estimate** has absolute error below
0.005 bit/use. A separate **region estimate** has Hausdorff error at
most 0.003495 bit/use in the coordinate maximum norm. Neither estimate
is a coding guarantee.

| Question | Uniform guarantee | Evidence |
|---|---|---|
| What can be sent? | $`0\le C_\Sigma-M_1<0.00999`$; also $`M_1\ge(9751/10000)C_\Sigma`$. | Achievable one-use inner bound and all-length converses [S, R]. |
| Can one exhibit an operating point? | On rational rows a cloud with at most four labels and a rational rate pair retain the strict additive guarantee. | Section 4, including allocation and rounding. This specifies a coding distribution, not a finite codebook. |
| What can be computed about the sum? | The midpoint of a certified capacity bracket has error $`\le 0.0049955001<0.005`$, including numerical error. | Fixed accuracy [S], not an achievable increment above $`M_1`$. |
| What can be computed about the whole region? | $`d_{H,\infty}(\mathcal C,(\mathcal T+\mathcal Q)/2)\le699/200000=0.003495`$. An inner-support-only implementation is given below. | Both receiver priorities and **all** normals [F, W, E, P]; not a consequence of the sum row. |

**Scope.** A memoryless binary input, arbitrary finite marginal output
alphabets (possibly unequal, with zero entries), no feedback, assistance
or input cost, separate decoders, vanishing average error. No symmetry,
lower bound on signal strength, or restriction on the likelihood ratios.
The inequalities apply also to real transition probabilities; the algorithms
use explicitly given rational rows. All rates are in bits per channel use.
The decimals are uniform bounds, **not known sharp constants**.

The coding theorem, randomized time division, the one-use binary satellite
inequality, concave-envelope evaluation and UV outer bounds are prior
work [1-7, 10], as is the use of auxiliary receivers to bound operational
rates [8, 9]. In particular, the reduction to randomized time division
is classical for **the entire one-use Marton region** [3], not just
the sum [4, 5]. The new numerical results are the uniform comparisons,
with computer-assisted finite inequalities and analytic transfers. They
are not Lean 4 proofs. The midpoint operations are elementary; the work
is in certifying their respective widths. Section 7 gives a separate
analytic output-reduction result.

**What is ruled out?** No sequence of reliable codes in this class can
beat $`M_1`$ in limiting sum by 0.00999 bit/use. Strict suboptimality of
Marton for some unrestricted broadcast channels [13] does not supply
a binary-input counterexample. The bounds here imply neither a positive
binary-input gain over Marton nor universal equality.
General evaluation of $`C_\Sigma`$ or $`\mathcal C`$ to *arbitrary requested*
accuracy is not settled in either direction by these fixed accuracies.

## 1. The achievable benchmark and a computable inner support

Let $`\mathcal C`$ be the closed private capacity region, $`h_K(w)=\sup_{r\in K}w\cdot r`$,
and $`C_\Sigma=h_{\mathcal C}(1,1)`$. Write $`M_n`$ for the optimized
cloud-inclusive Marton sum **per block** on $n$ copies. With cloud $T$,
satellites $U,V$ and $`(T,U,V)-X^n-(Y^n,Z^n)`$ its objective is

```math
\min_{R=Y,Z} I(T;R^n)+I(U;Y^n\mid T)+I(V;Z^n\mid T)-I(U;V\mid T).
```

Coding on superletters gives $`M_n/n\le C_\Sigma`$. Conversely take the
independent messages of a reliable code as satellites with a constant
cloud and apply Fano's inequality, giving $`C_\Sigma=\sup_n M_n/n`$.
A joint decoder can recover both messages, so $`C_\Sigma\le\log_2 2=1`$.
The supremum identity gives no stopping length. In particular, $`M_1`$ uses a
one-use distribution in an asymptotic coding theorem, not a blocklength-one
reliable code.

For $`p=\Pr(X=1)`$ put $`y(p)=I_p(X;Y)`$, $`z(p)=I_p(X;Z)`$ and $d=y-z$.
Let $`Hf(q)=\sup_{\mathbb E P=q}\mathbb E f(P)`$ be the least concave
majorant in the prior. A single linear reward needs at most two posterior
priors. This does **not** restrict an optimal unpriced cloud to two letters.

Color each posterior by one receiver, giving it satellite $X$ and giving the
other a constant. Write $`\pi_Y,\pi_Z`$ for the two subprobability measures,
whose sum has mass one and mean $q$. Write $`\pi_Y f=\int f\,d\pi_Y`$.
The same cloud has two sum bounds and individual caps

```math
B_1=y(q)-\pi_Z d,\quad B_2=z(q)+\pi_Y d,\quad
D=y(q)-\pi_Z y,\quad D'=z(q)-\pi_Y z .
```

Let $`\mathcal T`$ be the closed convex downward region of these trials,
including either unicast. This is randomized time division: the choice
of recipient is in the cloud, not a predetermined schedule. At one
binary input letter the satellite
inequality [4] bounds the conditional satellite sum at each prior by
$`\max(y,z)`$, attained by the better color. Thus $`h_{\mathcal T}(1,1)=M_1`$.
It would be incorrect to apply that inequality to the $2^n$ inputs of a
superletter, or to treat a price on the cloud information [5] as a
weight on the two message rates.

For $`0\le t\le1`$ a trial scores $`(1-t)D+t\min(B_1,B_2)`$ in direction
$`(1,t)`$ [F, T]. If $`D\le\min(B_1,B_2)`$ the corresponding corner is feasible:
$`D+D'-B_1=z(q)-(\pi_Y+\pi_Z)z\ge0`$, and likewise for $`B_2`$.
Otherwise unicast $`y(q)`$ dominates the score. The score also bounds
the trial's polygon support from above, by pricing the first cap at
$1-t$ and the sum at $t$. Hence maximizing scores gives the exact
support of $`\mathcal T`$.

**Why this also computes the full one-use support.** Here is a short
private-message proof [D] of the reduction in [3]; the sum calculation
alone would not suffice. In one cell of a general Marton cloud,
omit conditioning on that cell and set
$`k=I(U;Y)+I(V;Z)-I(U;V)`$. If $`k\le y(p)`$, assign $X$ to $Y$.
Neither sum bound nor the prioritized individual cap falls. Otherwise
[4] gives $`k\le z(p)`$. Reveal $U$ in the cloud in this cell and assign
each conditional input to $Z$. The prioritized cap keeps $`I(U;Y)`$;
the new contributions to the two sum bounds, including the extra
cloud information, are

```math
I(U;Y)+I(X;Z\mid U)\ge k,\qquad
I(U;Z)+I(X;Z\mid U)=z(p)\ge k .
```

The first inequality uses
$`I(V;Z)-I(U;V)\le I(V;Z\mid U)\le I(X;Z\mid U)`$.
The other individual cap need not be preserved: the polygon or unicast
argument just given suffices. Apply this to every cell and repeat for
the other priority. Thus $`\mathcal T=\mathcal M_1`$, the full convex
one-use private Marton region. No weighted satellite inequality or
all-length optimality is assumed. Only $`\mathcal T\subseteq\mathcal C`$
and the sum equality are needed for the estimates.

Pricing the minimum gives

```math
\begin{aligned}
h_{\mathcal T}(1,t)
 &=\min_{0\le\beta\le t}\max_{0\le q\le1}
 \{(1-\beta)y(q)+\beta z(q)+H\max(A_\beta,B_\beta)(q)\},\\
A_\beta&=(t-\beta)z-(1-\beta)y,\qquad B_\beta=\beta d .
\end{aligned}\tag{1}
```

Indeed the priced score is concave in the colored law, including its
mean, and affine in $`\beta`$. Minimax [11] applies on compact convex domains
(equivalently, separate the downward convex hull of the two bills).
Then maximize over colors and splits at fixed mean. For the opposite
priority exchange the receivers. Taking $`t=1,\ \lambda=1-\beta`$ gives

```math
M_1=\min_{\lambda\in[0,1]}\max_q
\{\lambda y(q)+(1-\lambda)z(q)+H\max((1-\lambda)d,-\lambda d)(q)\}.
\tag{2}
```

## 2. An upper bound on actual codes

Write $`u_Y=y,u_Z=z`$ and $`\bar s`$ for the opposite receiver. For any
physical test channels with profiles $`f_s`$ and refinements $`g_s`$
retaining the coarse reports, take $`w_Y=w,\ w_Z=1-w`$, $`0\le w\le1`$.
At the **same** time-averaged code prior $q$, the packing information
$`P=\sum_s I(J_s;R_s^n)/n`$ of the two independent messages $`J_s`$
obeys both directional bounds $`F_Y=y+H(-d), F_Z=z+Hd`$ and the ordered
comparison [W, R, S]

```math
\begin{aligned}
V_w=\sum_s\big[ &(1-w_s)u_s+
 H\{w_s(u_s-f_s)+H[w_s(f_s-u_s)+H((1-w_s)(g_s-u_s))]\}\\
 &+H((1-w_s)(f_{\bar s}-g_s))\big].
\end{aligned}\tag{3}
```

Here a profile inside $`D_f^J`$ denotes its corresponding observation:
$`D_f^J=I(X^n;O_f^n\mid J)/n`$, with the superscript omitted for no
conditioning. Independence and the encoder Markov chain give

```math
n(D_f^{J_Y}+D_f^{J_Z}-D_f)
=I(J_Y;J_Z\mid O_f^n)+I(X^n;O_f^n\mid J_Y,J_Z)\ge0 .
```

This includes randomized encoders. Add these normalized charges with
weights $`w_s`$ to $`P=\sum_s(D_{u_s}-D_{u_s}^{J_s})`$. The result is the
sum over $s$ of

```math
\begin{aligned}
 &(1-w_s)D_{u_s}+w_s(D_{u_s}-D_{f_s})
 +w_s(D_{f_s}^{J_s}-D_{u_s}^{J_s})\\
 &\quad +(1-w_s)(D_{g_s}^{J_s}-D_{u_s}^{J_s})
 +(1-w_s)(D_{f_{\bar s}}^{J_s}-D_{g_s}^{J_s}).
\end{aligned}
```

Switch one site at a time in each difference, using the same off-site
observations on its two sides. At a uniform site, the first three
differences use native past and coarse future, then disclose $`J_s`$,
then refine that future. Their conditional priors form a martingale.
Taking conditional concave majorants from the innermost switch outward
gives the nested term. The crossed switch has its own majorant. Bound
the bare term by subadditivity and concavity. Giving one message to
the opposite decoder and switching the remaining conditional difference
gives the two directions. Fano's inequality transfers these bounds to
the reliable limit. In particular, with

```math
B_{\rm eq}=\sup_q\min\{F_Y(q),F_Z(q),\inf_{f,g}V_{1/2}(q)\},
\qquad C_\Sigma\le B_{\rm eq}.
```

The infimum is over actual ordered experiments, not arbitrary functions.
At a fixed root a posterior tree's score before maximization is linear
in its profiles. Mixing whole experiments with visible tags is legal;
subtracting separately optimized bounds is not.
The single common test is included: take $`f_s=g_s=j`$ for both arms.
The two innermost roofs collapse since
$`H[wa+H((1-w)a)]=Ha`$ for $`0\le w\le1`$, by concavity of $Ha$ and
the lower bound $`H((1-w)a)\ge(1-w)a`$.

## 3. Uniform additive loss

### The two finite comparisons

The following are the computer-assisted inputs, not consequences of
the one-letter evaluation theorem.

1. **All strengths** [R, Theorem 1 and Sections 1-6]. For all pairs of
   binary-input experiments, $`M_1\ge(9751/10000)B_{\rm eq}`$. The two
   covers have 15,249 and 14,399 paid leaves. This is a lower guarantee,
   not a sharp ratio. The obstruction to 98% for the equal-share
   *comparison* in [R] is not a counterexample for operational capacity.
2. **High strength on a physical grid** [S, Sections 2-4, 8]. Let a
   column have rows $`c(1-v),c(1+v)`$ and let every tilt belong to
   $`\{\pm[1-(1-i/J)^2]:0\le i\le J\}`$. Sort by the stronger fair-input
   information $m$ and write the weaker as $rm$. For $`m\ge19/64`$ and
   $`5/8\le r\le1`$, $`P\le M_1+99/10000`$. At $r=5/8$ even strong
   unicast plus $99/10000$ suffices. There are complete covers for
   $J=256$ and $264$ (96,434 and 98,698 paid leaves, respectively).

Each run below is a complete cover, not a disjoint sector of the other
run. For a given comparison the two implementations share proposal
ideas but check different meshes. The last column reports a downward
rounding of the minimum slack in the respective normalized payment,
not a further operational improvement.

| Comparison | Mesh | Paid leaves | Minimum rounded slack |
|---|---|---:|---:|
| Ratio [R] | Triangular prior, 321 signed shapes | 15,249 | $107961/2^{30}$ |
| Ratio [R] | Square prior, 289 signed shapes | 14,399 | $819795/2^{33}$ |
| Additive [S] | Triangular prior, 513 signed tilts | 96,434 | $33247/2^{30}$ |
| Additive [S] | Square prior, 529 signed tilts | 98,698 | $256501/2^{33}$ |

**What the finite checks certify.** With $`\ell(x)=x\log_2 x`$,
$`\ell(0)=0`$, define

```math
k_v(p)=(1-p)\ell(1-v)+p\ell(1+v)-\ell(1+(2p-1)v),\qquad D(v)=k_v(1/2).
```

Dropping null columns gives $`\sum c=1,\ \sum cv=0`$ and profile
$`\sum c k_v`$. In units of its fair height $`m_s>0`$ each arm is a mixture
of $`k_v/D(v)`$ with weights $`\sigma_v=cD(v)/m_s`$ for nonzero $v$.
On the left half $`-(k_v/D(v))''(p)\le4/p`$, since
$`D(v)\ge v^2/(2\ln2)`$; reflect on the right. Triangular prior knots
$`i(i+1)/(2N(N+1))`$ with $N=100$ and square knots $`i^2/(2N^2)`$ with
$N=116$ give respective unit-height chord allowances $`3/(2N(N+1))`$
and $`3/(2N^2)`$. Compare with $`-4p\ln p`$: the first panel costs at most
$4$ times its length divided by $`\mathrm e`$, the next one (two for
square knots) use a midpoint tangent, and the curvature bound times
squared length over eight suffices thereafter. Only positive profile
terms pay this upward error; each nested roof is monotone and commutes
with constant shifts. Thus a unit allowance $e$ charges $`(1+r)e`$ to
either directional price in strong-height units. At $w=1/2$, (3) costs
$`e\sum_s(2u_s(1/2)+2f_s(1/2)+g_s(1/2))/(2m)`$ in those units.
The lower trials use actual grid priors and need no such charge.

For the ratio certificate a *common* interpolation of the normalized
columns works at all prior knots, with error at most $35/10^6$.
The two constructions first interpolate $`k_v\ln2/v^2`$ and
$`D(v)\ln2/v^2`$ on signed square pole-distance meshes of resolutions
$960,1296$, respectively. The absolute power-series coefficients at
degree $j$ are bounded by $`1/[(j+1)(j+2)]`$. Thus the second derivative
is bounded by $`1/(1-|v|)`$ on each half; the pole panel uses the
$`x\ln x`$ chord directly. The interpolation error in each series is at
most $`9/(8J^2)`$; the denominator is at least $1/2$ and the ratio at
most two, giving $`27/(4J^2)`$ before the subsequent finite compression.
The readers check the remaining error on every fine knot. The normalized
angular coordinates do not themselves pay for physical tests: for each
common slope $`\gamma`$,
$`\sum_{v\ne0}\sigma_v(1+\gamma v)/D(v)\le1/m_s`$ by mean zero.
For each retained column take a lower bound for this cost over the
tilts assigned to it, then minorize these discrete costs by one affine
function of the shape coordinates. In particular, when $`1+\gamma v<0`$
the bound $`-(\ln2)\gamma^2/2`$ follows by completing the square and
using $`D(v)\ge v^2/(2\ln2)`$. A reserve no larger than that affine
function at each corner is therefore affordable **on average**.

Here is how the angular interpolation works [R, Section 4]. For three
rational column labels with means $`x,v_0,w_0`$, build a convex minorant
$`V_{\ast}(x)\le v_0\le1`$ and a convex lower and concave upper envelope
$`W_-\le w_0\le W_+`$ in $`(x,v_0)`$. Each is a fixed maximum of affine
minorants or minimum of affine majorants verified on every column.
Use the two fractional positions between these bounds as coordinates
(zero if redundant). On a box, at the two $x$ endpoints use one
minorant in the lower fractional $`v_0`$ bound and $`V_{\ast}`$ in the upper;
convexity brackets the true $`v_0`$ after interpolation. On the four
resulting points select planes $`l\le W_-`$ and $`h\ge W_+`$ and take
$`e_-=\max(W_--l)`$, $`e_+=\max(h-W_+)`$. Both maxima suffice throughout
the hull by convexity. For a fractional interval $[a,b]$ in $`w_0`$ use
$`(1-a)l+a(h-e_+)`$ below and $`(1-b)(l+e_-)+bh`$ above. This gives one
set of nonnegative weights on eight corners representing all three
means. The construction is per arm, not per prior.

For the additive grid use raw moments of mass $`c/m_s`$, **including**
zero tilts, of $`(1,v,D(v),X_v,V_v,R_v)`$, with three rational labels.
Every proposed bounding plane has its intercept recomputed on the
entire signed dictionary. For example, if
$`k_v(p)\le b+a v+d_0D(v)+e_1X_v+e_2V_v+e_3R_v`$ at every signed
tilt, the corresponding unit ordinate is at most
$`b/m_s+d_0+e_1 \xi_s+e_2 \nu_s+e_3 \zeta_s`$, where the last three variables
are the label moments. The term $a v$ vanishes **before** forming
any boxes. The two arms share the coordinate $L=1/m$.
Their masses are $L,L/r$; on radial corners with weights $`\alpha_i`$
the weak-arm unit weights are $`\alpha_i r_i/r`$, giving mean
$`\sum_i(\alpha_i r_i/r)(L_i/r_i)=L/r`$. Restoring the factor $r$
therefore gives the same interpolation weights. Upper and lower affine
envelopes enclose the odd and even coordinates and, when used, the
extra skew coordinate. In detail, normalize the magnitude of the odd
coordinate by a fixed concave upper envelope in $`L_s`$. Use that
envelope at the inner end of its fractional interval and one affine
majorant at the outer end. For the even coordinate between a convex
lower and concave upper envelope, use the lower fraction with a
minorizing plane and the full upper envelope, and the upper fraction
with the full lower envelope and a majorizing plane. Jensen's inequality
brackets both coordinates after interpolation. The skew coordinate
can use two affine bounds on the preceding coordinates. Their
interpolation is common to every prior knot.

A formal corner need not be a channel. Take the adverse bound
for each signed occurrence *before* interpolating, and maximize an upper
tree only after preserving this inequality. The physical test mass
averages to at most $mL=1$ per arm. The high-strength roots cover
$`1\le L\le7/2`$, both signs up to simultaneous input reflection, and the
entire stated ratio interval, with a separate unicast-only seam.
In particular the middle band $`5/4\le L\le19/8`$, $`29/32\le r\le1`$
uses every pair of odd-magnitude intervals cut at $1/2$ and $3/4$
in the positive quadrant, and the two opposite-sign quadrants. The
complement uses the low and high $L$ strips for $`r\ge7/8`$ and the
full $L$ range below $29/32$. Overlap is harmless.

For both comparisons a reserved experiment can put mass fractions
$`b/(a+b),a/(a+b)`$ at tilts $a,-b$ and split each to two neighboring
coarse knots of the same mean. A negative coarse tilt $-v$ may then
split to $-1$ with probability $v c$ and otherwise to a pair of mean
$`-v(1-c)/(1-vc)`$, $`0\le c\le1`$. Omit a zero-mass branch. Retain the
coarse report and fill unused mass with uninformative outputs. This
is a physical refinement, even if the budget at a formal corner alone
would not be physical.

In either certificate, on each closed cloud-price interval one probability
vector on pairs of trials and upper rows must work at **both ends and
all corners**. In strong-height units the tested scores are
$`\lambda B_1^-+(1-\lambda)B_2^- - \alpha U^+`$, with
$`\alpha=9751/10000`$ and required mixture score at least zero for the
ratio, or $`\alpha=1`$ and score at least $-99L/10000$ for the grid.
The uppers include mixtures of the directions at a common root and (3).
Two additional grid actions use actual single-color chords: the all $Z$
chord for $`H(-d)(q)`$ pays $`(F_Y(q),z(q))`$, at least
$`(P,P-\max d)`$ by the other direction, and the reverse chord gives the
opposite comparison. These are trial deficits, not new upper bounds.
Affinity in price, common interpolation and separation of the two
cloud bills now give the stated comparisons. Both children of each
domain split are required. Q80 integer intervals and directed MPFR-256
arithmetic enclose the inputs; integer inequalities, not the floating
proposals or the counts of leaves, determine acceptance.

### Transfer to arbitrary output alphabets

Split each tilt to its two adjacent signed grid points preserving its
mean, retaining the old output tag [A, S]. Forgetting the refinement recovers
the original channel. Consequently $`C_\Sigma(W)\le C_\Sigma(\widehat W)`$.
This is the garbling order of experiments [12]; the two marginals can
be treated separately because the individual decoding errors depend
only on them and their sum upper-bounds the joint error.
The profile increment is a conditional information, nonnegative and
concave in the prior, zero at both endpoints, hence bounded by twice
its fair value. Since $`D''(v)=1/((1-v^2)\ln2)`$, on positive grid panels
at pole distances $`j^2/J^2,(j+1)^2/J^2`$, $`j\ge2`$, the fair chord
cost is at most $`25/(32J^2\ln2)`$. For $j=0,1$ compare with $`x\ln x`$
after rescaling pole distance by $J^2$. Before division by $`J^2\ln2`$
the costs are bounded by $`1/\mathrm e`$ and the larger of
$`3/2-\ln(5/2),4\ln(8/5)-3/2`$ (tangent at $5/2$). Reflect on the
negative side. All these fair costs are below $`6/(5J^2)`$. Each cloud
bill increases by at most the sum of the two maximum increments, so

```math
M_1(\widehat W)-M_1(W)\le24/(5J^2).
```

Sort the **refined** arms. A null arm gives unicast. At high strength
below the ratio seam, visibly mix the weak arm with a noiseless read
until its fair height is $5m/8$. This is an upgrade still on the grid
and does not change strong unicast. The seam bound therefore applies.

For $`m\le19/64`$, every normalized profile lies between the two pole
profiles $`-2p\log_2 p`$ and $`-2(1-p)\log_2(1-p)`$. Indeed, integrating
the negative prior curvature with $`G(p,x)=\min(p,x)-px`$ expresses
$`k_v(p)/D(v)`$ as the expectation of $`G(p,x)/G(1/2,x)`$ under density
proportional to $`G(1/2,x)/(1+(2x-1)v)`$. For $`p\le1/2`$ the quotient
is nonincreasing in $x$ and the density shifts left in likelihood-ratio
order as $v$ increases. Reflect for the other half. The maximum pole
value is $`2/(\mathrm e\ln2)<17/16`$. Their absolute contrast is below
$9/20$: on $[0,1/2]$ the positive difference is concave, and its tangent
at $1/6$ has negative slope and intercept $`2(1/3-\ln(6/5))/\ln2<9/20`$.
At fixed normalized profiles the half-price upper from (2), divided by
$m$, is convex in $r$; at zero it is at most $17/16$ and at one at most
$17/16+9/40$. Thus the ratio comparison gives

```math
C_\Sigma-M_1\le\frac{249}{9751}M_1
\le\frac{249}{9751}\frac{19}{64}\left(\frac{17}{16}+\frac9{40}\right)
=\frac{487293}{49925120}<0.0099
```

on this low-strength branch. Combining all branches and undoing the lift,

```math
0\le C_\Sigma(W)-M_1(W)\le0.0099+\frac{24}{5\cdot256^2}<0.00999 .
\tag{4}
```

This improves the earlier 0.013345 operational ceiling in [E, P],
without replacing operational capacity by the UV sum or a single-genie
functional. A lower obstruction for such an outer functional need not
be an achievable gain [9, G].

## 4. A terminating sum estimator

On rational rows use the triangular prior mesh above with $N=2048$
and its reflection. The chord deficit of either physical profile is
bounded by that of binary entropy by data processing on the mixture
of the two endpoint priors. On the left half the curvature is at most
$3/p$. Comparison with $`-3p\ln p`$ on the first panel and the curvature
bound on each later panel give $`\delta=3/(2N(N+1))`$; reflect.
Enclose the two profiles at knots within $`\tau=2^{-48}`$. For example,
reduce each positive integer logarithm by a power of two, then use
$`\ln((1+x)/(1-x))=2\sum_{j\ge0}x^{2j+1}/(2j+1)`$ with $`0\le x\le1/3`$.
After 28 terms the omitted tail is at most
$`2x^{57}/(57(1-x^2))`$. A zero summand costs exactly zero.

More explicitly, for a column $`(u/d_0,v/d_0)`$ and prior $k/P$ set
$`a=(P-k)u`$, $b=kv$. Its contribution times $`Pd_0`$ is
$`a\log_2(Pu)+b\log_2(Pv)-(a+b)\log_2(a+b)`$. The exponent in range
reduction is an exact integer. At scale $2^{80}$, rounding the
successive odd powers outwards gives interval widths at most three
ticks by the contraction $`x^2\le1/9`$. Each of 28 terms then costs at
most eight ticks and the final tail at most one. Dividing by the
enclosed $`\ln2>2/3`$ gives fewer than 1,024 ticks of uncertainty in
each log. The positive and negative coefficients separately sum to at most
one after normalization over columns. Thus rounding the midpoint of
the ordinate interval to the nearest multiple of $`\tau`$ and clipping
to $[0,1]$ meets the tolerance independently of the output count.

For each price in (1) take the upper hull of the larger of the two
rewards at the knots. The maximum of two affine interpolants is below
the interpolant of their maximum. The hull and joined root term are
piecewise affine, so only knot roots are needed. Each envelope
trial at a knot is a genuine posterior split. At fixed price the mesh
therefore costs $`3\tau`$ on either side and at most $`2\delta`$ extra on
the upper side (root and positive child term). The mesh maximum is a
convex maximum of lines in $`\beta`$ with slopes $`\pi d-d(q)\in[-2,2]`$
when nodal values are clipped to $[0,1]$. Bisect by the sign of any
active slope, retaining a minimizer, for 26 steps on $[0,t]$. At the
left endpoint of the last interval the mesh value $v$ gives the bracket
below. The lower endpoint includes an extra $`3\tau+10^{-10}`$ for the
explicit rate pair constructed next:

```math
[v-2t/2^{26}-6\tau-10^{-10},\ v+3\tau+2\delta].
```

Its width is below $10^{-6}$. Intersect with $[0,1]$. At $t=1$ this
encloses $`M_1`$ in $[l,u]$.

**An achievable output.** Keep the two maximizing knot splits from
the final price endpoints at $t=1$. Color each atom by its larger
tabulated ordinate. The two lines are $`B_1+\beta(B_2-B_1)`$ with
tabulated slopes $`s_l\le s_r`$. If $`s_l\ge0`$, use the left trial;
if $`s_r\le0`$, use the right one. In the former case the left endpoint
is zero; in the latter the right endpoint is one or the slope is zero.
Otherwise mix them with left mass $`s_r/(s_r-s_l)`$. The averaged line
is then constant. Evaluated at the right endpoint it dominates the
left trial there, so both averaged bounds are at least $v-2/2^{26}$.
The same lower bound holds in the endpoint cases.

Put the trial index **inside** the cloud, not in a time share of
already minimized rates. Concavity at the mixed root makes each true
sum bound at least its tabulated average minus $`3\tau`$, and each true
cap at least its average minus $`2\tau`$. Also the *tabulated* caps sum
to at least either tabulated sum bound minus $`2\tau`$, by the two
concavity identities in Section 1. Thus the two averaged caps, each
reduced by $`2\tau`$ and clipped below at zero, together fund at least
$`v-2/2^{26}-6\tau`$. Rounding both down in units $`1/(2\cdot10^{10})`$
loses at most $10^{-10}$. Allocate the rounded sum
$`R=\lfloor 10^{10}l\rfloor/10^{10}`$ to $Y$ up to its safe cap
and the remainder to $Z$. This gives a rational law on at most four
cloud labels and an achievable rate pair in the closure sense. By (4),

```math
C_\Sigma-R\le0.0099+\frac{24}{5\cdot256^2}+10^{-6}+10^{-10}
=0.0099742422875<0.00999 .
```

The relative guarantee is for $`M_1`$, not for an absolutely rounded
rate on an arbitrarily weak channel.

**A numerical output.** Return the midpoint of

```math
\left[l,\ \min\{1,u+0.00999,10000u/9751\}\right].
```

Even rounding the two endpoints outwards to multiples of $10^{-10}$
costs at most
$`(0.00999+0.000001)/2+10^{-10}=0.0049955001<0.005`$
in total midpoint error. The lower endpoint is an achievable sum
in the closure sense; **the midpoint may exceed capacity**. For example,
take two erasure channels revealing the input with probabilities $1/4$
and $3/4$. The stronger receiver can simulate the weaker, so by unicast
and joint decoding $`C_\Sigma=M_1=3/4`$. Even with $l=u=3/4$, the displayed
rule returns $0.754995$. More precision in (1) computes the inner support
more accurately, not an arbitrarily small operational gap. The later
solver [L, Section 1] uses a finer, signal-scaled interval and additional
optional upper bounds. None is needed for the strict 0.005 target.
At these fixed tolerances the number of knots and price steps is
independent of the input. The common row denominator has bit length
at most the sum of the input denominator lengths. The indicated exact
arithmetic therefore takes polynomial time on explicit binary-encoded
rational tables; this is not a complexity bound uniform in precision.

## 5. Why the region estimate needs a different proof

At each prior $q$, require one UV law [7]. In terms of its two posterior
laws $`\pi,\nu`$ of the same mean $q$, the constraints are

```math
\begin{aligned}
 R_Y&\le y(q)-\pi y,& R_Z&\le z(q)-\nu z,\\
 R_Y+R_Z&\le y(q)-\pi d,& R_Y+R_Z&\le z(q)+\nu d .
\end{aligned}
```

The laws can be coupled conditionally independently given the input.
In the code converse choose a uniform site $i$ and the history
$`(Y^{i-1},Z_{i+1}^n)`$. Let $`\pi,\nu`$ be the posterior laws after
disclosing the site and history together with $`J_Y,J_Z`$, respectively.
Forward and reverse chain rules give the individual caps. For the
first sum bound give $`J_Y`$ to the other decoder, obtaining
$`P\le D_y+D_z^{J_Y}-D_y^{J_Y}`$. Switch the conditional difference
using exactly this history and bound $`D_y\le y(q)`$. The other sum
bound follows with $`J_Z`$. In particular these are **simultaneous**
conditions, not two independently optimized UV sums.

Intersect with the ordered sum and weighted cuts of [W, E]
at that **same** $q$, for **both** priorities, and only then take
the closed convex hull over $q$ to define $`\mathcal Q`$. Include every
physical test used in the certificate. For example, for $`(1,t)`$ add
$`(1-t)`$ times the $Y$ packing term to $t$ times the word comparison.
One may retain $`-(1-t)D_y^{J_Y}`$ by subtracting $`(1-t)y`$ at either
message-conditioned native edge *before* taking its roof, **once**.
Indeed the chain rule for $`D_y^{J_Y}`$ conditions on native past and
message; additionally disclosing the off-site future can only decrease
the marked information by conditional concavity. The UV converse, like
the word bounds, uses the code's time-averaged input prior: include the
uniform time index in the auxiliaries. Taking a convergent subsequence
of priors and posterior laws gives a common root in the reliable limit.
Thus

```math
\mathcal T\subseteq\mathcal M_1\subseteq\mathcal C\subseteq\mathcal Q ,
```

where $`\mathcal M_1`$ is the full one-use Marton region with time sharing.
The inner trial may choose a different root from the code.

**Small normals.** At fixed $q$ combine the UV individual cap and
the two sum cuts with second sum weight $`\beta/t`$ for $t>0$. The
priced upper has the root term of (1) and *separate* roofs
$`HA_\beta+HB_\beta`$. The defect
$`Hf+Hg-H\max(f,g)`$ at $q$ cannot increase on subtracting a
nonnegative concave tax from either reward [F, Section 3].
To see this, vary the tax multiplier. Each right derivative is minus
the least expected tax among maximizing splits, paid only by the taxed
color. If the combined roof equals either single roof, choose that
color's optimizer. Otherwise a supporting line has mixed contacts
$l<q<r$. If the taxed color touches at $l$, a two-point optimizer of
its separate roof cannot extend strictly left of $l$: its affine
segment would then touch the dominating line internally and coincide
at $q$. A concave nonnegative tax $`g_0`$ therefore costs the separate
optimizer at least $`(1-q)g_0(l)/(1-l)`$, no less than the combined cost
$`(r-q)g_0(l)/(r-l)`$. Reflect for a right contact. Integrate the
nonpositive derivative of the Lipschitz defect.

Apply this with $`A_\beta=-(t-\beta)d-(1-t)y`$ and the minimizing
price in (1). Homogeneity, including the exact unicast axis, gives

```math
h_{\mathcal Q}(1,t)-h_{\mathcal T}(1,t)
\le t\sup_{q,\lambda}
\{(1-\lambda)Hd(q)+\lambda H(-d)(q)
 -H\max((1-\lambda)d,-\lambda d)(q)\}\le t A,
\quad A=\frac{1133118}{2^{26}} .
\tag{5}
```

The last inequality is a separate contact certificate [W, Section 1].
On the polygonal grid a maximum occurs at a vertex of a separate roof:
between such vertices the negative combined roof is convex. Exchange
colors and reflect to reduce to a first-roof contact on $`q\le1/2`$.
For each box of opposite chord ends $`[l,h]\times[r,s]`$ and cloud prices
one common colored split $`(\pi_0,\pi_1)`$ of mean $q$ lower-bounds the
combined roof. Write $`C_{ij}`$ for chord evaluation at $q$ and put
$`V_v=(1-\lambda)(k_v(q)-\pi_0 k_v)+\lambda\pi_1 k_v`$.
Concavity bounds the opposite chord between the widest and narrowest
choices. The residual for the two arms is at most the sum of their
independent mean-zero tilt maxima of
$`V_v-\lambda C_{ls}k_v`$ and $`-V_v+\lambda C_{hr}k_v`$.
These are upper hulls at zero. The same split pays both price endpoints.

The tight replay uses 129 prior and 513 spectral nodes. The separate
roofs pay upward prior interpolation error column by column via the
curvature ratio $`4p(1-p)v^2/(1+(2p-1)v)`$ to binary entropy; the combined
roof uses uncharged actual nodes. For a tilt refinement write the two
profile gains as $g,h$. They are nonnegative concave, so by the tax
lemma adding $`(1-\lambda)g,\lambda h`$ to the original rewards can
only increase the defect. These new rewards equal the refined ones
plus $`(1-\lambda)h,\lambda g`$. The two separate roofs rise by at most
one common allowance **in total**, and the combined roof cannot fall.
Indeed the tilt curvature relative to the entropy of $`(1+v)/2`$ is
$`(1-a^2)/(1+av)\le1-av`$ for $a=2p-1$. On an interval of width at
most $w$ the ratio is bounded by $1-av+w$ at the original tilt.
Averaging uses $`\mathbb E v=0`$, so $1+w$ times the maximal spectral
entropy chord error suffices. The 2,732,494 checked leaves give
$1132376/2^{26}$ including prior charges, plus $742/2^{26}$ for this
spectral transfer. Both arithmetic paths produce identical input
integers. At $`t\le2893/4096`$ this gives $`tA\le(1+t)K/2`$, $K=13980/10^6$.

**Remaining normals.** Use the separate full-domain certificate
[E, "Unrestricted coordinate radius below 0.0035"]. For a fixed
colored law its priced support is
$`(1-t)D+t[sB_1+(1-s)B_2]`$. This is bilinear in $`(t,s)`$; the support
payment required by a *fixed* outer point is affine in $t$. Thus a
single trial on a closed rectangle is certified by its four corners.
An upper row must cover all channel corners and both prior endpoints
for the panel in question; one cannot interpolate independently chosen
inner optimizers. A convex combination of two upper rows is allowed if
one mixing weight works for every corner. A prior panel can also be
settled by the tax lemma at the **same** price, or by comparing with
an actual UV posterior law. A same-price roof comparison may be made
*before* minimizing: for priority $Y$ the price of the first sum bill
in the unweighted comparison is $s$; for the reverse priority it is
$1-s$ in the original order. A guard proved only at an isolated price
cannot be extended to its neighboring price interval.

For the rootwise comparisons write $`R_t=R_Y+tR_Z`$, $`\Sigma=R_Y+R_Z`$,
$`y=y(q)`$, $`z=z(q)`$. Two useful ways to build legal laws are:

* **Pair the actual UV posteriors** [W, H]. Take $`\pi`$ for $Z$ satellites
  with mass $1-s$ and $`\nu`$ for $Y$ satellites with mass $s$, both tags
  inside the cloud. The two weighted inner bills are
  $`y+(1-s)\pi(tz-y)`$ and $`(1-t)[y-(1-s)\pi y]+t[z+s\nu d]`$, where
  the functions inside averages are evaluated at the posterior.
  Subtracting from $`R_t`$ and using the simultaneous UV rows bounds the
  deficits by $`s(R_t-y)`$ and $`(1-s)t(\Sigma-z)-s(1-t)(y-R_Y)`$.
  Set $`a=(R_t-y)_+`$ and $`b=t(\Sigma-z)_+`$. Taking $`s=b/(a+b)`$
  gives deficit at most $`ab/(a+b)`$ (zero if both vanish). The weaker
  choice $`a=t(\Sigma-y)_+`$ also works since $`R_Y\le y`$. For every
  $`x\in[0,1]`$, $`ab/(a+b)\le x^2a+(1-x)^2b`$ by completing the square.
  The color mass can depend on the actual outer point. In contrast, a
  price $x$ used to certify a whole panel must work throughout it.
* **Move the prior** [W]. Use only $`\pi`$ with $Z$ satellites, adding a
  deterministic posterior at 1 with mass $`\theta=(q'-q)/(1-q)`$ to move
  right, or at 0 with mass $`(q-q')/q`$ to move left; take zero mass
  when stationary. With $`V\ge\Sigma`$ a sum upper at $q$, and
  $`\Delta=y-y(q')`$, the two deficits are bounded by
  $`\Delta+t\theta(V-y)_+`$ and $`(1-t)\Delta+t[V-z(q')]`$.
  Indeed the old posterior terms in the two bills are now multiplied
  by $`1-\theta`$; use $`R_t\le y+\pi(tz-y)`$ and $`R_Y\le y-\pi y`$.
  A single destination $q'$ pays both normal endpoints, and the
  largest required $`\theta`$ is at a prior-panel endpoint.

The integer cover uses 257 prior knots, 129 compressed shapes, 4,096
fine positive tilt panels, 513 physical columns and 1,089 tabulated
physical support planes. The two main coordinates per arm are the difference and sum
of the compressed unit ordinates at $69^2/32768$ and its reflection.
The error per ordinate is at most $417/2^{22}$, using one mixture at
all knots. Specifically [B, W], on each fine panel intersect the
admissible weight intervals for the two neighboring retained columns
at **every** prior and both tilt endpoints. The tilt monotonicity in
Section 3 covers the interior. The prior allowance is at most
$368/2^{22}$. To see what is priced, put $`K_v=k_v/D(v)`$, with its
continuous limit at zero. Direct maximization gives

```math
\max_p -p(1-p)K_v''(p)=
\frac{2(1-\sqrt{1-v^2})}{D(v)\ln 2}\le\frac2{\ln 2}.
```

Indeed the derivative ratio of $`D(v)\ln 2`$ to $`1-\sqrt{1-v^2}`$
at $`v=\tanh u>0`$ is $`u/\sinh u`$, decreasing. The ratio of the
functions is at least its endpoint value $`\ln 2`$. Hence each unit
shape costs at most twice the panel's binary-entropy chord deficit.
The two interval readers verify this panel by panel. A negative profile
term needs no upward charge.

**Physical strength check** [B, Section 3]. A mean-zero tilt law on
$1,-s$ has fair height $`m(s)=(s+D(s))/(1+s)`$. Among laws of that
height it maximizes the profile at $p<1/2$, and its reflection minimizes
it. Interpolate $`k_v(p)`$ by $`a+bv+cD(v)`$ with double contact at $-s$
and equality at $1$. The ratio of second derivatives in $v$ is
$`(1-(2p-1)^2)/(1+(2p-1)v)`$, increasing. The coefficient $c$ is
its average on $[-s,1]$ with weights $`(1-v)D''(v)`$. The interpolant
minus the kernel is convex through the double zero, then concave to
the endpoint zero, hence nonnegative. Integrate and reflect; limiting
heights are immediate. At the pin $`b_0=69^2/32768`$, set
$`J_v=K_v(b_0)-K_v(1-b_0)`$. The largest absolute unit odd coordinate is
$`(sJ_1-D(s)J_s)/(s+D(s))`$. This decreases since $`D(s)/s`$ and $`J_s`$
increase, whereas $`m(s)`$ increases. Thus exceeding the tabulated
odd-coordinate upper bound at $s=j/128$ forces height below $`m(s)`$.
Pay twice the compression error when comparing a stored odd coordinate.

Two coordinates per arm and the strength ratio give 32 corners.
Finer tests bound actual ordinates by affine functions of
selected ordinates. For a signed raw residual $`\sum_j a_j k_v(p_j)`$,
use the upper hull at zero on all raw knots, paying for rounding and
adding $`\delta_s\sum_j(-a_j)_+`$ if the tilt upgrade raises each
ordinate by at most $`\delta_s`$. The resulting upper intercept is
nonnegative since a null column is available. It may be divided by a
**positive lower** strength on a slice to give a unit-profile upper
bound. In contrast, a nonnegative normalized gap is converted to
absolute units using the **upper** strength. These tests retain a
single affine bound per signed ordinate throughout a box.
If vertical sides are replaced by affine bounds in the first
coordinate, the actual second coordinate uses one common fraction
between them. For a further ordinate split, use a common fraction
between its two sheets as well. If their order reverses at a virtual
corner, use the adverse endpoint; round outwards also when extrapolating
with a negative coefficient. This keeps the interpolation valid even
though a virtual corner need not represent a channel.

The domain includes $`0\le r\le1`$, the full feasible strength range,
both signs of the second odd coordinate after orientation, and
unrestricted even coordinates. The two-priority tree has 4,556 leaves,
9,111 visits, depth 21. Its width bound, joined to (5), is

```math
h_{\mathcal Q}(w)-h_{\mathcal T}(w)\le (1+t)K/2,\qquad
w=(1,t)\ \text{or}\ (t,1),\quad 0\le t\le1 .
\tag{6}
```

**Geometry.** Negative components can be replaced by zero by downward
closure. Divide (6) by $1+t$ for unit dual $`\ell_1`$ norm. The resulting
width is at most 0.006990. Since support functions add under Minkowski
addition and capacity lies between the bounds, their Minkowski midpoint
has support error at most half this width. For compact convex sets the
maximum absolute support difference on dual unit normals is exactly
$`d_{H,\infty}`$, by separation from the other set plus a closed coordinate
ball. This proves the 0.003495 radius. It does **not** bound the direct
distance from $`\mathcal C`$ to the achievable set by 0.003495.
Conversely this region radius alone would give error at most
$`2\cdot0.003495=0.006990`$ on the sum, not the sharper scalar guarantee.

**Beyond finite outputs.** The inequalities also extend to general
marginal output laws [E, "Output alphabets"]. Under the fair output
measure the two conditional densities are $1-v$ and $1+v$; the tilt
$v$ is sufficient. Use nested finite dyadic quantizations of this
statistic. For each fixed code the conditional probabilities of the
finite messages given the quantized output words converge by martingale
convergence, hence so do their mutual informations. The two messages
as independent satellites on that quantized superletter achieve the
rectangle of these informations per use. Fano and a choice of resolution
for each block therefore put every reliable limit in the closure of
the increasing union of quantized capacity regions. The reverse inclusion
is garbling. Each quantized inner lies in the original inner, so (4)
passes to the limit with its strict numerical margin. The closed convex
hull of the quantized outers gives the same uniform support bound (6)
against the original inner. This is a limiting statement, **not** an
algorithm on unspecified measures.

## 6. Computing a region without an oracle for the outer intersection

There is a useful alternative to computing $`\mathcal Q`$ itself. From (6),
for $`\rho=K/4`$ the set

```math
\widehat{\mathcal C}_{\rm box}=\mathcal T+[0,\rho]^2
```

also has error at most $`\rho`$: on nonnegative unit normals its support
is exactly $`h_{\mathcal T}+\rho`$, while capacity lies between
$`h_{\mathcal T}`$ and $`h_{\mathcal T}+2\rho`$. The same bound follows for
mixed signs. This is the midpoint with the **looser box outer**
$`\mathcal T+[0,2\rho]^2`$, not an identity with the original midpoint.
In particular (1) computes its support, not the rates of a new code.

Even a **finite rational polygon** can meet the non-strict advertised
target. The rounding observation of [H, "Numerical and logical audits"]
applies to the frozen comparison: all eight numerical budget uses are
$`\lfloor K\,2^{44}/m'\rfloor`$ for positive integer divisors $m'$.
Replacing $K$ by $`K'=\lfloor K\,2^{44}\rfloor/2^{44}`$ changes none,
and $`2\cdot2893 A\le(4096+2893)K'`$ still holds. Thus
$`\rho'=K'/4=61484690225/17592186044416<0.003495`$.

For $`w_i=(i/D_0,1-i/D_0)`$, $`0\le i\le D_0`$, compute upper endpoints
$`U_i`$ for $`h_{\mathcal T}(w_i)`$ to error $`\epsilon`$ using (1), scaling
the larger normal component to one and scaling the answer back. Put
$`P_0=[0,1]^2\cap\bigcap_i\{x:w_i\cdot x\le U_i\}`$. This contains
$`\mathcal T`$. Both support functions are 1-Lipschitz in the first
normal coordinate on this simplex, since $`|x_1-x_2|\le1`$. The nearest
grid normal therefore gives $`h_{P_0}-h_{\mathcal T}\le\epsilon+1/D_0`$.
With $`D_0=2^{49}`$, triangular $N=2^{25}$, ordinate precision $2^{-55}$
and 52 price bisections, use exact rational endpoints (no decimal
rounding) and

```math
\epsilon=\frac{3}{N(N+1)}+6\cdot2^{-55}+2\cdot2^{-52}.
```

Then $`P_0+[0,\rho']^2`$ has error at most
$`\rho'+\epsilon+1/D_0<699/200000`$. This conservative construction
proves termination, not practical complexity. Rounding an ideal
midpoint with no allowance would not by itself prove the stated bound.

**Adaptive polygon rule.** More generally let $B$ be any certified
upper bound on $`h_{\mathcal C}-h_{\mathcal T}`$ on the positive unit
simplex. Write $`g(u)=h_{\mathcal T}(u,1-u)`$. For an interval with endpoint
upper estimates $U,V$ and midpoint lower estimate $L$, accept when
$`U+V-2L\le\delta`$; otherwise bisect. The chord joining the two uppers
minus $g$ is concave and nonnegative, so its maximum is at most twice
its midpoint value. Thus the sampled inequalities
$`(u,1-u)\cdot r\le U_u+s`$ in the nonnegative quadrant, $`s\ge0`$, define
a single polygon containing $`\mathcal T+[0,s]^2`$ and of support at most
$`g+s+\delta`$ throughout. Its Hausdorff error is at most
$`\max\{B-s,s+\delta\}`$. In particular, for target $`\rho`$ take
$`s=\rho-\delta`$ when $`0<\delta\le\min(\rho,2\rho-B)`$.
At interval length $2/D$ and support interval width at most $e$,
the left side of the test is at most $2/D+4e$ by the Lipschitz bound.
The width premise is essential: a coarser polygon requires a separate
comparison leaving enough room for its chord error.

## 7. Reducing large output tables, even near zero capacity

**Uniform relative compression** [G, Section 6]. For $`0<\eta<1/16`$ a
binary-input receiver of fair information $`m_s`$ can be replaced by a
genuine receiver on $`O(\log^2(1/\eta))`$ of its original tilt directions
whose whole profile changes by at most $`\eta m_s`$. On rational input
the new probabilities are rational and the construction is polynomial
in the input length and the number of requested accuracy bits. Here
is a direct proof using positive moment matching [14, M] and a separate
estimate near zero tilt. Reweighting is **not** required to be a
degradation. This differs from bounding information loss under an
actual merging of outputs at a given input distribution [15].

Use $`k=\lceil\log_2(96/\eta)\rceil`$, $`\tau=2^{-k}`$. Keep a central bin
$`|v|\le1/2`$; on each side split the remaining tilts by pole distance
$`1-|v|`$ at $`0,\tau,2\tau,4\tau,\ldots,1/2`$, assigning ties once.
In each bin preserve the raw moments of degrees $`0,\ldots,k`$ on at
most $k+1$ atoms. Indeed, for $k+2$ distinct tilts $`v_i`$ the vector
$`a_i=1/\prod_{j\ne i}(v_i-v_j)`$ annihilates these moments by comparison
of leading coefficients in polynomial interpolation. Merge duplicates
and move the masses along such a vector to the first zero, then repeat.
After clearing denominators each direction is integral with polynomial
bit length, and each deletion adds at most one pivot's bit length to
a common mass denominator. Mass and zero mean give stochastic rows
$`c_i(1\mp v_i)`$, with at most $`(2k+1)(k+1)`$ columns. This construction
needs no logarithms of very small channel entries.

For $`-1\le a\le1`$ put $t=1+av$ and work in nats. On the central bin
the degree $k$ expansion of $`t\ln t`$ about $t=1$ has error at most
$`|v|^{k+1}/(1-|v|)\le4\tau v^2`$. On every other bin,
$`t_{\max}\le2t_{\min}+\tau`$. Put $`c=t_{\max}+\tau`$ and
$`z=1-(t+\tau)/c\in[0,1/2]`$. The polynomial

```math
t\left(\ln c-\sum_{j=1}^{k-1}z^j/j\right)
```

exceeds $`t\ln t`$ by at most $`\tau+c\tau/k\le3\tau\le12\tau v^2`$:
use $`t\ln(1+\tau/t)\le\tau`$ and $`t/(1-z)\le c`$, with zero handled
by continuity. These polynomial coefficients need not be computed.
The absolute coefficients of the three terms of $`k_v(p)\ln2`$ sum to
two. Matching moments and charging both measures therefore costs at
most $`48\tau\mathbb E v^2/\ln2\le96\tau m_s`$, as claimed. In particular
no absolute error was divided by a vanishing information.

**All-length transfer.** If the profiles change uniformly by
$`\delta_Y,\delta_Z`$, any one-site conditional prefix information
$`I(U;R\mid S)`$ changes by at most $`2\delta_R`$: it is the difference of
the profile averaged at the posteriors given $S$ and given $`(U,S)`$.
Replace one coordinate at a time, conditioning on the other outputs
of the same receiver. Their joint law with the encoder variables is
unchanged. In each Marton sum endpoint group the cloud with its own
satellite, e.g. $`I(T,U;Y^n)+I(V;Z^n\mid T)`$; the penalty is unchanged.
Thus every $`M_n/n`$ and $`C_\Sigma`$ change by at most
$`2(\delta_Y+\delta_Z)`$, a relative error at most $`4\eta`$ here because
each original value is at least $`\max_s m_s`$ (the null case is exact).
The operational regions have coordinate Hausdorff distance at most
$`2\max_s\delta_s`$: apply the same telescope to each message of a
reliable code and use the independent labels as superletter satellites
on the other channel, then reverse roles. This reduces output size,
not the unknown number of uses needed for a capacity approximation.

**A restricted improvement** [E, W]. Suppose the given profiles are
within $`\epsilon`$ per arm of $s$ times the profiles of a known base
pair, $`0\le s\le1`$. Realize the scaled pair by a visible erasure mask,
common to both receivers. Its inner region is $`s\mathcal T_{\rm base}`$.
Condition on the mask of a code: the message informations at each
fixed mask are achievable on the base superletter of the surviving
length. Averaging and convexity give the outer $`s\mathcal C_{\rm base}`$
for the scaled channel, not necessarily equality. Thus $s$ times the
base box estimate has error at most $`s\rho+2\epsilon`$ on the given
channel. For $`s\le7/10`$ and $`\epsilon\le1/40000`$ this is at most
$0.0024965$. The supplied profile comparison is a hypothesis; this
smaller radius is not universal.

## Sources and attribution

**Classical and related literature.** The uniform numerical bounds are
not attributed to the following prior works.

1. T. M. Cover, [Broadcast channels](https://doi.org/10.1109/TIT.1972.1054727),
   IEEE Trans. Inf. Theory 18 (1972), 2-14. B. E. Hajek and M. B. Pursley,
   [Evaluation of an achievable rate region for the broadcast channel](https://doi.org/10.1109/TIT.1979.1055989),
   ibid. 25 (1979), 36-46.
2. K. Marton, [A coding theorem for the discrete memoryless broadcast channel](https://doi.org/10.1109/TIT.1979.1056046),
   IEEE Trans. Inf. Theory 25 (1979), 306-311. A. El Gamal and
   E. C. van der Meulen, [A proof of Marton's coding theorem for the discrete memoryless broadcast channel](https://doi.org/10.1109/TIT.1981.1056302),
   ibid. 27 (1981), 120-122. Y. Liang, G. Kramer and H. V. Poor,
   [On the equivalence of two achievable regions for the broadcast channel](https://doi.org/10.1109/TIT.2010.2090236),
   ibid. 57 (2011), 95-100.
3. A. A. Gohari and V. Anantharam, [Evaluation of Marton's inner bound for the general broadcast channel](https://doi.org/10.1109/TIT.2011.2169537),
   IEEE Trans. Inf. Theory 58 (2012), 608-619. V. Anantharam, A. Gohari
   and C. Nair, [Improved cardinality bounds on the auxiliary random variables in Marton's inner bound](https://doi.org/10.1109/ISIT.2013.6620431),
   ISIT 2013, 1272-1276; [On the evaluation of Marton's inner bound for two-receiver broadcast channels](https://doi.org/10.1109/TIT.2018.2880241),
   IEEE Trans. Inf. Theory 65 (2019), 1361-1371.
4. C. Nair, Z. V. Wang and Y. Geng, [An information inequality and evaluation of Marton's inner bound for binary input broadcast channels](https://doi.org/10.1109/ISIT.2010.5513519),
   ISIT 2010, 550-554. Journal version: Y. Geng, V. Jog, C. Nair and
   Z. V. Wang, [same title](https://doi.org/10.1109/TIT.2013.2253511),
   IEEE Trans. Inf. Theory 59(7) (2013), 4095-4105, Theorem 1.
5. Y. Geng, A. Gohari, C. Nair and Y. Yu, [On Marton's inner bound and its optimality for classes of product broadcast channels](https://doi.org/10.1109/TIT.2013.2285925),
   IEEE Trans. Inf. Theory 60 (2014), 22-41.
6. C. Nair, [Upper concave envelopes and auxiliary random variables](https://doi.org/10.1007/s12572-013-0081-7),
   Int. J. Adv. Eng. Sci. Appl. Math. 5 (2013), 12-20.
7. C. Nair and A. El Gamal, [An outer bound to the capacity region of the broadcast channel](https://doi.org/10.1109/TIT.2006.887492),
   IEEE Trans. Inf. Theory 53 (2007), 350-355. C. Nair,
   [A note on outer bounds for broadcast channel](https://arxiv.org/abs/1101.0640),
   arXiv:1101.0640 (2011), Bound 3 and Claim 3.
8. A. Gohari and C. Nair, [Outer bounds for multiuser settings: The auxiliary receiver approach](https://doi.org/10.1109/TIT.2021.3128136),
   IEEE Trans. Inf. Theory 68 (2022), 701-736.
9. Y. Geng, [A simple auxiliary receiver outer bound for broadcast channels](https://doi.org/10.1109/ISIT63088.2025.11195345),
   ISIT 2025, 1-6. A. Gohari, Y. Liu and C. Nair,
   [A two auxiliary receiver outer bound to the capacity region of a two-receiver discrete memoryless broadcast channel](https://doi.org/10.1109/ISIT62367.2026.11653844),
   ISIT 2026, 1-6.
10. V. Jog and C. Nair, [An information inequality for the BSSC broadcast channel](https://doi.org/10.1109/ITA.2010.5454102),
    ITA 2010, 1-8. A. El Gamal and Y.-H. Kim,
    [Network Information Theory](https://doi.org/10.1017/CBO9781139030687),
    Cambridge University Press (2011). C. Nair, H. Kim and A. El Gamal,
    [On the optimality of randomized time division and superposition coding for the broadcast channel](https://doi.org/10.1109/ITW.2016.7606810),
    ITW 2016, 131-135.
11. M. Sion, [On general minimax theorems](https://doi.org/10.2140/pjm.1958.8.171),
    Pacific J. Math. 8 (1958), 171-176.
12. D. Blackwell, [Equivalent comparisons of experiments](https://doi.org/10.1214/aoms/1177729032),
    Ann. Math. Statist. 24 (1953), 265-272.
13. M. Huang, Yanxiao Liu and Yi Liu, [Sub-optimality of Marton's inner bound for the two-receiver broadcast channel](https://arxiv.org/abs/2608.19869v1),
    arXiv:2608.19869v1 (2026).
14. V. Tchakaloff, *Formules de cubatures m&eacute;caniques &agrave;
    coefficients non n&eacute;gatifs*, Bull. Sci. Math. (2) 81 (1957),
    123-134, MR0094632. C. Bayer and J. Teichmann,
    [The proof of Tchakaloff's theorem](https://doi.org/10.1090/S0002-9939-06-08249-9),
    Proc. Amer. Math. Soc. 134 (2006), 3035-3040.
15. A. Kartowsky and I. Tal,
    [Greedy-merge degrading has optimal power-law](https://doi.org/10.1109/TIT.2018.2879802),
    IEEE Trans. Inf. Theory 65 (2019), 917-934.

**Technical proof inputs** (anonymous manuscripts, SHA-256 prefixes for
version identification, not publication claims).

- [S] *A uniform fixed-error sum solver for binary input, arbitrary outputs*,
  Sections 1-5, 8, `ac539138c9ac`.
- [A] *A terminating binary sum solver and a conditional input-rank
  criterion*, Section 2, `a17e61d720a9` (lift only; its adjacent-panel
  cover is not the unrestricted result).
- [L] *Two ordered histories, one paid packet*, Section 1, `7e792ace1de1`.
- [T] *Finite transfers for two private messages on a memoryless broadcast
  channel*, Section 1, `aca3ee4bd8b0`.
- [D] *Which rates admit codes with negligible dependence after mixed
  observations?*, Section 6, `aa2f78e47fa5`; *A physical all-length
  switch bound for opposing clicks*, Section 1.1, `12e1f9173b37`
  (only the promotion and price argument).
- [R] *A universal 97.51% guarantee, and why the same comparison stops
  before 98%*, Theorem 1, Sections 1-6, `da76f5b71ad3`.
- [F] *How much can two binary-input receivers disagree?*, Section 3,
  `5a4e06e4b2be` (weighted reduction, not its older numerical input).
- [W] *Binary broadcast sum gaps, contact certificates, and what the word
  graph buys*, Sections 1, 3-4, `b2ef319852e8`.
- [B] *Binary broadcast sums: a replayable global ratio and a 98% weak-signal
  theorem*, Sections 2-3, `52f167f83116` (compression and physical
  strength, not the claimed uniform ratio).
- [E] *Binary-input sum and region gaps in the balanced strip*, unrestricted
  coordinate-radius section and its erasure consequence, `fa3c426cfacb`.
- [P] *One-Letter Pinning, Finite-Letter Additivity, and Converse Barriers
  for Binary-Input Broadcast Channels*, Sections I-II, `ad67067eca14`.
- [H] *All-normal private-region radius for binary-input broadcast channels*,
  frozen-program rounding and point-dependent color argument, `233de6cc94da`.
- [G] *Binary broadcast sums: a reflected-class separation, a new worst-ratio
  witness, and universal precision bounds*, Sections 1-2, 6, `809b5f4d8597`.
- [M] *Positive Blackwell-moment compression for every finite input alphabet*,
  Sections 1-2, `efbf9aa12f5f` (positive moment rule and all-length transfer).
