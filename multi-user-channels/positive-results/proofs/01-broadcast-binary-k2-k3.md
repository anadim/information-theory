# How much of broadcast sum capacity does a single-letter code achieve?

**Binary input, arbitrary finite outputs.** Let $`C_\Sigma`$ be the operational sum capacity in bits per channel use. The following are universal **achievable-rate lower bounds**, not estimates of capacity.

| Receivers | Single-letter inner bound | Guaranteed fraction of $`C_\Sigma`$ | Not established |
|---|---|---|---|
| Two | Marton with a common cloud, $`M_1`$ | $`9751/10000 =`$ **97.51%** | A universal 98% guarantee |
| Three | Marton-type splitting over all seven nonempty decoding subsets, $`M_1^{(7)}`$ | $`304655958747/329351168000 >`$ **92.5018607%** | A universal 93% guarantee |

Both comparisons are **computer-assisted**. Neither fraction is asserted sharp; neither proof is a Lean 4 formalization. Even if a particular outer bound is too large to certify a higher percentage, it need not be achievable. An unpaid cell in a numerical search is not a channel counterexample either.

**What can we compute?** For explicitly listed rational marginals, Section 4.8 gives a finite, polynomial-bit-time selection rule for these fixed guarantees. It returns a rational sum rate and an auxiliary law, not a capacity-achieving finite-block code. The capacity bracket also gives an estimator; its center is not the promised rate.

## 1. Statement, scope and prior work

There is a single encoder, possibly stochastic, and one independent uniform private message per receiver. The channel is discrete and memoryless, without feedback, cost constraint or assistance. The output probabilities may be real and may vanish. We require vanishing average error. Individual error probabilities depend only on the marginals, and their sum bounds the probability of any error. Thus the results are independent of the output coupling. No degradedness, symmetry, signal-strength floor, bound on the finite output sizes, or prescribed input prior is assumed.

Here **single-letter** means that the auxiliary distribution is defined on one use of the given channel. Random coding uses arbitrarily long blocks; rates at the boundary are understood in closure. The comparator is the supremum of reliable sums over **all** blocklengths for the same channel, not a finite-letter outer bound or the value of a multi-letter Marton optimization. In particular, the claims are

```math
\frac{9751}{10000}C_\Sigma\le M_1\le C_\Sigma,\qquad
\frac{304655958747}{329351168000}C_\Sigma\le M_1^{(7)}\le C_\Sigma
```

for the respective receiver counts. These undivided statements include $`C_\Sigma=0`$. They do not give an exact capacity formula, an arbitrary-precision algorithm, or a coordinatewise region guarantee. A numerical midpoint between inner and outer bounds need not be a rate.

**What is fundamentally impossible?** Even a decoder given all outputs cannot recover more than one bit per use: it can run all original decoders, so Fano and data processing bound the joint message entropy by $`H(X^n)+o(n)\le n+o(n)`$. This classical cut is attained if one marginal is noiseless. The new guarantees concern a different question: how close a single-letter scheme gets to the *channel's own* limit, even when that limit is arbitrarily small.

Superposition, time division, Marton coding and their common-cloud formulations are classical [1–5]. For two receivers the full one-use sum uses the minimum of the two cloud informations plus
$`I(U;Y\mid W)+I(V;Z\mid W)-I(U;V\mid W)`$, optimized over $`(W,U,V)\to X\to(Y,Z)`$. The evaluation and cardinality literature [6–10] is distinct from an operational approximation theorem. In particular [7,8] bound the satellite expression on a binary input; **the universal guarantees need only feasible satellites**, not the extremal theorem. Three-receiver superposition for special message sets [11] is not a general private-message sum formula. We use unbinned superposition with message splitting [12,19]; structured coding for three users is a separate line of work [13]. The converses use standard information telescoping, outer-bound and concave-envelope ideas [14–18,20].

Strict suboptimality of Marton's region for general two-receiver channels is prior work [21]; that fact alone supplies no binary-input sum gap. Constant-gap approximation has precedents in other models, including Gaussian interference [22] and relay networks [23]. The results here do not replace exact theorems under degradation, receiver order or restrictions on the message sets [11,24–28]. Neither the symmetry of the outputs studied in [29] nor a receiver order is imposed. The use of additional test receivers has precedents [17,30,31]; we derive the particular inequalities needed below. The new claims here are the **quantitative uniform comparisons** above, including the simultaneous choices needed to make a finite certificate cover arbitrary output alphabets.

## 2. Two reductions used in both proofs

### 2.1 From a reliable code to one-dimensional upper bounds

For any physical receiver $`A`$, including a memoryless test receiver, set

```math
f_A(p)=I_p(X;A),\quad p=\Pr(X=1),\qquad
Hh(q)=\sup_{\mathbb E P=q}\mathbb E h(P).
```

$`H`$ is the least concave majorant on $`[0,1]`$. For a given length $`n`$ code let
$`q=n^{-1}\sum_{\ell=1}^n\Pr(X_\ell=1)`$ and $`D_A^L=n^{-1}I(X^n;A^n\mid L)`$, where $`L`$ denotes a collection of messages. Omit the superscript when empty. Memorylessness and concavity give $`D_A\le f_A(q)`$. Fano bounds rate $`R_i`$ by $`D_i-D_i^{T_i}+o(1)`$ for message $`T_i`$; revealing earlier independent messages $`L`$ gives $`D_i^L-D_i^{L,T_i}+o(1)`$.

Switch $`A^n`$ into $`B^n`$ one site at a time. At site $`\ell`$ keep the same exterior $`L,A_{<\ell},B_{>\ell}`$ on both sides. Given $`X_\ell`$, the marked output noise is fresh. Thus

```math
D_B^L-D_A^L=\mathbb E[f_B(P)-f_A(P)]\le H(f_B-f_A)(q),
```

where $`P`$ is the marked posterior with a uniform random site, hence $`\mathbb EP=q`$. Indeed the difference of the two hybrid mutual informations cancels their common exterior, and the remaining conditional information is that of the marked input alone. Revealing an additional message, or refining the same future outputs, refines the posterior. For successive refinements we can therefore apply $`H`$ conditionally from the innermost term out. Unrelated switches need not have the same posterior; they only have the same mean $`q`$.

One useful weighted version is, for $`a\ge b\ge0`$,

```math
bD_B^L-aD_A^L\le H(bf_B-af_A)(q).
\tag{1}
```

Indeed $`D_A^L\ge\mathbb E f_A(P)`$: expand by the forward chain rule, then condition the output entropy further on the opposite suffix. The noise entropy given the input is unchanged. Multiply the switch identity by $`b`$ and subtract $`(a-b)D_A^L`$. Reversing the condition on $`a,b`$ would not justify this step.

### 2.2 From arbitrary finite outputs to mixtures of one-parameter columns

An output column of positive fair mass $`c`$ has entries $`c(1-d),c(1+d)`$, $`-1\le d\le1`$. The masses sum to one and $`\sum cd=0`$. Delete zero-mass columns. Put $`\phi(x)=x\log_2 x`$, $`\phi(0)=0`$, and

```math
k_d(p)=(1-p)\phi(1-d)+p\phi(1+d)-\phi(1+(2p-1)d),\quad
D(d)=k_d(1/2),\quad K_d=k_d/D(d).
```

Write $`K_0(p)=4p(1-p)`$ by continuity. A receiver has $`f(p)=\sum c k_d(p)`$ and fair information $`m_f=f(1/2)`$. If $`m_f>0`$, then $`f/m_f`$ is a probability mixture of the $`K_d`$ with weights $`\sigma_d=cD(d)/m_f`$. **These reweighted tilts need not have zero mean.** A zero fair information means identical rows and zero rate at that receiver. If all are zero we are done; a null arm can otherwise be ignored or assigned any unit shape with coefficient zero.

Let $`F(u)=D(u)\ln(2)/u^2`$ with $`F(0)=1/2`$. Expanding the logarithm gives

```math
F(u)=\sum_{j\ge0}\frac{u^{2j}}{(2j+1)(2j+2)},\qquad
\frac12\le F(u)\le F(1)=\ln2,\qquad
-K_d''(p)=\frac4{F(|d|)[1+(2p-1)d]}.
\tag{2}
```

Thus $`d^2/(2\ln2)\le D(d)\le d^2`$. Concavity, the zero endpoints and the fair value one give $`0\le K_d\le2`$. On the left half $`-K_d''(p)\le4/p`$; reflect on the right.

Two facts will let finite tests cover continuums.

**Prior interpolation.** A unit profile exceeds its polygonal interpolant by a nonnegative amount. Only positive occurrences pay an upper error. On a panel of width $`h`$ a curvature upper bound $`B`$ costs $`Bh^2/8`$, by subtracting the zero-boundary parabola. At the left endpoint compare with $`-4p\ln p`$, costing at most $`4h/\mathrm e`$. For polygonal data, replace any posterior by its adjacent knots, preserving the mean and the value. Under the mass and mean constraints an extremal split then needs at most two knots. The upper hull is affine on elementary panels, so maxima of fixed sums of such polygonal bounds occur at knots. The same argument applies to nested roofs: $`H`$ preserves order and commutes with addition of constants. Upward rounding of nodal upper hulls is safe at every stage.

**Tilt interpolation with a common weight.** Use the nonnegative knots $`1-(j/J)^2`$, $`0\le j\le J`$, and their reflections. Before division interpolate the numerator $`V_d=k_d\ln(2)/d^2`$ and denominator $`F(d)`$ on the positive side, taking limits at zero. With $`u=2p-1`$, the absolute coefficient of $`d^j`$ in $`V_d`$ is at most $`1/[(j+1)(j+2)]`$: the numerator up to sign is $`1-u^{j+2}`$ for even $`j`$ and $`u-u^{j+2}`$ for odd $`j`$. Both absolute second derivatives are bounded by $`1/(1-d)`$. For a nonterminal panel the width is $`(2j+1)/J^2`$ and the distance to the pole is $`j^2/J^2`$ for $`j\ge1`$, so the error is at most $`9/(8J^2)`$. On the terminal panel compare both signs with $`(1-d)\ln(1-d)`$, costing at most $`1/J^2`$. The ratio of interpolants is a convex combination of the endpoint $`K`$'s, with linear weights reweighted by the endpoint $`F`$'s. It lies in $`[0,2]`$. As $`F\ge1/2`$, the total unit-profile error is at most

```math
2(1+2)\frac{9}{8J^2}=\frac{27}{4J^2}.
\tag{3}
```

Crucially, the weights do not depend on the prior. The same is true after reflecting $`d`$ and $`p`$.

## 3. Two receivers

### 3.1 Upper comparison and feasible lower trials

Write $`y=f_Y`$, $`z=f_Z`$, $`u_Y=y`$, $`u_Z=z`$, and $`F_Y=y+H(z-y)`$, $`F_Z=z+H(y-z)`$. Revealing the first message to the second decoder and dropping the nonpositive last term gives either directional bound at the actual $`q`$ by Section 2.1.

For each arm $`i`$ choose a memoryless test channel of profile $`f_i`$ and a refinement of profile $`g_i`$ retaining its coarse report. Denote the opposite arm by $`\bar i`$. Define

```math
W_{f,g}=\frac12\sum_{i=Y,Z}
\left[u_i+H\!\left(u_i-f_i+H\!\left(f_i-u_i+H(g_i-u_i)\right)\right)
                   +H(f_{\bar i}-g_i)\right],
```

```math
B_{\rm eq}=\sup_q\min\{F_Y(q),F_Z(q),\inf_{f,g}W_{f,g}(q)\}.
\tag{4}
```

To see $`C_\Sigma\le B_{\rm eq}`$, let $`P=\sum_i(D_{u_i}-D_{u_i}^{T_i})`$, indexing a physical word by its profile. For a coarse word $`A^n`$ the charge

```math
n(D_A^{T_Y}+D_A^{T_Z}-D_A)
=I(T_Y;T_Z\mid A^n)+I(X^n;A^n\mid T_Y,T_Z)\ge0
```

follows by independence and the encoder-channel Markov chain. Adding both normalized charges to $`2P`$ gives the sum over $`i`$ of

```math
D_{u_i}+(D_{u_i}-D_{f_i})+(D_{f_i}^{T_i}-D_{u_i}^{T_i})+
(D_{g_i}^{T_i}-D_{u_i}^{T_i})+(D_{f_{\bar i}}^{T_i}-D_{g_i}^{T_i}).
```

For the first difference use the native past and coarse future. Next reveal $`T_i`$, then refine that same future. These three switches have nested posteriors. The last switch is separate. Section 2.1 gives (4), including for a stochastic encoder. For every fixed posterior tree the score is linear in its profiles before optimization. Maximizing therefore gives a convex upper functional of those profiles.

For the lower bound take a cloud with child priors $`a\le x\le b`$ of mean $`x`$ (or one child). Color each child $`Y`$ or $`Z`$. On that child the owner gets satellite $`X`$ and the other satellite is constant. The cloud is decoded by both, but its bits belong to the private messages and are counted once. The two possible sum constraints of this **one** law are

```math
A=y(x)+\mathbb E_Z(z-y),\qquad B=z(x)+\mathbb E_Y(y-z),
\tag{5}
```

where the expectations include the color indicators. Indeed the satellites contribute $`\mathbb E_Y y+\mathbb E_Z z`$ without binning, and the two cloud ceilings are $`y(x)-\mathbb E y`$ and $`z(x)-\mathbb E z`$. Superposition therefore achieves the minimum. Merging trials by including their index in the cloud gives at least their average in each coordinate, by concavity at the merged prior. For any fixed channel it therefore suffices, for each $`\lambda\in[0,1]`$, to exhibit a trial mixture with
$`\lambda A+(1-\lambda)B\ge \rho B_{\rm eq}`$, $`\rho=9751/10000`$. Otherwise $`(\rho B_{\rm eq},\rho B_{\rm eq})`$ separates from the closed downward convex hull of the finite trial bills. A separating normal must be nonnegative and can be normalized to $`(\lambda,1-\lambda)`$, a contradiction. It is not valid to optimize the two bills separately.

### 3.2 Prior and shape enclosures

Order the fair heights as $`m,rm`$, $`0\le r\le1`$. A null second arm is settled by unicast. Work in units of $`m>0`$. The two independent covers use the following left prior grids reflected about $`1/2`$. The last column is the unit-fair prior interpolation fee.

| Grid | Left prior $`p_j`$, $`0\le j\le N`$ | $`N`$ | Coarse tilt resolution $`M`$ | Fine resolution $`J`$ | Fee $`e`$ |
|---|---|---:|---:|---:|---|
| Triangular | $`j(j+1)/(2N(N+1))`$ | 100 | 160 | 960 | $`3/(2N(N+1))`$ |
| Square | $`j^2/(2N^2)`$ | 116 | 144 | 1296 | $`3/(2N^2)`$ |

For the first panel use Section 2.2 and $`\mathrm e>8/3`$. In units $`1/[N(N+1)]`$, the triangular interior curvature test costs $`(j+1)/j\le3/2`$ for $`j\ge2`$. On $`[1,3]`$ use the midpoint tangent of $`-4p\ln p`$; the endpoint deficits are $`4(1-\ln2)`$ and $`4(3\ln(3/2)-1)`$, both below $`3/2`$. In units $`1/N^2`$ the square-grid test costs $`(2j+1)^2/(4j^2)\le49/36`$ for $`j\ge3`$. On $`[1/2,2]`$ and $`[2,9/2]`$ the two endpoint tangent deficits $`4[x\ln(x/c)-x+c]`$ with midpoint $`c`$ are each at most $`3/2`$ (checked with outward logs). Tangent minus chord is affine. This proves the fees. A directional price costs $`(1+r)e`$; the word costs

```math
\frac e2\sum_i\left[2u_i(1/2)+2f_i(1/2)+g_i(1/2)\right]
\tag{6}
```

in normalized units, by counting the positive profiles in (4). Trials use nodal priors and pay no prior fee.

For each fine tilt knot, the reader certifies a **single** convex weight on the two enclosing integer coarse columns, forced to the corresponding endpoint at coarse knots. One reader proposes the weight from an odd contrast; the other intersects all allowed weight intervals. Every prior ordinate must pass. With (3) and integer quantization the total unit error is at most $`\delta=35/10^6`$, zero at the two ends and the fair prior. Hence each unit law has **one** probability vector on the signed coarse dictionary valid at every prior knot. Every original tilt contributing to a coarse label lies between its two neighboring tilts, with a one-sided interval at a pole.

Here are details of the box construction, since independently optimized fictitious channels would not imply a theorem. Assign each signed coarse column three rational coordinates $`(x_j,v_j,w_j)`$, with mirror $`(-x_j,v_j,-w_j)`$, $`|x_j|\le1`$, $`0\le v_j\le1`$. The implementations use the odd and even contrasts near $`.18`$ and an odd residual near $`.052`$. Their exact choice is free. All affine intercepts are recomputed against **every** column: for slopes $`b`$, the lower intercept for data $`a_j`$ is $`\min_j(a_j-b\cdot p_j')`$ at labels $`p_j'`$, and the upper uses the maximum.

Let $`(x,v,w)`$ be the mean label. Fix a convex maximum $`V_{\ast}(x)`$ of affine lower bounds on $`v`$, and a convex lower and concave upper envelope $`W_-(x,v),W_+(x,v)`$ for $`w`$ made the same way. These families stay fixed on subdivision. Parameterize

```math
v=(1-b)V_*(x)+b,\qquad w=(1-c)W_-(x,v)+cW_+(x,v),\quad b,c\in[0,1],
```

using zero for a redundant coordinate. In a box use both $`x`$ endpoints. For the low $`v`$ endpoint use $`b_l`$ and a single lower plane, rounded down. For the high endpoint use $`b_h`$ and the full $`V_{\ast}`$, rounded up. Convexity makes the upper chord valid, so a common vertical weight represents the true $`(x,v)`$ by four points. Select planes $`l`$ of $`W_-`$ and $`h`$ of $`W_+`$, and bound $`d_-=\max(W_--l)`$ and $`d_+=\max(h-W_+)`$ upwards over these four points. Convexity makes the bounds valid over their hull. For each point use the two outward values

```math
(1-c_l)l+c_l(h-d_+),\qquad (1-c_h)(l+d_-)+c_h h.
```

After interpolation these bracket the true $`w`$, giving eight formal corners with one set of weights. Re-intercept two affine bounds on each nodal ordinate, then subtract or add $`\delta`$ except at the anchors. The bounds are required **after averaging**. Do not clip a formal corner or assume it is a marginal. For each linear expression use the high bound at positive occurrences and the low at negative occurrences for an upper, and the reverse for a lower; the average bounds the true expression. Maximization over posterior trees preserves the upper direction.

### 3.3 Why the test channels are physical

For an arm of height $`m_i>0`$ and any one real $`\gamma`$,

```math
\sum_{d\ne0}\sigma_d\frac{1+\gamma d}{D(d)}\le\frac1{m_i}.
\tag{7}
```

Indeed the left side is the raw sum of $`c(1+\gamma d)/m_i`$ omitting only mass at zero. On the closed assignment interval of each label take the minimum numerator. If nonnegative, divide by the largest $`D`$; if negative, divide by the smallest positive $`D`$ when bounded away from zero. A lower bound valid also at a zero crossing is $`-.35\gamma^2$`: for a negative numerator use (2) and `$(1+\gamma d)/d^2\ge-\gamma^2/4`$, with $`\ln2<.7`$. Capping a positive lower cost at 200 is safe. For a common $`\gamma$` in the box re-intercept an affine minorant of these costs. At each corner reserve a positive raw mass no larger than its rounded-down value. By (7) only its **average** needs to fit `$1/m_i`$.

At a corner use a balanced experiment on $`+h,-k`$ in proportions $`k/(h+k),h/(h+k)`$, for snapped rationals $`0<h,k<1`$. Split each tilt between adjacent multiples of $`1/256`$ preserving its mean. This is the coarse report. Keep nonnegative grid tilts unchanged. At $`-v`$ send a fraction $`v\alpha`$ to $`-1`$ and the remaining mass to neighboring grid tilts of mean $`-v(1-\alpha)/(1-v\alpha)`$, omitting a zero-mass branch; $`0\le\alpha\le1`$. Keep the coarse tag. This refinement preserves the conditional mean. Prices use the **raw** $`k_d`$, not the unit $`K_d`$.

Chart the weak arm after input reflection and reverse its data and test back. Multiply each weak corner's mass by its radial endpoint. Average with the two angular weight vectors and the independent radial barycentric weights, then restore scale $`m`$. The strong mass is at most $`m/m=1`$ and the weak mass at most $`mr/(mr)=1`$ by (7). Fill any missing mass with an uninformative column. The resulting raw laws are balanced and give nonnegative rows summing to one; tagged refinement realizes exactly the required mixture. Thus the true channel has a legal word comparison even when some formal corner alone would exceed unit mass.

### 3.4 Finite certificate and conclusion

Simultaneously reflecting both inputs permits $`x_Y+x_{Z^\#}\ge0`$, where $`\#`$ denotes the weak chart reflection. Use the nonnegative square split at $`r=3/4`$ and the two mixed-sign rectangles for all $`r`$. The negative square contributes at most the origin. Discard a box only when its two upper skew endpoints sum to a strictly negative number. Every other cut covers both closed children in one of the seven coordinates.

The six upper choices are the five directions $`jF_Y/4+(1-j/4)F_Z`$ for $`j=0,\ldots,4$`, **mixed before maximizing at a common grid prior**, and the funded word (4). Add (6) or the directional fee. For each choice `$i`$ its upper corner values $`U_i`$ average to at least $`B_{\rm eq}/m`$ by the linear-expression argument and Section 3.3. Partition the price interval $`[0,1]`$ with endpoints on the $`1/1024`$ grid. On each interval certify nonnegative weights $`\theta_{ti}`$ of total one on pairs of trial and upper choice. At **both** price ends and all $`2\cdot8\cdot8=128`$ corners check

```math
\sum_{t,i}\theta_{ti}\big[\lambda A_t^-+(1-\lambda)B_t^- -\rho U_i\big]\ge0.
\tag{8}
```

Here the minus signs denote lower evaluations in units of $`m`$. The square reader checks the worse endpoint by the sign of the mixed slope. The weights cannot change with the corner. Interpolate first in $`\lambda`$, then average using the geometric weights. Section 3.1 now yields $`M_1\ge\rho B_{\rm eq}\ge\rho C_\Sigma`$. This is a bound against arbitrary reliable codes, not just against the binary-input satellite optimization.

There is also a **rounding reserve** for selecting a rate on rational inputs. The two covers use different grids, partitions and integer arithmetic. The checker takes the minimum **after** rounding each lower payment down and each upper payment up. The following are cumulative results over all four initial boxes:

| Cover | Paid boxes | Closed price intervals | Lower bound on left side of (8) |
|---|---:|---:|---:|
| Triangular | 15,249 | 83,322 | $`107961/2^{30}`$ |
| Square | 14,399 | 79,034 | $`819795/2^{33}`$ |

Both exceed $`2^{-14}`$. The checker requires at least this much even if floating proposals on another machine produce a different subdivision. Separation with diagonal target $`\rho B_{\rm eq}+2^{-14}m`$ therefore works for **each** finite list, not just for unrestricted Marton coding. If $`r=0`$, then $`B_{\rm eq}=C_\Sigma=\max_p y(p)`$ by the directional bound and unicast. Nodal unicast loses at most $`em`$, and $`1-e\ge\rho+2^{-14}`$.

### 3.5 Why 98% is not a simple change of target

This additional comparison is **restricted**. It shows that even an exact computation of (4) cannot certify a universal 98% by this method. It is not a counterexample to 98% of *capacity*. In fact the same example admits 98.2% by a different comparison. All decimal parameters in this section are exact.

Put $`\eta=10^{-6}`$, $`Y_0=K_{.68152}`$ and $`Z_0=.958498K_{-.969368}`$. Assume $`y/m_0,z/m_0`$ lie within $`\eta`$ in uniform norm of $`Y_0,Z_0`$ respectively, for some $`0<m_0\le1/(2\cdot10^7)`$. This set contains strictly positive binary-output marginals: take a rare column of fair mass and tilt $`(10^{-8},.68152)`$ or $`(39770211/10^{16},-.969368)`$, respectively, and its complementary column. Set $`m_0=10^{-8}D(.68152)`$. For rare data $`(\alpha,d)`$ the other tilt is $`-\alpha d/(1-\alpha)`$, with profile at most $`2(\alpha d)^2/(1-\alpha)$` by (2). Add twice the rare fair-height discrepancy, divide by `$m_0`$ and check the two tube radii.

**Upper on the inner bound.** Only for this obstruction use the binary satellite inequality [8, Theorem 1]: at a child of prior $`p`$ the two satellite informations less the binning penalty sum to at most $`\max(y(p),z(p))`$. Take $`\lambda=.352323`$ and $`\ell(p)=.192715-.101430p`$. On the triangular mesh of Section 3.2 with $`N=2200`$, the following comparisons pass after charging $`2/[N(N+1)]`$ to each left side for interpolation:

```math
\max\{\lambda(Z_0-Y_0),(1-\lambda)(Y_0-Z_0)\}\le\ell,\qquad
\lambda Y_0+(1-\lambda)Z_0+\ell\le1.11921.
```

Average the affine child line to the root and pay $`3\eta`$ for the actual profiles. Thus $`M_1/m_0<1.11922`$.

**Lower on the comparison.** Fix $`q=.533196`$. In each arm's own coordinate use root $`x=q`$ for $`Y`$ and $`x=1-q`$ for $`Z`$, reversing the second input. Let $`U_i`$ be the corresponding ideal profile in that coordinate. Use the following parameters:

| Arm | $`l`$ | $`h`$ | $`d`$ | $`v`$ | $`b`$ | $`c`$ | $`\zeta`$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| $`Y`$ | .327339 | .873716 | .803301 | .848476 | .8 | .00261612 | -.295585 |
| $`Z`$ | .255329 | .810300 | .753017 | .791747 | .73368 | .00112825 | -.428992 |

The split on $`0,b`$ gives each directional price at least $`U_i(x)+(x/b)[U_{\bar i}(1-b)-U_i(b)]-3\eta>1.14209`$ in units of $`m_0`$. Write $`a=(h-x)/(h-l)`$, $`u=al/d`$ and use the posterior laws

```math
Q_i=a\delta_l+(1-a)\delta_h,\quad
R_i=(a-u)\delta_0+u\delta_d+(1-a)\delta_h,\quad
P_i=(1-x/v)\delta_0+(x/v)\delta_v .
```

Evaluate the three nested roofs of (4) at $`Q_i,R_i,R_i`$ (split $`l$` and then do nothing), and the separate roof at `$P_i`$. The native contribution is at least $`\frac12\sum_i[U_i(x)+(Q_i-2R_i)U_i]-4\eta>1.14209`$, where a law acts by expectation. The remaining terms before halving are $`(R_i-Q_i+P_{\bar i}^{\#})f_i+(R_i-P_i)g_i`$ per arm; $`\#`$ reverses the opposite law. For every signed tilt $`t`$ the checker establishes

```math
(R_i-Q_i+P_{\bar i}^{\#})k_t+\phi_i(t)\ge0,\qquad
(R_i-P_i)k_t-\phi_i(t)\ge0,\qquad
\phi_i(t)=\frac{c\max(t,0)^2}{1+\zeta t}.
```

Divide each residual by $`t^2`$ on each half, using the one-sided limits $`k_t(p)/t^2\to 2p(1-p)/\ln2`$. By the series of Section 2.2 an absolute second derivative bound is $`5/(1-|t|)`$: sum the absolute signed masses at interior priors divided by $`\ln2`$ and add $`2c\zeta^2/(1+\zeta)^3`$, checking the result is below 5. Test the square-to-pole mesh of resolution 2520 with fee $`45/(8\cdot2520^2)`$; at zero the original residuals vanish. Since $`\phi_i`$ is convex (matched zero derivatives and positive-side curvature $`2c/(1+\zeta t)^3`$), each refined raw law has at least the credit of its coarse law by conditional Jensen. Thus the remaining terms are nonnegative for **every** physical refinement. We have proved

```math
M_1/m_0<1.11922<(49/50)\,1.14209\le(49/50)B_{\rm eq}/m_0.
```

**A different converse succeeds on this set.** Add the two charges of Section 3.1 to $`P`$ with weights $`w_Y=3/4,w_Z=1/4`$. The bare term and the four switches in their displayed order now have coefficients $`1-w_i,w_i,w_i,1-w_i,1-w_i`$. The same posterior argument bounds the sum by the maximum at a common prior of

```math
\sum_i\left[(1-w_i)u_i+
 H\{w_i(u_i-f_i)+H[w_i(f_i-u_i)+(1-w_i)H(g_i-u_i)]\}
 +(1-w_i)H(f_{\bar i}-g_i)\right].
```

In the local coordinates take $`(h,A,B)=(.38283,8.6539,.12117)`$ and $`(.65386,2.70436,.06299)`$ respectively. In units of $`m_0`$ put mass $`A`$ at $`h`$ and $`N_0=10^7`$ at $`-Ah/N_0`$; split the latter into mass $`B`$ at $`-1`$ and the remainder at $`-(Ah-B)/(N_0-B)`$. This preserves the mean, $`0<B<Ah`$, and $`m_0(A+N_0)\le1`$; fill with blanks. Omitting either small-tilt balancing column in the numerical calculation costs less than $`3\eta$` by (2). The total absolute coefficients of native and test profiles are four and five, so pay `$19\eta`$. The checker takes exact rational roofs of outward bounds on the triangular grid $`N=448`$, charging $`2/[N(N+1)]`$ times the positive fair heights (including the weights), and obtains $`C_\Sigma/m_0<1.1396$`. The trial (5) at `$x=.53577`$ routing $`.2395`$ to $`Y`$ and $`.8645`$ to $`Z`$ gives $`M_1/m_0>1.11915>(491/500)\,1.1396`$. This local repair leaves the **universal** 98% question open.

**The limitation persists under blocking.** In fact the equal-rate point of sum $`1.14209m_0$` survives the following intersection of outer tests, not merely (4). At block size `$k`$, use $`u_i`$ for the native product information on the input simplex of $`X^k`$, $`f_i,g_i`$ for arbitrary joint block experiments with the latter refining the former, and $`H`$ for the simplex roof. For nonnegative rate weights $`\alpha_i`$ and $`0\le 2w\le\min_i\alpha_i`$, the price of $`k\sum_i\alpha_i R_i^{\rm rate}`$ is

```math
\sum_i\left[(\alpha_i-w)u_i+
H\{w(u_i-f_i)+H[w(f_i-u_i)+H(wg_i-(\alpha_i-w)u_i)]\}
+wH(f_{\bar i}-g_i)\right].
\tag{8a}
```

Indeed add weight $`w`$ on **each** coarse charge to the weighted Fano expression. Section 2.1 gives the third switch conditional on the first two histories: the extra negative coefficient $`\alpha_i-2w`$ multiplies the native information with message $`T_i`$ revealed. Conditioning its chain rule on the refined future preserves the upper direction in (1). This proves (8a) at the code's mean block law. Fixed-size blocking does not change reliable rates per use: pad an incomplete last block and take the length to infinity.

Use the root $`\operatorname{Bernoulli}(q)^{\otimes k}`$ for all tests. The usual two-auxiliary outer bound [15,20] also admits this point. For a posterior label $`L_i`$ the individual ceiling is $`I(L_i;Y_i)`$ and the sum ceiling is that plus $`I(X;Y_{\bar i}\mid L_i)`$. Use the $`0,b`$ split of Section 3.5 for each label, independently given $`X`$. The sum tests were checked above; $`U_i(x)-(x/b)U_i(b)-2\eta>1.14209/2`$ gives the individual tests. Tensor the labels, multiplying all four bounds by $`k`$.

A posterior law $`L`$ of mean $`x`$ is a side experiment: an atom $`p`$ of weight $`a_p`$ has rows $`a_p(1-p)/(1-x),a_pp/x`$. Take products independently of the ports given $`X^k`$. Write $`L^k f=I(X^k;F\mid L^k)`$ for the expected profile of port $`F$` at the corresponding product posterior. In (8a) use `$Q_i^k,R_i^k,R_i^k`$ on the chain, $`P_i^k`$ on the separate roof. Native terms add across sites: the $`2w`$ component is paid by the original half-sum, and $`U_i(x)-R_iU_i-2\eta>1.14209/2`$ pays the excess $`\alpha_i-2w`$. There is a further argument for the **joint** ports.

Fix an arm, suppress its index and write $`O=P_{\bar i}^\#`$, with coarse and refined observations $`F,G`$. The remaining bill before weight $`w`$ is

```math
\begin{aligned}
(R^k-Q^k+O^k)f+(R^k-P^k)g
={}&I(F;X^k)-I(F;O^k)\\
 &+I(F;Q^k)-I(F;R^k)+I(G;P^k)-I(G;R^k).
\end{aligned}
```

Let $`C(V),\Phi(V)`$ denote sums of $`O k_t,\phi_i(t)`$ against the fair raw masses of the unary experiment $`V`$. At site $`j`$, telescope the three differences with exteriors
$`J=(X_{<j},O_{>j})`$, $`H'=(R_{<j},Q_{>j})`$, $`T=(R_{<j},P_{>j})`$, respectively. Each exterior is independent of the marked input. Thus the first increment is $`C(F,J)`$; the others are the $`R-Q`$ and $`R-P`$ evaluations of the unary profiles of $`(F,H')`$ and $`(G,T)`$. By the two tilt inequalities their sum with the first increment is at least

```math
C(F,J)+\Phi(G,T)-(C+\Phi)(F,H').
```

Put $`a_0=1-v_{\bar i}`$ and let $`D_0`$ be the law on $`a_0,v_i`$ of mean $`x`$. It is a garbling of both $`O`$ and $`P`$: splitting each atom to either enclosing support with its mean fixed reconstructs that source law. Thus the two positive terms dominate $`(C+\Phi)(F,R_{<j},D_{0,>j})`$ by convexity of the homogeneous column costs. We must still compare $`D_0`$ with $`Q`$, which need not be a garbling.

Change one future site and fix the other symbols including the block port. At its posterior $`p`$, the marked-input rows are proportional to $`(1-p)A_h+pB_h`$, $`h=0,1`$, with $`A_h,B_h\ge0`$, by averaging all other independent inputs. By homogeneity use rows $`U=A_0+zB_0,V=A_1+zB_1`$ at odds $`z=p/(1-p)`$, reweight each posterior mass by $`(1-p)/(1-x)`$ and restore the common factor $`1-x`$. The reweighted mean is $`\mu=x/(1-x)`$. Denote the two costs by $`c(z),d(z)`$. The second derivative of the $`C`$-summand at prior $`r'`$ is

```math
\frac{r'(1-r')(A_0B_1-A_1B_0)^2}
{\ln(2)\,UV[(1-r')U+r'V]} .
```

Consequently $`c''`$ is nonnegative and nonincreasing; take limits from positive rows. Both $`d`$ and $`.03c-d`$ are convex. Indeed on $`0<t<1`$ the raw derivative is
$`k_t(r')''=4r'(1-r')/[(1-t^2)(1+(2r'-1)t)\ln 2]`$ in $`t`$. The $`O`$-mass $`(1-x)/(1-a_0)`$ at $`a_0<1/2`$ gives $`(O k_t)''\ge4(1-x)a_0/\ln2`$, and the checker verifies $`2c_i/(1+\zeta_i)^3<.03\cdot4(1-x)a_0/\ln2`$. On $`t\le0`$ the transfer vanishes. Passing to the homogeneous perspective and then to affine rows preserves these convexities.

For a two-point odds law of mean $`\mu`$ with endpoints $`a',b'`$, the Jensen gap of $`c`$ is its variance times the divided difference $`c[a',\mu,b']`$. By integrating twice, this divided difference is the integral of $`c''((1-s-t)a'+s\mu+tb')`$ on $`s,t\ge0,\ s+t\le1`$. Both endpoints for $`D_0`$ are smaller than for $`Q`$, since $`a_0<l<x<v_i<h`$. The checker also verifies that the reweighted $`D_0`$ variance exceeds $`1.03`$ times the $`Q`$ variance. Hence the Jensen gaps obey

```math
\Delta_{D_0}(c+d)\ge\Delta_{D_0}c\ge1.03\,\Delta_Q c\ge\Delta_Q(c+d).
```

The mean values cancel. Summing over symbols and replacing the future sites successively proves nonnegativity for every joint refinement. Thus neither optimizing the rate weights nor intersecting all these block tests and full block UV removes the obstruction. This is still only a statement about the specified **equal-share family**.

### 3.6 Where a higher percentage is certified

**All shapes at unequal strengths.** If $`0\le r\le3/4`$, both grids in Section 3.2 can instead be used at $`\rho'=980001/10^6$` (**98.0001%**). Repeat (8) with this numerator and denominator. There are three initial boxes: the nonnegative skew square and both mixed-sign rectangles, each crossed with `$[0,3/4]`$ and the full four remaining coordinate intervals. The same reflection, cash and common-price tests apply. The zero-strength case again follows from $`1-e>\rho'`$. This is a separate computation, **not** an extrapolation from the reserve in Section 3.4. The comparison allows several different upper bounds; it does not promise this fraction of any one prescribed directional bound.

| Restricted cover | Paid boxes | Closed price intervals | Minimum rounded reserve |
|---|---:|---:|---:|
| Triangular | 58 | 226 | $`107551/2^{30}`$ |
| Square | 56 | 175 | $`872987/2^{33}`$ |

**Close spectra, including equal strengths.** Let $`d`$ be the supremum distance between the two cumulative distribution functions of the unit-fair tilt laws in Section 2.2, in the **same** input orientation. This is neither a raw total variation distance nor a requirement of shared atoms. The following simpler, sufficient tests use only the two directional bounds. Both endpoints of each interval are included.

| $`r`$ | $`[.705,.76]`$ | $`[.76,.80]`$ | $`[.80,.85]`$ | $`[.85,.90]`$ | $`[.90,.95]`$ | $`[.95,.97]`$ | $`[.97,1]`$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| Maximum $`d`$ used for 98.0001% | .248 | .214 | .175 | .139 | .107 | .097 | .094 |
| Maximum $`d`$ used for 97.51% | .276 | .240 | .198 | .161 | .129 | .120 | .118 |

These cutoffs are not claimed best. The second line is redundant for the operational comparison but illustrates what the directional bounds alone pay. To prove the table set $`y/m=u,\ z/m=rv,\ f=u-rv`$. At $`x=\min(p,1-p)`$ let $`P=-2x\log_2x`$ and $`L=-2(1-x)\log_2(1-x)$`. By tilt monotonicity (proved in Section 4.4) the endpoint range is `$[L,P]`$. Summation by parts against the difference of the laws gives $`|u-v|\le d(P-L)`$. Thus, with $`c=1-r+rd,\ k=rd`$,

```math
\max f\le A=\max_x(cP-kL),\qquad \max(-f)\le B=\max_x(kP-cL).
```

At a fixed root $`q`$, a colored cloud of that mean can attain the priced increment $`H\max\{(1-\lambda)f,-\lambda f\}(q)$` above the priced bare terms of (5). This dominates both `$(1-\lambda)Hf(q)`$ and $`\lambda H(-f)(q)`$. The same-price combination of directional ceilings has the **sum** of these increments. Its excess is at most $`\min((1-\lambda)A,\lambda B)\le AB/(A+B)`$, interpreted as zero for $`A=B=0`$. Separation at this root, then maximization over roots, gives the same upper bound on $`(C_\Sigma-M_1)/m`$. Since $`M_1\ge m`$, the checker need only show $`\rho' AB\le(1-\rho')(A+B)`$, replacing $`\rho'`$ by $`\rho`$ for the second row.

Both maxima increase weakly with $`d`$. At fixed $`d`$, $`A`$ decreases and $`B`$ increases with $`r`$, so on a closed strength panel take $`A`$ at the left end and $`B`$ at the right. Use $`x=j^2/(2\cdot512^2)`$, upper values of $`P`$ plus the square-grid fee of Section 3.2, and lower values of $`L`$ (its chord is a minorant). This bounds each maximum by a nodal maximum; the harmonic expression is nondecreasing in both nonnegative arguments. The two directed logarithm evaluations each close 85 and 98 radial panels respectively, bisecting both children on a failed test.

## 4. Three receivers

Sort the fair heights as $`m(1,s,t)`$, $`m>0`$, $`0\le t\le s\le1`$. Write $`r=(1,s,t)`$, $`f_i(p)=I_p(X;Y_i)`$ for $`i=0,1,2`$, $`F_\Sigma=m(1+s+t)`$, and $`L=\max_{i,p}f_i(p)`$. Then $`m\le L\le M_1^{(7)}`$. The latter is the supremum of one-use Marton-type sums permitting one auxiliary for each nonempty decoding set: one common layer, three pairs and three private layers. Smaller sets can superpose on their supersets. We give the packing argument for the specific unbinned laws we use, so the guarantee applies even if the hierarchy is restricted to these laws. Not every law needs all seven layers.

### 4.1 Achievable decoder constraints

Take a common root of prior $`q_0`$, with labels $`b`$ of probabilities $`w_b`$ and conditional priors $`z_b`$ of mean $`q_0`$. In a pair branch $`P_b=\{i,j\}`$ split $`z_b`$ into priors $`a,c`$ with probabilities $`u,v`$, routing the first leaf to $`i`$ and the second to $`j`$. Define

```math
S_b=u f_i(a)+v f_j(c),\qquad
J_{d,b}=f_d(z_b)-u f_d(a)-v f_d(c),\qquad h_b=\min_{d\in P_b}J_{d,b}.
```

For a unicast branch of owner $`i`$ use $`S_b=f_i(z_b)`$, no pair, $`h_b=0`$. An achievable sum is

```math
L_T=\min_d\left[f_d(q_0)+\sum_b w_b\{S_b-f_d(z_b)+e_{d,b}\}\right],
\qquad
e_{d,b}=\begin{cases}J_{d,b}&d\in P_b,\\ h_b&d\notin P_b.\end{cases}
\tag{9}
```

Generate independent conditional books below each common word. At a position with label $`b`$ only the indicated pair book is active, and at a leaf only its owner sends an input satellite. Inactive variables are constant. There is no binning penalty. Allocate the weighted routed private informations and, to each pair, $`\sum_{b:P_b=P}w_b h_b`$. Write $`A_d`$ for the total private information routed to $`d`$, i.e. the sum of its leaf informations times their unconditional weights. With the correct root, decode incident pairs and then the private satellite.

More explicitly, let $`\mathcal P_d`$ be the incident pairs, $`W`$ the root, $`U_E`$ the tuple of books for $`E\subseteq\mathcal P_d`$, and $`V_d`$ the private satellite. Each nonempty downward-closed error set with correct root consists of $`V_d`$ and some $`U_E`$. Its packing bound is

```math
I(V_d,U_E;Y_d\mid W,U_{\mathcal P_d\setminus E})
= A_d+\sum_{P\in E}\sum_{b:P_b=P} w_b J_{d,b}.
```

Use the chain rule with the missing pairs first: their active labels are disjoint given $`W`$, and each reveals its split but not the private input. Given all incident pairs, the remaining satellite contributes exactly $`A_d`$. This proves every correct-root packing inequality, including $`E=\varnothing`$.

For a wrong root, test for the existence of a jointly typical incident tuple. All books under that root are independent of the true output. The root rate plus all incident pair rates and the decoder's private rate may approach the information of this whole tuple. At a nonincident pair branch the residual input information is $`f_d(z_b)`$; at an incident pair only the other owner's leaf remains unknown. At a unicast branch the residual is zero for its owner and $`f_d(z_b)`$ for the others. Adding back the rates not decoded by $`d`$ gives exactly (9). Equivalently the available root rate is the minimum over $`d`$ of

```math
f_d(q_0)-\sum_b w_b f_d(z_b)
  +\sum_{b:d\in P_b}w_b(J_{d,b}-h_b)\ge0.
```

Allocate the common and pair bits to original private messages of their members, count them once, and back off nonzero rates before taking closure. If a pair split is **promoted** to the root, replace its label by two labels of masses $`w_bu,w_bv`$. Then $`e_{d,b}=J_{d,b}`$ for every $`d`$ on that branch, and it has no pair payload. The menu also permits just one owner or just a two-user split without a common root, of value $`S_b+h_b`$. With a fixed tree and promotion choices, (9) is a minimum of linear forms: expand every choice for an outsider's minimum and then the decoder minimum. Thus it is concave in the array of nodal profiles.

### 4.2 Upper bounds for the same code

For each order $`i,j,k`$, reveal preceding messages successively. Dropping the last nonpositive term and applying Section 2.1 gives the ceiling

```math
P_{ijk}(q)=f_i(q)+H(f_j-f_i)(q)+H(f_k-f_j)(q).
\tag{10}
```

For the terminal-discounted version use $`\lambda=7/8`$ on the last Fano inequality. By (1),

```math
R_i+R_j+\lambda R_k\le f_i(q)+H(f_j-f_i)(q)+H(\lambda f_k-f_j)(q)+o(1).
```

Choose each terminal once, keeping the other two in a fixed priority order. Sum the three right sides **at the same $`q`$** and divide by $`2+\lambda=23/8`$. This restores coefficient one on every rate.

For a third ceiling, take an actual receiver $`J`$ as a physical test word. Independence gives $`\sum_i I(T_i;J^n)\le I(T_0,T_1,T_2;J^n)\le I(X^n;J^n)`$, hence $`\sum_i D_J^{T_i}-2D_J\ge0`$. Add this slack to the Fano sum. For nonnegative $`a_i`$ summing to one, keep $`\sum_i a_iD_i`$; the remaining terms are

```math
\sum_i\big[(D_J^{T_i}-D_i^{T_i})-(1-a_i)(D_J-D_i)\big].
```

Switch the same two words in both differences, refining the second posterior by $`T_i`$ for the first. For $`g_i=f_J-f_i`$ the ceiling is

```math
\sum_i a_i f_i(q)+\sum_i H\big[H g_i-(1-a_i)g_i\big](q).
\tag{11}
```

Use $`a_J=0`$ and $`a_i=1/2`$ otherwise. The pivot's own term vanishes. All of (10), the combined discounted row and (11) are convex in the profile array for fixed choices, even after maximizing over a fixed interval of $`q`$.

### 4.3 Continuous prior errors, including signed cancellation

Use $`Q=4096`$ ticks. Starting at $`0,1`$ on the left, from a positive tick $`a`$ take the largest power-of-two step $`w\le64`$ dividing $`a`$ with $`w^2\le4a`$, up to $`Q/2`$. Reflect about $`Q/2`$. There are 129 knots. Let $`E_y`$ be a unit profile minus its polygonal interpolation. The numerical lemmas are

```math
0\le Q E_y\le147/100,\qquad Q(E_y-E_z)\le130/100
\tag{12}
```

for any two unit profiles at the **same** prior. In particular the more generous fee $`D_{\ast}=3/(2Q)`$ is valid. Here is the finite test proving (12).

For an interior left panel in real units $`[a,a+w]`$ write $`p=a+wv`$. Divide $`0\le v\le1`$ into $`N'`$ equal subpanels. On each, let $`p_0`$ be its left endpoint in the prior coordinate. For $`|d|\in[l,h]`$, an upper on $`-\frac{d^2}{dv^2}(QE_{K_d})`$ and a lower valid for every second tilt are, by (2),

```math
U=\frac{4Qw^2}{F(l)[1-(1-2p_0)h]},\qquad
B=\frac{4Qw^2}{(\ln2)(2-2p_0)}.
```

Use $`U`$ rounded up and $`B`$ rounded down. Take $`c=U`$ or $`c=\max(0,U-B)`$ for the two tests. The zero-boundary solution with curvature $`c`$ is the integral of $`c(z)G(v,z)`$, where $`G(v,z)=\min(v,z)(1-\max(v,z))`$. It majorizes the corresponding error by concavity of the difference. At subpanel ends integrate the linear pieces exactly; in each subpanel add $`c/(8N'^2)`$ to the larger endpoint bound. One computation uses 512 uniform tilt bins, 96 positive terms for a lower $`F(l)`$ and $`N'=32`$; the other uses 256 quadratic bins, directed logarithms and $`N'=48`$, integrating by slope differences. Both check every left interior panel. At the endpoint, $`|d|\le7/8`$ gives curvature at most 64, hence $`QE\le8/Q`$; otherwise compare to $`-2p\ln p/F(7/8)`$ to obtain $`QE\le2/(\mathrm e F(7/8))<1.30`$. Reflection and averaging over the two spectral laws complete the test.

Consequently a signed form of unit profiles with nonnegative strengths $`A,B`$ has upper interpolation error

```math
A E_y-B E_z\le \big[1.47A-0.17\min(A,B)\big]/Q .
\tag{13}
```

Split off the common strength and use $`E_z\ge0`$ on any remaining negative part. This is a bound on a signed error, not a claim that each separate error is at most $`1.30/Q`$.

### 4.4 Two strength reductions and a weak-message replacement

For the next finite comparisons, each $`K_d(p)`$ is nondecreasing in signed $`d`$ when $`p\le1/2$`, with the reverse direction on the right. Indeed normalize the Green representation from (2) by its value at `$1/2`$. The ratio $`G(p,z)/G(1/2,z)`$ is nonincreasing in $`z`$ for $`p\le1/2`$. Increasing $`d`$ multiplies the normalizing measure by a nonincreasing likelihood ratio proportional to $`[1+(2z-1)d_{\rm old}]/[1+(2z-1)d_{\rm new}]`$. Two nonincreasing functions have nonnegative covariance. Limits give the poles. Thus outward bounds at tilt-bin ends enclose the **whole interval**. The two tests use respectively 128 and 256 closed signed bins, grouping four or two consecutive panels of the 513-knot signed dictionary of Section 4.5.

**Small $`s+t`$.** Recouple the two weak outputs independently given $`X`$ and let a super-receiver observe both, so it can run both original decoders. Its profile is $`f_1+f_2-I_p(Y_1;Y_2)\le f_1+f_2`$. The two-receiver order starting with receiver 0 gives $`f_0+H(f_1+f_2-f_0)`$ as an upper. In units of $`m`$ the aggregate weak profile is $`(s+t)`$ times a single unit mixture. For $`\tau=93/100`$ and $`v_0=27/40`$, at every pair of distinct knots $`a<b`$ and knot $`q\in[a,b]`$, let $`\pi`$ denote the two-atom split of mean $`q`$. Certify **one** nodal unicast prior $`r'`$ for the entire chord:

```math
\inf_d\{K_d(r')-\tau[K_d(q)-\pi K_d]\}
\ge\tau\{v_0\sup_e\pi K_e+(1+v_0)D_*\}.
\tag{14}
```

There are 366,016 triples including endpoints. The left side uses low, high, low ordinates in that order; the right side uses highs. The fee pays the leading root and positive aggregate weak term. Integrate over the two laws, use nonnegativity for $`s+t\le v_0`$, and take the best nodal unicast. Between consecutive knots a fixed chord and interpolated root are affine, and the same unicast optimum dominates both endpoints even if the displayed trials differ. This proves $`L\ge.93 C_\Sigma`$ on this strip, not everywhere. Both readers also pay $`(\tau,v_0)=(37/40,69/100)`$, giving a slightly wider strip at the lower target.

**Large $`s+t`$.** On $`s+t\ge27/40`$ the second finite comparison gives

```math
F_\Sigma\ge(17/12)C_\Sigma.
\tag{15}
```

Use the fixed order $`0,1,2$`. The nodal version of (10) plus `$D_{\ast} F_\Sigma`$ is convex in $`(s,t)`$ at fixed shapes, whereas $`12F_\Sigma/17`$ is affine. Test only the clipped triangle's vertices $`(27/40,0),(27/80,27/80),(1,0),(1,1)`$. By convexity in the nodal array, product averaging of the three spectral laws reduces this **upper** test to pure tilts. At each middle bin and root knot maximize the leading root **together with** its incoming roof over the leading bin, and the outgoing roof over the last bin. Use the same middle bin in both roofs. Upward hull rounding and high positive, low negative occurrences give the required inequality against $`12F_\Sigma/17`$ at every knot.

**Small $`t`$.** Put $`g=f_0-f_2`$. Switching the same words for $`I(T_2;Y_2^n)-I(T_2;Y_0^n)`$ without and with $`T_2`$ gives at most $`n\sup_p[Hg(p)-g(p)]`$. In units of $`m`$ bound this by

```math
\delta(t)=\sup_{y,z;\,a\le p\le b}\{tJ_z-J_y\},\qquad J_y=y(p)-\pi_{a,p,b} y ,
```

where $`y,z`$ are unit shapes. This is convex and nondecreasing in $`t`$ by $`J_z\ge0`$. For each nodal triple maximize the weak gap using highs at the root and lows at the ends; minimize the leading gap by the reverse choices and clip its lower bound at zero. Add $`(1+t)D_{\ast}`$ for the positive terms of $`Hg-g`$. The same polygonal reduction as in (14) applies. The independent upper bounds in millionths are:

| $`t`$ | Integer logarithms | Directed 256-bit logarithms |
|---|---:|---:|
| $`.15`$ | 19,261 | 19,205 |
| $`.17`$ | 24,251 | 24,206 |
| $`.19`$ | 29,747 | 29,703 |
| $`.21`$ | 35,757 | 35,722 |

By Fano and independence,

```math
n R_\Sigma\le I(T_0,T_2;Y_0^n)+I(T_1;Y_1^n)+nm\delta(t)+o(n).
```

Receiver 0 need **not** decode $`T_2`$ in the original code. Instead take $`(T_0,T_2)`$ and $`T_1`$ as independent inputs to the old encoder and channel viewed as a memoryless superchannel. Generate two new independent codebooks under their old product law. Packing while treating the other input as noise achieves the two mutual informations per super-use, with simultaneous reliability by the union bound. Dividing by $`n`$ yields $`C_{01}\ge C_\Sigma-m\delta(t)`$ for the original two active marginals. The two-user scheme embeds in the seven-subset hierarchy with the third message absent.

It suffices to use $`\beta=19/20`$ against $`C_{01}`$. Section 3 proves more than this; a separate two-active-receiver cell proof also gives $`\beta`$ without Section 3. Since $`m\le M_1^{(7)}`$, for $`t\le37/200`$,

```math
\delta(t)\le\frac{24251+3\cdot29747}{4\cdot10^6}
=\frac{28373}{10^6},\quad
M_1^{(7)}\ge\frac{C_\Sigma}{1/\beta+\delta(t)}
\ge\frac{19000000}{20539087}C_\Sigma.
\tag{16}
```

This uses the **upper chord** of the convex debit, not an interpolation of achievable ratios. Likewise, at $`t=.163`$ the debit is at most $`(7\cdot19261+13\cdot24251)/(20\cdot10^6)`$, giving a coefficient above $`.93`$ throughout $`t\le.163`$.

### 4.5 The all-strength finite comparison

Write $`\kappa=185/200`$. Partition the code-prior interval into eight closed eighths $`I`$. For a fixed row $`j`$ let $`U_{j,I}`$ be the maximum of its nodal upper on $`I`$ before the continuous fee, in physical units. Put $`B_j=F_\Sigma`$ for ordinary and discounted orders, $`B_j=F_\Sigma+f_J(1/2)$` for (11). For every cell and every owed group the finite assertion is that **one** nonnegative mixture `$\theta`$ with total one satisfies

```math
\sum_{T,j}\theta_{Tj}
\left[L_T-\kappa\{U_{j,I}+D_* B_j\}\right]\ge0 .
\tag{17}
```

Each $`L_T`$ is achievable, so their weighted mean is no larger than the best one. The prior of $`T`$ need not be the code prior. Every chosen row bounds the **same** code, not separate codes at separate priors.

**Geometry.** In rate ticks $`2^{-20}`$ enclose the 129 ordinates of each signed tilt
$`d_j=\operatorname{sgn}(j)[1-(1-|j|/256)^2]`$, $`-256\le j\le256`$. At each nonnegative knot take the difference of the band midpoints at $`1/8,7/8`$, normalize by its value at the pole and round to a multiple of $`2^{-16}`$. Call this name $`x`$; reflect it oddly. The even name is $`V(|x|)`$, where $`V`$ linearly joins heights $`(0,21,80,161,256)/256`$ at $`(0,1,2,3,4)/4`$. The reader reconstructs these by subtracting the zero-tilt midpoint sum, normalizing by the pole-minus-zero sum, and rounding the values at the first knots reaching the quarter skews to multiples of $`1/256`$. It checks convexity and the endpoints. Names are rational coordinates, not asserted physical moments of a channel at a corner.

The original comparison checks each proposed affine minorant and majorant at **both names** of each closed tilt interval against its entire ordinate enclosure. Interpolate the two names linearly in signed tilt and integrate over the spectral law. The compact reproof uses (3) at $`J=1024`$ and interpolates each fine knot in **tilt**, not knot index, between its two coarse neighbors. In rate ticks, the maximum of
$`\pi l_{\rm coarse}-l_{\rm fine}`$ and $`h_{\rm fine}-\pi h_{\rm coarse}`$ over all fine knots and ordinates is $`117/10`$, where $`l,h`$ are outward bounds and $`\pi`$ interpolates the coarse endpoints. The additional continuum error is at most $`27/4`$ ticks by (3).

To use **the very same chart**, including for restricted sectors, one must undo the $`F`$-reweighting in (3). On a fine interval of width at most $`2/1024`$, (2) bounds the oscillation of $`F`$ by $`8/1024+1/4096`$: the first 1024 nonconstant terms have derivative sum at most $`\sum_{j=1}^{1024}1/(2j)<4`$, and the remaining sum is at most $`\sum_{j>1024}1/(4j^2)\le1/4096`$. For interpolation coordinate $`u`$ the change in weight is at most $`u(1-u)|\Delta F|/\min F\le|\Delta F|/2`$. The largest adjacent fine-knot ordinate difference is at most 444 ticks. Thus changing back to linear weights costs at most $`3663/2048`$ ticks. The total $`117/10+27/4+3663/2048`$ is below 32. Widen each nonanchor coarse ordinate by 32 ticks on both sides, keep the three anchors exact and check each plane at every coarse name. Ordinary interpolation on a fine interval followed by interpolation to the coarse ends is precisely linear interpolation on the coarse interval. No angular error is subtracted again from (17).

Every mean name lies between $`V(|x|)`$ and 1. By simultaneous input reflection take the strongest skew nonnegative. Cut into four quarter strips for it and eight for each other arm: $`4\cdot8\cdot8=256`$ products. Triangulate each closed strip from the top of its inner edge to the bottom of its outer edge. The outside strip on each side has only one nondegenerate triangle. There are $`7\cdot14\cdot14=1372`$ initial triangle products, each with the full strength triangle $`(0,0),(1,0),(1,1)`$.

**Why the corners suffice.** At each knot, affine lower and upper sheets bound the true unit ordinate at the mean name. In its triangle use barycentric weights $`\mu`$. The ordinate is between the two $`\mu`$-averages of corner bounds. Interpolate between those averages and use the same interpolation fraction at all three corners for that ordinate. This gives corner arrays representing the true profile, with the **same $`\mu`$ at every knot**. Multiply the three geometric weight vectors and the barycentric weights of the strength triangle. The resulting average represents the actual scaled array because each strength multiplies its own unit profile. This is not an assumption of independent broadcast outputs. There are at most $`3^4=81`$ products to check; vertices identical after zero scaling need only be counted once.

For each fixed row use upper signed evaluations and upward-rounded upper hulls. For each decoder expand the **whole** linear form (9) before taking interval endpoints, then take the minimum over the decoder and outsider choices. Round down. At each corner check the integer version of (17) with $`200`$ times the lower versus $`185`$ times the upper including the rounded-up fee. The extra pivot fee uses an upper bound on the pivot fair height. A common mixture passes throughout by concavity of the lower and convexity of each fixed upper. Optimizing separately at every corner would not suffice.

**Closed traversal.** Start every root with all eight groups unpaid. Remove only groups proved at the current product. If any remain, bisect one triangle edge at its exact midpoint and send the entire remaining mask to **both** closed children. The reader reconstructs the root order, every pending product, each shape's affine sheets, the legal priors, leaf owners, promotions and positive integer masses. It rejects a skipped root, a repeated group, an unpaid leaf, a truncated stream or trailing bytes. The original 34-range certificate records 34,724,188 nodes, 17,362,780 leaves and 20,840,380 grouped witnesses, with no open groups. The identity $`2\cdot17{,}362{,}780-1372=34{,}724{,}188`$ checks the census, **not** the inequalities. The separate compact certificate recomputes a new subdivision and permits common mixtures across the three row families; this is valid because all rows compare with the same code. It need not have the original node count.

### 4.6 From the paid target to the stated fraction

In (17) the paid error is $`1.50B_j/Q`$. Replacing 1.50 by 1.47 in the actual continuous upper costs less by at least $`.03F_\Sigma/Q$` in every row. The signed saving (13), in additional units `$.17m/Q`$, is at least:

* $`2t`$ for the two differences of an ordinary order;
* $`3(1+\lambda)t/(2+\lambda)=45t/23`$ for the sum of the three discounted paths, since each returns $`t+\lambda t`$ before normalization;
* $`3t`$ for (11), since each of two arms returns at least $`t`$ in its inner difference and $`t/2`$ in the opposite outer one. The positive strengths paid are exactly $`2r_J+\sum_{i\ne J}r_i`$.

The savings apply before each roof, so they survive nested majorization and nonnegative mixtures. For $`t\ge37/200`$ one has $`t/(1+s+t)\ge t/(2+t)\ge37/437`$. For $`s+t\ge27/40`$ use (15). Subtract the actual fees from the paid fees in (17), apply the code bounds and let the error vanish. This yields

```math
\begin{aligned}
M_1^{(7)}
&\ge \frac{37}{40}\left[C_\Sigma+\frac{F_\Sigma}{Q}
\left(\frac3{100}+\frac{17}{100}\frac{45}{23}\frac{37}{437}\right)\right]\\
&\ge \frac{37}{40}\left[1+\frac{17}{12\cdot4096}
\left(\frac3{100}+\frac{17}{100}\frac{45}{23}\frac{37}{437}\right)\right]C_\Sigma\\
&=\frac{304655958747}{329351168000}C_\Sigma .
\end{aligned}
```

On the complement, (14) or (16) gives a strictly larger coefficient. The exact fraction lies strictly between $`925018607/10^9`$ and $`925018608/10^9`$, so the advertised percentage is rounded **down**. This proves the second comparison.

### 4.7 A direct consequence of combining the two bounds

The preceding three-receiver calculation only requires a 95% pair guarantee. There is a small further improvement if one uses Section 3 as well. Put the merged cloud (trial index and child label) in $`U_{\{0,1\}}`$, keep the two private descendants and set the other four auxiliaries constant. The third receiver has no message to decode. The pair's private rates are the two averaged routed informations, and its cloud rate is the smaller of the two cloud informations at the **merged** prior. These satisfy both individual satellite and joint cloud-plus-satellite packing bounds. Thus the hierarchy contains the two-bill LP of Section 4.8 even though that LP need not be a single binary-branch tree in (17).

In particular, writing $`V`$ for the best sum in the union of these pair trials and the three-receiver menu, $`V\ge m`$ and $`V\ge(9751/10000)(C_\Sigma-m\delta(t))`$. Move the debit to the other side and use $`m\le V`$. For **$`t\le.21`$ only**, the last debit in the table gives a fraction at least

```math
\frac1{10000/9751+35757/10^6}=\frac{9751000000}{10348666507}>.93.
```

On $`t\ge.21`$ replace $`37/437`$ by $`21/221`$ in Section 4.6, since $`t/(1+s+t)\ge t/(2+t)`$. The other strip (14) is unchanged. Consequently the **combined** universal fraction is at least

```math
\frac{37}{40}\left[1+\frac{17}{12\cdot4096}
\left(\frac3{100}+\frac{17}{100}\frac{45}{23}\frac{21}{221}\right)\right]
=\frac{9063002703}{9797632000}>92.5019709\%.
```

This is a separate corollary of the two comparisons, not a higher target passed by the three-receiver forest. Its excess over the stated three-receiver fraction is $`9435/8563130368>2^{-20}`$. It still does not give a universal 93% result.

### 4.8 What can actually be computed?

The proof also supplies finite inner values without optimizing the full hierarchy. For two receivers take all colored trials of (5) on the triangular prior grid. Let $`V_2`$ be the largest minimum of the two **averaged** bills over probability vectors on those trials. This is a finite linear program: maximize $`v`$ subject to each averaged bill being at least $`v`$. Merging the trial index into the cloud makes $`V_2`$ achievable. Separation in Section 3.1 proves the guarantee for $`V_2`$ itself. If the second arm is null, nodal unicast loses at most $`me\le eC_\Sigma`$ by Section 3.2, with $`1-e>9751/10000`$.

For three receivers take the best of the pairwise $`V_2$` values, nodal unicasts, pair-only splits and (9) on the 129 knots with two initial root labels, allowing either or both pair splits to be promoted. Use every legal owner assignment and mean-preserving split. This finite maximum `$V_3$` contains every trial in the compact proof of (17), and the other two strips only need nodal unicast and a pair. Thus with `$\rho`$ the corresponding guaranteed fraction, $`V_K\le C_\Sigma\le V_K/\rho`$.

**Selecting a rational achievable sum.** Write $`m`$ for the largest fair information in either problem and use the rational scale

```math
b=\tfrac12\max_i\sum_y c_{iy}d_{iy}^2.
```

Equation (2) gives $`b\le m\le2b`$. Return zero for $`b=0`$. Otherwise the two reserves in Sections 3.4 and 4.7 imply $`V_K\ge\rho C_\Sigma+2^{-20}b`$ for the headline $`\rho`$ of that receiver count. No lower cutoff on $`b`$ is needed.

Enclose every required **physical** profile ordinate to width $`2^{-25}b$`. Evaluate signed forms outwards before taking minima. Their absolute coefficient sums are at most three in (5) and five in (9): one root, the weighted owner terms, the subtracted branch terms, and at most two units from the Jensen differences. Hence each complete bill has width at most `$5\cdot2^{-25}b<2^{-22}b`$. A minimum, probability average or optimum over the fixed simplex preserves the uniform error bound. Use the lower bills and let $`v`$ be their optimum. For the two-bill LP enumerate single trials and mixtures of two trials at a crossing of their averaged bills: a vertex with $`k`$ positive weights has normalization and at most two active bill constraints for the $`k+1`$ unknowns, so $`k\le2`$. Parallel or coincident bills need no interior crossing. For the three-user maximum keep the best lower-valued candidate, including all three such pair LPs. The winning weights and law are rational. By downward closure

```math
\rho C_\Sigma < v-2^{-22}b \le V_K \le C_\Sigma .
```

This rule need not identify the exact optimizer or resolve ties between logarithms. On explicitly listed rational tables the nonzero rational $`b`$ has polynomial bit length: all contributing rational denominators can be multiplied with bit cost bounded by a polynomial in the table size. Thus the required number of precision bits is polynomial. Use the log series in Section 5 after range reduction, omitting zero terms. The number of knots, trials and comparisons is fixed independently of the channel description, though very large. This proves a polynomial-bit-time **fixed-factor rate selection** statement, not a practical runtime bound or a uniform approximation scheme for capacity.

**Estimation is different.** The geometric midpoint $`V_K/\sqrt{\rho}`$ estimates a **positive** $`C_\Sigma`$ within multiplicative factor $`1/\sqrt{\rho}`$, but need not be achievable. The factors are less than $`1.0127`$ and $`1.039741$`, respectively (round **up**, not down). The same holds with the selected rational sum in place of `$V_K`$. Better numerical accuracy on $`V_K`$ does not shrink the fixed capacity bracket to a point.

### 4.9 Five restricted shape comparisons

The following are **local** improvements at every code prior. Each row is a product of four small closed triangles, not a whole shape sector. Use the chart in Section 4.5: interpolate linearly in signed tilt between adjacent names, then take the spectral mean for each of the three receivers. The exact integer vertices are `FACE_PRODUCTS` in the checker, in order of the three mean names followed by $`(s,t)`$, all in units $`2^{-22}`$. A common reflection and sorting by strength are allowed. This check uses whole adjacent intervals, not the 32-tick collar.

Here $`z:(a_i,c_j)`$ denotes a pair branch of prior $`z`$ with leaf $`a`$ routed to $`i`$ and $`c`$ routed to $`j`$. All priors are in units $`1/4096`$. Normalize the listed branch masses to sum to one; their weighted mean is the displayed root.

| Product | Root | Masses | Branches | Guaranteed fraction |
|---|---:|---|---|---:|
| A | 2048 | $`1:1`$ | $`1280:(384_2,2816_0)`$; $`2816:(1280_0,3712_1)`$ | $`>93.55\%`$ |
| B | 2304 | $`2:11`$ | $`896:(256_2,1792_0)`$; $`2560:(1280_0,3712_1)`$ | $`>93.33\%`$ |
| C | 2176 | $`1:3`$ | $`1024:(256_2,2048_0)`$; $`2560:(1152_0,3712_1)`$ | $`>94.83\%`$ |
| D | 2176 | $`6:11:1`$ | $`1152:(384_2,2560_0)`$; $`2688:(1152_0,3712_1)`$; $`2688:(1280_0,3712_1)`$ | $`>93.47\%`$ |
| E | 1920 | $`215:84:13`$ | $`1408:(384_1,2560_0)`$; $`3072:(1408_0,3712_2)`$; $`2944:(1408_0,3712_2)`$ | $`>93.81\%`$ |

For each decoder, expand (9) before enclosing a signed form. On D the two equal-prior labels are distinct; on both D and E the outsider makes a separate election on **each** nonincident branch. For a form in one receiver's unit profile, take a signed upper using the bands at each knot and its two neighbors (one neighbor at a pole). Monotonicity from Section 4.4 covers the adjacent closed intervals. For proposed slopes subtract their dot product with each name from that upper and take the largest residual as intercept. The resulting plane bounds the form at the spectral mean. Maximize it over the three shape vertices and multiply by the worse strength endpoint, respecting the sign. Negation gives a lower. No optimality of the proposed slopes is needed.

Apply these same bounds to individual ordinates for the upper rows. B uses the terminal-discounted row with priority $`(1,2,0)`$. A, C and E use (11) with $`J=0`$; D takes the better of this and the ordinary order bound. For the latter, maximize each fixed order on a whole elementary panel before taking the minimum over orders, then maximize over panels. Pay $`D_{\ast}`$ times the maximum positive strength sum, including the extra pivot allowance. Comparison with the fixed lower gives the strict entries above. These calculations do not use the 256-sector forest.

The restrictions are nonvacuous. The checker exhibits a strictly positive representation of each shape triangle's centroid by three **nonzero** tilt knots, and verifies nonzero areas and strict order at the strength centroid. For nominal centroid weights $`\sigma_d`$ set raw masses $`\epsilon r_i\sigma_d/D(d)`$ on those knots. Fill the remaining mass with a single balancing tilt of order $`\epsilon`$. Its fair contribution is $`O(\epsilon^2)$` by (2), so the normalized shape and strength coordinates tend to the respective centroids. For sufficiently small positive `$\epsilon`$ the marginals are physical and lie inside the indicated product.

### 4.10 A higher target on 38 complete sectors

Index a sector by $`64i+8j+k`$ where the three skew intervals are $`[i,i+1]/4`$, $`[j-4,j-3]/4`$, $`[k-4,k-3]/4`$ after the common reflection. The **separate** `--higher` test replaces 185 by 186 in (17) on the half-open index ranges $`[0,3)`$, $`[192,195)`$ and $`[224,256)`$. Each geometric interval is closed, with all three even coordinates, all strengths and all code priors. Since $`C_\Sigma\le\sum_i\max_p f_i(p)\le2F_\Sigma`$, even just the individual rebate $`.03F_\Sigma/Q`$ gives

```math
\frac{186}{200}\left(1+\frac{3}{200Q}\right)=\frac{76185879}{81920000}>93.00034\%.
```

No group in the other 218 sectors is promoted by this argument. In particular the five local trees of Section 4.9 do not pay for entire sectors.

| Sector range | Nodes | Leaves | Grouped comparisons |
|---|---:|---:|---:|
| $`[0,3)`$ | 67,090 | 33,550 | 39,161 |
| $`[192,195)`$ | 21,671 | 10,838 | 15,235 |
| $`[224,232)`$ | 130,546 | 65,287 | 78,429 |
| $`[232,240)`$ | 58,098 | 29,063 | 36,060 |
| $`[240,256)`$ | 49,244 | 24,643 | 29,849 |

These are counts from the compact 186/200 computation, not the original 185/200 census. All five streams terminated with no unpaid groups.

For comparison, an additional row used in the original higher-target streams, but not required by the compact checker, uses a tagged physical mixture $`f_J=(1-\theta)f_i+\theta f_k`$, $`0\le\theta\le1`$, at **each site**. With $`h=f_J-f_j`$, the row is $`f_i+H(f_k-f_i)+H[Hh-h]`$. Insert $`D_J^{T_i}`$ and $`D_J^{T_i,T_j}`$ in the ordered telescope. The switches from $`i`$ to $`J`$ and $`J`$ to $`k`$ cost respectively $`\theta H(f_k-f_i)`$ and $`(1-\theta)H(f_k-f_i)`$. The two remaining switches with opposite signs have the same exterior, with $`T_j`$ additionally disclosed for the positive $`h`$; conditional splitting gives $`H[Hh-h]`$. Its total positive height, including the first two terms, is $`F_\Sigma+f_J(1/2)`$. This proves the higher-target transfer for that row as well.

## 5. Verification contract

The companion single-file checker runs under `python3 -B -I -O`. The default checks the arithmetic lemmas, numerical enclosures, spectral and three-receiver strength tests, local products, transfers and historical index. **Use `--full` for the universal cell proofs**, or run `--two` and disjoint `--sectors FIRST END` jobs covering the half-open interval `[0,256)`. The two-receiver run also covers the restricted $`r\le3/4`$ comparison. Run `--higher` separately for Section 4.10. The checker requires 64-bit Linux, `g++` with C++17 and signed-overflow sanitization, `libmpfr.so.6` and executable temporary storage; no external solver, saved search tree or channel data are needed. The optional `--original DIR` mode uses pinned archival sources to regenerate the 32-sector pair proof and the selected original three-receiver streams rather than the compact subdivision. Historical endpoints must be boundaries of the 34 indexed ranges. The archival sources use assertions, so this mode explicitly launches them with optimization **off**. Neither reading a receipt nor running the numerical lemmas alone verifies a cell of either universal cover.

The arithmetic uses integer logarithm enclosures at scale $`2^{80}`$ and a second computation with MPFR at 256 bits, rounding down and up. For example, reduce a natural logarithm to $`1\le x\le2`$ and use $`2\sum_{j\ {\rm odd}}z^j/j`$ with $`z=(x-1)/(x+1)\le1/3`$; the tail from odd $`k`$ is at most $`2z^k/[k(1-z^2)]`$. The independent square grid uses the positive series for $`-\ln(1-z)`$ with tail at most $`z^k/[k(1-z)]`$. Zero likelihoods contribute zero, not a logarithm at zero. Positive denominators are bounded oppositely to the numerators. The two-receiver readers require equal integer unit dictionaries and either identical or union-enclosed raw data. The three-receiver reader requires agreement of both coarse and fine integer tables. All geometric acceptance tests use integer floors for lower bounds, ceilings for upper bounds and exact sign tests after clearing positive denominators. The floating searches may fail to propose a witness but cannot certify one. The two prior meshes use different hull traversals and distinct integer payment scales. Optimizing the Python interpreter does not remove the checks.

## References

1. T. M. Cover, [“Broadcast channels,”](https://doi.org/10.1109/TIT.1972.1054727) *IEEE Trans. Inf. Theory* **18**(1), 2–14 (1972).
2. B. E. Hajek and M. B. Pursley, [“Evaluation of an achievable rate region for the broadcast channel,”](https://doi.org/10.1109/TIT.1979.1055989) *IEEE Trans. Inf. Theory* **25**(1), 36–46 (1979).
3. K. Marton, [“A coding theorem for the discrete memoryless broadcast channel,”](https://doi.org/10.1109/TIT.1979.1056046) *IEEE Trans. Inf. Theory* **25**(3), 306–311 (1979).
4. A. El Gamal and E. C. van der Meulen, [“A proof of Marton's coding theorem for the discrete memoryless broadcast channel,”](https://doi.org/10.1109/TIT.1981.1056302) *IEEE Trans. Inf. Theory* **27**(1), 120–122 (1981).
5. Y. Liang, G. Kramer and H. V. Poor, [“On the equivalence of two achievable regions for the broadcast channel,”](https://doi.org/10.1109/TIT.2010.2090236) *IEEE Trans. Inf. Theory* **57**(1), 95–100 (2011).
6. A. A. Gohari and V. Anantharam, [“Evaluation of Marton's inner bound for the general broadcast channel,”](https://doi.org/10.1109/TIT.2011.2169537) *IEEE Trans. Inf. Theory* **58**(2), 608–619 (2012).
7. C. Nair, Z. V. Wang and Y. Geng, [“An information inequality and evaluation of Marton's inner bound for binary input broadcast channels,”](https://doi.org/10.1109/ISIT.2010.5513519) *Proc. IEEE ISIT*, 550–554 (2010).
8. Y. Geng, V. Jog, C. Nair and Z. V. Wang, [“An information inequality and evaluation of Marton's inner bound for binary input broadcast channels,”](https://doi.org/10.1109/TIT.2013.2253511) *IEEE Trans. Inf. Theory* **59**(7), 4095–4105 (2013).
9. Y. Geng, A. Gohari, C. Nair and Y. Yu, [“On Marton's inner bound and its optimality for classes of product broadcast channels,”](https://doi.org/10.1109/TIT.2013.2285925) *IEEE Trans. Inf. Theory* **60**(1), 22–41 (2014).
10. V. Anantharam, A. Gohari and C. Nair, [“On the evaluation of Marton's inner bound for two-receiver broadcast channels,”](https://doi.org/10.1109/TIT.2018.2880241) *IEEE Trans. Inf. Theory* **65**(3), 1361–1371 (2019).
11. C. Nair and A. El Gamal, [“The capacity region of a class of three-receiver broadcast channels with degraded message sets,”](https://doi.org/10.1109/TIT.2009.2027512) *IEEE Trans. Inf. Theory* **55**(10), 4479–4493 (2009).
12. R. Tang, S. Xie and Y. Wu, [“On the achievable rate region of the K-receiver broadcast channels via exhaustive message splitting,”](https://doi.org/10.3390/e23111408) *Entropy* **23**(11), 1408 (2021).
13. A. Padakandla and S. S. Pradhan, [“Achievable rate region for three user discrete broadcast channel based on coset codes,”](https://doi.org/10.1109/TIT.2018.2798669) *IEEE Trans. Inf. Theory* **64**(4), 2267–2297 (2018).
14. I. Csiszár and J. Körner, [“Broadcast channels with confidential messages,”](https://doi.org/10.1109/TIT.1978.1055892) *IEEE Trans. Inf. Theory* **24**(3), 339–348 (1978).
15. C. Nair and A. El Gamal, [“An outer bound to the capacity region of the broadcast channel,”](https://doi.org/10.1109/TIT.2006.887492) *IEEE Trans. Inf. Theory* **53**(1), 350–355 (2007).
16. C. Nair, [“Upper concave envelopes and auxiliary random variables,”](https://doi.org/10.1007/s12572-013-0081-7) *Int. J. Adv. Eng. Sci. Appl. Math.* **5**(1), 12–20 (2013).
17. A. Gohari and C. Nair, [“Outer bounds for multiuser settings: The auxiliary receiver approach,”](https://doi.org/10.1109/TIT.2021.3128136) *IEEE Trans. Inf. Theory* **68**(2), 701–736 (2022).
18. A. El Gamal and Y.-H. Kim, [*Network Information Theory*](https://doi.org/10.1017/CBO9781139030687), Cambridge University Press (2011).
19. H. Romero and M. K. Varanasi, [“Rate splitting, superposition coding and binning for groupcasting over the broadcast channel: A general framework,”](https://arxiv.org/abs/2011.04745) arXiv:2011.04745 (2020).
20. C. Nair, [“A note on outer bounds for broadcast channel,”](https://arxiv.org/abs/1101.0640) arXiv:1101.0640 (2011).
21. M. Huang, Yanxiao Liu and Yi Liu, [“Sub-optimality of Marton's inner bound for the two-receiver broadcast channel,”](https://arxiv.org/abs/2608.19869v1) arXiv:2608.19869v1 (2026).
22. R. H. Etkin, D. N. C. Tse and H. Wang, [“Gaussian interference channel capacity to within one bit,”](https://doi.org/10.1109/TIT.2008.2006447) *IEEE Trans. Inf. Theory* **54**(12), 5534–5562 (2008).
23. A. S. Avestimehr, S. N. Diggavi and D. N. C. Tse, [“Wireless network information flow: A deterministic approach,”](https://doi.org/10.1109/TIT.2011.2110110) *IEEE Trans. Inf. Theory* **57**(4), 1872–1905 (2011).
24. P. P. Bergmans, [“Random coding theorem for broadcast channels with degraded components,”](https://doi.org/10.1109/TIT.1973.1054980) *IEEE Trans. Inf. Theory* **19**(2), 197–207 (1973).
25. J. Körner and K. Marton, [“General broadcast channels with degraded message sets,”](https://doi.org/10.1109/TIT.1977.1055655) *IEEE Trans. Inf. Theory* **23**(1), 60–64 (1977).
26. A. El Gamal, [“The capacity of a class of broadcast channels,”](https://doi.org/10.1109/TIT.1979.1056029) *IEEE Trans. Inf. Theory* **25**(2), 166–169 (1979).
27. C. Nair, [“Capacity regions of two new classes of two-receiver broadcast channels,”](https://doi.org/10.1109/TIT.2010.2054310) *IEEE Trans. Inf. Theory* **56**(9), 4207–4214 (2010).
28. C. Nair and Z. V. Wang, [“The capacity region of the three receiver less noisy broadcast channel,”](https://doi.org/10.1109/TIT.2011.2145970) *IEEE Trans. Inf. Theory* **57**(7), 4058–4062 (2011).
29. Y. Geng, C. Nair, S. Shamai (Shitz) and Z. V. Wang, [“On broadcast channels with binary inputs and symmetric outputs,”](https://doi.org/10.1109/TIT.2013.2279392) *IEEE Trans. Inf. Theory* **59**(11), 6980–6989 (2013).
30. Y. Geng, [“A simple auxiliary receiver outer bound for broadcast channels,”](https://doi.org/10.1109/ISIT63088.2025.11195345) *Proc. IEEE ISIT*, 1–6 (2025).
31. A. Gohari, Y. Liu and C. Nair, [“A two auxiliary receiver outer bound to the capacity region of a two-receiver discrete memoryless broadcast channel,”](https://doi.org/10.1109/ISIT62367.2026.11653844) *Proc. IEEE ISIT*, 1–6 (2026).
