# When separate relays attain their exit cut

**Result.** For any fixed finite number of separate relays, the budgets at
which *all* the exit bits can carry information are exactly the closed
private-message broadcast region of the first hop. There is a quantitative
conversion: a near-cut code, even one succeeding only with small probability,
gives an achievable private rate vector. The loss is bounded in terms of the
rate deficit, the log loss of success and the marginal channels. A different
result applies when one observation goes directly to the destination:
partial decode-forward (PDF) is quantitatively near optimal close to the
direct-plus-pipe ceiling on product rows. There is also a version for
the optimized cut when the source cut has a strictly higher maximum.

**Attribution.** Splitting a message, private binning and PDF are classical
[Diamond, Bin, Relay].
The finite identity (2) below and the broadcast exponential strong
converse [KK] already imply the qualitative diamond equivalence. The
product single-relay equality criterion is [EGN, Remark 10]. Even the
row predictor behind the first bound in (9) is present in [LO].
The refinements here concern designated cells, finite success, explicit
stability and extraction, power sums, and quantitative PDF guarantees.
In particular the factor $k$ in the first bound in (9) is sharp;
with independence on every $r$ arms the sharp replacement is $k/r$.
For product rows, elementary global rate fractions $1/k$ for splitting
and $1/2$ for single-relay PDF are sharp; the quadratic exponent
estimates are sharp in order only. No general single-letter capacity
formula, new qualitative broadcast strong converse or undecidability
premise is asserted.

| Question | Result | Operational meaning |
|---|---|---|
| Can the exits be filled? | (1), (2) | Exact test in terms of a closed region, not generally an algorithm. |
| What does a single successful experiment buy? | (3)-(11), (11s) | Simultaneous private rates; also a same-length code with exponentially small error at fixed slack. |
| Can dependence be priced? | (1b), (9), (11m) | A computable additive correction, a fractional cover, and an exactly solvable masked family. |
| Can the exponent be inverted? | (12a) | All finite numbers of arms; convergence in the power parameter only. |
| When is PDF enough? | (13)-(18) | Achievable rate versus two different ceilings; a conditional-product benchmark and an explicit list-success penalty. |

## 1. Model and answers

Logs, entropies and divergences are in bits; $`\ln`$ is natural. Write
$`[v]_+=\max(v,0)`$ and $`h_2`$ for binary entropy. Alphabets are finite and
nonempty. There is no feedback, shared assistance, input cost, direct path
or cooperation before compression. The encoder knows one uniform message.
The memoryless first hop is
$`V(y_1,\ldots,y_k\mid x)`$, $`1\le k<\infty`$. **Dependence across arms at a
use is allowed.** Relay $i$ sends $`J_i=f_i(Y_i^n)`$ with at most
$`m_i=\lfloor 2^{nc_i}\rfloor`$ possible labels, $`0\le c_i<\infty`$. The
destination sees only $`J=(J_i)_i`$. Write $`D=D_V(c)`$ for capacity in the
vanishing average-error sense. Independent coding coins can be fixed by
averaging, not channel noise. For integer-rate, strictly causal pipes, send
the previous epoch's labels while collecting the current epoch; $j$ data
epochs need $j+1$ epochs and have error at most $j$ times the block error.
First take the block error to zero at fixed $j$, then increase $j$.
Conversely a causal pipe transcript is a local block function. Rational
budgets can be grouped. The finite results below are for the block model.
See [Diamond] for the topology, distinct from pipes *into* a multiple-access
hop.

Let $W$ be **any** broadcast law with marginals $`W_i=V_i`$ and output sizes
$`q_i`$. Its closed region $`\mathcal B`$ is for $k$ independent uniform private
messages known to one encoder, each decoded locally, with vanishing average
probability of any error. The maximum and sum of marginal errors sandwich
that error, so this region depends only on the marginals [BC]. It is
downward closed by averaging restrictions to random Cartesian subcodes,
convex by time sharing and compact by closure and the pooled input bound
$`\sum_i r_i\le\log|\mathcal X|`$. Define

```math
s=\sum_i c_i,\qquad
d=\operatorname{dist}_1(c,\mathcal B)
 =s-\max_{r\in\mathcal B,\,r\le c}\sum_i r_i,\qquad
\Delta=s-D .
```

The distance identity follows by clipping at $c$. The exit sum $s$ need
not be the smallest cut. Nor does the private **sum** alone suffice: a
noiseless four-letter arm and a constant arm have broadcast sum two, but
unit exits permit only one bit.

**Theorem 1 (exit stability).** Let $E$ be the limiting negative normalized
log optimal success with $`\lceil2^{ns}\rceil`$ messages. Put
$`L_i=2\lceil\log q_i\rceil+4`$, and take $`\alpha=1`$ for conditionally
independent arms, $`\alpha=k`$ otherwise. Then

```math
\boxed{0\le E\le\Delta\le d\le E+\sqrt{\alpha E\sum_iL_i^2}},
\qquad
\boxed{D=s\ \Longleftrightarrow\ c\in\mathcal B
                 \Longleftrightarrow\ E=0}.                                      \tag{1}
```

In particular the split-and-forward **achievable rate** in closure is
$`R_{\rm split}=s-d`$, and
$`0\le D-R_{\rm split}\le\sqrt{\alpha\Delta\sum_iL_i^2}`$.
This is a guarantee for a coding strategy, not an evaluator for $d$ or $D$.
The equivalences include axes, singleton arms and boundary points. They
also hold with capacity at any fixed allowed error less than one
(limsup average error, so allowance zero means vanishing error), or with
the supremum of rates attainable with success at least $`2^{-o(n)}`$.

For **each** length $n$ code of rate $`R=(\log M)/n`$ with success $p>0$, put
$`u=s-R+n^{-1}\log(1/p)`$. The last bound of (1) holds with $`u`$ in place of
$E$; it is useful when $u$ is small, even if $`p\to0`$.
More strongly $`u\ge E`$: with $`B=\sqrt{\alpha\sum_iL_i^2}`$,

```math
p\le 2^{-n[R-s+E]_+},\qquad
E\ge \left(\frac{\sqrt{B^2+4d}-B}{2}\right)^2.
```

This is exponential decay **near the exit sum**, not at every rate above
$D$. Sections 3 and 4 give alternative bounds, including logarithmic
dependence on row-envelope masses rather than output sizes.

### Block identity and the exact finite experiment

The usual superletter argument gives
$`D=\sup_{n,f,P_{X^n}} I(X^n;J)/n`$. Indeed
$`(1-p_e)\log M\le I(X^n;J)+1`$ by Fano and data processing; conversely
repeat the fixed trial as a point-to-point memoryless channel [Coding].
The label counts multiply within budget, and a bounded remainder can be
padded. Under a $`\lfloor nc_i\rfloor`$-bit convention, concatenate before
packing and allow a bounded number of extra uses on positive links.
Splitting one uniform message into independent parts, broadcasting them
and forwarding the separate decisions proves $`\Delta\le d`$. Restriction
from below fits the rounded budgets; a zero rate uses a singleton.

**A computable rate and a different estimator.** Put
$`C_i=\max_{P_X} I(X;Y_i)`$ and $`B_0=\max_i\min(c_i,C_i)`$. For a
**product** physical hop,

```math
B_0\le R_{\rm split}\le D\le
K_\diamond:=\max_{P_X}\min_{S\subseteq[k]}
\left(I(X;Y_S)+\sum_{i\notin S}c_i\right)
\le\sum_i\min(c_i,C_i)\le kB_0 .                                          \tag{1a}
```

Use one arm alone for the lower bound. For any trial retain $`Y_S^n`$,
pay the remaining pipe budgets, then use memorylessness, subadditivity
and concavity at the **same** time-averaged input law for all $S$.
This proves the cut bound for any coupling. For product rows,
$`I(X;Y_S)\le\sum_{i\in S}I(X;Y_i)`$ by conditional independence; choose
$`S=\{i:C_i<c_i\}`$. For rational data $`B_0`$ and $`K_\diamond`$ are
computable to requested precision by the entropy meshes of Section 5.
$`B_0`$ is an achievable rate in closure. In contrast,
$`\widehat D=2kB_0/(k+1)`$ has
$`|\widehat D-D|\le(k-1)D/(k+1)`$ by the two endpoints of (1a), but
can exceed capacity (identical noiseless bits and unit pipes, $k>1$).
At $`B_0=0`$ both values vanish.

The $1/k$ rate guarantee is sharp even for $`R_{\rm split}`$. Give
each arm an independent erasure of the same bit with survival
probability $v>0$, and pipes large enough to send all words. Identical
coupling **for broadcast** and time sharing give private sum $v$.
Pooling the physical observations gives a binary erasure channel with
survival probability $`1-(1-v)^k`$, hence $`D=K_\diamond=1-(1-v)^k`$.
The ratio tends to $1/k$ as $`v\downarrow0`$. The coupled mask example
in Section 4 rules out a positive fraction in general. These are cut
and coding consequences, not the Gaussian relay-selection guarantees
in [Selection].

**Cell peaks.** For fixed maps pad with unused labels and write
$`Q_f(j\mid x^n)=V^n(\prod_i f_i^{-1}(j_i)\mid x^n)`$,
$`w_j=\max_{x^n} Q_f(j\mid x^n)`$,
$`Z(f)=\sum_jw_j`$, $`Z_n=\max_f Z(f)`$, $`N=\prod_i m_i`$.
For any $M$, $`M p\le Z_n`$ since each label tuple can credit only one
message. For $`M\ge N`$, give each tuple a distinct message and encode it
by a maximizing input, ignoring extras; repeated input words are allowed.
With exactly $N$ messages the same encoding and maps are a private code
on the **same physical coupling**. Conversely its simultaneous success
is bounded by the same peaks. Thus

```math
P_{\rm diamond}^*(n,M)=Z_n/M\quad(M\ge N),\qquad
P_{\rm BC,V}^*(n;m_1,\ldots,m_k)=Z_n/N .                                      \tag{2}
```

For a fixed induced channel the peak sum is the Shtar'kov sum and its
log is the Sibson information of order infinity for a full-support
input [Leak]. Concatenation gives
$`Z_{n+l}\ge Z_n Z_l`$, and $`1\le Z_n\le N`$. Hence
$`D_\infty=\lim_n n^{-1}\log Z_n=\sup_n n^{-1}\log Z_n`$ and
$`E=s-D_\infty`$. Rounding each private alphabet up instead costs at most
$k$ bits of negative log success by restriction and padding. The exponent
at demand $`R\ge s`$ is exactly $`R-D_\infty`$. For arbitrary demands
$`Mp\le2^{nD_\infty}`$, proving $`u\ge E`$ and $`D\le D_\infty`$. Thus any
approach to $s$ at subexponential success forces $E=0$. By (2) this
means subexponential simultaneous broadcast success at the rounded
budgets, impossible outside $`\mathcal B`$ by [KK]. In the other direction
splitting gives $D=s$ in closure; this does **not** require reliable
transmission at the exact rounded grid sizes. The proof below quantifies
the implication without invoking [KK].

More generally, a list of size $l$ at the sink and
at most $b$ possible relay-conference transcripts give $`Mp\le lb Z_n`$:
fix a transcript, extend each resulting local map arbitrarily on
inconsistent words, drop the consistency constraint and sum over transcripts.
Subexponential $lb$ leaves the exit exponent unchanged when assistance
is optional. No invariance of interior capacity is implied.

**The unassisted exponent at other rates.** The superletter version
of the classical correct-decoding exponent [DK] is

```math
\lim_{N'\to\infty}-\frac{1}{N'}\log P_{\rm diamond}^*(N',\lceil2^{N'R}\rceil)
=\inf_{n,f,Q}\left\{v+[R-i]_+\right\},\quad
i=\frac1n I_Q(X^n;J),\quad
v=\frac1n D_{\rm KL}(Q_{J\mid X^n}\Vert Q_f\mid Q_{X^n}).                   \tag{2a}
```

Here $`R\ge0`$, the maps respect the budgets and $Q$ ranges over laws on
supported input-cell pairs, not just physical trials. Indeed, condition
on success of a deterministic code. Under this law $J$ determines the
message $`M_0`$ and thus $X^n$, so $`ni\le\log M`$. Splitting the divergence
from the original law on $`(M_0,J)`$ gives
$`-\log p=\log M-H(M_0)+nv+I(M_0;J\mid X^n)=nv+\log M-ni`$.
This proves the lower bound, including repeated codewords.

Conversely, repeat any fixed trial $m$ times. At rate $`r<\min(R,i)`$
per original use, iid random inputs from $`Q_{X^n}`$ and a decoder for
$`Q_{J\mid X^n}`$ give success tending to one under this alternative
channel. In the same average the log likelihood ratio of the alternative
to the physical output rows is at most $`mn(v+\epsilon)`$ with probability
tending to one by the law of large numbers. Fix a book good for the
intersection. Its physical success is at least
$`(1-o(1))2^{-mn(v+\epsilon)}`$. Pad fewer than $n$ uses and add ignored
messages to reach demand, losing $`R-r+o(1)`$ in exponent. If the minimum
is zero use just one useful message. Taking limits gives the upper bound.
At $`R\ge s`$ this agrees with (2), not in general with $`R-D`$.

Write $`\mathcal E(R)`$ for (2a) and set
$`D^{[t]}=\sup_{n,f,Q}(i-v/t)`$ for $`0<t\le1`$. Then

```math
\mathcal E(R)=\max\{0,\sup_{0<t\le1}t(R-D^{[t]})\},\qquad
D\le\max\{R:\mathcal E(R)=0\}=\inf_{0<t\le1}D^{[t]}\le D^{[1]}=D_\infty .
```

Indeed the closure of the trial pairs $`(i,v)`$ is convex by concatenating
independent blocks in approximated proportions, and compact: $`i\le s`$,
and $v$ is bounded by the negative log of the smallest positive first-hop
entry since every positive cell contains a path. Apply bilinear minimax
[Minimax] to $`v+t(R-i)`$ on this closure and $[0,1]$; the minimum at
$t=0$ is zero. Physical trials give $`D^{[t]}\ge D`$. Finally
$`n(i-v)=H_Q(J)+\mathbb E_Q\log Q_f(J\mid X^n)\le\log Z(f)`$ by divergence
from the normalized peaks, with equality at the peak trial below.
Interchanging the limit $`t\downarrow0`$ with the block supremum to
deduce a strong converse at $D$ would require more.

In fact at fixed $n,f$ and $0<t<1$, write $`z=1/(1-t)`$. Then

```math
\max_Q n(ti-v)=
\log\max_\pi\sum_j\left(\sum_{x^n}\pi(x^n) Q_f(j\mid x^n)^z\right)^{1/z}.
```

Here $`\pi`$ ranges over input laws. Subtract $`(1-t)ni`$ from $`n(i-v)`$
above and write $`ni=\min_\pi\mathbb E_J D_{\rm KL}(Q_{X^n\mid J}\Vert\pi)`$
by the divergence chain rule. First maximize over each input posterior:
its optimizing law is proportional to $`\pi(x^n)Q_f(j\mid x^n)^z`$,
omitting zero-mass columns. Then maximize over the cell distribution
by the same log-sum identity. This is the classical fixed-channel
order $z$ expression [DK, Leak], still to be optimized over readers
and blocklengths.

## 2. Turning successful trials into private rates

**Private coding lemma [Bin].** For any finite upstream law
$`(U_1,\ldots,U_k,X^n)`$ followed by the genuine $W^n$, in any order the
closed region contains the simultaneous rates

```math
r_i=n^{-1}[H(U_i\mid U_{<i})-H(U_i\mid\widetilde Y_i^n)]_+.                 \tag{3}
```

Here is a proof of the precise corner needed. Omit nonpositive layers,
which only helps the remaining differences. On $m$ independent copies
assign every word of auxiliary $i$ independently to a uniform pair of
bins $`(M_i,F_i)`$ of rates $`R_i,f_i'`$ per superletter, with
$`f_i'>H(U_i\mid\widetilde Y_i^n)`$ and
$`R_i+f_i'<H(U_i\mid U_{<i})`$. Given the predecessor words, remove atoms
of conditional probability above
$`a=2^{-m(H(U_i\mid U_{<i})-\epsilon)}`$. For sufficiently small fixed
slack their mean removed mass goes to zero by the law of large numbers.
On the retained sublaw the sum of the bin variances is bounded by the
sum of squared atom masses, at most $a$. For $b$ bins the expected sum
of absolute deviations from equal retained mass is at most $`\sqrt{ba}`$.
Restoring deleted atoms costs at most twice their mass. Thus the bin pair
becomes uniform independently of the predecessors in mean variation.
Processing the predecessors to their bins and telescoping these bounds
makes the whole vector close to independent uniforms.

Given the output, list auxiliary words of posterior probability at least
$`2^{-m(H(U_i\mid\widetilde Y_i^n)+\epsilon)}`$. This includes the true
word with high probability, and each other word collides in $`F_i`$ with
probability $`1/|F_i|`$. The union bound gives vanishing decoding error.
Fix bin assignments with small variation and total error. Replace the bin
law by independent uniforms, sample the inputs from their old conditional
law given the bins (use any input on empty bins), and use the physical
broadcast channel. The error increase is bounded by the variation, since
the channel is downstream. Fix the auxiliary indices and coding tapes by
averaging. Taking slack to zero proves (3); no rectangle of correlated
auxiliary values was assumed. For two receivers this is the private
constant-cloud Marton corner, not a claim that one-letter Marton is exact.

**Common accounting.** Keep a law on $`(X^n,J)`$ supported on positive
cells. Write

```math
h=H(J)/n,\quad a=n^{-1}\mathbb E[-\log Q_f(J\mid X^n)],\quad
a_i=n^{-1}\mathbb E[-\log W_i^n(f_i^{-1}(J_i)\mid X^n)].
```

The probabilities inside the logarithms always use the **original** rows.
For product arms $`\sum_i a_i=a`$; for arbitrary arms $`a_i\le a`$ separately,
so $`\sum_i a_i\le\alpha a`$. Three useful choices satisfy $u=s-h+a$:

* For an actual information trial, $`a=H(J\mid X^n)/n`$ and
  $`u=s-I(X^n;J)/n`$. In fact $nu$ is the sum of the nonnegative charges
  $`\sum_i(nc_i-H(J_i))`$, $`\sum_iH(J_i)-H(J)`$ and $`H(J\mid X^n)`$.
* For a deterministic code condition on success. Under this law a tuple
  $j$ determines $`m=g(j)`$ and has mass $`Q_f(j\mid x^n(m))/(Mp)`$.
  Thus $`nh=\log(Mp)+na`$, even for a noninjective encoder, giving the
  finite $u$ of Theorem 1. Fixing independent tapes to at least their
  average success can only decrease $u$.
* For a peak trial draw $j$ with probability $`w_j/Z(f)`$ and use a
  maximizing word $`x^n(j)`$. Then $`nh=\log Z(f)+na`$, so
  $`u=s-(\log Z(f))/n`$. Taking optimal maps and limits yields $E$.

In the last two trials $`a_i`$ are **cross entropies**, not in general
conditional entropies. In all three, $`0\le a\le u`$ since $`h\le s`$.
Keep just this upstream law and generate **fresh** outputs through $W^n$
independently of $J$ given $X^n$. Put
$`b_i=H(J_i\mid\widetilde Y_i^n)/n$`. Applying (3) with `$U_i=J_i`$
gives rates at most $`c_i`$ and sum at least $`h-\sum_i b_i`$. In particular

```math
d\le s-h+\sum_i b_i=u-a+\sum_i b_i .                                         \tag{4}
```

Each coordinate also satisfies $`r_i\ge[c_i-(s-h)-b_i]_+`$, since the
sum of the chain-entropy deficiencies is $s-h$. Each bound on the right
of (4) is thus a bound on actual loss of achievable rates. Using the
postselected old channel as the broadcast channel would be invalid.

In particular the private sum is exactly the supremum, over all lengths
and upstream laws, of
$`(H(U_1,\ldots,U_k)-\sum_i H(U_i\mid\widetilde Y_i^n))/n`$.
One direction is (3); use the independent messages of reliable codes
and Fano for the other. The same argument with coordinatewise clipping
gives $`R_{\rm split}=\sup\sum_i\min(c_i,r_i)`$ with $`r_i`$ as in (3).
For rational data, enumeration of finite rational upstream laws at
all lengths and certified lower estimates of their rates gives increasing
lower approximations to $`R_{\rm split}`$ and hence decreasing upper
approximations to $d$. This gives no effective stopping rule.

## 3. Fresh information, logarithmic alphabet size and extraction

**Information perturbation.** For related entropy-difference and
surprisal-variance bounds see [RW]. If laws $p,q$ of $`(J,Y)`$ have the same
$J$-marginal $`\mu`$ and $Y$ has $m$ letters, then

```math
|I_p(J;Y)-I_q(J;Y)|\le(2\log m+4)\sqrt{D_{\rm KL}(p\Vert q)}.                 \tag{5}
```

It suffices to consider $`m\ge2`$ and finite divergence. Interpolate linearly
in the coordinates $w$ between $`\sqrt p`$ and $`\sqrt q`$. Put
$`v_{jy}=w_{jy}^2`$, $`\nu_y=\sum_jv_{jy}`$,
$`r_{jy}=v_{jy}/(\mu_j\nu_y)`$ on positive coordinates. Each squared row
norm is at most $`\mu_j`$ by convexity. In nats the functional
$`\sum v_{jy}\ln r_{jy}`$ gives the endpoint informations; its gradient
is $`2w_{jy}\ln r_{jy}`$ since the derivatives of the column totals cancel.
Ignore identically zero entries and take endpoint limits. Since
$`\sum vr\le m`$ (use $`v_{jy}\le\mu_j$`), the mass of `$\ln r\ge z\ge0`$
is at most $`\min(1,me^{-z})`$. Integrating against $2z$ gives a positive
log-square contribution at most $`(\ln m)^2+2\ln m+2`$. The negative
contribution is at most one since $`x\ln^2 x\le4/e^2<1`$ on $[0,1]$
and $`\sum_{jy}\mu_j\nu_y\le1`$. Thus the gradient norm is at most
$`2(\ln m+8/5)`$, using $`\ln m\ge\ln2>2/3`$. By Jensen,
$`\|\sqrt p-\sqrt q\|_2^2\le-2\ln\sum\sqrt{pq}\le(\ln2)D_{\rm KL}(p\Vert q)`$.
Integrate along the segment and use
$`2(\ln m+8/5)/\sqrt{\ln2}\le 2\log m+4`$. This proves (5), independently
of the size of $J$.

**Hybrid words.** On one arm, given $`(X^n,J_i)`$, sample an auxiliary old
word from the marginal product row restricted to the designated cell,
independently of the fresh word there. This is a comparison law, not a
claim about the selected noise. Suppressing the arm subscript, put
$`C_l=(Y^{l-1},\widetilde Y_{l+1}^n)`$. Replacing fresh letters by old
ones from left to right gives

```math
I(J;Y^n)-I(J;\widetilde Y^n)
=\sum_l[I(J;Y_l\mid C_l)-I(J;\widetilde Y_l\mid C_l)] .
```

At each context the index marginal is the same. The divergence in (5)
can only grow on adjoining $X^n$ to the compared laws. After averaging,
the enlarged divergence is the mean divergence of the old conditional
letter given $`(X^n,J,Y^{l-1})`$ from the row at $`X_l`$, since the fresh
suffix drops out. The sum is $`n a_i`$ by the divergence chain rule for a
row conditioned on its cell. Hence, by (5) and Cauchy-Schwarz,

```math
b_i\le L_i\sqrt{a_i}.                                                       \tag{6}
```

Indeed the old word determines the designated index. More generally the
same proof bounds the **absolute information difference** per use by
$`L_i\sqrt v`$ for any old conditional word law of mean divergence $nv$
from the row. These comparisons need only one fresh marginal at a time.
Substituting (6) in (4) gives
$`d\le u-a+\sqrt{\alpha a\sum_i L_i^2}\le u+B\sqrt u`$.
This proves (1), including its finite version and inverse. In particular
one and the same private code sequence can approach the coordinates
$`[c_i-u-L_i\sqrt u]_+`$ simultaneously, since $`a_i\le a\le u`$.

**Hamming version [Blow].** Define
$`z(x)=\min(1,\sqrt{x\ln(2)/2})`$ and
$`f_q(x)=h_2(\min(z(x),1/2))+z(x)\log\max(1,q-1)`$.
At each joint prefix maximally couple the old next-letter conditional
given its own past with the prescribed fresh row given **both** pasts.
The latter word has the product law. Pinsker's inequality in bits and
concavity over prefixes, sites and trials bound the mean mismatch fraction
by $`z(v)`$ at divergence $nv$. A mismatch bitmap plus the differing old
symbols cost at most $`n[h_2(\theta)+\theta\log\max(1,q-1)]`$ in conditional
entropy at the actual fraction $`\theta`$; the clamp is only for replacing
it by an upper bound. Thus $`b_i\le f_{q_i}(a_i)`$, and

```math
d\le u+\sum_i f_{q_i}(u),\qquad
E\ge\min\{1,(d/K)^4\},\qquad K=1+\sum_i(4+\lceil\log q_i\rceil).              \tag{7}
```

For $`u\le1`$ use $`h_2(t)\le\log(1+2\sqrt{t(1-t)})\le4\sqrt t`$
by Jensen and $`\ln2\ge1/2`$. The fourth power is convenient, **not**
the strongest order.

**Same-length extraction without unique recovery.** Suppose a set of
tuples of density $`\theta>0`$ in the grid has inputs $`x(j)`$ on which
fixed local lists of sizes at most $`l_i`$ miss the designated labels
with total marginal miss probability at most $e$. For integers $`t,K_i\ge1`$
there is a private code at this very length with sizes $`K_i`$ and error

```math
\le(1-\theta)^t+e+\sum_i (K_i-1)t l_i/m_i.                                 \tag{8}
```

Give each private message an independent bin of $t$ uniform labels with
replacement. Search the selected bins at **equal positions** for the
first good tuple. If none exists count an error. Otherwise send $`x(j)`$;
each decoder seeks a unique bin intersecting its list. Wrong bins remain
independent of the search and output. The union bound and averaging
give (8); the bound uses only marginal miss and collision probabilities.

For the near-cut trials set $`v=\sqrt{1/n+\sum_i b_i}`$ and list labels
of posterior probability at least $2^{-nv}$ on each fresh arm, with
empty lists on null outputs. The expected sum of misses is at most $v$
by Markov's inequality for the negative log posteriors. For $v<1$ keep
supported tuples with conditional sum of misses at most $`\sqrt v`$;
their mass is at least $`1-\sqrt v`$. For each choose an input doing
at least as well as the conditional average, possible by freshness.
If this set is $G$, then
$`nh\le 1+\log|G|+\sqrt v\log N`$ by revealing membership. When $`u=o(1)`$
and $`n\to\infty`$, (6) gives $`v=o(1)`$, $`h\to s`$ and
$`\theta=|G|/N=2^{-o(n)}`$. Take $`l_i=\lfloor2^{nv}\rfloor`$,
$`t=\lceil n/\theta\rceil`$ and $`K_i=1+\lfloor m_i/(nt l_i)\rfloor`$.
Then error is at most $`\exp(-n)+\sqrt v+k/n`$ and the rates tend to
$`c_i`$. No good Cartesian rectangle or extra channel uses are needed.

For example let $a,b$ be uniform three-bit words subject to
$`a\oplus b<6$` (integer order), and observe `$(a\oplus N,b)`$ with a
fresh low-bit flip of probability $1/4$ at each trial. The old label
pair is the old observation. The first posterior probabilities given
its fresh observation are $5/8,3/8$; the second is a point mass.
At list threshold $1/4$ take the same XOR restriction as good set:
low-bit flips preserve it. Sending the designated tuple itself has zero
list miss. With two messages per arm and $t=2$, (8) gives error at
most $13/16$. The random bins in fact succeed with probability
$`(1-4^{-2})(6/8)^2(7/8)^2=6615/16384`$, counting a failed search or
nonunique intersection as an error.

Small entropy per use does **not** mean the old label is recoverable.
With two independent clean input bits and an additional independent
fair noise bit on arm one, at $n=j^2$ forward $n-j$ data bits and $j$
noise bits on the first unit pipe and $n$ data bits on the second. The
sink ignores noise and has zero error at rate $2-1/j$, but even given
the inputs and fresh words the first old label is guessed with probability
at most $2^{-j}$.

## 4. Channel-sensitive near-saturation bounds

Within each marginal allow an unchanged deterministic field and
conditionally independent components $`W_{ij}`$, each allowed to depend
on the whole input. One component per arm always works. Define

```math
\begin{gathered}
R_{ij}=\sum_y\max_x W_{ij}(y\mid x),\quad A_{ij}=R_{ij}-1,\quad
A_i=\sum_j A_{ij},\quad A=\sum_i A_i,\\
b_{ij}=1+\lceil\log R_{ij}\rceil,\quad
B_2=\sum_{ij}b_{ij}^2,\quad b_*=\max_{ij}b_{ij}.
\end{gathered}
```

Supply a singleton component if necessary. For each $u$ above, including
$E$ and $`\Delta`$ by limits, the following bounds both hold:

```math
\begin{aligned}
d&\le\alpha u/t+\sum_{ij}\log(1+tA_{ij})
   \le\alpha u/t+2tA && (0<t\le1),\\
d&\le\alpha u/t+14t B_2 && (0<t\le 1/(2b_*)).
\end{aligned}                                                              \tag{9}
```

Thus $`d\le(\alpha+2A)\sqrt u`$ for $`u\le1`$; on two product arms with
one component each this gives in particular
$`\Delta\le d\le\Delta/t+\log(1+tA_1)+\log(1+tA_2)`$.
Inverting the two bounds gives

```math
\alpha E\ge\min\{d/2,d^2/(8A)\},\qquad
\alpha E\ge
\begin{cases}
d^2/(56B_2), & b_*d\le14 B_2,\\
(b_*d-7B_2)/(2b_*^2), & b_*d\ge14 B_2.
\end{cases}                                                               \tag{10}
```

Use $`t=\min(1,d/(4A))`$ or $`t=\min(d/(28B_2),1/(2b_{\ast}))`$ for $d>0$;
if $A=0$ omit the division by $A$ and use $`\alpha E\ge d`$.
The second expression optimizes the
displayed quadratic, not the true exponent. A component consisting
of an independent visible seed and a masked $w$-bit packet has
$`R_{ij}\le2^w`$ by summing the seed masses, however large the seed.
Retaining independent components under grouping $l$ uses scales $`B_2`$
and $d$ by $l$ and keeps $`b_{\ast}`$ fixed (serialize or run $l$ independent
private codes); the second certified deficit scales by $l$.

### Proof of (9)

The first estimate uses the reverse-hypercontractive resampling method
[Smooth, LO], retaining the exact envelope normalization. For a probability
law $`\nu`$ on one component write $`K_{\nu,t}f=(1-t)f+t\nu f`$.
For positive $f$ normalize $`\nu f=1`$. At each $x>0$,

```math
x^t-1\le t\ln(t+(1-t)x)+t^2(x-1).
```

The derivative of right minus left divided by $t$ is
$`t+(1-t)/(t+(1-t)x)-x^{t-1}`$. For $`x\ge1`$ the first two terms sum to
at least $`t+(1-t)/x\ge x^{t-1}`$; for $`x\le1`$ at most
$`1/(t+(1-t)x)\le x^{t-1}`$. The difference vanishes at one.
Averaging and using $`\ln v\le v-1`$ gives
$`\mathbb E_\nu\ln K_{\nu,t} f\ge t^{-1}\ln\mathbb E_\nu f^t`$.

Such estimates tensorize, adding any additive costs. For two factors
apply the first estimate to $`g=K_2 f`$, then use convexity of log-sum-exp,

```math
\mathbb E_2\ln\mathbb E_1 g^t\ge\ln\mathbb E_1\exp(t\mathbb E_2\ln g),
```

and apply the second estimate. Iterate and approach nonnegative functions
from above. Replace each resampling measure by the unnormalized envelope
$`m(y)=\max_x W_{ij}(y\mid x)`$. The resulting product operator dominates
the row operator on nonnegative functions and sends $1$ to
$`\prod_j(1+t A_{ij})^n`$. Leave deterministic fields unchanged (on the
fixed row they are constant). Applied to the cell indicators and divided
by this mass it gives a probability predictor from a fresh word, independent
of the unknown input. At each supported $`(x^n,j_i)`$ the indicator is
unchanged by the $t$-th power. Using cross entropy for this predictor
and averaging yields

```math
b_i\le a_i/t+\sum_j\log(1+tA_{ij}).                                       \tag{11}
```

In particular, put $t=1-e^{-z}$ with $z>0$. Using $`1/t\le1+1/z`$
and $`t\le z`$, then optimizing in $z$, gives
$`b_i\le a_i+2\sqrt{A_i a_i/\ln2}`$ (take limits for zero costs).
Since $s-h=u-a$ and $`a_i\le a\le u`$, (6) and (11) show that the
**same** vector in (3) satisfies

```math
r_i\ge\left[c_i-u-\min\{L_i,2\sqrt{A_i/\ln2}\}\sqrt u\right]_+
\quad\text{for every }i .
```

With one component $`A_i\le q_i-1`$. Compare [Smooth, Theorem 3.2]:
there the geometric success guarantee is for a uniform message and
a fixed word per message. Here the pointwise predictor allows arbitrary
supported designated labels and a random input given the label.

For the second estimate, instead set $`\mu=m/R`$ on one component,
$`R=\sum m`$, $`b=1+\lceil\log R\rceil`$ and $`Kf=(1-t)f+t\mu f`$.
Every row satisfies $`\nu\le R\mu`$. For $`t\le1/(2b)`$ we claim

```math
\mathbb E_\nu\ln Kf\ \ge\ t^{-1}\ln\mathbb E_\nu f^t-7tb^2 .
```

Normalize $`\mu f=1`$, $`x=f(y)>0`$. On $`x\le1`$,
$`(x^t-1)/t\le\ln(t+(1-t)x)`$ by differentiation using
$`t+(1-t)x\ge x^{1-t}`$. For $`x\ge1`$ the excess of the left side over
the right is at most $`2t+(t/2)x^t\ln^2 x`$ by Taylor's bound and
$`-\ln(1-t)\le2t`$. For $`1\le x\le R`$, $x^t<2$ and $`\ln x\le b`$.
For $x>R$, with $`z=\ln(x/R)`$,
$`x^t\ln^2x\le2b^2 e^{z/2}(1+z)^2\le8b^2 x/R`$ since
$`(1+z)^2e^{-z/2}`$ is maximal at three and below four.
Average using $`\mathbb E_\nu x\le R`$: the cost is at most
$`2t+tb^2+4tb^2\le7tb^2`$. Use $`\ln v\le v-1`$ to conclude.
This operator is already stochastic and row-independent. Tensorization
and conversion to bits give $`b_i\le a_i/t+14t\sum_j b_{ij}^2`$.
In both cases (4), $`\sum_i a_i\le\alpha a`$, $`a\le u`$ and $`\alpha/t\ge1`$
give (9).

**Sharp coupling factor for every $`k\ge2`$.** Use $k$ unit pipes,
input $`X=(X_2,\ldots,X_k)`$ of $k-1$ bits, and observations
$`(N,N\oplus X_2,\ldots,N\oplus X_k)`$ with a fresh fair bit $N$.
Each marginal is input independent, so $A=0$ and $d=k$. Forwarding
recovers all input bits without error. Also
$`Z_n\le|\mathcal X|^n`$ by summing over inputs instead of maximizing.
Hence $`D=D_\infty=k-1`$ and $`\Delta=E=1`$. Thus the first line of (9)
at $t=1$ cannot use a smaller uniform coefficient than $k$ on this
class. Recoupling physically to the product of the same marginals gives
$`D=D_\infty=0`$. It is the saturation **set** that survives recoupling,
not the success probabilities, exponents or interior capacities.

Even **all pairwise** tables can hide the distinction for three arms:
take $`(N_1,N_2,N_1\oplus N_2\oplus X)`$ with independent fair masks.
All pairs are uniform at each input. Three unit pipes give $D=1$,
$`E=\Delta=2`$ and $d=3$ by forwarding and $`Z_n\le2^n`$; deleting any
one arm leaves no information. The fully independent recoupling has
$D=0$.

## 5. What is sharp, what is computable, and what can fail

**Strict separation of the losses.** Two independent binary symmetric
channels (BSCs) with the same input bit, crossover $p=1/4$ and unit
pipes can forward both words. Uniform input is optimal by symmetry and
concavity; the output XOR has parameter $3/8$ and is independent of the
first output there. For broadcast only, couple the two flips identically;
pooling and time sharing give the triangle of sum $`C=1-h_2(1/4)`$.
The unprocessed one-use peaks are $`(9,3,3,9)/16`$, tensorize, and cannot
increase in sum under processing (maximum of sums is at most sum of
maxima). Therefore

```math
0<E=\log(8/3)<\Delta=1-h_2(3/8)+2h_2(1/4)<d=1+h_2(1/4).
```

The inequalities follow also from $`h_2(3/8)>h_2(1/4)`$,
$`h_2(3/8)<1`$ and $`2h_2(1/4)>\log(8/3)`$ (equivalent to $4>3$).
With a shared flip the diamond value would instead be $C$.

**Sharp order for the exponent only.** Keep those independent arms and
use $`c_i=(C+v)/2`$, $`0<v\le1/16`$. Now $d=v$; at uniform input the
exit cut is strictly smallest since $C>1/8$ and
$`h_2(3/8)-h_2(1/4)\ge\log(5/3)/8>1/16$`. By (1), `$E\le v`$ gives
$`v\le(1/4+6\sqrt2)\sqrt E<9\sqrt E`$. In an alternative experiment use
half the sites for each receiver, changing only the intended arm at
each site to crossover $p-v$. Its capacity exceeds $C+v$ since
$`h_2'(p)=\log3>1`$. Fill the two grids with independent reliable codes
in that experiment. If $`q\to1`$ is their alternative success and $`p_0`$
their true success, binary data processing gives
$`q\log(1/p_0)\le nD_{\rm KL}({\rm Ber}(p-v)\Vert{\rm Ber}(p))+1`$.
The divergence is at most $`v^2/[p(1-p)\ln2]\le8v^2`$ by $`\ln x\le x-1`$.
For a stronger lower bound, (9) has $A=1$ here. Keep
$`\log(1+tA_i)\le tA_i/\ln2`$ and take $`t=v\ln(2)/2`$.
Together with (2) along even lengths this proves

```math
v^2/81<(\ln2)v^2/4\le E\le8v^2 .
```

The constants are not claimed optimal; this is not a matching law for
the ordinary capacity deficit $`\Delta`$.

**Dependence on size is necessary.** Let $A,B$ be $m$-bit inputs, let
$K$ be an independent Bernoulli $p$ coin ($`p\le1/2`$), and take
$`Y_1=(K,L_K)`$ with $`L_0=A,L_1=B`$, $`Y_2=A\oplus B`$ and $`c_i=m`$.
In $`H(Y_1^n\mid M_1)`$ condition each term further on previous input
pairs. The independent coin and
$`(1-p)H(A\mid U)+pH(B\mid U)\ge pH(A,B\mid U)`$ give a lower bound
$`nh_2(p)+pH(A^n,B^n\mid M_1)`$. The inputs carry message two, so
Fano gives $`r_1+p r_2\le m`$ and $`r_2\le m`$. Independent uniform
auxiliaries $`A,A\oplus B`$ in (3) attain $`((1-p)m,m)`$, giving $`d=pm`$.
But forwarding just $`L_K`$ and the XOR gives jointly uniform packets
with conditional entropy $`(1-2^{-m})h_2(p)`$ given the inputs. Hence
$`\Delta\le(1-2^{-m})h_2(p)`$.
For the same readers, on a grid demand send $`(A,B)=(a,a\oplus z)`$
for tuple $`(a,z)`$. This maximizes the cell mass: one if $z=0$,
otherwise $1-p$. The success is $`1-(1-2^{-m})p`$. In the selected
trial the index pair is deterministic given the inputs, yet its mean
negative log cell probability is positive for $p>0$.

Even for positive dyadic product rows, append one private input bit
to each output and then independently flip every output bit with
probability $`\epsilon=2^{-2m}`$. The extra bits increase the private sum
by at most two: apply (3) to the independent messages of any good
augmented code on the base channel, removing at most $n$ bits from
each marginal information before using Fano. Flips cannot improve it.
Forwarding as before loses at most $`2m h_2(\epsilon)`$ additional bits
by describing the flips. Under uniform independent inputs the original
augmented marginal and joint informations are $m+1,m+1,2m+2$; each
loss is at most $`(2m+3)h_2(\epsilon)<1`$ for $`m\ge16`$, using
$`h_2(\epsilon)\le(2m+2)\epsilon`$. The exit cut is strictly smallest.
Taking $m=j^2,p=1/j$ for powers of two $`j\to\infty`$ gives
$`\Delta\to0`$ but $`d\ge j-2\to\infty`$. Alternatively $p=1/2$ gives
$`\Delta/s\to0`$ but $`\liminf d/s\ge1/4`$.

**Removing one very strong arm.** Let $`C_i=\max I(X;Y_i)\ge c_i>0`$
and use subscript $-i$ for the diamond without it. For any coupling,

```math
\Delta_{-i}\le\Delta\le\Delta_{-i}+(c_i/C_i)D_{-i}.                          \tag{11a}
```

The information gain of its index is at most $`nc_i`$. For the other
direction spend fraction $`c_i/C_i`$ of the sites serving this arm alone
and run the smaller network on the rest. The arm can still use its
whole pipe allowance. Approach the rates from below.

With two unit pipes $`D_{-i}=\min(1,C_j)`$ for $`j\ne i`$. If $`C_i>2/g`$
and $`0<g\le2`$, the promise $`\Delta=0`$ versus $`\Delta\ge g`$ implies
$`1-D_{-i}=0`$ versus $`1-D_{-i}>g/2`$. Approximation to $g/8$ decides
this promise, also with $E$ in place of $`\Delta`$ by (1). On rational
data one can race the strict tests that some $`C_i>2/g`$ and that both
are below $4/g$. At least one terminates. This reduces the remaining
promise to bounded **marginal capacities**, not bounded alphabets.

The upper loss is sharp even on positive dyadic product rows. Addition
modulo eight of noise with probabilities $`(32,16,8,4,1,1,1,1)/64`$ has
capacity one: noise entropy is two, uniform shifts give three output
bits. At each use either drive $m$ independent copies on arm one or
one copy on arm two, with uniform filler on the idle arm; no flag is
given. Marginal capacities are $m,1$: compare each row to uniform, then
use uniform inputs in the corresponding mode. At mean first-mode
fraction $x$, the divergence to the product uniform law likewise
bounds the two marginal informations per use by $mx,1-x$, including
timing information. The indices are independent given the input word,
so their joint information is at most the sum of their informations.
With unit pipes this gives $`\min(1,mx)+1-x\le2-1/m`$, attained by the
schedule in (11a).

**A single equal-pipe test for a sum threshold.** For $`k\ge2`$ let
$`S=\max_{r\in\mathcal B}\sum_i r_i`$, $`m=\lceil\log|\mathcal X|\rceil`$,
$`0\le q\le m`$ and $`L=\max(8,k-1)m+1`$. Append $L$ independent octal input
coordinates, each seen by **all** arms through independent copies of
the unit-capacity channel above. Use the product of the augmented
marginals as the physical hop. With $`c_i=(L+q)/k`$ for every $i$,

```math
S^+=S+L,\qquad d^+=[q-S]_+,\qquad
D^+=L+q\ \Longleftrightarrow\ S\ge q .                                    \tag{11b}
```

Indeed a common stream of rate approaching $L$ can carry parts of all
private messages: one code suffices by identical marginals and a union
bound. Conversely, **only in the broadcast experiment**,
couple the padding outputs identically and call the common word
$Z$. It carries at most $nL$ bits about the messages. At each supported
$Z=z$ the base channel is still genuine given the base input, so (3)
on the now possibly dependent messages gives
$`H(M_1,\ldots,M_k\mid Z)-\sum_i H(M_i\mid Y_i^n,Z)\le nS`$ after averaging.
Apply Fano. A base vector of sum $`\min(S,q)`$ fits since each
$`c_i\ge q`$; the unused allowances accommodate the common stream.
Clipping proves (11b).

The exit cut is strictly smallest at a known input. Uniform independent
inputs give marginal information at least $`L>(k-1)(L+q)/k`$. Thus
every nonempty proper subset of observations carries more information
than the sum of its corresponding pipes. For one physical pad even
the first two outputs give $`H(N_2-N_1)-1`$ bits: the first output
is uniform independent of the noise difference, and conditioned on
the input the two outputs have entropy four. The law of $`N_1`$
contains a uniform component of weight
$1/8$. Condition on the component flag: the difference entropy is three
on this branch and at least two otherwise by conditioning further on
$`N_1`$. Thus the joint information is at least $9L/8>L+q$.
For a smaller bank one can take $`L=\lfloor\max(8/5,k-1)m\rfloor+1`$:
the cyclic difference counts $`v=(1364,711,382,213,120,213,382,711)`$
out of $4096$ satisfy $`\prod_j v_j^{v_j}<2^{38400}`$, so its entropy
exceeds $21/8$ and the joint information exceeds $13L/8>L+q$.
This is a reduction **to** saturation, not an algorithm deciding it.

**Deterministic boundary [Det].** For deterministic arms, (9) with
unchanged deterministic fields gives $`d=\Delta=E`$. In fact the classical
capacity is

```math
D=\max_{P_X}\min_{S\subseteq[k]}\left\{H(Y_S)+\sum_{i\notin S}c_i\right\}.
                                                                            \tag{12}
```

The upper bound is by retaining $`Y_S^n`$ and the remaining labels,
subadditivity and concavity at the time-averaged input. For fixed input
law, (3) with $`U_i=Y_i`$ in all orders achieves the entropy polymatroid
$`r(S)\le H(Y_S)`$, $`r_i\ge0`$. Indeed sorting any nonnegative linear
weights decreasingly maximizes their objective by filling the successive
prefix sums with equality (the chain rates); downward closure handles
negative weights. Intersect with the pipe box. At a sum maximizer each
coordinate not at its pipe bound belongs to a tight entropy set or could
be increased. The union of tight sets is tight by submodularity; its
complement has all pipes full, yielding the minimum in (12).

For **two** arms, if only $`Z=f(X)`$ is deterministic and the other output
is $Y$, the classical region [GP] uses
$`r_Z\le H(Z)`$, $`r_Y\le I(U;Y)`$,
$`r_Z+r_Y\le H(Z\mid U)+I(U;Y)`$ over $`P_{U,X}`$.
Use $`(Z,U)`$ in both orders in (3) and time share. For the converse set
$`U_j=(M_Y,Y^{j-1},Z_{j+1}^n)`$; Fano, subadditivity and enlarging the
first argument give the individual bounds after time mixing.
For the sum use $`I(M_Y;Y^n)+H(Z^n\mid M_Y)+o(n)`$ and telescope
$`H(Z^n\mid M_Y)-H(Y^n\mid M_Y)`$ to obtain
$`\sum_j[I(U_j;Y_j)+H(Z_j\mid U_j)]+o(n)`$. Include uniform time in $U$.
Preserve the input mixture and the two conditional entropy averages by
Caratheodory, so $`|U|\le|\mathcal X|+2`$ suffices.

For rational tables and budgets, simplex meshes compute (12) or the
semideterministic **region** and hence $d$: changing a probability vector
on $l$ points by variation $`\eta\le1/2`$ changes its entropy by at most
$`h_2(\eta)+\eta\log l`$ by coupling. Decreasing the three rate ceilings
by at most $`\epsilon`$ is accommodated by decreasing each rate by
$`\epsilon`$ and clipping at zero. Thus in the latter case strict
nonsaturation is semidecidable, and a promise of zero versus at least
$g>0$ for either $E$ or $`\Delta`$ is decidable by approximating $d$
within $g/4$. This is not a formula for every semideterministic diamond
value below the cut. In general rational finite trials give increasing
lower approximations to $D$ and decreasing upper approximations to $E$;
clear the budget denominators to test alphabet sizes by integer powers.
There is no convergence rate in this reasoning.

**Continuity without a block horizon.** For fixed alphabets,

```math
|D_V(c)-D_V(c')|\le\|c-c'\|_1,\qquad
D_{(1-\eta)V+\eta V'}(c)\le D_V(c)+\eta\log|\mathcal X|,\quad 0\le\eta\le1 .
```

Coarsen the labels evenly on shrinking pipes. The maximum log bin size
is at most $`n[c_i-c_i']_++2`$, bounding the information lost. Repeat
any trial before coarsening, then swap the budgets. For the second
bound reveal the iid replacement pattern to the sink and the inputs
and observations at the replaced sites. This costs at most
$`n\eta\log|\mathcal X|`$ in input information: the pattern is independent,
and the revealed outputs add nothing given the corresponding inputs.
Conditional on these data, hardwire the revealed outputs in the readers
and use dummy inputs at those sites in a length $n$ trial of $V$.
The remaining information is at most $`nD_V(c)`$. A nearby table $P$
admits this mixture with
$`\eta=\max_{x,y:V(y\mid x)>0}[1-P(y\mid x)/V(y\mid x)]_+\to0`$
($y$ denotes a tuple), proving upper semicontinuity. The superletter
supremum gives lower semicontinuity at fixed budgets. This argument
does not produce a uniform precision algorithm for $D$.

**What an estimator would buy.** If given an oracle estimating either
$E$ or $`\Delta`$ uniformly to requested precision, take a rational grid
of step $`h\le1`$ from zero on $`[0,\lceil\log|\mathcal X|\rceil]^k`$.
Keep points with estimate at most $`\xi=(h/K)^4/4`$, requesting error
at most $`\xi`$ with $K$ from (7). Rounding down any feasible point
gives a survivor, and each survivor has $`E\le2\xi`$ and hence $d<h$.
This is a two-sided $h$ region approximation in maximum norm; if
$G$ is the largest surviving sum, then the broadcast sum lies in
$[G-h,G+kh]$. This reduction supplies **no such oracle**.

**Finite attainment is stronger.** For integer budgets, at a fixed $n$
the information maximum equals $s$ iff a grid has every peak one:
equality requires a uniform tuple deterministic given the input, and
conversely choose one forcing input per tuple. This is exactly zero-error
full-grid coverage in either model by (2). Yet take sixteen inputs, one
arm reporting a partition row (one row of size five, eleven singletons),
the other the input, both budgets two. With $K=4^n$ labels per pipe,
assign row words to bins with totals $`N_j`$ of input words. The best
zero-error message count for this assignment is
$`\sum_j\min(K,N_j)`$, since the second arm can distinguish that many
in each bin. The heavy row forces at most $K^2-5^n+K<K^2$.
Independent random bin assignments give $`\mathbb E N_j=K`$ and
$`\operatorname{Var}N_j\le(5^2+11)^n/K=9^n`$. The expected missing fraction
is at most $`(3/4)^n`$. Thus even the zero-error supremum is four despite
no finite full grid. The first two exact counts are 15 and 247:
isolate the heavy word, distribute the 22 size-five words at length
two with at most two per other bin, then fill empty slots with singletons.
The finite support test at a specified length is decidable on rational
tables; searching lengths only semidecides a finite hit.

### Recovering the broadcast boundary by powers of cell peaks

For two arms remove **both** label bounds in this paragraph's transform.
Let $`p\ge1`$, $`0\le\lambda\le1`$, write $`w_{ab}`$ for the joint cell peaks,
and put $`S_\lambda=\max_{r\in\mathcal B}(r_1+\lambda r_2)`$. Define

```math
Z_{p,\lambda}(f)=\sum_a\left(\sum_b w_{ab}^{p/\lambda}\right)^\lambda,
\qquad F_{p,\lambda}=\sup_{n,f}n^{-1}\log Z_{p,\lambda}(f).
```

For $`\lambda=0`$ sum $`\max_b w_{ab}^p`$ over rows. Empty labels can be
deleted. Concatenation multiplies these sums. For this fixed hop,

```math
\begin{aligned}
F_{p,\lambda}&=\sup_{c\ge0}\{c_1+\lambda c_2-pE(c)\},\\
E(c)&=\max\left\{0,\sup_{p,\lambda,\,{\rm order}}
               (c_1+\lambda c_2-F_{p,\lambda})/p\right\},\\
0&\le F_{p,\lambda}-S_\lambda
\le\alpha(L_1^2+\lambda^2 L_2^2)/(4p).                                      \tag{12a}
\end{aligned}
```

The reversed order interchanges both arms and their prices. The error
bound is in **power**, not blocklength.

For any law $`\mu`$ of $`(A,B)`$ on positive cells write
$`a_{\ast}=-n^{-1}\mathbb E_\mu\log w_{AB}`$. Twice optimizing entropy plus
mean log weight (subtract divergence from the normalized weights) gives

```math
\log Z_{p,\lambda}(f)=\max_\mu\{H(A)+\lambda H(B\mid A)-pn a_*\}.
```

At $`\lambda=0`$ choose a maximizing column in each row. For maps under
budgets $c$ take $`\mu=w/Z(f)`$. The objective is
$`p\log Z(f)-(p-1)H(A)-(p-\lambda)H(B\mid A)`$, at least
$`p\log Z(f)-n[(p-1)c_1+(p-\lambda)c_2]`$. Optimize and take limits to
prove one inequality in the first line of (12a).

Conversely fix any $`n,f,\mu`$ without budgets. Take $m$ independent
copies. Hash the two index words separately at rates per original use
just below $`(H(A),H(B\mid A))/n`$, using a singleton for zero.
The variance argument of (3), with just one bin index per arm, makes
the joint hash law close in mean variation to uniform. The product of
the $m$ peaks is at least $`2^{-m(na_{\ast}+\epsilon)}`$ except on mass $`o(1)`$.
Thus some hashes cover a $`1-o(1)`$ fraction of the grid with such words:
the missed bins have at most that exceptional mass plus the variation
in uniform probability. For each covered pair choose a representative,
send its maximizing inputs and hash the separate decisions. Both
labels are correct with at least the indicated product probability.
By (2), $E$ at these rates is at most $`a_{\ast}+\epsilon/n`$. Approach the
corner and let $`\epsilon\downarrow0`$ to prove the reverse inequality.

For inversion, $E$ is nondecreasing by random Cartesian restriction of
private codes and increases by at most the budget increase because
$`Z_n`$ is monotone. Concatenation in rational proportions gives convexity,
then continuity gives all proportions. Extend to the plane by clipping
negative arguments to zero; monotonicity preserves convexity. A supporting
slope has coordinates in $[0,1]$. A zero slope forces $`E(c)=E(0)=0`$;
otherwise sort the coordinates and write them as $`(1,\lambda)/p`$.
The support inequality and the first line give equality for that choice.
For the final line, feasible budgets have $E=0$. Conversely take the
maximizing input for each cell under any $`\mu`$ and use (3) with a fresh
word. The weighted private information is at least
$`(H(A)+\lambda H(B\mid A))/n-b_1-\lambda b_2`$.
Apply (6), $`\sum a_i\le\alpha a_{\ast}`$, and
$`\max_{x\ge0}(L\sqrt x-px/\alpha)=\alpha L^2/(4p)`$ on each arm.

This transform and $E$ compute one another **given** a requested-precision
oracle for one of them on rational arguments. In the first line cap each
$`c_i`$ at $`\ell_i=\lceil\log q_i\rceil`$ since more labels cannot increase
$`Z_n`$ and $`p\ge1`$. On this box $`E\le\ell_1+\ell_2`$, giving Lipschitz
constants $`\ell_1+\ell_2,\ell_2`$ for $F$ in $`p,\lambda`$. In the inverse,
$p>P$ contributes at most $s/P$ since constant maps give $`F\ge0`$.
Use the stated moduli and rational grids on the remaining compact boxes.

For instance with $`(N,N\oplus X)`$ and a fair independent bit $N$,
$`D^{(0)}=D=D_\infty=\min(c_1,c_2,1)`$, where $`D^{(0)}`$ denotes the
zero-error supremum. Send matching subsets of positions and take XOR.
Each index alone is input independent, so summing joint peaks costs
at most the other index count, and always $`Z_n\le2^n`$ by summing over
inputs. Thus $`F_{p,\lambda}=(1+\lambda-p)_+`$ by lowering both prices
to the smaller rate capped at one. At two uses and $`\lambda=1/2`$ the
maxima of the unlogged sums for $p=1,3/2,2$ are $2,1,1$: the formula
bounds them above; identity maps attain the first and constants the rest.

**Perfect cells first.** At fixed length take $`p\to\infty`$ instead.
There are finitely many partitions, so this means retaining only cells
of peak one. Regularizing this latter transform gives exactly the support
of the closed **zero-error** private region. Indeed a zero-error private
code supplies a perfect grid. In reverse the entropy variational formula
now uses only perfect cells, at cost zero. In the hashing proof choose
$`\lceil\log N'\rceil+1`$ independent pairs of hashes for a grid of size
$N'$. Each misses any prescribed bin pair with probability below $1/2$
for large $m$, by symmetry and the preceding variation bound. Some list
covers all pairs by the union bound. Send the ordinal of a suitable
hash pair as a prefix, then the representative. Each positive-rate
receiver has at least two distinct perfect labels at the fixed length
$n$, so their forcing inputs send a bit to that receiver without error.
Time-share the prefixes, costing $`O(n\log m)`$ uses for fixed $n$.
Zero rates need no prefix. This realizes the corner in zero-error closure.
In contrast (12a) takes block suprema **first**, recovering ordinary
private support as $`p\to\infty`$. With strictly positive rows, only
constant local maps can force a tuple, whereas an informative marginal
of positive weight makes ordinary support positive. No unrestricted
zero-error version of (1) is inferred.

**A sufficient zero-error conversion [Zero].** For a zero-error diamond
code, fix all coding coins at a zero-error realization. Suppose every
row has Cartesian support, as on a product hop. Let $`A_{im}`$ be the
support of reader $i$'s index at message $m$. The products
$`\prod_i A_{im}`$ are the actual tuple supports and thus disjoint.
Color the intersection graph on the **distinct** supports at arm $i$
with $`\chi_i`$ colors. Keep a most frequent color tuple, retaining at
least $`M/\prod_i\chi_i`$ messages. On each arm the remaining supports
are identical or disjoint. Relabel an index by the unique surviving
support containing it, arbitrarily elsewhere. Each retained message
now forces a distinct perfect tuple.

To see the conversion for any fixed $k$, let $U$ be uniform on these
tuples. For $l$ independent copies hash each local word separately to
$`K_i=\max(1,\lfloor2^{l(H(U_i\mid U_{<i})-\epsilon)}\rfloor)`$ bins.
The variation proof of (3) with no auxiliary bins shows that the
expected uncovered fraction of the grid is $`o(1)`$: it is bounded
by the expected variation from uniform. By symmetry each prescribed
bin tuple is missed with probability below $1/2$ for large $l$. Among
$`1+\lceil\log\prod_i K_i\rceil`$ independent collections of hashes some
list covers every tuple, by a union bound. Prefix its chosen ordinal
to the forcing inputs, time-sharing the binary transmissions as above
among the positive-rate arms. This costs $`O(kn\log l)`$ uses for fixed
$n,k$. Let $`l\to\infty`$ and then $`\epsilon\downarrow0`$. The resulting
private sum is at least
$`(\log M-\sum_i\log\chi_i)/n`$ in zero-error closure, with each rate
at most $`c_i`$ since the distinct surviving supports on arm $i$ are
disjoint and nonempty. Thus zero-error private
feasibility is equivalent to approaching the cut by zero-error diamond
codes **with** $`\sum_i\log\chi_i=o(n)`$ (restrict private codes from
below and forward singleton decisions for the forward direction).
Disjointness alone gives no such combinatorial bound: in an $N$ by $N$
grid indexed from zero take rectangles $`\{0,j\}\times\{j\}`$ for
$`1\le j<N`$ and all remaining cells as singletons. This gives
$N^2-N+1$ disjoint rectangles but $`\chi_1\ge N-1`$.

## 6. One primitive relay: quantitative partial decode-forward

Now $Y$ is the relay observation, $Z$ the **direct** observation,
$`P(y,z\mid x)`$ an arbitrary memoryless joint law, and $`J=f(Y^n)`$
the single pipe label, $`\log|\mathcal J|\le nc`$. Write

```math
\begin{aligned}
C_p&=\sup_{n,P_{X^n},f} I(X^n;Z^n,J)/n,\qquad C_Z=\max_{P_X}I(X;Z),\\
K_d&=C_Z+c,\quad g=K_d-C_p,\quad G=K_d-R_{\rm pd},\\
R_{\rm pd}&=\max_{P_{U,X}}\min\{I(X;Z)+c,\ I(U;Y)+I(X;Z\mid U)\},
\qquad U-X-(Y,Z).
\end{aligned}                                                              \tag{13}
```

The first identity has the same superletter proof as before.
$`K_d`$ is a ceiling, not necessarily the optimized cut-set bound. In
diamond notation $`C_p=D_P(c,\log|\mathcal Z|)`$ by passing the whole word;
in general $`C_Z`$ cannot substitute for $`\log|\mathcal Z|`$. More precisely
$`0\le C_p-D_P(c,b)\le[\log|\mathcal Z|-b]_+`$: the uncompressed receiver
can simulate any reader, and the budget continuity bound of Section 5
applies. Simulation in both directions at $`b=\log|\mathcal Z|`$ also
preserves finite success and zero error.

**Classical achievability [Relay, EGN].** For a fixed trial split the
message into a cloud and a satellite. Independently draw iid $U^n$ clouds
and conditionally iid $X^n$ words per satellite in each cloud. The relay
decodes the cloud below $`I(U;Y)`$ and forwards its random bin of rate $c$.
The destination decodes a unique jointly typical pair matching that bin.
Charge relay error separately and bound the destination error with
the true bin supplied. With rates $`r_0,r_1`$ the wrong-satellite cost vanishes if
$`r_1<I(X;Z\mid U)`$; wrong clouds cost at most
$`2^{n(r_0+r_1-I(X;Z)-c+o(1))}`$ by independence and bin collision.
These packing exponents follow by bounding the independent probability
of a joint typical set by its joint probability times the reciprocal
typical likelihood ratio. Use a singleton for an absent layer, take
slack and fix the random choices. Maximizing the sum gives (13).
The optimization depends only on marginals; it is not full DF. Preserve
$`P_X`$ and the mean of $`H(Y\mid U=u)-I(X;Z\mid U=u)`$ to see
$`|U|\le|\mathcal X|+1`$ suffices. Entropy continuity and simplex meshes
compute $`R_{\rm pd}`$ to requested precision for rational data.
If $Y$ is deterministic given $X$, $U=Y$ gives
$`I(U;Y)+I(X;Z\mid U)=I(X;Y,Z)`$, hence the classical exact
semideterministic relay result [EGA] in this model.

**Theorem 2 (product observations).** If $`P=P_Y P_Z`$ conditionally on
$X$ and $`A_Y=\sum_y\max_x P_Y(y\mid x)-1`$, then for $`0<t\le1`$

```math
\boxed{0\le g\le G\le g/t+\log(1+t A_Y)}.                                  \tag{14}
```

Equivalently $`0\le C_p-R_{\rm pd}\le (1/t-1)g+\log(1+t A_Y)`$.
For $`0<g\le1`$ take $`t=\sqrt g`$ to get $`G\le(1+2A_Y)\sqrt g`$.
Conversely the computable gap $G$ certifies
$`g\ge\sup_{0<t\le1}t[G-\log(1+t A_Y)]_+`$.
This brackets capacity, not necessarily to arbitrary precision.
At $g=0$ let $`t\downarrow0`$ to recover exactly [EGN, Remark 10].

**Sharp global factor for this strategy.** On product rows PDF achieves at least
$`\max\{C_Z,\min(c,C_Y)\}`$, where $`C_Y`$ is the relay marginal capacity:
use constant $U$ or $U=X$. Here $`C_p\le K\le C_Z+\min(c,C_Y)`$
by the two cuts and conditional independence, with $K$ the optimized
cut in Section 7. Thus $`R_{\rm pd}\ge K/2\ge C_p/2`$ and
$`4R_{\rm pd}/3`$ estimates $`C_p`$ to relative error at most $1/3$
(zero if $`C_p=0`$), not necessarily achievably.
For sharpness take independent erasures of the same bit, each surviving
with probability $v>0$, and $`c=\log 3`$ so the relay can send its entire
word. Identical marginals give
$`I(U;Y)+I(X;Z\mid U)=I(X;Z)`$, so $`R_{\rm pd}=v`$. The pooled channel
reveals the bit unless both erase, giving $`C_p=2v-v^2`$ exactly. The
ratio tends to $1/2$ as $`v\downarrow0`$. This elementary consequence
of the classical cuts and PDF is not a limitation on other codes.
It also shows why a strict shortfall from $`K_d`$ need **not** be a
strict shortfall from the optimized cut-set bound: the source cut is
tight in this example.

**Proof of (14) and the correlated extension.** For the inequalities it
suffices that $`J=f(Y^n)`$ have entropy at most $nc$; operational codes
obey the stronger range constraint. Fix a trial, set
$`r=I(X^n;Z^n,J)/n`$, $`a=H(J\mid X^n)/n`$ and
$`a'=I(J;Z^n\mid X^n)/n\le a`$. Retain $`(J,X^n)`$ and draw independent
fresh words $`\widetilde Y^n,\widetilde Z^n`$ from their marginal rows
given $X^n$, independently of $J$ there. Write
$`b=H(J\mid\widetilde Y^n)/n\ge a`$. Exactly

```math
\begin{aligned}
r&=T+b-a+a'
 +[H(Z^n\mid J)-H(\widetilde Z^n\mid J)]/n,\\
nT&=I(J;\widetilde Y^n)+I(X^n;\widetilde Z^n\mid J).
\end{aligned}                                                              \tag{15}
```

Expand $`I(X^n;J)`$ and the two conditional destination informations to
obtain this identity. With
$`U_l=(J,\widetilde Y^{l-1},\widetilde Z_{l+1}^n)`$, telescope [CK]

```math
H(\widetilde Z^n\mid J)-H(\widetilde Y^n\mid J)
=\sum_l[H(\widetilde Z_l\mid U_l)-H(\widetilde Y_l\mid U_l)].
```

Since $`U_l-X_l-(\widetilde Y_l,\widetilde Z_l)`$, subadditivity of
$`H(\widetilde Y^n)`$ bounds $nT$ by
$`\sum_l[I(U_l;\widetilde Y_l)+I(X_l;\widetilde Z_l\mid U_l)]`$.
Include independent uniform time $L$ in $`U=(L,U_L)`$ and take $`X=X_L`$.
The second entry of (13) is at least $T$; the first is at least $r$
by $`nr\le I(X^n;Z^n)+nc`$, subadditivity and input concavity.
Both statements hold for the **same** trial on the original marginals.

For product observations $a'=0$, the bracket in (15) vanishes and
$`r\le C_Z+c-a`$. Thus $`r\le R_{\rm pd}+b-a`$. Apply (11) to the actual
relay index, put $`\delta=K_d-r\ge a`$, and obtain
$`G\le\delta+(1/t-1)a+\log(1+tA_Y)\le\delta/t+\log(1+tA_Y)`$.
Take the infimum over trials. Achievability gives the opposite side.

**Component refinement.** Use the relay arm alone in Section 4,
writing $`A_j,B_2,b_{\ast}`$ for its parameters. The same substitution
for $b$ gives the following two inequalities:

```math
G\le g/t+\psi(t),\qquad
\begin{aligned}
\psi_1(t)&=\sum_j\log(1+t A_j) &&(0<t\le1),\\
\psi_2(t)&=14tB_2 &&(0<t\le1/(2b_*)).
\end{aligned}                                                             \tag{15a}
```

Use either admissible $`\psi_j`$, or their minimum where both apply.
The first with $t=1-e^{-z}$ as after (11) yields
$`C_p-R_{\rm pd}\le2\sqrt{g\sum_j A_j/\ln2}`$ for every $g$.
The second gives the piecewise lower bound (10) on $g$ with $d=G$
and $`\alpha=1`$. A deterministic field need not be charged. Section 7
replaces the unknown $g$ by a computable converse deficit.

**Arbitrary coupling.** The mean row divergences of the old $Y^n,Z^n$
given $`(X^n,J)`$ are respectively $na,na'$. The fresh destination has
the same unconditional marginal as the old one, so the entropy bracket
in (15) is $`I(J;\widetilde Z^n)-I(J;Z^n)`$. The Hamming comparison
or (5)-(6) and $`a'\le a`$ give, with $`L_q=2\lceil\log q\rceil+4`$,

```math
r\le R_{\rm pd}+\min\left\{
 f_{|\mathcal Y|}(a)+ f_{|\mathcal Z|}(a),\
 (L_{|\mathcal Y|}+L_{|\mathcal Z|})\sqrt a\right\}.                        \tag{16}
```

For the first alternative bound $`H(Z^n\mid J)-H(\widetilde Z^n\mid J)`$
by the old-word description cost given the fresh word and $J$. In
particular for $`\gamma=\sqrt{a\ln(2)/2}\le1/2`$ the loss is at most
$`a+2h_2(\gamma)+\gamma\log(|\mathcal Y||\mathcal Z|)`$; (15) actually
removes the extra $a$. Every reliable sequence with
$`H(J\mid X^n)=o(n)`$ has limiting upper rate at most $`R_{\rm pd}`$ by
Fano. Approaching a strictly larger capacity requires $`\liminf a>0`$.
This is a statement about sequences, not an upper bound of $`R_{\rm pd}`$
on all codes.

**A quantitative sufficient condition [SDPI].** If
$`P(z\mid x,y)\ge\rho Q_x(z)`$ on all supported $`(x,y)`$, $`\rho>0`$, then
$`H(J\mid X^n,Z^n)\ge\rho H(J\mid X^n)`$. At fixed $x^n$, independently
refresh from $`Q_{x_i}`$ with probability $`\rho`$ and otherwise use the
residual row; write $S$ for the residual sites. Then $`(S,Y_S)`$ simulates
$Z^n$, and $S$ is independent of $Y^n,J$. By independence of the
relay letters at this input,

```math
I(J;Z^n)\le\mathbb E_S I(J;Y_S)
\le\mathbb E_S\sum_{i\in S}I(J;Y_i\mid Y^{i-1})=(1-\rho)H(J).
```

In the subset chain rule adding the earlier letters does not change the
first entropy and can only decrease the entropy given $J$. Average over
$x^n$. Thus $`K_d-r\ge \rho a`$ by expanding the pipe information given
$Z^n$. Consequently $`G\le g+(L_{|\mathcal Y|}+L_{|\mathcal Z|})\sqrt{g/\rho}`$.
One can take $`\rho=\min_x\sum_z\min_{y:P_Y(y|x)>0}P(z\mid x,y)`$ when
positive, normalizing the minima separately at each $x$. This includes
strictly positive tables and product rows. Hence $`C_p=K_d`$ iff
$`R_{\rm pd}=K_d`$ here. Strict shortfall is semidecidable on rational
data; zero versus $`g\ge\eta>0`$ is decidable by computing $G$ within
$`\eta/4`$, **not** by comparing unknown reals for equality.

**Two necessary distinctions.** On $`(Y,Z)=(N,N\oplus X)`$ with a fair
independent bit $N$, both marginals are useless. PDF is zero but a one-bit
pipe forwarding $N$ attains $`K_d=1`$ with $a=1$. In the two-unit-pipe
diamond, forwarding both bits gives $D=1$ (input bound), while the
product of the same marginals has $D=0$. Neither diamond saturates.

Conversely even product observations do not make the private BC test
valid for one direct observation. Take $`X=(A,B)`$, $Y=X$ and
$`Z=(K,L_K(X))`$ where $K$ is uniform on the three forms $`A,B,A\oplus B`$.
Fair independent bits and $U=X$ give $`R_{\rm pd}=C_p=2`$ with $c=1$,
$`C_Z=1`$. But for any upstream $U$, any two forms determine $X$, so
$`\sum_j H(L_j\mid U)\ge(3/2)H(X\mid U)`$. Conditioning the weak
receiver's entropy chain additionally on past inputs yields
$`H(Z^n\mid M_w)\ge n\log3+H(X^n\mid M_w)/2`$. Fano gives
$`r_w+r_s/2\le1`$, attained by time sharing the two axes. Hence at
$`(1,1)`$ the diamond has $d=1/2$, $A=3+1$ and $`E\ge1/128`$ by (10).

In fact with exits $`(1,b)`$ it attains two bits iff $`b\ge\log6`$.
Compare the noiseless-arm region of Kang and Ulukus [Diamond,
Theorem 1]. After conversion from nats, its constraints already imply
the necessary threshold: call the weak observation $`Y_w`$ and its
description $`V`$. Their (3) writes the strong index as $`h(m)`$, and the
converse uses $`H(X^n)=\log M`$ in matching units. For our **word** reader,
one can assume injectivity for vanishing error: each repeated-word
class contributes at most one to $Mp$, so keeping one message per
distinct word preserves at least $Mp$ messages with average error
at most $`(1-p)/p`$. This is not a license to give the strong relay an
extra message input in a finite-success experiment.
Under the factorization $`P_{UX}P_{Y_w\mid X}P_{V\mid UY_w}`$,
at $R=2$ the chain $`2\le H(X\mid U)+I(U;Y_w)\le H(X)\le2`$ forces uniform
$X$ and $`I(U;X\mid Y_w)=0`$. As $`U-X-Y_w`$ and every pair of inputs
shares an edge, $U$ is independent of $`(X,Y_w)`$. The strong budget
requires $`H(X\mid U,V)\le1=H(X\mid U,Y_w)`$, so equality holds by
data processing. A description cannot merge edges with distinct
input posteriors at fixed $U$; thus $`H(Y_w\mid U,V)=0`$. The sum
constraint gives $`1+b\ge2+I(Y_w;V\mid X,U)=2+\log3`$.

The following independent proof controls the success exponent even
for repeated input words. Each weak symbol is an edge of the complete graph on four
inputs. A weak word $z$ is compatible with $2^n$ input words $`A_z`$.
For each weak bin $F$ select in every nonempty strong bin one word
maximizing compatibility count with $F$, obtaining $`R_F`$ of size
$`\le2^n`$. The contribution to $`3^nZ(f)`$ is
$`\sum_{z\in F}|A_z\cap R_F|`$. Cauchy-Schwarz over $`R_F`$, then the
power mean on $F^2$, bound this by
$`2^n |F|(\sum_{z,z'\in F}r(z,z')^t/|F|^2)^{1/(2t)}`$ for $`t\ge1`$,
where $`r=2^{-n}|A_z\cap A_{z'}|`$. The full row power sum is
$`(1+4\cdot2^{-t})^n`$ (one identical, four adjacent and one opposite
edge per site). Extend the inner sum and use concavity over at most
$2^{nb}$ bins partitioning $6^n$ words. This gives

```math
Z_n/4^n\le[2^b(1+4\cdot2^{-t})/6]^{n/(2t)} .
```

For $`b<\log6`$ take a large fixed $t$; even $`D_\infty<2`$. For the
other direction forward the weak word unchanged. This is an input
ceiling test, not exit saturation at budgets with $1+b>2$.
At $b=1,t=3$ the bound strengthens the preceding estimate to
$`3/2\le D(1,1)\le D_\infty(1,1)\le11/6`$; the lower bound is from
splitting. At any $b$ each two input words share a possible weak word,
so zero error requires distinct strong labels. The zero-error rate is
one, also with direct observation.

**Finite witnesses for this distinction.** With one use, one bit on
the strong arm and $`m=1,\ldots,6`$ weak labels, the maxima of $`3Z(f)`$
are $6,8,9,10,10,10$. With one weak bin each strong representative
counts three edges. Otherwise the representatives in each weak bin
count its edges at most once except possibly their mutual edge. At
most $`\min(m,4)`$ edges can be counted twice, since they cross the
strong partition. With vertices $0,1,2,3$, take strong classes
$`01|23`$ and weak bins $`\{01,02,03\},\{12,13,23\}`$. Split off $03$,
then $13$ for the next two increases.

With the weak word **uncompressed**, two uses give
$`Z_2=40/3>(10/3)^2`$. The input words are points of a four-by-four
array, the weak words its 36 two-by-two rectangles. A strong class of
$r$ points contributes to $`9Z(f)`$ the number of rectangles met. This
is at most $6r+6$, trivially for $`r\ge5`$. For $`r\le4`$ each point lies
in nine rectangles. Pair overlaps cost $`\binom r2+2a`$ where $a$ counts
aligned pairs (same row or column). Triple overlaps add at most $a$:
each such triple specifies a unique rectangle and two aligned pairs,
and each aligned pair participates in at most $`r-2\le2`$ triples.
Dropping the negative fourth-order term gives
$`9r-\binom r2-a\le6r+6`$. Summing over four classes gives 120. Partition
by coordinate difference modulo four. Each class meets 30 rectangles,
six in two points and the others in one. Of 144 equiprobable incidences
at uniform input, 48 leave two equally likely words, the rest one.
This gives information $`(4-1/3)/2=11/6`$ per use **with the weak word
forwarded in full**, not a matching construction at $`(1,1)`$.

**Zero-error scope [Zero].** More generally, suppose the primitive
row supports are Cartesian. Write $`C_0(P_Z)`$ for the point-to-point
zero-error supremum of the direct marginal, and analogously for
$Y$ or $`(Y,Z)`$. Then

```math
C_p^{(0)}(c)\le\min\{C_0(P_Z)+c,C_0(P_{YZ})\}.
```

Fix the coding coins. Some relay label is possible for at least
$M/2^{nc}$ messages. Their direct supports must be disjoint since
the common label is possible with every direct word in each support.
Revealing both words gives the other bound. If every two input
letters share a possible direct output, so do every two words.
Thus distinct messages require disjoint relay labels, hence disjoint
relay-word supports. Forwarding a relay zero-error code attains
$`C_p^{(0)}=\min(c,C_0(P_Y))`$. This is not a computable formula for
general point-to-point zero-error capacity. Nor can Cartesian support
be dropped: for $X$ in an $M$-letter alphabet let $Y$ be a fair bit
selecting which entry of $Z$ equals $X$, filling the other entry
with an independent uniform letter. Both marginal zero-error rates
are zero, yet one pipe bit gives $`\log M`$ without error.

For a solvable example take $`Y=X\in\{0,1,2\}`$ and $`Z=\mathbf1_{\{X\ne0\}}`$.
Here both ordinary and zero-error capacity are

```math
\max_{0\le q\le1}\{h_2(q)+\min(q,c)\}
=\begin{cases}
1+c & 0\le c\le1/2,\\
h_2(c)+c & 1/2\le c\le2/3,\\
\log3 & c\ge2/3 .
\end{cases}
```

Indeed the exact zero-error count is
$`\sum_{j=0}^n\binom nj\min(2^j,\lfloor2^{nc}\rfloor)`$: separately in
**each** direct-word class of weight $j$, assign distinct labels up
to this limit. The largest term determines the normalized log limit,
by the binomial entropy bounds. The ordinary cuts give the same maximum
at $`q=P(X\ne0)`$ by splitting the nonzero mass equally; PDF attains it.
Optimize on either side of $q=c$ using the unconstrained maxima of
$`h_2(q)`$ and $`h_2(q)+q`$ at $1/2$ and $2/3$, respectively.

## 7. Strengthening the PDF test at subexponential success

This section treats the primitive model and, separately, the ordinary
strictly causal relay. In the latter let $`T_i`$ be the relay input, a
function of $Y^{i-1}$; $X^n$ depends only on the message, and the row is
$`P(y,z\mid x,t)`$. Set $J$ constant and $c=0$. In the primitive case
$T$ is constant, $`J=f(Y^n)`$ as before. These are alternatives, not a
new resource in either model. Write

```math
K=\max_{P_{XT}}\min\{I(X;Y,Z\mid T),\,I(X,T;Z)+c\}.
```

Use $`R_{\rm pd}`$ of (13) in the primitive case and
$`\max_{P_{UTX}}\min\{I(U;Y\mid T)+I(X;Z\mid U,T),I(X,T;Z)\}`$ in the
ordinary case. The latter is the classical block-Markov PDF bound
[Relay, EGN (11); compare GN, Remark 6]: in block $j$ use independent books
$`t^n(a_{j-1}),u^n(a_j\mid a_{j-1}),x^n(b_j\mid a_j,a_{j-1})`$ drawn
from the successive conditional product laws. Start and flush with
known indices. The relay knowing $`a_{j-1}`$ decodes $`a_j`$ below
$`I(U;Y\mid T)`$. Backwards, the destination knowing $`a_j`$ decodes
$`(a_{j-1},b_j)`$; wrong satellites require rate below $`I(X;Z\mid U,T)`$
and wrong preceding indices require sum below $`I(X,T;Z)`$ by the same
packing argument as in Section 6. Bound error first for finitely many
blocks and then let their number grow. Preserving $`P_{XT}`$ and one
average entropy difference as in Section 6 permits
$`|\mathcal U|\le|\mathcal X||\mathcal T|+1`$.

**Proposition (finite list bound).** For any law $Q$ of $`(X,T,Y,Z,V')`$
on allowed entries, evaluate all the following quantities in $Q$:

```math
\begin{aligned}
a&=D_{\rm KL}(Q_{YZ\mid XT}\Vert P\mid Q_{XT}),&
b&=a+I(V';Z\mid X,T,Y),\\
A&=I(X;Y,Z\mid T)-I(V';Z\mid T,Y)-I(X;Y\mid T,Z,V'),\\
B&=I(X,T;Z)+c-I(V';Y\mid X,T,Z).
\end{aligned}
```

For $M$ uniform messages, list size at most $l$, net rate
$`r=n^{-1}\log(M/l)`$ and success $p>0$,

```math
-n^{-1}\log p\ge\min_Q\max\{b,\ r+a-\min(A,B)\}.
                                                                            \tag{17}
```

Consequently $`C\le C_{\rm sub}\le U_{\ast}:=\max_{Q:b=0}\min(A,B)\le K`$,
where $C$ denotes the applicable ordinary capacity and $`C_{\rm sub}`$
the supremum rate at single-guess success $`2^{-o(n)}`$. At zero cost
the entries are [EGN, Proposition 1 (26)-(27)] for the primitive model,
or the two outer inequalities [EGN, Theorem 1 (3),(6), Remarks 2,4]
for the ordinary model. That theorem is stated without self-interference;
Remark 2 relaxes it to general rows, and only the $V$ bounds are used
here, without any additional balance constraint. In particular (26)-(27)
of the cited preprint are used as **necessary**, not sufficient,
conditions. The positive-cost statement, not these two zero-cost
expressions, gives a list exponent. $`U_{\ast}`$ need not be the best known
outer bound; see also [EGN, Theorem 7].

**Proof.** Fix any coding tapes to at least average success and work
with the resulting deterministic code, writing $p$ for its success.
This can only decrease the left side of (17). Condition on success [Change].
Its divergence $`h=-\log p`$
splits into message cost $`h_M=\log M-H(M_0)`$ and conditional trajectory
cost $`h_0`$, where $`M_0`$ denotes the message. Then
$`H(M_0\mid Z^n,J)\le\log l`$, so $`nr\le I(M_0;Z^n,J)+h_M`$.
Take the selected law at independent uniform
time $i$, with $`V'=(i,V_i)`$ and $`V_i=(J,Y^{i-1},Z_{i+1}^n)`$.
Under the original law given $`M_0`$ generate the relay letters forward
and then the destination letters backwards. Project the divergence
chain rule onto $`(X_i,T_i)`$ in the first stage and
$`(X_i,T_i,Y_i,V_i)`$ in the second; $J$ is known by the second stage.
Convexity under mixing gives $`h_0/n\ge b`$. No Markov property is imposed
on the selected law. Cross entropy with the original rows gives

```math
H(Y^n,Z^n\mid M_0)=n[H_Q(Y,Z\mid X,T)+a]-h_0 .
```

Subtract $`H(Y^n\mid M_0,Z^n,J)\le nH_Q(Y\mid X,T,Z,V')`$ by the
forward chain rule to lower bound $`H(Z^n,J\mid M_0)`$. For the other
entropy use $`H(Z^n,J)\le n[H_Q(Z)+c]`$ or telescope to get

```math
H(Z^n,J)=H(Y^n)+\sum_i[H(Z_i\mid V_i)-H(Y_i\mid V_i)]
\le n[H_Q(Y\mid T)+H_Q(Z\mid V',T)-H_Q(Y\mid V',T)].
```

Here $J$ is a function of $Y^n$, and $`T_i`$ a function of $Y^{i-1}$.
In fact, subtracting $`H_Q(Y,Z\mid X,T)-H_Q(Y\mid X,T,Z,V')`$
from the two upper bounds per site gives $B,A$, respectively.
Thus $`nr\le n(\min(A,B)-a)+h`$, proving (17).
Preserve the $`(X,T,Y,Z)`$ mixture and posterior averages of
$`H(Z\mid X,T,Y)`$, $`H(Y\mid X,T,Z)`$ and $`H(Z\mid T)-H(Y\mid T)`$:
$`|\mathcal X||\mathcal T||\mathcal Y||\mathcal Z|+3`$ values of $V'$
suffice. Compactness now gives a strictly positive minimum for $`r>U_{\ast}`$;
zero cost is parametrized by $`Q_{XT}P_{YZ\mid XT}Q_{V'\mid XTY}`$.
On rational data both programs are computable by meshes on the allowed
support (cross entropies use only fixed positive entries).

**Connected-support test.** Suppose the destination entry of $K$ is
active at **every** optimizer and every used $`(x,t)`$ row there has
connected bipartite $Y,Z$ support after isolated vertices are deleted.
Then

```math
C_{\rm sub}=K\ \Longleftrightarrow\ C=K
\Longleftrightarrow\ R_{\rm pd}=K\ \Longleftrightarrow\ U_*=K .
```

Indeed a zero-cost optimizer attaining $K$ has an optimizing input and
both $`I(V';Y\mid X,T,Z)=I(V';Z\mid X,T,Y)=0`$. The endpoint laws of
$V'$ agree across every supported edge. Connectivity makes them constant
in the row [Common]. Now $`V'-(X,T)-(Y,Z)`$, so
$`A=I(V';Y\mid T)+I(X;Z\mid V',T)`$ and $`B=I(X,T;Z)+c`$.
PDF achieves the cut, giving all converse implications by sandwiching.
This covers fixed allowed error below one. Activity holds if $K$ equals
the maximum destination term or is strictly below the maximum source
term: otherwise mix a putative optimizer having destination slack
slightly with a source maximizer and use concavity. On the stated
activity and connectivity promise, $`K-R_{\rm pd}`$ semidecides strict
shortfall from $K$ and distinguishes equality from a promised gap by
the same precision argument as before. For the **direct-plus-pipe**
ceiling it suffices that all rows be connected: if $`K<K_d`$ neither
side can attain $`K_d`$, otherwise apply the test. Here the quantity
to compute is $`K_d-R_{\rm pd}`$, not $`K-R_{\rm pd}`$.
The ordinary product-row implication without self-interference is
already [EGN, Remark 6]. The extension to connected rows at ordinary
success is a double-Markov consequence of the same converse. It is
(17) that carries the implication to subexponential success.

Connectivity can hold without the minorization of Section 6: take $Y$
independent of binary $X$, with masses $`(1,2,1)/4`$ on $0,1,2$, and
$`Z=X\oplus N`$ where the conditional flip probabilities given $Y$ are
$0,1/4,1$. The middle letter joins both destination vertices, but the
two extreme letters have disjoint destination supports. As a finite
example send two fair independent bits, put
$`J=\mathbf1_{\{Y_1+Y_2\ge2\}}`$ and guess $`(Z_1\oplus J,Z_2)`$. Of the
64 equally weighted noise choices (site multiplicities $2,3,1,2$ for
$`(Y,N)=(0,0),(1,0),(1,1),(2,1)`$), 29 succeed: 10 from $`Y_1=0`$,
9 from $`Y_1=1`$ and 10 from $`Y_1=2`$. In the selected law even
$`I(V';Z\mid X,Y)>0`$: at site one with $`Y_1=1`$, success forces
$`N_1=J`$, and both values occur. Thus the cost $b$ need not equal $a$.

### Quantitative comparisons at the computable outer bound

For the primitive model keep $`K_d=C_Z+c`$ and for the ordinary model
put $`K_d=\max_{P_{XT}} I(X,T;Z)`$. In either case write
$`G=K_d-R_{\rm pd}`$ and $`g_{\ast}=K_d-U_{\ast}`$. Thus
$`0\le g_{\ast}\le K_d-C_{\rm sub}\le K_d-C\le G`$.
The following deductions use the same trial throughout. At a zero-cost
optimizer in (17) write $`V_0=V'`$ and put

```math
\tau=I(V_0;Y\mid X,T),\qquad \zeta=I(V_0;Z\mid X,T),\qquad
w=\tau-\zeta=I(V_0;Y\mid X,T,Z).
```

Keep $`(X,T,V_0)`$, regenerate $`(\widetilde Y,\widetilde Z)`$ from the
original row independently of $`V_0`$ given $`(X,T)`$, and denote the
two legal PDF entries by $`A_0,B_0`$ (information sum first). Since
$`V_0-(X,T,Y)-Z`$, $`A=I(V_0;Y\mid T)+I(X;Z\mid V_0,T)-\tau`$.
In particular $`B=B_0-w`$, $`w\le g_{\ast}`$, and exactly

```math
A-A_0= I(V_0;Y\mid T)-I(V_0;\widetilde Y\mid T)
      +I(V_0;\widetilde Z\mid T)-I(V_0;Z\mid T)-w.                          \tag{17a}
```

**All rows connected.** Suppose at each fixed $`(x,t)`$ there is a
uniform $`0<\rho\le1`$ with $`I(V;Z)\le(1-\rho)I(V;Y)`$ for every
$V-Y-Z$ using that row. Then $`\zeta\le(1-\rho)\tau`$.
Conditional on $T$, apply (5) to each difference in (17a).
The two divergences averaged over $T$ are at most $`\tau,\zeta`$
by projecting out $X$. Jensen and $`w\ge\rho\tau`$ now give

```math
G\le g_*+(L_{|\mathcal Y|}+\sqrt{1-\rho}\,L_{|\mathcal Z|})
                   \sqrt{g_*/\rho}.                                      \tag{17b}
```

Indeed the loss between the two minima is at most
$`L_{|\mathcal Y|}\sqrt\tau+L_{|\mathcal Z|}\sqrt\zeta`$.
This is a guarantee relative to the **maximum destination term**,
not to an arbitrary smaller optimized cut.

Here is a fully explicit sufficient coefficient using classical
strong data processing [SDPI]. In a connected row discard isolates,
write $`p=P_Y`$, $`m=|\operatorname{supp}p|`$, and take any $`\gamma>0`$
such that
$`\mathbb E\operatorname{Var}(f(Y)\mid Z)\ge\gamma\operatorname{Var}(f(Y))`$
for all real $f$. If $m>1$ and $e$ is the least positive edge mass,
one can take $`\gamma=e^2/(m-1)`$. Indeed each pair of $Y$-vertices
sharing a neighbor contributes at least $e^2$ times its squared
difference in the conditional variance expansion. Join the extrema of
$f$ by at most $m-1$ such steps and use Cauchy-Schwarz.

For any posterior $`\pi=P_{Y\mid V=v}`$ put $`f=\pi/p`$,
$`p_{\ast}=\min_y p(y)`$. The divergence lost upon passing $`\pi,p`$ through
$`P_{Z\mid Y}`$ is the mean conditional Jensen gap of $`x\log x`$ at $f$
given $Z$: the output likelihood ratio is $`\mathbb E[f\mid Z]`$.
Since $`f\le1/p_{\ast}`$, the gap is at least
$`p_{\ast}\mathbb E\operatorname{Var}(f\mid Z)/(2\ln2)`$ by the second
derivative bound, with zeros by continuity. Also
$`D_{\rm KL}(\pi\Vert p)\le\operatorname{Var}(f)/\ln2`$ by $`\ln x\le x-1`$.
Average over $v$ to get $`\rho=p_{\ast}\gamma/2`$; take $`\rho=1`$ on a
singleton and minimize over rows. Thus (17b) holds when **all** rows
are connected, even without a common component. No equality of KL
and squared-correlation contraction coefficients is being used.
For the preceding three-symbol example one can take $`\gamma=2/5`$:
for binary $N$,

```math
\operatorname{Var}(\mathbb E[f\mid N])=
\frac{\operatorname{Cov}(f,N)^2}{\operatorname{Var}(N)},\qquad
\frac{\operatorname{Var}(\mathbb E[N\mid Y])}{\operatorname{Var}(N)}
=\frac{9/64}{15/64}=\frac35 .
```

Apply Cauchy-Schwarz to $`\operatorname{Cov}(f,\mathbb E[N\mid Y])`$
to obtain $`\gamma`$, hence $`\rho=1/20`$.

An alternative row coefficient, **linear** in the smallest positive
edge mass $e$, is $`\rho=e/(4mL)`$, where $`L=m+|\operatorname{supp}P_Z|-1`$
in that row. Let $`u_y,v_z,w_0`$ denote the laws of $V$ given $y$,
given $z$, and unconditionally. Write
$`w_1=I(V;Y\mid Z)=\sum_{y,z}P(y,z)D_{\rm KL}(u_y\Vert v_z)`$.
By the square-root distance estimate in (5) and Cauchy-Schwarz on
a simple path of at most $L$ edges,
$`\|\sqrt{u_y}-\sqrt{u_{y'}}\|_2^2\le L(\ln2)w_1/e`$.
Convexity in the second law gives the same bound with $`w_0`$ in
place of $`u_{y'}`$. Since $`w_0\ge p(y)u_y`$,

```math
(\ln2)D_{\rm KL}(u_y\Vert w_0)
\le\sum_{v:w_0(v)>0}\frac{(u_y(v)-w_0(v))^2}{w_0(v)}
\le(1+p(y)^{-1/2})^2\|\sqrt{u_y}-\sqrt{w_0}\|_2^2 .
```

Multiply by $`p(y)`$ and sum to obtain $`\rho I(V;Y)\le w_1`$.
Use the larger valid coefficient per row before taking the minimum.

**Product rows.** Here $`\zeta=0`$, $`w=\tau`$, and the joint law with
$Z$ is unchanged. Both choices in (15a), including (14) with a
single component, satisfy the stronger

```math
G\le g_*/t+\psi(t).                                                        \tag{17c}
```

For ordinary rows the envelope takes the maximum over $`(x,t_0)`$,
where $`t_0`$ denotes a relay input, not the smoothing parameter.
To see why (11) applies beyond deterministic cells, condition on
$`T=t_0`$, set $`f_v(y)=Q(V_0=v\mid Y=y,T=t_0)`$ (complete null outputs
by any probability vector), and use the normalized row-independent
operator $K$ from Section 4. For given supported $`(v,x,t_0)`$ let
$`\nu=P_{Y\mid x,t_0}`$ and $`\pi=Q_{Y\mid v,x,t_0}`$. Tensorization and
the log-sum inequality give, in bits,

```math
\mathbb E_\nu\log K f_v
\ \ge\ t^{-1}\log\mathbb E_\nu f_v^t-\psi(t)
\ \ge\ \mathbb E_\pi\log f_v-D_{\rm KL}(\pi\Vert\nu)/t-\psi(t).
```

Indeed the second step subtracts divergence from the law proportional
to $`\nu f_v^t`$. Since $`\sum_v K f_v=1`$, cross entropy and averaging
give $`H(V_0\mid\widetilde Y,T)\le H(V_0\mid Y,T)+\tau/t+\psi(t)`$.
In (17a) this costs at most $`(1/t-1)\tau+\psi(t)`$ and $`B_0\ge B`$.
Now $`\tau\le g_{\ast}`$ proves (17c). These losses need not be small away
from saturation.

### A Renyi comparison and a certified gap example

For the primitive **product** case put

```math
\Psi(\lambda)=\max_{q\in\operatorname{conv}\{P_Y(\cdot\mid x)\}}
  [H(q)-H_{\lambda/(\lambda-1)}(q)],\qquad
H_\beta(q)=\frac{\log\sum_y q(y)^\beta}{1-\beta}.
```

For every $`\lambda>1`$,

```math
G\le\lambda g_*+\Psi(\lambda),\qquad 0\le g_*\le g.                         \tag{18}
```

Use the same zero-cost optimizer and regeneration as in (17a).
Given $`V_0=v`$ let $`r_v,q_v`$ be the old and regenerated relay-output
laws. Projecting out $X$ gives $`\mathbb E_vD_{\rm KL}(r_v\Vert q_v)\le\tau`$.
For $`\beta=\lambda/(\lambda-1)`$, divergence from the probability
proportional to $`q^\beta`$ gives

```math
H(q)-H(r)-\lambda D_{\rm KL}(r\Vert q)\le H(q)-H_\beta(q).
```

Thus $A$ exceeds the regenerated PDF information sum by at most
$`\Psi(\lambda)+(\lambda-1)\tau`$. The other PDF term is at least $B$.
It follows that $`U_{\ast}-R_{\rm pd}\le\Psi(\lambda)+(\lambda-1)g_{\ast}`$,
which proves (18). This is a relaxation of the zero-cost converse,
not an improvement over optimizing that converse. No equality of the
two observation marginals was needed. If they coincide then
$`R_{\rm pd}=C_Z`$ by the chain rule and $G=c$.

For **binary relay output**, $`\Psi(\lambda)\le1/[3(\lambda-1)]`$.
Indeed for $`0<q\le1/2`$ write $`u=\tfrac12\ln((1-q)/q)`$ and
$`\phi(t)=\ln(q^t+(1-q)^t)`$. For $`t\ge1`$,
$`\phi''(t)=u^2/\cosh^2(tu)\le u^2/\cosh^2u<4/9`$ since

```math
24+12u^2+u^4-36u=(u^2-3/2)^2+15(u-6/5)^2+3/20>0
```

and $`24\cosh u\ge24+12u^2+u^4`$. Integrating twice at $1$,
using $`\phi(1)=0,\phi'(1)=-(\ln2)h_2(q)`$ and $`\ln2>2/3`$, proves the
bound, including endpoints by continuity. Infimizing the resulting
$`g_{\ast}+(\lambda-1)g_{\ast}+1/[3(\lambda-1)]`$ gives

```math
G\le g_*+2\sqrt{g_*/3},\qquad
g_*\ge \frac{3G^2}{(1+\sqrt{1+3G})^2}\ge\frac{3G^2}{4+6G}.
```

Use a limit when $`g_{\ast}=0`$ and $`\sqrt{1+3G}\le1+3G/2`$ for the last
step. This optimizes the certificate, not the true shortfall from
$`K_d`$ or from the possibly smaller cut.

**Independent BSC$`(1/4)`$ observations and $c=1/8$.** The following
strict comparisons use outward rational bounds, not rounded rates:

```math
0.18872<R_{\rm pd}=C_Z<0.18873<0.21312<C_p
\le C_{\rm sub}\le U_*<0.29524<0.31372<K_d=K .
```

The pooled information at fair input exceeds $`K_d`$ since
$`h_2(3/8)-h_2(1/4)>1/8`$. For the lower bound use the classical
compress-forward (CF) inner bound [Relay, CF] with fair input and
$`V_1=Y\oplus{\rm Ber}(q)`$ independently, $q=14431/50000$.
Writing $w=3/8+q/4$ gives
$`I(V_1;Y\mid Z)=h_2(w)-h_2(q)<1/8`$ and
$`I(X;Z,V_1)=C_Z+h_2(w)-h_2(1/4+q/2)>0.21312`$.
This is an achievable witness, not the optimized CF value. In the
primitive CF theorem a relay description book of rate just above
$`I(V_1;Y)`$ covers the relay word; binning it at rate above
$`I(V_1;Y)-I(V_1;Z)`$ allows recovery with $Z^n$, after which the
ordinary joint test packs rates below $`I(X;Z,V_1)`$.

For the upper bound use (18) at $`\lambda=4`$. Maximize the entropy
difference on $`q\in[1/4,3/4]`$. On $[1/4,1/2]$ set
$`v=((1-q)/q)^{1/3}`$. The derivative times $`\ln2`$ is
$`3\ln v-4(v-1)(1+v^3)/(1+v^4)\le0`$: use $`\ln v\le v-1`$ and
$`1+4v^3-3v^4\ge13-9\sqrt[3]3>0`$ by monotonicity on this interval.
By symmetry $`\Psi(4)=h_2(1/4)-8+3\log(1+3\sqrt[3]3)`$.
Hence $`U_{\ast}\le C_Z+(\Psi(4)+3/8)/4`$. This last number is an upper
bound, not an attainable rate or the exact value of $`U_{\ast}`$. For the
earlier BSC specialization of the outer program see [EGN, Theorem 6].

## 8. Evidence and scope

The universal arguments are analytic. A separate Lean 4 development
contains `NetworkCoding.diamond_saturation_real_links` for **two**
relays, a rational broadcast table, **product physical hop** and real
nonnegative budgets. `diamond_saturation_any_coupling` and
`diamond_saturation_uniform_coupling` vary the **broadcast** coupling
only. `NetworkCoding.Diamond.broadcast_of_near_cut_code` gives
same-length extraction for sufficiently long, reliable near-cut codes
(not arbitrary subexponential success); `NetworkCoding.Diamond.near_broadcast` gives
a different stability modulus on rational budgets: for $a>0$ a deficit
at most $`\min(a,a^4/[1024(q_1+q_2+1)^2])`$ permits both private
rates $`[c_i-12a/\ln2]_+`$. This is not a formalization of the sharp-order
example, (8)'s constants, arbitrary physical coupling, the many-arm
moduli or the PDF comparisons. Finite computer checks of example
channels, inequalities and integer certificates do not prove
all-blocklength coding theorems.

## References and prior-work boundaries

* **[Coding]** C. E. Shannon, "A Mathematical Theory of Communication,"
  *Bell System Technical Journal* 27 (1948), 379-423, 623-656;
  I. Csiszar and J. Korner, *Information Theory: Coding Theorems for
  Discrete Memoryless Systems*, 2nd ed., Cambridge, 2011;
  A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge,
  2011. Coding, Fano, time sharing, entropy identities and packing.
  **[CK]** I. Csiszar and J. Korner, [Broadcast Channels with
  Confidential Messages](https://doi.org/10.1109/TIT.1978.1055892),
  *IEEE Trans. Inf. Theory* 24 (1978), 339-348 (sum identity).
* **[DK]** S. Arimoto, [On the Converse to the Coding Theorem for
  Discrete Memoryless Channels](https://doi.org/10.1109/TIT.1973.1055007),
  *IEEE Trans. Inf. Theory* 19 (1973), 357-359; G. Dueck and
  J. Korner, [Reliability Function of a Discrete
  Memoryless Channel at Rates above Capacity](https://doi.org/10.1109/TIT.1979.1056003),
  *IEEE Trans. Inf. Theory* 25 (1979), 82-85. The fixed-channel
  correct-decoding exponent is classical; (2a) regularizes over readers.
  **[Minimax]** M. Sion, [On General Minimax Theorems](https://doi.org/10.2140/pjm.1958.8.171),
  *Pacific J. Math.* 8 (1958), 171-176.
* **[BC]** T. M. Cover, [Broadcast Channels](https://doi.org/10.1109/TIT.1972.1054727),
  *IEEE Trans. Inf. Theory* 18 (1972), 2-14; H. Sato,
  [An Outer Bound to the Capacity Region of Broadcast Channels](https://doi.org/10.1109/TIT.1978.1055883),
  *ibid.* 24 (1978), 374-377. Marginal recoupling is for broadcast.
* **[Bin]** K. Marton, [A Coding Theorem for the Discrete Memoryless
  Broadcast Channel](https://doi.org/10.1109/TIT.1979.1056046),
  *IEEE Trans. Inf. Theory* 25 (1979), 306-311; A. A. Gohari and
  V. Anantharam, [Evaluation of Marton's Inner Bound for the General
  Broadcast Channel](https://arxiv.org/abs/0904.4541v3), (1)-(4);
  A. A. Gohari, A. El Gamal and V. Anantharam,
  [On Marton's Inner Bound for the General Broadcast Channel](https://arxiv.org/abs/1006.5166v2),
  (1)-(5); M. H. Yassaee, M. R. Aref and A. Gohari,
  [Achievability Proof via Output Statistics of Random Binning](https://arxiv.org/abs/1203.0730v3),
  *IEEE Trans. Inf. Theory* 60 (2014), 6760-6786, arXiv v3 Theorem 1.
  The private binning argument uses also D. Slepian and J. K. Wolf,
  "Noiseless Coding of Correlated Information Sources," *IEEE Trans.
  Inf. Theory* 19 (1973), 471-480.
* **[KK]** O. Kosut and J. Kliewer, [Strong Converses Are Just Edge
  Removal Properties](https://arxiv.org/html/1706.08172v4#S7.SS3),
  *IEEE Trans. Inf. Theory* 65 (2019), 3315-3339,
  [journal DOI](https://doi.org/10.1109/TIT.2018.2889687);
  arXiv v4 Theorem 10 and VII-C.
  The application is to general discrete broadcast channels; not a
  general strong converse at interior diamond capacity. For an earlier
  explicit exponent bound on a restricted class see Y. Oohama,
  [Strong Converse Exponent for Degraded Broadcast Channels at Rates
  outside the Capacity Region](https://arxiv.org/abs/1504.05941v1).
* **[Leak]** R. Sibson, [Information Radius](https://doi.org/10.1007/BF00537520),
  *Z. Wahrscheinlichkeitstheorie verw. Geb.* 14 (1969), 149-160;
  Yu. M. Shtar'kov, [Universal Sequential Coding of Single Messages](https://www.mathnet.ru/eng/ppi811),
  *Probl. Peredachi Inf.* 23(3) (1987), 3-17;
  I. Issa, A. B. Wagner and S. Kamath, [An Operational Approach
  to Information Leakage](https://arxiv.org/abs/1807.07878v1), Theorem 1.
* **[Zero]** C. E. Shannon, [The Zero Error Capacity of a Noisy
  Channel](https://doi.org/10.1109/TIT.1956.1056798), *IRE Trans.
  Inf. Theory* 2 (1956), 8-19; H. S. Witsenhausen, [The Zero-Error
  Side Information Problem and Chromatic Numbers](https://doi.org/10.1109/TIT.1976.1055607),
  *IEEE Trans. Inf. Theory* 22 (1976), 592-593; Y. Chen and N. Devroye,
  [Zero-Error Relaying for Primitive Relay Channels](https://doi.org/10.1109/TIT.2017.2760620),
  *ibid.* 63 (2017), 7708-7715; M. Asadi, K. Palacio-Baus and N. Devroye,
  [A Relaying Graph and Special Strong Product for Zero-Error Problems
  in Primitive Relay Channels](https://doi.org/10.1109/ISIT.2018.8437657),
  ISIT 2018, 281-285. The two relay references concern a single relay
  and a direct observation, not the separate-support conversion above.
* **[Blow]** R. Ahlswede, P. Gacs and J. Korner, [Bounds on Conditional
  Probabilities with Applications in Multi-User Communication](https://doi.org/10.1007/BF00535682)
  (1976); K. Marton, [A Simple Proof of the Blowing-Up Lemma](https://doi.org/10.1109/TIT.1986.1057176),
  *IEEE Trans. Inf. Theory* 32 (1986), 445-446. These are method
  precedents, not the general broadcast attribution.
* **[Smooth]** E. Mossel, K. Oleszkiewicz and A. Sen,
  [On Reverse Hypercontractivity](https://arxiv.org/abs/1108.1210);
  J. Liu, R. van Handel and S. Verdu, [Second-Order Converses via Reverse
  Hypercontractivity](https://arxiv.org/abs/1812.10129v2), Theorems 2.3
  and 3.2. Their named discrete broadcast application is degraded.
  **[LO]** J. Liu and A. Ozgur, [Capacity Upper Bounds for
  the Relay Channel via Reverse Hypercontractivity](https://arxiv.org/abs/1811.11303v1),
  *IEEE Trans. Inf. Theory* 66 (2020), 5448-5455,
  [journal DOI](https://doi.org/10.1109/TIT.2020.3008599);
  arXiv v1 Lemma 8, (44)-(45), (82)-(90), and Corollary 9 for an
  identical-marginal product relay converse. With our refresh probability
  $`t=1-e^{-s}`$ their (84) already bounds the mass by $`(1+tA)^n`$;
  (85) relaxes this to $e^{nAs}$. The row envelope and actual-index
  square-root phenomenon predate the transfer to designated cells.
* **[RW]** D. Reeb and M. M. Wolf, [Tight Bound on Relative Entropy by
  Entropy Difference](https://doi.org/10.1109/TIT.2014.2387822),
  *IEEE Trans. Inf. Theory* 61 (2015), 1458-1473. Background for (5)
  and the binary variance estimate; no sharp constant is claimed here.
* **[SDPI]** R. Ahlswede and P. Gacs, [Spreading of Sets in Product
  Spaces and Hypercontraction of the Markov Operator](https://doi.org/10.1214/aop/1176995937),
  *Ann. Probab.* 4 (1976), 925-939; V. Anantharam, A. Gohari, S. Kamath
  and C. Nair, [On Maximal Correlation, Hypercontractivity, and the Data
  Processing Inequality Studied by Erkip and Cover](https://arxiv.org/abs/1304.6133);
  M. Raginsky, [Strong Data Processing Inequalities and $`\Phi`$-Sobolev
  Inequalities for Discrete Channels](https://arxiv.org/abs/1411.3575);
  Y. Polyanskiy and Y. Wu, [Strong Data-Processing Inequalities for
  Channels and Bayesian Networks](https://arxiv.org/abs/1508.06025v4).
  Contraction, minorization and tensorization are classical tools.
* **[Det]** K. Marton, "The Capacity Region of Deterministic Broadcast
  Channels," *Trans. Int. Symp. Inform. Theory* (1977), 243-248;
  M. S. Pinsker, [Capacity of Noiseless Broadcast Channel](https://www.mathnet.ru/eng/ppi1530),
  *Probl. Peredachi Inf.* 14(2) (1978), 28-34; T. S. Han,
  [The Capacity Region for the Deterministic Broadcast Channel with a
  Common Message](https://doi.org/10.1109/TIT.1981.1056303),
  *IEEE Trans. Inf. Theory* 27 (1981), 122-125; M. R. Aref,
  [Information Flow in Relay Networks](https://searchworks.stanford.edu/view/1011657),
  Stanford dissertation (1980 imprint);
  N. Ratnakar and G. Kramer, [The Multicast Capacity of Deterministic
  Relay Networks with No Interference](https://doi.org/10.1109/TIT.2006.874431),
  *IEEE Trans. Inf. Theory* 52 (2006), 2425-2432. For two deterministic
  arms see also Y. Qiu, W. Chen and H. V. Poor, [The Deterministic
  Broadcast Channel Revisited: A Bipartite Graph Approach](https://arxiv.org/abs/2609.23322).
  **[GP]** S. I. Gel'fand and M. S. Pinsker, [Capacity of a Broadcast
  Channel with One Deterministic Component](https://www.mathnet.ru/eng/ppi1427),
  *Problems of Information Transmission* 16(1) (1980), 17-25.
* **[Diamond]** B. E. Schein and R. G. Gallager, [The Gaussian Parallel
  Relay Network](https://doi.org/10.1109/ISIT.2000.866312), ISIT 2000;
  B. E. Schein, [Distributed Coordination in Network Information Theory](https://dspace.mit.edu/entities/publication/8dcc383b-e954-44a4-bab2-cdaf3f0b5f7d),
  MIT PhD thesis, 2001; A. Sanderovich, S. Shamai, Y. Steinberg and
  G. Kramer, [Communication via Decentralized Processing](https://doi.org/10.1109/TIT.2008.924659),
  *IEEE Trans. Inf. Theory* 54 (2008), 3008-3023; W. Kang and
  S. Ulukus, [Capacity of a Class of Diamond Channels](https://arxiv.org/abs/0808.0948v1),
  *ibid.* 57 (2011), 4955-4960, arXiv v1 Theorem 1 (one noiseless
  observation, (9)-(13)); X. Wu, A. Ozgur, M. Peleg and S. Shamai
  (Shitz), [New Upper Bounds on the Capacity of Primitive Diamond Relay
  Channels](https://doi.org/10.1109/ITW44776.2019.8989311), ITW 2019, 1-5;
  D. Gunduz, Yanxiao Liu and Yi Liu, [An Improved Upper Bound on the
  Capacity of the Primitive Diamond Relay Channel](https://arxiv.org/abs/2610.12034v1),
  Sections I-II (product model, outer bounds and coding benchmarks).
  On partial separation see R. Tandon and S. Ulukus, [Diamond Channel
  with Partially Separated Relays](https://doi.org/10.1109/ISIT.2010.5513569),
  ISIT 2010, 644-648. For split-and-forward with a different, Gaussian
  multiple-access second hop see B. Chern and A. Ozgur, [Achieving
  the Capacity of the N-Relay Gaussian Diamond Network Within log N
  Bits](https://arxiv.org/abs/1207.5660v2) and J. Li and Y.-H. Kim,
  [Partial Decode-Forward Relaying for the Gaussian Two-Hop Relay
  Network](https://arxiv.org/abs/1508.00443v1).
  For a different many-relay block-Markov achievable scheme see Y. Tang
  and M. Vu, [A Partial Decode-Forward Scheme for a Network with N
  Relays](https://arxiv.org/abs/1303.6919).
  **[Selection]** C. Nazaroglu, A. Ozgur and C. Fragouli, [Wireless
  Network Simplification: the Gaussian N-Relay Diamond Network](https://arxiv.org/abs/1103.2046v2);
  S. Jain, S. Mohajer and M. Cardone, [Best Relay Selection in Gaussian
  Half-Duplex Diamond Networks](https://arxiv.org/abs/2001.02851v1).
  These results concern Gaussian second hops, not independent pipes.
* **[Relay]** E. C. van der Meulen, "Three-Terminal Communication
  Channels," *Advances in Applied Probability* 3 (1971), 120-154;
  T. M. Cover and A. El Gamal, [Capacity Theorems for the Relay
  Channel](https://doi.org/10.1109/TIT.1979.1056084), *IEEE Trans.
  Inf. Theory* 25 (1979), 572-584; T. M. Cover, "The Capacity of
  the Relay Channel," in *Open Problems in Communication and
  Computation*, Springer, 1987, 72-73; Y.-H. Kim, [Coding Techniques
  for Primitive Relay Channels](https://web.eng.ucsd.edu/~yhk/pdfs/allerton2007.pdf),
  Allerton 2007, 129-135, (5) for PDF and Proposition 3 for CF;
  A. El Gamal, A. Gohari and C. Nair, [Achievable
  Rates for the Relay Channel with Orthogonal Receiver Components](https://doi.org/10.1109/TIT.2026.3693057),
  *IEEE Trans. Inf. Theory* 72 (2026), 4508-4521.
  **[EGA]** A. El Gamal and M. R. Aref, [The Capacity of the
  Semideterministic Relay Channel](https://doi.org/10.1109/TIT.1982.1056502),
  *ibid.* 28 (1982), 536.
  **[CF]** S. H. Lim, Y.-H. Kim, A. El Gamal and S.-Y. Chung,
  [Noisy Network Coding](https://arxiv.org/abs/1002.3188v2),
  *IEEE Trans. Inf. Theory* 57 (2011), 3132-3152.
* **[EGN]** A. El Gamal, A. Gohari and C. Nair, [A Strengthened Cutset
  Upper Bound on the Capacity of the Relay Channel and Applications](https://arxiv.org/abs/2101.11139v3),
  *IEEE Trans. Inf. Theory* 68 (2022), 5013-5043,
  [journal DOI](https://doi.org/10.1109/TIT.2022.3163647);
  arXiv v3 Theorems 1, 6-7, Remarks 2, 4-6, Proposition 1, Remark 10.
  **[GN]** A. Gohari and C. Nair, [Outer Bounds for Multiuser Settings:
  The Auxiliary Receiver Approach](https://doi.org/10.1109/TIT.2021.3128136),
  *ibid.* 68 (2022), 701-736. See Corollary 1 and Remark 6 (manuscript
  numbering) on comparing the auxiliary-receiver bound with PDF. The ordinary
  connected-support implication follows from the zero-cost outer
  inequalities and the double Markov argument. The positive-cost
  list bound (17) treats success below one as well.
* **[Change]** W. Gu and M. Effros, [A Strong Converse for a Collection
  of Network Source Coding Problems](https://doi.org/10.1109/ISIT.2009.5205934),
  ISIT 2009, 2316-2320; H. Tyagi and S. Watanabe, [Strong Converse Using Change
  of Measure Arguments](https://arxiv.org/abs/1805.04625),
  *IEEE Trans. Inf. Theory* 66 (2020), 689-703.
  **[Common]** P. Gacs and J. Korner, "Common Information Is Far Less
  Than Mutual Information," *Problems of Control and Information Theory*
  2 (1973), 149-162. These supply methodological context.
* **Related primitive-relay boundaries.** Z. Zhang, [Partial Converse
  for a Relay Channel](https://doi.org/10.1109/18.21243), *IEEE Trans.
  Inf. Theory* 34 (1988), 1106-1110 (predecessor of [EGN, Remark 10]);
  Y.-H. Kim, [Capacity of a Class of Deterministic Relay Channels](https://doi.org/10.1109/TIT.2007.915921),
  *ibid.* 54 (2008), 1328-1329; R. Tandon and S. Ulukus, [A New Upper
  Bound on the Capacity of a Class of Primitive Relay Channels](https://doi.org/10.1109/ALLERTON.2008.4797748),
  Allerton 2008, 1562-1569;
  M. Aleksic, P. Razaghi and W. Yu, "Capacity of a Class of Modulo-Sum
  Relay Channels," *IEEE Trans. Inf. Theory* 55 (2009), 921-930; F. Xue, "A New Upper
  Bound on the Capacity of a Primitive Relay Channel Based on Channel
  Simulation," *ibid.* 60 (2014), 4786-4798; X. Wu, A. Ozgur and
  L.-L. Xie, "Improving on the Cut-Set Bound via Geometric Analysis of
  Typical Sets," *ibid.* 63 (2017), 2254-2277. See also X. Wu and
  A. Ozgur, [Improving on the Cut-Set Bound for General Primitive Relay
  Channels](https://doi.org/10.1109/ISIT.2016.7541584), ISIT 2016, 1675-1679;
  L. P. Barnes, X. Wu and A. Ozgur, [A Solution to Cover's Problem for
  the Binary Symmetric Relay Channel: Geometry of Sets on the Hamming
  Sphere](https://doi.org/10.1109/ALLERTON.2017.8262827), Allerton 2017,
  844-851; X. Wu, L. P. Barnes
  and A. Ozgur, "'The Capacity of the Relay Channel': Solution to
  Cover's Problem in the Gaussian Case," *IEEE Trans. Inf. Theory*
  65 (2019), 255-275; J. Liu, [Minoration via Mixed Volumes and Cover's
  Problem for General Channels](https://doi.org/10.1007/s00440-022-01111-6),
  *Probab. Theory Relat. Fields* 183 (2022), 315-357. The critical
  pipe rate for preserving the **pooled** capacity (including Liu's
  identical finite product marginals) is not the destination-cut
  problem considered here.
