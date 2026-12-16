# Multi-User Information Theory Is Uncomputable

**Abstract.** Given a rational transition table and a finite code, one
can compute the error exactly. Can one compute how far the code's rate
is from capacity? For a single memoryless link the answer is yes. For
several classical networks the answer is no: for every fixed finite
$E>0$, no algorithm estimates capacity within $E$ bits per use on
every finite table. A transfer theorem distinguishes a gap, a strict
comparison, enumerable exclusions and saturation of a rate constraint.
Three different proofs emerge. First, the saturation points of a
single-message two-relay network encode the private-message broadcast
region, transferring the numerical impossibility for broadcast.
Second, near-optimal operation can force a matching between four-way
readings of binary tables. This rules out numerical algorithms for
deterministic two-user interference, even one-sided, a strictly causal
relay, and broadcast with full output feedback. The same matching
argument applies to three-encoder distributed compression, even at
distortion $1/2$ with a strictly positive law and a binary joint loss.
A prediction test also gives deterministic two-way and multiple-access
examples in which just one sender can adapt. For multiple access this
changes the average-error sum from computable without feedback to
uncomputable with the common output fed back to one sender. Third,
noiseless unicast coding can detect membership in the closure of an
entropy cone. Here the affirmative endpoint is not even semidecidable,
yet the reduction does not preclude numerical approximation. The
distinction is which side of the boundary admits finite certificates.

## 1. What the title means

### 1.1. The computational boundary in one table

All alphabets are finite. Tables of probabilities are rational and given
explicitly. We use $\log$ for base two and $\ln$ for the natural logarithm.
Channel rates are in bits per use.
The number of terminals is fixed in each noisy-channel impossibility below.
The numbers of messages and vertices in the noiseless graph reductions
can grow. No computational restriction is placed on a code.

In the table **Computable** means to any requested precision.
**Uncomputable** means no uniform approximation even at a fixed finite positive
additive tolerance, however large. **Undecidable** refers only to
the stated exact decision, without a numerical impossibility conclusion.
**A** denotes vanishing joint average error, **M** vanishing maximal
error and **Z** zero error (or exact reproduction of the demanded
bits). A list gives separate theorems, not an equality of the
capacities. **D** denotes an expected average distortion constraint
with vanishing slack, at zero unless a different target is stated.

| Problem and hypotheses | Quantity or test | Criterion | Result | Section |
|:--|:--|:--|:--|:--|
| Memoryless point-to-point channel | Capacity | A | Computable | 1 |
| Multiple access, independent senders, no feedback | Sum capacity | A | Computable | 1 |
| Clean record and one masked stream, one of two states fixed for the block | Unweighted sum capacity | A | Computable | 5.6 |
| Multiple access with private generalized feedback, relay construction only | Unweighted sum capacity | A, M, Z | Computable | 6.5 |
| Independent memoryless sources, separate encoders, one decoder | Minimum sum at feasible rational targets, bounded rational joint losses | Expected loss | Computable | 7.7 |
| Two-receiver broadcast, private messages, no feedback | Sum capacity | A, M | Uncomputable | 4 |
| Cognitive interference with noncausal message knowledge; two-by-two X channel, zero rates allowed | Sum capacity | A, M | Uncomputable | 4 |
| Deterministic two-user interference | Sum; symmetric rate; any fixed strictly positive rational weighted sum | A, M, Z | Uncomputable | 5 |
| One-sided interference, deterministic | Unweighted sum capacity | A, M, Z | Uncomputable | 5.5 |
| One-sided interference, strictly positive dyadic product outputs | Unweighted sum capacity | A, M | Uncomputable | 5.5 |
| Deterministic three-user interference | Sum capacity | A, M, Z | Uncomputable | 5 |
| One strictly causal relay, joint dyadic output law | Single-message capacity | A, M, Z | Uncomputable | 6 |
| One strictly causal relay, strictly positive dyadic joint law | Single-message capacity | A, M | Uncomputable | 6 |
| Multiple access, only sender 2 observes the strictly past private relay output | Support $R_1+aR_2$, fixed rational $0\le a<1$ | A, M, Z | Uncomputable | 6.5 |
| Three separate encoders, one decoder, dyadic i.i.d. source, binary joint loss | Minimum sum at distortion zero | D | Uncomputable | 7 |
| Three helpers and a fully informed terminal, binary loss on the hidden source | Minimum helper sum at $R_4=0$; unrestricted minimum of $R_1+R_2+R_3+4R_4$ | D | Uncomputable | 7 |
| Individual binary losses, one decoder, even 262,147 encoders fixed (three trivial losses) | Minimum unweighted sum at distortion zero | D | Uncomputable | 7.4-7.5 |
| Three encoders, binary loss, positive dyadic joint law; also remote coding with positive dyadic hidden law and positive dyadic conditionally independent kernels | Minimum unweighted sum at distortion $1/2$ | D | Uncomputable | 7.6 |
| Two-receiver broadcast, dyadic joint law, full strictly causal output feedback | Private sum capacity | A, M, Z | Uncomputable | 8 |
| Deterministic two-way channel, one terminal nonadaptive, the other strictly causal | Sum capacity | A, M, Z | Uncomputable | 8.6 |
| Deterministic multiple access, full common output fed back strictly causally to **one** encoder only | Sum capacity | A, M, Z | Uncomputable | 8.6 |
| Two-relay diamond, separate block compression, no direct link, even a positive dyadic product hop and equal integer links | Single-message capacity | A, M | Uncomputable | 9 |
| Multiple descriptions, one common and one per directed arc, $a$ arcs | Is the minimum sum $k+a$, promised at least this much? | D, Z | Undecidable | 10.7 |
| Directed single-unicast index coding | Is $\beta=k$, promised $\beta\ge k$? | A, Z | Undecidable | 10 |
| Unit-edge multiple-unicast directed acyclic graph | Is $C=1$, promised $C\le1$? | A, Z | Undecidable | 10 |
| Two unicast sessions on a unit-edge directed acyclic graph | Is $C_2=v$, promised $C_2\le v$? | A, Z | Undecidable | 10 |

The positive integers $k,v$ are part of the inputs. In the last three
rows no procedure halts exactly on the affirmative instances, even
if its behavior outside the promise is unrestricted. The two network
rows trade a fixed threshold for a fixed number of sessions. Neither
is the noisy two-hop diamond above them. For that diamond even a
procedure halting exactly when capacity falls **short** of the link
sum is impossible. The reversal of the strict side matters.

The table classifies the stated problems, not every network topology.
In particular, feedback to **one** multiple-access encoder does not
settle feedback to both. Nor does the two-way row allow both terminals
to adapt. The no-feedback maximal-error multiple-access problem and
numerical approximation in the last three rows remain unresolved here.

The boundary is not determined by the number of users. The average-error
multiple-access and broadcast channels both have two independent
messages. Moving the separation from the encoders to the decoders
changes what can be computed. And a single message already suffices in
both relay models. The relevant question is which observations can be
used together when choosing an input or making a decision.

The first two rows help locate the obstruction. For one link the answer
is $\max_{p(x)} I(X;Y)$. For two independent senders and one decoder the
average-error sum is $\max_{p(x_1)p(x_2)} I(X_1,X_2;Y)$. Time sharing cannot
increase this linear objective on the rate region. These classical coding
theorems give numerical algorithms, not just identities: use rational
meshes of the indicated simplices. At total variation distance $t\le 1/2$,
entropy on $d$ symbols changes by at most $h_2(t)+t\log d$, by coupling
and describing a disagreement. Here $h_2$ is binary entropy. This
gives an effective stopping rule even at zero probabilities.

### 1.2. Which limit, and which uniformity?

Channel messages are independent and uniform. An error means **at least
one required decision is wrong**. Codes are deterministic and unassisted.
Average error averages over messages and noise. Maximal error takes the
worst message tuple, still averaging over the noise. Zero error means
correctness for every message tuple and every supported trajectory.
There is no feedback to a source unless explicitly specified. Relay
nodes have only the observations specified in their own model.

Write $M_i$ for a message with $K_i$ possible values. For a channel, a
nonnegative rate vector $R$ is achievable if, for every
$\delta>0$, at all sufficiently large $n$ there is one code with
$\log K_i/n\ge R_i-\delta$ for all $i$ and error at most $\delta$.
The sum capacity is the supremum of the **sum at a common point**, not
the sum of the separate maxima. A zero-error sum is the supremum of the
sums of finite zero-error codes; repetition and padding suffice. For a
deterministic channel a deterministic code's maximal error is either
zero or one. The source and noiseless graph problems use the distinct
normalizations in Sections 7 and 10.

We repeatedly use the following decoding inequality. Describe the
error indicator and, only on error, the actual message. For a decoder
of $M_i$ from $Y$ with error at most $p$ this gives
$H(M_i\mid Y)\le1+p\log K_i$, so
$(1-p)\log K_i\le I(M_i;Y)+1$. This form requires no preliminary
bound on the rate of a bad code.

For a scalar value $F$ on a family $\mathcal X$, the numerical
impossibilities say precisely

$$
\forall E\in(0,\infty)\quad
\neg\exists\text{ program }A_E\quad
\forall x\in\mathcal X:\quad
\bigl(A_E(x)\downarrow\in\mathbb Q\ \land\ |A_E(x)-F(x)|\le E\bigr).
\tag{1}
$$

The program may depend on the tolerance. The input sizes, in particular
the alphabet sizes, need not be bounded. A precision algorithm instead
takes $(x,k)$ and guarantees error $2^{-k}$. Failure of the latter need
not imply (1) without an additional argument. Neither assertion supplies
one specified $x_*$ for which $F(x_*)$ is a noncomputable real. Nor is
(1) a statement about relative error or about normalizing the rate to
lie in $[0,1]$. On that interval the constant $1/2$ already meets an
additive tolerance of $1/2$.

**Reading guide.** The [transfer principle](#2-the-master-meta-theorem-how-an-obstruction-transfers)
uses [three different hardness inputs](#3-three-inputs-with-different-logical-content).
Ordinary [broadcast](#4-broadcast-what-a-joint-encoder-can-do) implies
the [two-relay theorem](#9-two-relays-a-different-proof-by-saturation).
The proofs for [interference](#5-interference-extracting-a-common-wiring-from-independent-encoders),
[one relay](#6-one-strictly-causal-relay-when-the-tables-are-noise),
[distributed compression](#7-distributed-compression-the-matching-can-depend-on-the-data)
and [adaptive communication](#8-feedback-and-one-sided-adaptation)
use the finite-action gap directly. Only the [exact endpoints](#10-noiseless-coding-undecidability-at-the-boundary)
need the matroid theorem. The [verification map](#11-lean-4-statement-dependency-and-verification-map)
separates the audited Lean 4 statements from the mathematical proofs;
the [open problems](#12-open-problems-and-the-scope-of-the-conclusion)
include binary broadcast and the classical zero-error graph problem.

## 2. The master meta-theorem: how an obstruction transfers

The useful part of a numerical answer is sometimes just a certificate that
a rate is **too high**. This observation gives a common proof for problems
whose achievable codes look quite different.

**Theorem 1 (the transfer principle).** Let $F$ be a finite real
value on effectively described instances. A *menu* is a computably
printed nonempty finite list $(x_i,B_i)$ of valid instances and
uniformly computable real benchmarks. Any of the following conditions
rules out a uniform precision algorithm.

**Separation.** An effective reduction from a decision problem gives
a menu with one of the following pairs of alternatives. In the first
row each $\epsilon_i>0$ is a printed rational.

$$
\begin{array}{c|cc}
&\text{YES}&\text{NO}\\ \hline
\text{gap}&\exists i:\ F(x_i)\ge B_i&\forall i:\ F(x_i)\le B_i-\epsilon_i\\
\text{strict cut}&\exists i:\ F(x_i)>B_i&\forall i:\ F(x_i)<B_i .
\end{array}
\tag{2}
$$

The decision problem must forbid even a partial algorithm halting
and correct throughout the promise. For a total undecidable dichotomy
this is automatic. For the gap row only, it suffices that no **total**
separator exists if the reduction prints valid menus and gaps on the
whole ambient domain, including off the promise.

**Enumerated exclusion.** Given a program $e$ and an integer $j\ge0$,
one can print a menu. If $e$ halts, every menu has some $F(x_i)\ge B_i$.
If it does not halt, some menu has all $F(x_i)<B_i$. More generally
the side admitting a strict exclusion must not be computably enumerable.

**Saturation.** For a family of nonempty closed downward-closed
regions $\mathcal R(w)\subset[0,L(w)]^2$ with computable integer
bounds $L(w)$, the maximum sum $S(w)$ has uniformly enumerable
convergent lower bounds but no uniform precision algorithm. For each
nonnegative rational pair $c$, one can construct $x(w,c)$ with

$$
F(x(w,c))\le c_1+c_2,\qquad
F(x(w,c))=c_1+c_2\ \Longleftrightarrow\ c\in\mathcal R(w).
\tag{3}
$$

In the last case even deciding saturation is impossible. In every
case, if there is a uniform effective operation $(x,t)\mapsto x^{[t]}$
**within the family** with $F(x^{[t]})=tF(x)$ for integers $t\ge1$,
then (1) holds. In the gap case it suffices that the two bounds scale
as inequalities, or that menus of arbitrarily prescribed integer
separation can be directly printed. For a minimum reverse signs by
using $-F$. In the menu tests one can use high witnesses for $F_0$
and low converses for $F_1$ if
$F_0(x)\le F(x^{[t]})/t\le F_1(x)$ for every $t\ge1$, with
$x^{[1]}=x$.

**Proof.** In the gap row estimate both $F(x_i)$ and $B_i$ to within
$\epsilon_i/8$. Accept if any estimated difference exceeds
$-\epsilon_i/2$. This is a finite rational comparison even if a
nondecisive entry lies at a threshold. In the strict row refine all
intervals in parallel until one is certified above its benchmark or
all are certified below. Termination uses the promise; no modulus
of separation is needed.

In enumerated exclusion dovetail the searches over $j$ and precision.
Reject when all value upper endpoints in a menu lie strictly below
the corresponding benchmark lower endpoints. Exactly the nonhalting
programs would eventually be rejected, which is impossible: running
this search alongside the program would decide halting. We did not
choose a good menu in advance or test equality of two limiting reals.

In the saturation case choose a finite square grid of rational mesh $h$
including the origin and rounding down both coordinates. Start with
all grid points. Discard $c$ as soon as a certified upper endpoint for
$F(x(w,c))$ is strictly below $c_1+c_2$. By (3) this is safe. The largest
surviving grid sum plus $2h$ is always an upper bound on $S(w)$: round
down a maximizing point. Every infeasible grid point eventually disappears.
Since the grid is finite, the upper bound is eventually at most $S(w)+2h$.
In parallel improve the lower bound. Stop when the interval has width
less than $3h$. Taking $h$ small computes $S(w)$, a contradiction.
A saturation decider could prune the grid directly. Even a procedure
halting exactly at nonsaturation would suffice.

Finally, for fixed error $E$, hardwire an integer $m>E$. Divide the
answer for $x^{[t]}$ by $t$ with $t>2^k m$. This yields precision
$2^{-k}$. For the one-sided gap variant take $t_i\epsilon_i\ge4m$,
approximate $t_iB_i$ to within $m/2$ and compare the fixed-error
answer to that rational approximation minus $2m$. A high entry
exceeds this threshold; every low entry falls below it. The same
rule works for directly printed gaps of $4m$. In the two strict
searches the divided answer with radius $m/t$ need not enclose
$F(x)$ in the one-sided variant. Its upper endpoint still dominates
$F_0(x)$ and is at most $F_1(x)+2m/t$; the lower endpoint is between
$F_0(x)-2m/t$ and $F_1(x)$. Thus the same strict tests are sound
and eventually detect the promised side. No step depends on the size
of an unknown affirmative witness. $\square$

**An equivalent decision problem.** With exact powers and a decidable
input domain, failure at *every* fixed tolerance, failure of requested
precision, and the absence of a **total** separator for

$$
F(x)\ge b\quad\text{versus}\quad F(x)\le b-\delta
\qquad(b,\delta\in\mathbb Q,\ \delta>0)
$$

are equivalent. Precision separates by evaluating to $\delta/4$.
Conversely, query a separator at unit gap and thresholds $-r,r$ for
increasing positive integers $r$ until the answers are high and low,
respectively. Finiteness ensures termination and puts the value in
$[-r-1,r]$. On an interval $[L,U]$ use its midpoint $b$ and gap
$(U-L)/4$. A high answer allows replacing $L$ by $b-\delta$; a low
answer allows replacing $U$ by $b$. These deductions use only the
contrapositive of correctness on the opposite branch. The width
contracts by a factor at most $3/4$ even for arbitrary answers inside
the gap. A partial separator might never answer there. This equivalence
explains the decision problem; it does not identify which networks
realize it. For that we need independent reductions.

**Regions and embeddings.** A finite rational approximation to a region
within two-sided distance $t$ in the sup norm estimates any fixed rational
linear support $a\cdot R$ to within $t\sum_i |a_i|$. Approximate a
maximizer in one direction and a maximizing list element in the other.
An outer cover alone would not do. In particular a fixed-error sum
impossibility rules out such a region algorithm. It also transfers to a
general network problem by any computable value-preserving embedding.
One must preserve the available observations, local actions, objective
and error convention, not merely draw the same edges.

**An endpoint is different.** Let $x_e=1$ for nonhalting and
$x_e=1-2^{-j}$ for first halting at step $j\ge1$. Simulating $k$ steps
and returning $1$ if no halt is seen computes $x_e$ within $2^{-k}$.
Equality to $1$ is nevertheless not even semidecidable. The strict
side now detects **halting**, already enumerable. This is the reverse
of the orientation in enumerated exclusion.

### 2.1. What half a century of single-letter methods cannot give

Suppose $F(x)=\sup_n f_n(x)$ with uniformly computable finite-level
values. Write $L_N(x)=\max_{n\le N} f_n(x)$. There is a uniform
precision algorithm **if and only if** there is a computable stopping
rule $N(x,k)$ such that

$$
0\le F(x)-L_{N(x,k)}(x)<2^{-k}.
\tag{4}
$$

Indeed, given the rule use tolerance $2^{-k-1}$ each for truncation and
for evaluating the finite maximum. In reverse, dovetail strict
comparisons $F(x)-L_N(x)<2^{-k}$ using the two evaluators. Some comparison
must succeed. Even a computable horizon with one fixed finite error is
impossible under (1), since evaluating that prefix to one bit of additive
accuracy would give a fixed-error algorithm.

This explains a precise failure of single-letterization. A universally
exact formula with computably bounded auxiliaries, an effectively
searchable compact domain and an effectively continuous objective would
give an algorithm of the kind just excluded. The same is true of two
enumerable families of certified inner and outer bounds converging to the
same answer: wait for the interval to close. The conclusion is **not**
that every variational characterization is impossible, that auxiliary
variables are useless, or that a particular channel cannot have a
one-letter answer. The missing object is a general, effective converse.

**A test for proposed formulas.** Suppose a nonempty bounded feasible
set is specified by a uniformly printed formula in rational polynomial
equalities and inequalities, inside a computable box. Suppose the
objective is computable on that set with a known uniform modulus.
Then its supremum is computable. Cover the box by sufficiently small
rational cubes. Real quantifier elimination tests exactly which cubes
intersect the feasible set; in each of these one can select a real
algebraic witness. Evaluate at these witnesses and take the largest
value. The modulus bounds the discretization error, even when no
rational grid point is feasible. This applies to finite entropy
expressions with polynomial probability maps: bound the derivatives
of the maps on the box and use Section 1.1. It accommodates exact
conditional independence constraints and computably bounded auxiliary
alphabets. Even a formula of this kind with a uniform finite additive
allowance would contradict (1), by adding one bit of evaluation error.

A cardinality bound **alone** is not this test. Put $a_e=1-x_e$
in the halting example above. The coefficient is uniformly computable,
but $\max\{x:0\le x\le1,\ a_e x=0\}$ is one on nonhalting and zero
otherwise. An arbitrary computable-real equality cannot replace
the effective intersection procedure.

### 2.2. Why grouping is a proof obligation

For memoryless broadcast and interference without feedback, one use of
$W^{[t]}$ is $t$ independent copies of the **same** transition. A vector
code serializes into a code of length $tn$. In the other direction use
a length-$tn$ code and package its letters. For the all-length convention
pad a bounded remainder in the serialization direction. For zero error
repeat a finite code to obtain a multiple of $t$. This proves the scaling
in Theorem 1; it asserts no additivity for different channels. We give
separate proofs for the two relay models. Grouping generally changes
the alphabet sizes.

### 2.3. How to certify a rate from one imperfect code

It is too quick to argue that enumerating finite codes enumerates
lower bounds. One high-rate code with a small positive error is not
itself reliable at unbounded lengths. Here is a uniform repair for
the average-error memoryless networks used here, including those
with strictly causal adaptation.

Enumerate deterministic length-$n$ codes. Their joint error $p$ is
rational, since the finite transcripts have rational probabilities.
For $p<r<1/4$ rational, a certified achievable tuple is

$$
R_i=\frac1n\max\{0,(1-2r)\log K_i-h_2(2r)\}.
$$

Indeed greedily pack length-$k$ words over each message alphabet
with minimum distance greater than $\lfloor 2rk\rfloor$. A deleted
ball has at most $2^{k h_2(2r)}K_i^{2rk}$ words, by summing the
binomial coefficients through radius $\lfloor2rk\rfloor$. Use at
least one word. Run $k$ independent blocks, resetting local histories.
Independently permute each inner message alphabet in each block,
with permutations known to the terminals as part of the code design.
For any fixed outer tuple the inner tuples are then independent uniform
**over the design**. Under design and noise the block error indicators
are independent with mean $p$. The probability of more than $rk$ bad
blocks is at most $p(1-p)/(k(r-p)^2)$. Otherwise every outer decoder
corrects. Averaging fixes a design with vanishing average error; pad
incomplete tails. For the diamond concatenate the local link indices.

Conversely, along a reliable sequence the per-use message logs stay
bounded by the finite observation alphabets and the decoding inequality.
Choose $r$ tending to zero from above the errors. The losses vanish.
Enumerating rational lower estimates of the displayed expressions
therefore yields convergent lower records for these average-error
supports. For zero error enumerate the exact codes directly. This
argument neither fixes a random design uniformly over message tuples
nor provides a computable time to stop the enumeration.

## 3. Three inputs, with different logical content

### 3.1. An operational broadcast theorem

**Input B.** For rational finite two-receiver memoryless broadcast
channels, no program approximates the independent-private-message sum
capacity at any fixed positive additive tolerance uniformly over the
tables. This is the imported broadcast theorem, for **average error**
and **no feedback**. Section 11 describes its formal statement. Section 9
will use only this operational conclusion; it will not assume a particular
form of a hard broadcast channel.

### 3.2. A finite-action gap

**Input F.** Consider finite words in permutation generators and
their inverses. At a vertex $v$ the test can inspect the bits
$1_{\{w(v)=v\}}$ for the listed words $w$. A finite model is a nonempty
finite set and one permutation of it for each generator. There is an
effective map from programs to tests with the following alternatives:

* **YES:** some finite model passes at every vertex.
* **NO:** every finite model fails at a fraction at least $\eta$ of its
  vertices, for a supplied rational $0<\eta\le1$.

For this input YES corresponds to halting. An unused generator may
be added to make the generator set nonempty. In the weighted version
one tests a uniformly chosen vertex with a finite distribution of
predicates. Conjoin the predicates of positive weight at that same
vertex. Perfect success is preserved, and the probability of failing the
conjunction dominates the weighted loss. A finite permutation action
sampled at a uniform vertex answers a word-membership test in its
stabilizer by exactly these fixation bits. The input follows from
[the tailored-game reduction, Theorem 1.1](https://arxiv.org/html/2501.00173v1)
and [the subgroup-test transfer, Theorem 7.3 and proof of Corollary 7.5](https://arxiv.org/html/2408.00110v1#S7).
For positive width $d$ in the tailored-game construction, one may
take a lower bound $1/(2C d^4 2^{6d})$ with a fixed integer $C\ge1$
dominating the universal constant in the transfer. A dummy variable
ensures positive width. This **test-dependent** loss is not the
game soundness constant. It is a gap against *all* finite models,
not merely the absence of a perfect one. The constructions using this
input do not need the unknown size of the YES model to compute an
alphabet or a separation.

### 3.3. Membership in a closure

**Input E.** For noiseless coding the input is instead the undecidability of
recognizing **almost-entropic matroids**: given a finite rank table,
does it lie in the closure of the joint entropy vectors of finite
random variables? We use the matroid form of the recognition theorem
[in Theorem 1 and Section 7 of arXiv:2509.06302](https://arxiv.org/html/2509.06302v1#Thmthm1).
It concerns a closure, not exact finite representation. We assume no
effective bound on the distance of a negative input from that closure.
The reduction in Section 10 preserves just this distinction.

**How to read the reductions.** The same letters YES and NO refer
to different source predicates. The following are the implications
used in the proofs, not converses.

| Starting point | What the construction preserves | What an evaluator would reveal |
|:--|:--|:--|
| B, Sections 4 and 9 | The broadcast sum under a change of error criterion, or the whole feasible down-set as diamond saturation points | The broadcast sum, directly or by deleting infeasible grid points |
| F, base channel constructions in Sections 5, 6 and 8, before noise smoothing | A high zero-error rate on halting and a printed loss even under average error otherwise | Halting, by comparing with the amplified benchmark |
| F, Section 7 | A low source cost on halting and a printed excess cost otherwise, robust to distortion slack | Halting, now with the comparison reversed |
| E, Section 10 | Exact membership, through a finite list with at least one tight instance precisely for a nonidentity word | A numerical evaluator would detect strict failure, not tightness; an exact test would decide the word problem |

The rational-game premise in Section 5.7 is separate. None of the
unconditional numerical entries in the table of Section 1 requires
inferring that premise from B.

## 4. Broadcast: what a joint encoder can do

For a broadcast law $W(y,z\mid x)$ one encoder sees both messages
$(M_1,M_2)$; each decoder sees just its own output word. Write
$\mathcal C(W)$ for the average-error region and $C_\Sigma(W)$ for its
sum support. A first simplification is exact. Replacing $W$ by
$W_Y W_Z$ preserves $\mathcal C(W)$, since for a fixed code the two
marginal error probabilities are unchanged and

$$
\max(p_1,p_2)\le p_{\rm joint}\le p_1+p_2.
\tag{5}
$$

This is not equality of finite-block joint errors. It also uses the
absence of feedback: after observing past outputs an encoder need not
induce the same marginal experiment under this replacement.

**Theorem 2 (broadcast and its embeddings).** For finite rational
two-receiver broadcast the private sum satisfies (1) under average and,
separately, maximal error. The sum also satisfies (1) in cognitive
interference with noncausal knowledge of both messages at one encoder
and in the two-by-two X channel when zero rates are allowed.

**Proof.** The average-error broadcast statement is Input B. To see what
changes for maximal error, take a length-$n$ code with average error
$p_n\to0$. Mark a message pair bad if its conditional error exceeds
$\sqrt{p_n}$. The bad fraction is at most $\sqrt{p_n}$, hence at most
$1/2$ eventually. At $p_n=0$ there are no bad pairs. The message matrix
has at most $2|\mathcal X|^n$ entries for large $n$: for each input word,
the disjoint simultaneous decision events of all pairs encoded by that
word have total probability at most one.

Independently sample $L=\lceil n\log|\mathcal X|\rceil+2$ pairs of
uniform row and column permutations. The chance that any message pair
lands in bad entries on every trial is at most
$2|\mathcal X|^n 2^{-L}<1$. Fix a covering list. Knowing **both**
messages, the encoder chooses a successful permutation pair, announces
its index to both receivers, and sends the permuted pair using the old
code. Each receiver needs to invert only its own permutation.

If each marginal has two different rows, the $O(\log n)$ header bits
cost $o(n)$ uses with vanishing maximal error. For example, repeat each
bit $\lceil\sqrt n\rceil$ times separately on each arm using two inputs
distinguished by one output frequency; the variance bound gives error
$O(n^{-1/2})$ per bit. The new worst-pair error is at most
$\sqrt{p_n}+o(1)$. Padding covers the intervening lengths. If an arm has
identical rows, reliable communication to it has rate zero. Fix its
message favorably and discard the worse half of the other arm's messages
to convert average to maximal error there. Thus an evaluator for the
maximal-error sum would evaluate the average-error sum. The permutation
argument does not convert an unreliable code to a zero-error code.

In cognitive interference let the encoder knowing both messages control
the full broadcast input and ignore the other encoder's input. In the X
channel let one transmitter control the full input and the other have
no effect on either output. The two messages unique to the ignored
transmitter are independent of both observations. Correctly guessing
one of size $K$ has probability at most $1/K$, so joint error below
$1/2$ forces both sizes to be one. Setting them constant realizes the
reverse inclusion for the four-message sum. Each construction preserves
the operational objective and the indicated error criterion.
$\square$

The covering proof explains why this conclusion cannot simply be
transferred to maximal-error multiple access. Two independent encoders
cannot in general select the same good permutation index as a function
of their message pair.

### 4.1. Finite lower certificates for the broadcast sum

The diamond proof needs a way to approach $C_\Sigma(W)$ from below,
not a way to decide that a code is optimal. Fix $n$ and a finite law
$(U,V)\to X^n\to(Y^n,Z^n)$. Put

$$
a=I(U;Y^n),\qquad b=I(V;Z^n),\qquad c=I(U;V).
$$

The [two-auxiliary broadcast inner bound](https://arxiv.org/abs/1006.5166)
on this superletter gives the nonnegative pairs with
$nR_1\le a$, $nR_2\le b$, $n(R_1+R_2)\le a+b-c$ whenever these
constraints are feasible. The term $c$ pays for choosing correlated
auxiliary words in independently indexed bins. In particular

$$
C_\Sigma(W)=\sup_{n,U,V,X^n}\frac{a+b-c}{n}.
\tag{6}
$$

Indeed the inner bound gives the lower inequality (negative scores are
irrelevant). For the other, take the two independent messages of a
reliable code for $U,V$. Then $c=0$ and the decoding inequality gives
$(1-p_n)\log(K_1 K_2)\le a+b+2$. This proves (6).
Enumerate all finite sizes and rational joint laws, and take certified
lower approximations to their scores. Continuity for each fixed size
and (6) give convergent lower bounds. No cardinality bound or decision
about the best blocklength is needed for this enumeration. Theorem 2
rules out a uniform matching procedure from above.

### 4.2. Fixed shape is not fixed precision

For a fixed triple of alphabet sizes and a fixed positive tolerance
there **exists** a finite lookup procedure. The point is not merely
boundedness of capacity. Let the greatest total variation distance
between corresponding marginal rows of two laws be $t\le 1/2$.
Replace the coordinates of the block channel in (6) one at a time.
When replacing coordinate $j$, the law of $(U,Y_{-j})$ is unchanged.
Given $Y_{-j}$, with or without $U$, the two conditional output laws
at $j$ are mixtures of corresponding rows with the same mixing weights.
The entropy estimate of Section 1.1 bounds the change in $I(U;Y^n)$
at this step by $2[h_2(t)+t\log|\mathcal Y|]$. Apply the same estimate
to $Z$, divide by $n$ and take the supremum. The sum changes by at most

$$
4h_2(t)+2t\log(|\mathcal Y||\mathcal Z|).
$$

Take a sufficiently fine finite rational net of the row simplices.
For each net point **choose** a rational within half the tolerance
of its capacity. Hardwire these finitely many numbers and look up a
nearby point by rational comparisons. Existence of this finite table
does not compute its entries as the tolerance varies. In particular
the three quantifiers "all shapes at fixed precision," "one shape at
all precisions," and "one channel at all precisions" must not be
interchanged.

## 5. Interference: extracting a common wiring from independent encoders

In a two-user interference channel encoder $i$ sees only its own message,
and decoder $i$ sees only $Y_i^n$. To encode a finite action, one would
like each positive port of a word to be wired to a negative port. The
channel has **no such wires across uses**. We will infer one wiring from
near-optimality. The essential quantifier is that the wiring is fixed
*before* sampling the data whose consistency it will test.

### 5.1. Local labels and a fixed matching

Write words in traversal order. With $g\ge1$ generators and list
$\mathcal W$ in Input F, put

$$
s=1+|\mathcal W|+\sum_{w\in\mathcal W}|w|,\qquad
\alpha=\frac{\eta}{32gs},\qquad s2^{-b}\le\frac{\eta}{8},
\tag{7}
$$

choosing a positive integer $b$. A use represents a vertex. It has
a positive and a negative port for each generator. A local description
specifies a $b$-bit challenge $z$, a registry $\mathcal R(v)$ of
(challenge, paint) pairs for every suffix $v$ of the words, including
the empty suffix, and the claimed fixation bits. There are
$2|\mathcal W|+1$ paints. Require the empty challenge to be $z$, the
bits to pass the test, each claimed fixed endpoint to have challenge
$z$, and each claimed moved endpoint to have paint different from
the empty entry's paint.

On success the port labels record the generator and the following
entries in a common order. For a possible edge $i\xrightarrow{a}j$:

| Suffix | Positive port at $i$ | Negative port at $j$ |
|:--|:--|:--|
| $av$ | $\mathcal R_i(av)$ | $\mathcal R_j(v)$ |
| $a^{-1}v$ | $\mathcal R_i(v)$ | $\mathcal R_j(a^{-1}v)$ |

On failure use labels distinguishing generator and sign, matching no
normal or opposite-sign label. Number this finite alphabet from $1$
to $L$, padding to $L\ge2$. Each port may have $P$ identical copies;
there are $N=gnP$ ports of either sign in a block of $n$ uses.

**Lemma 3 (registry).** In YES, a model gives a fixed matching for
which every challenge vector admits registries with all labels equal
across matched pairs. In NO, for **every fixed bijection** between the
two sets of ports, even one mixing generators and copies, if

$$
H(Z)\ge nb-n\epsilon,\qquad 2s\sqrt\epsilon\le\eta/8,
$$

then, for arbitrary jointly distributed registries, the expected
number of unequal pairs is at least $16\alpha N$.

**Proof.** In YES match each positive port to the head of its generator
edge, preserving the copy number. Join each root to each distinct tested
endpoint. The degree is at most $2|\mathcal W|$ since the word maps are
permutations. Greedy coloring gives the paints; fill each registry by
following the paths.

For NO first take $P=1$. Keep all same-generator links and complete the
rest within each generator, independently of the data. The discarded
links were all mismatches. The result describes $g$ permutations. If
the original mismatch count is $D$, at most $sD$ roots fail a local
check or traverse a mismatched link in a tested word. Indeed a failed
root has a mismatched outgoing port, and at each specified step the
prefix is a permutation. Else the label comparisons identify every
reported endpoint with its true empty entry. A fixed endpoint cannot
be reported as moving. A moved endpoint reported fixed requires two
different vertices to have equal challenges.

We will use the following coupling repeatedly. A word of length $l$ on
$q$ symbols with entropy at least $l\log q-a$ couples to a uniform
product word at expected mismatch count at most $\sqrt{la}$. At each
step maximally couple the actual next-symbol conditional law to the
uniform law given both pasts. The variation bound by the square root
of $(\ln 2)/2$ times divergence in bits, the divergence chain rule and
the sum-of-squares inequality give the sharper $\sqrt{l(\ln 2)a/2}$.
The same proof works with a prescribed product reference instead of
the uniform law, replacing $a$ by relative entropy to that reference.

For any fixed word permutation the expected number of moved-endpoint
collisions under uniform challenges is at most $n2^{-b}$. Changing a
challenge affects at most two comparisons. Thus

$$
\eta n\le s\,\mathbb E D+sn(2^{-b}+2\sqrt\epsilon)
       \le s\,\mathbb E D+\eta n/4 .
$$

In particular $\mathbb E D\ge\eta n/(2s)=16\alpha gn$. With copies,
collapse the matching to a $P$-regular bipartite multigraph. Every
subset on one side has at least as many neighbors by counting incident
edges. Extract a perfect matching and repeat. Fix this decomposition
before sampling and sum the $P$ bounds. $\square$

### 5.2. Four choices and two scales

For a label $\ell\in\{1,\ldots,L\}$, assign weights $(0,\ell,w-\ell)$
to the three perfect matchings $01:23,\ 02:13,\ 03:12$ on four symbols,
where $w=4L$. Set

$$
\tau=\frac{\alpha}{64w},\qquad
\rho=2^{-68}\tau^2,\qquad m=\left\lceil\frac{w+2}{\rho}\right\rceil,
\qquad l=\lceil\log L\rceil .
\tag{8}
$$

For an integer $J$ to be chosen, a binary table has
$F=J(4m+2w)$ bits. Its first four chunks of $Jm$ bits are in fixed
positions, one for each symbol, independent of the label. Arrange the
rest in $Jw$ **fixed pairs of bits**. Use the partition $02:13$ on the
first $J\ell$ pairs and $03:12$ on the rest. The probe $P_\ell(X,a)$
reads the private chunk of $a$ and one bit of each pair, the first
for a symbol in the left class and the second otherwise. Its length
is $h=J(m+w)$. Selectors 0 and 1 always read opposite shared bits.
Consequently four reads, one per selector, recover the whole table
**even at four different labels**. This last property will matter
for distributed compression.

Two probes of the same table with the same label read
$h+Jd_\ell(a,a')$ distinct positions, where

$$
d_\ell(a,a')=m\,1_{\{a\ne a'\}}+t_\ell(a,a').
\tag{9}
$$

The small term $t_\ell$ is zero on the diagonal and takes the values
$(w,w-\ell,\ell)$ on the three matchings. These triples have constant
sum $2w$ and identify $\ell$ even as unordered triples. Any symbol
permutation $\sigma$ permutes the matchings. Consequently for any
$\ell,\ell',\sigma$ there is a matching on both of whose pairs

$$
t_\ell(a,a')-t_{\ell'}(\sigma(a),\sigma(a'))
\ge 1_{\{\ell\ne\ell'\}} .
\tag{10}
$$

Take the largest entry of the zero-sum integer difference. For different
labels on the same table the exact formula need not hold, but the union
size is between $h+Jm\,1_{\{a\ne a'\}}$ and that quantity plus $Jw$.
The private positions do not depend on the partition.

### 5.3. The common converse calculation

The same argument extracts a matching from channel codes and from
source codes. Denote the lists of positive and negative labels by
$\Lambda$, with copies understood. A finite variable $\Theta$ specifies
what may be used to choose a matching. The key differences among the
proofs are these:

| Model | What the matching may depend on | Why the challenge test survives |
|:--|:--|:--|
| Interference | The code alone | The two encoders have independent messages. |
| One relay | The code alone | Two hypothetical messages use the same noise tape. |
| Distributed compression | The code and the data arrays | The query word is independent of those arrays. |
| Broadcast with feedback | The code, one message, matrices and both table arrays | An entropy estimate and an additional pair of ports control the dependence. |
| Two-way or multiple access with one adaptive sender | The code and the nonadaptive sender's message | This fixes both table words without determining the challenges. |

Let $V$ be a uniform product word on four symbols of length $N\ge1$,
independent of $(\Theta,\Lambda)$. Let $R$ be
a possibly randomized word of negative choices. Their joint law will
come from a hypothetical good code.

We need two comparisons. Each involves two mathematical trials, not
two observations provided to a decoder. All bounds are **averages**,
including over $\Theta$. Write $d_H$ for the number of unequal
coordinates.

**Coarse comparison.** Given $\Theta$, couple two uniform product words
$V,V'$ in any way. Draw $R,R'$ independently given the two words and
$\Theta$, each by the kernel $R\mid\Theta,V$, averaging out the labels.
We require

$$
m\,\mathbb E d_H(V,V')\le m\,\mathbb E d_H(R,R')+(w+2\alpha)N .
\tag{11}
$$

**Fine comparison.** Draw one common $(\Theta,\Lambda)$. Conditional
on it, choose any coupling of two uniform product words. Independently
draw the two negative words by the corresponding conditional kernels
given also the common label list. We require

$$
\mathbb E\sum_i d_{\ell_i^+}(V_i,V'_i)
\le\mathbb E\sum_j d_{\ell_j^-}(R_j,R'_j)+2\alpha N .
\tag{12}
$$

**Matching principle.** These comparisons force a bijection from
negative ports to positive ports, depending **only** on $\Theta$,
with fewer than $3\alpha N$ expected label mismatches. It need not be
a wiring that the code explicitly uses.

**First test: change everything.** From uniform $V$, independently
change each symbol to a uniform different symbol to form $V'$. By (11),

$$
\frac1N\sum_j \mathbb E p_j(\Theta)\le\frac{w+2\alpha}{m}\le\rho,\qquad
p_j(\Theta)=\Pr(R_j=R'_j\mid\Theta).
$$

Apply the four-color estimate proved below for each $j$ and each
value of $\Theta$. It gives a coordinate $i(j)$ and a symbol
permutation $\sigma_j$. By concavity of the square root the predictions
$\widehat R_j=\sigma_j(V_{i(j)})$ have total expected error at most
$2^{32}\sqrt{\rho}\,N\le\tau N$. They are chosen from the kernel
**before** revealing the label list.

**Second test: change only what was missed.** Let $I$ be the positive
coordinates unused by all predictions for the given $\Theta$. Apply
fixed derangements there and leave all other coordinates unchanged.
Every prediction stays the same, so $\mathbb E d_H(R,R')\le2\tau N$.
By (11), $\mathbb E|I|\le(2\tau+\rho)N\le3\tau N$.
Keep one representative of every used coordinate and reassign
duplicates to the unused coordinates. This gives a bijection
$j\mapsto i(j)$ with expected prediction error at
most $4\tau N$ (we will use $6\tau N$).

**Third test: change everything in the most informative direction.**
Only now condition on a common label list as well. At each positive coordinate
$i=i(j)$ choose the matching in (10) for $\ell_i^+,\ell_j^-,\sigma_j$.
Let $V'_i$ be the partner of $V_i$. Both ideal words are uniform product
words conditional on every list. Thus each one-trial law, including
its prediction error averaged over lists, is unchanged. Every positive
distance in (12) contains $m$, and every actual negative distance contains
**at most** $m$. Replacing the small negative terms by the predictions
costs at most $12w\tau N$ in expectation. By (10) and (12),

$$
\mathbb E\#\{j:\ell_{i(j)}^+\ne\ell_j^-\}
\le (2\alpha+12w\tau)N<3\alpha N .
\tag{13}
$$

The large coefficient $m$ never multiplies a prediction error here.
This is why the last comparison must change every symbol, and why it
is the *test*, not the bijection, that may depend on the labels beyond
what $\Theta$ reveals.

**Four-color estimate.** In the first test let $C,C'$ be single symbols
drawn independently given $V,V'$ by the same kernel, with
$p=\Pr(C=C')$. Then for some coordinate $i$ and permutation $\sigma$,

$$
\Pr(C\ne\sigma(V_i))\le 2^{32}\sqrt p .
\tag{14}
$$

For $p\ge2^{-64}$ this is automatic. Otherwise put
$F_a=1_{\{C=a\}}$, $f_a=\mathbb E(F_a\mid V)$, $\mu_a=\mathbb E F_a$.
Decompose $f_a$ orthogonally by the number of nonconstant factors
in a product basis of constants and mean-zero functions. On one
mean-zero factor the transition is multiplication by $-1/3$.
Expanding $p$ and eliminating the degree-one mass using
$\sum_a\mathbb E F_a^2=1$ gives

$$
p=\frac43\sum_a(\mu_a-1/4)^2
 +\frac13\sum_a\mathbb E\operatorname{Var}(F_a\mid V)
 +\sum_a\sum_{j\ge2}\bigl(1/3+(-1/3)^j\bigr)\|f_a^{=j}\|_2^2 .
$$

Each last coefficient is at least $1/4$. For one color write $F_*=F_a$,
$G=\mu_a+\sum_i G_i$, $G_i=\mathbb E(F_*\mid V_i)-\mu_a$,
$v_i=\mathbb E G_i^2$. Then

$$
|\mu_a-1/4|\le\sqrt p,\qquad
\mathbb E(F_*-G)^2\le4p,\qquad 1/8\le v=\sum_i v_i\le1 .
$$

The last lower bound follows from $\mu_a(1-\mu_a)-4p$. The $G_i$ are
independent, centered and bounded by one in absolute value. Their sum
has sixth moment at most $6^6$: in the expansion group equal indices
into blocks, drop singleton blocks by centering, and bound each
partition with $r$ blocks by $(\sum_i v_i)^r$. Thus
$\mathbb E(1+|G|)^6\le2^5(2^6+6^6)<2^{24}$. Since $F_*^2=F_*$,
factor $G^2-G=(G-F_*)(G+F_*-1)$. Both factors are bounded in
absolute value by $1+|G|$, so

$$
\mathbb E(G^2-G)^2
\le \sqrt{\mathbb E(G-F_*)^2}\sqrt{\mathbb E(1+|G|)^6}
\le 2^{13}\sqrt p .
$$

Its degree-two part $2\sum_{i<j}G_iG_j$ has squared norm
$4\sum_{i<j}v_iv_j\ge2v(v-\max_i v_i)$.

For a maximizing coordinate $i$, the mean-square prediction error
from $V_i$ is therefore at most $4p+v-v_i\le2^{16}\sqrt p$.
Rounding the conditional expectation at $1/2$ gives error probability
at most twice this mean-square loss, by $\min(t,1-t)\le2t(1-t)$. Each rounded
class has measure a multiple of $1/4$ within $(2^{17}+1)\sqrt p$
of $1/4$, so it specifies a single value of its coordinate. Classes
on different coordinates would intersect in measure $1/16$, more
than their combined errors. The same argument excludes two identical
classes. Thus all four colors specify distinct values of one coordinate.
Summing their errors proves (14). $\square$

### 5.4. A deterministic channel with two senders

Use $P=1$ and set

$$
J=\left\lceil\frac{2l+3}{\alpha}\right\rceil,\qquad
\epsilon=\left(\frac{\alpha}{4(m+w)}\right)^2 .
\tag{15}
$$

Sender 1 supplies the challenge and registry, a table $X$ at each
positive port, a table $\widehat X$ at each negative port, and $2g$
free bits $T$. Sender 2 supplies positive and negative choices $S,R$
and $gh$ free bits $U$. Concatenate positive and negative probes into
$A_S,D_R$, respectively. The channel outputs are

$$
Y_1=(z,X,S,T\oplus R),\qquad
Y_2=(S,R,D_R,U\oplus A_S).
\tag{16}
$$

In the first XOR use the two-bit representation of the four symbols.
No common message, state, stochastic transition or extra observation
is present.

**Theorem 4 (two-user interference).** For the computable channel
(16), put

$$
B_1=b+g(F+2),\qquad B_2=g(h+2),\qquad B=B_1+B_2 .
$$

On YES a finite zero-error product code attains $(B_1,B_2)$. On NO
even the average-error sum is at most $B-\epsilon$. In all cases the
first rate is at most $B_1$ and the sum is at most $B$. Hence (1)
holds for the sum, for every fixed strictly positive rational weighted
support and for the symmetric rate, separately under A, M and Z.

**Achievability.** Use the vertices of the perfect action as channel
uses. The two encoders and decoders know its fixed matching. Sender 1
chooses $Z,X,T$ freely, fills the truthful registry, and copies tables
to the matched negative ports. Sender 2 chooses $S,U$ freely and copies
the choices in the same order. Receiver 1 can reconstruct $R$ from $S$.
Receiver 2 can reorder $D_R$ to obtain $A_S$. Both masks cancel for
**every** combination of messages. Neither encoder sees the other's
data.

**Converse.** Use capital letters for whole words, $N=gn$, and $I_i$
for the mutual information between sender $i$'s full input and its
output. Independence of the two input words gives

$$
\begin{aligned}
I_1&\le H(Z,X)+2N-H(R\mid S),\\
I_2&\le H(S,R)+Nh-H(A_S\mid D_R,S,R).
\end{aligned}
$$

For the first line subtract the entropy of $(S,R)$ given the first
input. For the second, conditioning on $(S,R,U)$ unmasks the positive
probe; the negative-probe entropy cancels. Thus $I_1\le nB_1$ and

$$
nB-I_1-I_2\ge
[nb+NF-H(Z,X)]+[2N-H(S)]+H(A_S\mid D_R,S,R).
\tag{17}
$$

All terms are nonnegative. Suppose on NO that $I_1+I_2\ge n(B-\epsilon)$.
Then each term is at most $n\epsilon$ and $H(Z)\ge nb-n\epsilon$.
For a label list $\lambda$ of positive probability write

$$
a_\lambda=NF-H(X\mid\Lambda=\lambda),\qquad
b_\lambda(s,r)=H(A_s\mid D_r,\Lambda=\lambda).
$$

Since $\Lambda$ is a function of sender 1's data, conditioning on it
leaves the selector law unchanged. Moreover

$$
\mathbb E a_\Lambda\le n\epsilon+2Nl,\qquad
\mathbb E b_\Lambda(S,R)\le n\epsilon .
$$

The first estimate charges the entire entropy of a possibly
data-dependent label list. For fixed $(s,r),(s',r')$ read both pairs
from the **same** first input. The entropy of the union of the
positive reads is at least its number of positions minus $a_\lambda$:
the unread bits can contribute at most their count. The negative
entropy is at most its number of positions, with no assumption of
independent table entries. Bounding the remaining conditional entropy
by the two $b_\lambda$ terms and canceling $Nh$ gives

$$
\sum_i d_{\ell_i^+}(s_i,s'_i)
\le \sum_j d_{\ell_j^-}(r_j,r'_j)
+\frac{a_\lambda+b_\lambda(s,r)+b_\lambda(s',r')}{J}.
\tag{18}
$$

Couple $S$ to a uniform product word $V$ at expected distance at most
$\sqrt{Nn\epsilon}\le N\sqrt\epsilon$, and attach $R$ by its conditional
law given $S$. Keep this joint law independent of sender 1. Conditional
on $\lambda$, take any coupling of $V,V'$ with both product-uniform
marginals, then attach the selectors by their fixed conditional kernels.
Each one-trial marginal is preserved. Replacing the positive choices in
(18) by the ideal ones costs at most $2N(m+w)\sqrt\epsilon$ on average.
The total error divided by $N$ is at most

$$
2(m+w)\sqrt\epsilon+\frac{2l+3\epsilon}{J}\le2\alpha .
$$

This proves (12). For a coupling independent of $\Lambda$, dropping
the small positive terms and using $t_\ell\le w$ on the negative side
gives (11), since the selector kernel does not depend on the labels.
Now (13) contradicts Lemma 3; (15) ensures $2s\sqrt\epsilon\le\eta/8$.
The bound holds for every length. The decoding inequality
$(1-p_n)\log(K_1K_2)\le I_1+I_2+2$ passes it to operational rates.

Zero-error codes are maximal-error codes, and maximal error dominates
average error. Thus the same gap works for all three criteria; no
expurgation of an arbitrary product code is being assumed. For weights
$a\ge b'>0$ write $aR_1+b'R_2=(a-b')R_1+b'(R_1+R_2)$.
The independent first-rate ceiling gives a NO loss of at least
$b'\epsilon$ below the weighted YES corner. Interchange user labels
if necessary.

For the symmetric rate $\sup\{r:(r,r)\text{ is achievable}\}$, add
$B_1-B_2=b+g(F-h)\ge0$ clean private bits from sender 2 to receiver 2
only. The old input projections are still independent across senders.
The additional output increases the second information bound by at most
$n(B_1-B_2)$, even under joint encoding with the old input. YES attains
$(B_1,B_1)$, whereas the NO sum is at most $2B_1-\epsilon$.
Theorem 1 and grouping finish the proof. $\square$

### 5.5. One-sided interference at unit weight

Can we remove interference at the first receiver altogether? In (16)
that receiver helped pay for the entropy of the negative choices $R$.
Removing this charge makes it possible, in principle, to sacrifice
first-user rate to improve the second. A weighted converse penalizing
that sacrifice would not settle the ordinary sum.

**One-sided theorem.** Even when $Y_1$ depends only on input 1, the
unweighted sum satisfies (1) for deterministic channels under A, M
and Z. It also satisfies (1) under A and M for strictly positive dyadic
laws with outputs independent given the inputs. The first receiver
need not observe the entire first input.

**The channel.** Keep the registry of Section 5.1, now with the
following parameters in place of (7) and (15). Write $r$ for the
number of bits needed for a paint:

$$
\begin{aligned}
r&=\lceil\log(2|\mathcal W|+1)\rceil,&
\alpha&=\eta/(256gs^3),\\
b&=\left\lceil64(2+r+s+\lceil\log s\rceil)/\eta\right\rceil .
\end{aligned}
$$

Compute $L,w,l,\tau,\rho,m$ as before, using this $b,\alpha$ in
the labels and (8). Put

$$
\zeta=\frac{\alpha}{40(m+w)},\quad
P=\left\lceil\frac{l+1}{\zeta^2}\right\rceil,\quad
u=gP,\quad J=\left\lceil\frac{16(l+2)}{\alpha}\right\rceil .
$$

Use the same two lists of tables and probes, now with $u$ ports of
each sign per site and with only the labels repeated. Omit $T$. The
outputs and benchmarks are

$$
Y_1=(z,X),\qquad Y_2=(S,D_R,U\oplus A_S),\qquad
B_1=b+uF,\qquad B_2=2u+uh .
$$

In YES send $(Z,X)$ and $(S,U)$ freely, and copy the tables and
selectors across a fixed matching. As in Theorem 4 this is a zero-error
product code at $(B_1,B_2)$. In NO we show an upper bound of
$B_1+B_2-1$ on the ordinary sum.

**How much of a table deficit can a selector see?** Abbreviate the
reads by $A,D$ and put $N=nu$. Suppose independent input words have
$I_1+I_2\ge n(B_1+B_2-1)$. Define

$$
d_z=nb-H(Z),\quad d_x=NF-H(X\mid Z),\quad d_s=2N-H(S).
$$

Here $I_1=nB_1-d_z-d_x$. The second output has entropy at most
$H(S)+2Nh$, and given the second input its entropy is
$H(A,D\mid S,R)\ge H(A\mid S)$. Hence

$$
d_z+d_x+d_s\le n+Nh-H(A\mid S).
$$

Given $S,Z$, the unreplicated positive labels $\Lambda^+$ and $A$,
only $NF-Nh$ bits of $X$ remain unspecified. As $S$ is independent
of the first input, this gives

$$
d_z+d_s\le n+H(\Lambda^+\mid Z)\le n(1+gl),
\qquad \sqrt{d_s/N}\le\zeta .
$$

This does not yet bound $d_x$. Condition on $Z$ and both label lists
$\Lambda$. Order the bits of $X$ and assign to each bit one minus its
entropy given its full past at this conditioning value. These deficits
are nonnegative, with sum averaging to
$a=NF-H(X\mid Z,\Lambda)\le d_x+2ngl$. For any fixed selection, its
entropy deficit is at most the sum of the selected deficits: its own
past is only part of the full past.

Each bit occurs in at most two of the four probes at a fixed label.
If $v_j$ is the variation distance of $S_j$ from uniform, the chance
of selecting a bit at port $j$ is at most $1/2+v_j$, even conditional
on all first-input data. Since
$\sum_j v_j^2\le\sum_j(2-H(S_j))\le d_s$, we obtain

$$
Nh-H(A\mid S)\le a/2+F\sqrt{Nd_s},\qquad
a\le n(2+4gl)+2F\sqrt{Nd_s}.
$$

The second inequality follows by substituting the first into the
information budget. The factor $1/2$ is essential at unit weight.
Retaining $H(D\mid S)$ in the output bound also gives

$$
I_2\le H(S)+Nh+I(R;D\mid S)-H(A\mid D,S,R).
$$

Thus $b_*=H(A\mid D,S,R)\le 2N+n$, allowing $R$ itself to carry
information through the read.

**Fix the action, then describe the labels.** Repeat (18) conditional
on $Z,\Lambda$. Couple $S$ to a uniform product word independently of
the first input, at expected distance at most $\sqrt{Nd_s}$. The
conditional selector kernels are unchanged by fixing the first input.
As in Section 5.4 the fine comparison has slack per port at most

$$
\frac{a+2b_*}{JN}+2(m+w)\sqrt{d_s/N}
\le\frac{4l+8}{J}+(10m+6w)\zeta\le\alpha/2 .
$$

Dropping the small positive terms gives the coarse comparison. The
three tests of Section 5.3 now give a fixed bijection with expected
mismatch count at most $(\alpha/2+12w\tau)N<2\alpha N$. Decompose
the copies and retain **one** matching of expected cost at most
$2\alpha gn$. Complete it within generators. This fixes an action,
with random mismatch count $D_0$ of mean at most $2\alpha gn$.

Let $E$ consist of the sites that fail locally or from which **any
registry suffix** crosses a mismatch. All suffix lengths together
sum to at most $s^2$. The permutation count of Lemma 3 gives

$$
\mathbb E|E|\le(1+s^2)\mathbb E D_0\le\eta n/(64s).
$$

Off $E$, following each suffix shows that its recorded entries are
the endpoint challenge and empty-entry paint. Therefore, given $Z$,
one can describe all positive labels by the bitmap of $E$, the empty
paints and fixation claims at every site, and the full registries on
$E$ only. The action is fixed, not part of the description. Returning
to the earlier bound on $d_z+d_s$ gives

$$
d_z\le n(2+r+s)+s(b+r)\mathbb E|E|\le3\eta nb/64 .
$$

In NO, at least $\eta n$ roots fail the test in this action. At
each such root outside $E$ a moved endpoint must be declared fixed.
Mark one such word there and nothing elsewhere, at cost at most
$n\log s$. Each mark equates the challenges of distinct vertices.
With $c$ marks, the undirected graph of equalities removes at least
$c/2$ free challenges: a nontrivial component of size $v$ removes
$v-1\ge v/2$, and the marked tails are distinct. Thus the list leaves
at most $2^{b(n-c/2)}$ choices, giving the incompatible bound

$$
d_z\ge\tfrac b2(\eta n-\mathbb E|E|)-n\log s\ge61\eta nb/128 .
$$

The decoding inequality proves the NO bound. The argument nowhere
requires the challenges and labels to be independent.

**Positive noise.** Independently replace each output by a uniform
letter with dyadic probability $p>0$. Both alphabets have sizes that
are powers of two. This preserves the one-sided constraint and gives
a strictly positive product law. Data processing preserves the NO
upper bound. In YES the witness length is unknown, so a union bound
over an entire witness block would not give a computable choice of $p$.

Choose rational $0<r_0<1/4$ with $2r_0 B_i+h_2(2r_0)<1/8$ for
both users and take $p<r_0/[2(u+1)]$. Repeat the witness block $k$
times. For each site and user separately encode its stream of free
$B_i$-bit letters over the repetitions by the distance code of
Section 2.3 with parameter $r_0$. Run the honest encoding in each
block. A first-user decision needs just its own site. A second-user
decision needs its site and at most $u$ matched sites to remove the
mask. Each stream is affected in a repetition with probability below
$r_0/2$, independently over repetitions, uniformly over messages.
For the fixed witness there are only finitely many streams. Letting
$k$ grow gives vanishing maximal error and rates at least $B_i-1/8$
in closure. Theorem 1 and grouping apply to both laws. Positive noise
does not preserve the zero-error conclusion. $\square$

### 5.6. Three users: an embedding and a counting identity

**Corollary 5.** The deterministic three-user sum satisfies (1) for A,
M and Z. Append an isolated noiseless bit link to (16). It adds exactly
one bit to the sum: the third decoder can get no more, and the first
two input-output relations are unchanged. This proof needs no
undecidability assumption about repeated games.

There is also a useful exact identity showing what separate receivers
can enforce. Take a nonempty relation $E$ of records
$(Q_1,A_1,Q_2,A_2)$. Let $L_n$ be the greatest number of question-word
pairs for which two local tables $A_i^n=f_i(Q_i^n)$ produce a record
in $E$ at every position. Each table sees its whole local word. Define
$\Gamma=\sup_n n^{-1}\log L_n$. Concatenation makes this a limit.
For **any** law of a word $T=(Q_1,A_1,Q_2,A_2)\in E^n$,

$$
H(T)-H(A_1\mid Q_1)-H(A_2\mid Q_2)\le\log L_n .
\tag{19}
$$

Indeed give each record weight $w(t)=p(a_1\mid q_1)p(a_2\mid q_2)$.
Their sum is the expected win count of independently sampled local
tables with these kernels, hence at most $L_n$. Concavity of the log
applied to $w(T)/p(T)$ proves (19). Equality is attained by the uniform
law on a maximizing table pair's won records.

One transmitter now chooses a record and its receiver sees it intact.
The other two send independent group symbols $U_i$ of orders
$m_i\ge|\mathcal A_i|$, and see at their respective receivers
$(Q_i,U_i+A_i)$, injecting answers into the groups. The sum under
average or zero error is exactly

$$
\log(m_1m_2)+\Gamma .
$$

The first information contribution is at most $H(T)$; each other
one is at most $n\log m_i-H(A_i\mid Q_i)$. Apply (19) and the decoding
inequality. Conversely the first sender indexes the $L_n$ won records,
the others send arbitrary group words, and each local receiver
recomputes and subtracts its own answer. The restriction to the won
set occurs *inside one codebook*. This identity explains the cost of
separate decoding; it is not used as a hardness premise.

**A computable comparison.** Keep the clean record transmitter but
use just one other sender with a cyclic alphabet of size
$m\ge\max_i|\mathcal A_i|$. A state $i\in\{1,2\}$, fixed throughout
the block and known to the payload receiver, selects its observation
$(Q_i,U+A_i)$. One code must work in both states. The ordinary
average-error sum is

$$
\log m+\max_{P_T}\min_{i=1,2}
  \bigl[H(Q_i)+H(T\mid Q_i,A_i)\bigr].
$$

Indeed the information converse in each state subtracts
$H(A_i^n\mid Q_i^n)$ from $H(T^n)$, leaving
$H(Q_i^n)+H(T^n\mid Q_i^n,A_i^n)$. Both terms are subadditive across
coordinates and concave in the one-letter law. Average the coordinate
laws **before** taking the minimum. Conversely choose independent
random codebooks with record law $P_T$ and uniform payload. The clean
receiver can decode below $H(T)$ and the other below
$\log m-\max_i H(A_i\mid Q_i)$ by ordinary random coding in each
state, treating the independent record as noise. A zero rate needs
only a singleton codebook. Averaging the sum of the two state errors
fixes one design. This is a finite compact optimization as in Section 1.

In contrast the support $R_{\rm clean}+2R_{\rm payload}$ is exactly
$2\log m+\Gamma$: twice the larger conditional entropy dominates
their sum in (19), and the same winning records work in either
state. Changing the objective changes which counting problem remains.
This calculation concerns neither a state varying within the block
nor one receiver observing both masks.

### 5.7. A conditional bridge back to zero-error broadcast

The counting argument also explains exactly which extra input would
strengthen the **no-feedback** broadcast result. This subsection is
an implication, not a fourth hardness assumption used in the table.

Allow a rational payoff $w\in[0,1]$ for each record. Replace the win
count by the maximum sum $L_n$ of products of payoffs over question
pairs, still using two local whole-word answer tables. Write
$q=|\mathcal Q_1||\mathcal Q_2|$ and $v_n=L_n/q^n$. Consider the
following **additional premise**: no total computable separator on
games and positive integers $d$ distinguishes

$$
\exists n\ge1:\ v_n\ge d^{-n}
\qquad\text{from}\qquad
\forall n\ge1:\ v_n\le(4d)^{-n}.
$$

This is a rational-game separator premise, not a consequence of
Input B. Under it the no-feedback **zero-error** private sum satisfies
(1). Here is the transfer, including the asymmetry between zero-error
achievability and the ordinary converse.

For positive support, concatenation gives a limit
$\Gamma=\lim_n n^{-1}\log L_n$. With $\lambda=\log(q/d)$ the
branches give $\Gamma\ge\lambda$ and $\Gamma\le\lambda-2$.
As in (19), multiplying the sampled-table weights by the payoff gives,
on positive record words,

$$
H(T)-\sum_i H(A_i\mid Q_i)+\mathbb E\log w^{(n)}(T)\le\log L_n,
$$

where $w^{(n)}$ is the product of the payoffs.

**Getting independent messages from edges.** Suppose a central
encoder can deliver the two endpoints of every edge in a nonempty
relation $E\subseteq A\times D$ without error. Partition the nonempty
rows by degrees in $[r,2r)$, $r$ a power of two. Some class has at
least $|E|/(1+\lfloor\log|D|\rfloor)$ edges. Put
$K=1+\ln(|A||D|)$ and color the columns uniformly and independently
with $l=\max(1,\lfloor r/K\rfloor)$ colors. If $l>1$ the probability
some retained row misses a color is at most $|A|l\exp(-r/l)<1$;
for $l=1$ coverage is automatic. Use the row and color as independent
messages. The encoder chooses an incident column of that color. The
product of the message sizes is at least
$|E|/[4K(1+\lfloor\log|D|\rfloor)]$. This loses only $O(\log n)$
bits on alphabets of at most exponential size in $n$. Coordination
is at the central encoder, not between the messages.

**Charging a fractional payoff.** Choose an integer $D_0\ge0$ with
all positive payoffs at least $2^{-D_0}$ and an integer $s\ge9$ with
$sD_0+1\le2^s$. A channel letter
selects a positive $s$-record $T$ of cost
$a(T)=\lceil-\log w^{(s)}(T)\rceil\le sD_0$ and payloads $U_i$ of
$p_i\ge\lceil\log|\mathcal A_i|^s\rceil+sD_0+1$ bits. With grouped
questions and injectively encoded answers, receiver $i$ gets

$$
(Q_i,S_i,Z_i),\qquad Z_i=U_i\oplus S_iA_i\oplus N_i .
$$

The binary matrices $S_i$ are fresh, uniform and independent. $N_2=0$;
$N_1$ is zero except for $a(T)$ fresh fair trailing bits. Increase $p_1$
so the integer $B=\lfloor p_1+p_2+s\lambda\rfloor-1-s$ is at least
four. All log roundings here are exact comparisons of positive rationals
with powers of two. For an all-zero game print a singleton channel
and $B=4$; only the low branch is possible.

Take maximizing tables at length $sn$. A single cost vector of
length $n$ carries weight at least $L_{sn}/(sD_0+1)^n$. If its
entries sum to $a$, each such question pair has weight at most
$2^{n-a}$. Use the local question words and all free payload bits as
endpoints, discarding the fixed noisy positions on arm 1. The answers
are locally determined, so the endpoints are recovered exactly. There
are at least $L_{sn}2^{a-n}2^{n(p_1+p_2)-a}/(sD_0+1)^n$ edges.
Row and color selection gives zero-error sum at least
$p_1+p_2+s\Gamma-1-\log(sD_0+1)$, hence at least $B$ on the high side.

**Converse.** Write $a_1=\sum_{j=1}^n a(T_j)$, $a_2=0$ for the block costs,
$d_1=sD_0,d_2=0$ for the one-letter maxima, and suppress word
superscripts. Then

$$
\begin{aligned}
H(Z_i\mid S_i,M_i,Q_i)
 &\ge H(A_i\mid M_i,Q_i)+\mathbb E a_i-n\kappa_i,\\
\kappa_i&=\log(1+(|\mathcal A_i|^s-1)2^{-(p_i-d_i)})\le1 .
\end{aligned}
$$

Condition on the message and the question word. Independently of the
actual answer, sample a dictionary for all answer words, with the
payload and cost vector for each drawn from its conditional law.
Use the entry for the actual answer, then sample the fresh trailing
noise. This gives the correct marginal experiment. Given the dictionary
and seeds, the joint entropy of answer and masked word is the answer
entropy plus the mean cost. A rival answer differing in $j$ positions
can explain the masked word with probability at most
$2^{-j(p_i-d_i)}$: each difference imposes at least $p_i-d_i$
independent binary constraints on a fresh matrix. Summing over rivals
bounds the expected list size by $2^{n\kappa_i}$. The remaining
conditional answer entropy is at most the log of that expectation.
Removing the dictionary from the conditioning gives the inequality.

Thus with $D_i=(Q_i,A_i)$,

$$
I(M_i;Q_i,S_i,Z_i)\le np_i+H(Q_i)-H(D_i\mid M_i)
                      -\mathbb E a_i+n\kappa_i .
$$

Independence of the messages gives
$I(D_1;D_2)\le\sum_i H(D_i\mid M_i)$ by adjoining the corresponding
message on each side. Sum the two information bounds, use
$\sum_i H(Q_i)-I(D_1;D_2)=H(T^n)-\sum_i H(A_i\mid Q_i)$ and
$-a_1\le\log w^{(sn)}$. The weighted counting bound yields ordinary
sum at most $p_1+p_2+s\Gamma+2$, which in the low case is at most
$B-4$ since $s\ge9$. The gap row of Theorem 1 proves the stated
implication. The fresh-matrix dictionary here uses **no feedback**.
Section 8 instead proves a feedback theorem directly from Input F.

## 6. One strictly causal relay: when the tables are noise

A single source sends one message. At time $i$ the relay input is a
function of its observations through $i-1$. The channel is a joint
memoryless law of the relay and destination outputs given the two
inputs. The source sees no observations.

**Theorem 6 (single relay).** For this model, even with dyadic
transition probabilities, (1) holds for each of average, maximal and
zero-error capacity. In the construction the two outputs are correlated
given the inputs. The relay-to-destination interaction is not an
orthogonal bit pipe.

The new issue is that there is no second independent message to pay
for the choices. Instead the channel draws a fresh table. The relay
knows the table but not the positions the source has selected. A
near-capacity strategy must reveal these particular positions without
knowing them. We prove this for arbitrary relay functions, not only
ones that copy tables.

### 6.1. A clock, not advance knowledge

Introduce a generator $c$ and replace each generator $a$ in the test by
$a c^{-1}$ and its inverse by $c a^{-1}$, in traversal order. In any
new action the composite $c^{-1}\circ a$ represents the old generator,
so the NO loss is preserved. In YES take $q\ge2$ cyclic layers of a
perfect action. Every generator advances one layer, with $c$ leaving
the old coordinate alone and $a$ applying its old permutation. Each
substituted letter returns to its starting layer. Every positive edge
goes to the next layer, except for the final wrap.

Use (7)-(10) on this modified test, with

$$
\begin{aligned}
\epsilon&=(\eta/(16s))^2,&
J&=\left\lceil 8(4+l)/\alpha\right\rceil,\\
\zeta&=\alpha/[8(m+w)],&
P&=\left\lceil (1+2l)/\zeta^2\right\rceil .
\end{aligned}
\tag{20}
$$

The channel does not depend on $q$. The source supplies $z$, the
registry, **both** choice vectors $S,R$ on $gP$ ports, and a free
$gPh$-bit payload $U$. The relay supplies $gP$ tables $\widehat X$.
Fresh independent fair $F$-bit tables $X$ on the positive ports are
the relay output. Let $A$ be the positive reads of $X$ selected by $S$,
and $D$ the negative reads of $\widehat X$ selected by $R$. The
destination sees just

$$
Y=(z,S,D,U\oplus A),\qquad B=b+gP(2+h).
\tag{21}
$$

For fixed inputs every $X$ and its corresponding $Y$ have probability
$2^{-gPF}$; all other pairs have probability zero. Thus the mask and
the relay observation are related by the channel law, not by shared
randomness supplied to the code.

**YES code.** Order the vertices by layers. Choose $Z,S$ freely, use
truthful registries for the whole cycle and copy the choices to their
matched negative ports. The relay forwards each entire table to its
matched position one layer later, without knowing the label or choice.
The first layer's relay input is arbitrary. On nonwrap edges the later
read $D$ gives the earlier pad $A$, so all payloads except the last
layer's are free. Fix that layer's payloads. This is strictly causal
and has zero error at rate $B-gPh/q$. Hence the zero-error supremum is
at least $B$; **finite attainment of $B$ is not required**.

### 6.2. Paying for hidden controls

For the converse let $M$ be the uniform message, $N=gnP$, and now
write $X$ for the entire random tape. It is independent of $M$.
The relay's entire input is one fixed function of this tape. For the
upper bound we could even let that function see the whole tape
noncausally; it cannot see the message. For fixed $M=u$, the positive
read $A_u$ consists of $Nh$ independent uniform bits. Thus
$H(Y^n\mid M)=Nh+H(D\mid A,M)$. Bounding the masked payload entropy
above by $Nh$ in the output entropy gives

$$
\begin{aligned}
nB-I(M;Y^n)\ \ge\
 &[nb+2N-H(Z,S)]\\
 &+[Nh-H(D\mid Z,S)]+H(D\mid A,M).
\end{aligned}
\tag{22}
$$

This proves the ceiling. Suppose a NO code has
$I(M;Y^n)\ge n(B-\epsilon)$. Each nonnegative deficit is at most
$n\epsilon$. In particular $H(Z)\ge nb-n\epsilon$.

The relay read can also communicate information through the source's
hidden choices. Given $R$ and the unreplicated negative label list,
its law is independent of $M$. These controls cost at most $2N+gnl$
bits. Therefore

$$
\begin{aligned}
H(D\mid M)&\ge H(D\mid Z,S)-2N-gnl,\\
\bar b:=\mathbb E_u H(A_u\mid D_u)
 &=Nh+H(D\mid A,M)-H(D\mid M)\\
 &\le2n\epsilon+2N+gnl\le(4+l)N .
\end{aligned}
\tag{23}
$$

### 6.3. Comparing two possible messages

For each $u,u'$ compute both readings on the **same random tape**.
The relay input then agrees in the two trials, no matter how nonlinear
the relay function. With $b_u=H(A_u\mid D_u)$ we have

$$
H(A_u,A_{u'})\le H(D_u,D_{u'})+b_u+b_{u'} .
$$

The left side counts distinct positive bits exactly. The negative
entropy is at most the number of distinct negative positions, even
when the relay tables are arbitrarily dependent. If the choices are
$s,r$ and $s',r'$, the coarse union bounds give

$$
m d_H(s,s')\le m d_H(r,r')+wN+(b_u+b_{u'})/J .
\tag{24}
$$

If the two label lists agree across trials, (9) instead gives

$$
\sum_i d_{\ell_i^+}(s_i,s'_i)
\le\sum_j d_{\ell_j^-}(r_j,r'_j)+(b_u+b_{u'})/J .
\tag{25}
$$

Unlike sender 2 in (16), the source may choose labels as a function
of $S$. This is why every port was repeated $P$ times. The complete
label list has entropy at most $2gnl$, whereas $H(S)\ge2N-n\epsilon$.
Apply the coupling in Lemma 3 conditional on each list, then attach
the message by its conditional law. This yields $V$ uniform product
and independent of $\Lambda$, with

$$
\mathbb E d_H(S,V)
\le\sqrt{N(2N-H(S\mid\Lambda))}
\le N\sqrt{(\epsilon/g+2l)/P}\le\zeta N .
\tag{26}
$$

For (11), draw the two messages by the unconditional kernels given
$V,V'$ and use (24). For (12), first fix the common labels, draw from
the conditional kernels given these labels and $V,V'$, and use (25).
Both operations preserve each one-message marginal. Replacing the
positive choices by their ideal words and paying (23) costs at most

$$
\bigl[2(m+w)\zeta+2(4+l)/J\bigr]N\le\alpha N
$$

in either case. Section 5.3 now produces a fixed bijection contradicting
Lemma 3, which allows arbitrary mixing of the copies. Consequently
every NO code has information below $n(B-\epsilon)$. Since
$(1-p_n)\log K\le I(M;Y^n)+1$ for $K$ messages, the operational
average-error capacity is at most $B-\epsilon$.

**Scaling with causality.** In one vector use run $t$ independent
copies of the same law. Independent submessages and parallel relay
strategies give the lower bound $tC$, by a union bound for fixed $t$.
Conversely serialize any vector code, computing the entire relay
input vector at the start of the group and ignoring the observations
within it until the next group. This is strictly causal and preserves
the error. Padding gives the reverse bound, also for maximal and zero
error. Theorem 1 proves Theorem 6. $\square$

### 6.4. A computable cut and a strictly positive table

The benchmark has an operational interpretation. Write $U_s,U_r$
for the two inputs, $Y_r=X$ for the relay observation, and $u=gP$.
The usual single-relay cut upper bound is

$$
\max_{p(U_s,U_r)}
\min\{I(U_s;Y,Y_r\mid U_r), I(U_s,U_r;Y)\}.
$$

It equals $B$ on **both** branches. Indeed $H(Y\mid U_s,U_r)=uh$,
so the second cut is at most $B$. Choose independent uniform $z,S,U$
and uniform independent relay tables, fixing the remaining source
controls. The negative read is uniform given the source input, while
the independent payload makes the masked word uniform given the other
output components. This attains $B$ on the second cut. For the first,
condition on $Y_r,U_r$. The destination output then determines $z,S$
and contains the masked uniform payload; given the source as well it
is deterministic. This gives at least $B$. Thus deciding equality of
ordinary capacity with this computable cut would decide halting. In
fact its **failure** cannot be semidecided uniformly.

The zero probabilities in (21) are not needed for the average- or
maximal-error impossibility. With a small dyadic probability $p>0$
replace **only** the destination output by a fresh uniform letter,
leaving the relay observation intact. Every relay output was already
possible and the destination alphabet has size a power of two.
The new joint law is strictly positive and dyadic. A destination
can simulate the change locally, so average-error capacity cannot
increase. On any fixed original code the information loss is at most

$$
H(Y^n\mid\widetilde Y^n)\le n[h_2(p)+p\log|\mathcal Y|] .
$$

To turn this into a lower bound, reset the relay every $n$ uses.
The resulting message-to-output experiment is a memoryless
point-to-point superchannel. Code across these blocks to achieve the
mutual information per scalar use. This avoids multiplying $p$ by
an unknown witness length in an error estimate. Choose $p$ effectively
so the displayed loss **per use** is less than $\epsilon/2$.
The YES capacity is then at least $B-\epsilon/2$ while the NO upper
bound stays at $B-\epsilon$. Powers preserve positivity and expurgation
gives maximal error for this single message. In contrast, every message
can produce every destination word under the modified law, so its
zero-error capacity is zero.

**Fixed dimensions.** As for broadcast, the ordinary capacity of a
relay with fixed alphabet sizes admits a nonuniform finite lookup at
each fixed positive tolerance. Here changing the law can change every
later relay input, so replacing individual output coordinates as in
Section 4.2 would not justify this assertion.

Let $W_0$ have smallest positive entry $p_*$ and let $W$ be at
maximum row variation distance $0<t<p_*$. Then
$W=(1-\theta)W_0+\theta V$ for a channel $V$, with $\theta=t/p_*$:
each positive entry loses at most $t$. Denote the source input
alphabet by $\mathcal X_s$. We have

$$
C(W)\le(1-\theta)C(W_0)+
\theta(\log|\mathcal X_s|+\log|\mathcal Y|).
$$

Indeed disclose the independent set of $V$ positions and the source
letters there. Conditional on these data, the retained positions are
a $W_0$ experiment with a possibly nonuniform message. At a deleted
position the relay can simulate its own marginal under $V$ using the
disclosed letter, its current input and local coins. The source has
no feedback. Conditional on the independent coins, the mutual
information in the retained outputs is at most their number times
$C(W_0)$, by coding across reset repetitions of this experiment.
Revealing the independent coins cannot decrease the mutual information.
Charge the deleted destination outputs by their alphabet sizes **after**
this argument, not by conditioning the simulation on their values.
The chain rule, averaging and the decoding inequality give the claim.

Conversely, reset repetitions and the decoding inequality identify
capacity with the supremum of the normalized mutual informations of
finite experiments, each continuous in the law. This gives lower
semicontinuity, hence continuity together with the displayed bound.
Use compactness as in Section 4.2. For zero error the finitely many
support patterns suffice instead. Neither lookup gives an effective
procedure as precision varies.

### 6.5. A multiple-access channel with private generalized feedback

Allow the relay in (21) an independent message $M_2$ of its own,
and require the destination to decode both messages. Sender 1 has
no feedback. Sender 2 sees the strictly past **private** observations
$X$, not the destination output. In this model the support

$$
F_a=\sup\{R_1+aR_2:(R_1,R_2)\text{ achievable}\}
$$

satisfies (1) for every fixed rational $0\le a<1$, separately for
A, M and Z. Yet on these very instances $F_1=B$ on both branches.

Indeed at each fixed message pair the positive pad is still uniform
on $Nh$ bits. The output entropy bound of (22) thus gives
$I(M_1,M_2;Y^n)\le nB$. Giving $M_2$ to the decoder and fixing its
value leaves a relay code. On NO the proof of Theorem 6 bounds
$I(M_1;Y^n\mid M_2)\le n(B-\epsilon)$, without any need to select
a good subcode. The decoding inequalities give

$$
R_1+aR_2=(1-a)R_1+a(R_1+R_2)\le B-(1-a)\epsilon .
$$

In YES let the second sender carry no message and run the zero-error
relay construction, approaching $(B,0)$. Parallel coding and
serialization respect the two distinct observation rules. Theorem 1
applies.

At unit weight there is a different zero-error code, needing no good
action. Sender 1 transmits $Z,S$ and forces every local check to fail
by misreporting the empty challenge. This makes the negative labels
fixed. Fix the negative choices $R$ too. Sender 2 can now put its
own bits at the known positions read by $D$. Ignore the masked payload.
The resulting rates $b+2u,uh$ sum to $B$, the information ceiling.
The table alone gives $B$: subtract the log-size of any conditional
destination support, $uh$, from $\log|\mathcal Y|$.
This exhibits the failure of a proposed sum reduction, not a formula
for all generalized-feedback multiple-access channels. In particular
it says nothing about both senders seeing the common receiver output.

## 7. Distributed compression: the matching can depend on the data

So far a code tried to deliver as much independent information as
possible. Turn the objective around. Three encoders separately observe
correlated sources. How little can they transmit if a common decoder
must reproduce specified functions of those sources? A central decoder
can coordinate its decisions. It cannot pool the observations *before*
compression.

For a finite i.i.d. hidden source, encoder $i$ maps its observation word
to an index in $\mathcal M_i$. The decoder sees only the three indices.
The rate cost is $n^{-1}\sum_i\log|\mathcal M_i|$. Distortion is the
expected average of a single-letter loss over the $n$ positions.
Write $R_\Sigma(0)$ for the infimum sum in the closed operational
region at distortion zero: both rate slack and expected distortion may
tend to zero. This is not a demand for an exact finite optimizer.

**Theorem 7 (three separate observations).** For finite dyadic sources,
three deterministic observations and general binary joint distortion,
$R_\Sigma(0)$ satisfies (1). More precisely, one can print an integer
$B$ and a rational $\delta_0>0$ with the following separation:

* In YES some finite code has sum $B$ and zero loss on every word.
* In NO no block code of sum at most $B+1$ has expected distortion
  at most $\delta_0$.

Thus the limiting alternatives are $R_\Sigma(0)\le B$ and
$R_\Sigma(0)\ge B+1$. Conditional on the hidden source the observations
are independent point masses. Equivalently this is a three-observation
remote-source problem with a general reproduction criterion, not
logarithmic loss.

### 7.1. Two masks and a helper

Use the original test of Section 5.1 and the fixed pairs of Section 5.2.
Keep (7)-(10) and set

$$
\begin{aligned}
\zeta&=\alpha/[16(m+w)],&
P&=\left\lceil\max\{1,b,2l/\zeta^2\}\right\rceil,\\
u&=gP,& J&=\left\lceil(64+16l)/\alpha\right\rceil .
\end{aligned}
\tag{27}
$$

The hidden letter consists of independent uniform $X,Y,W,Q$.
Each of $X,Y,W$ is an array of $u$ tables of $F$ bits.
$Q=(Z,S)$ consists of the $b$-bit challenge and $u$ four-symbol
positive selectors. The observations are exactly

$$
(X,Y),\qquad (X,W),\qquad (W,Q).
$$

The reproduction specifies a guess for $Q$, a registry, negative
selectors $R$, a full array $G$, and two $uh$-bit strings $A,D$.
Loss is zero precisely when the guess is correct and

$$
G=Y\oplus W,\qquad
A_i=P_{\ell_i^+}(X_i,S_i),\qquad
D_j=P_{\ell_j^-}(W_j,R_j).
\tag{28}
$$

Otherwise loss is one. Use the true challenge and the **returned**
registry to generate the labels. In particular the decoder may choose
the registry and $R$ after seeing all the indices. This freedom makes
the distortion table a relation with many admissible reproductions.
The observation tuple determines the hidden letter, so this is also
a joint distortion on the observations themselves. Set

$$
B=u(2F+h)+b+2u,\qquad \delta_0=\frac1{u(F+2h)}.
\tag{29}
$$

In YES let $\pi(j)$ be the positive port matched to negative port $j$
at the witness length. Write $(\pi X)_j=X_{\pi(j)}$. Transmit

$$
Y\oplus\pi X,\qquad W\oplus\pi X,\qquad (Q,D).
$$

The helper and decoder use the same truthful registry rule given $Z$
and $R_j=S_{\pi(j)}$. The XOR of the first two indices gives $G$.
Read the second index at the negative probes and XOR with $D$.
A fixed read commutes with XOR, and the matching preserves both label
and selector, so this gives $A$ in permuted order. The rate is $B$;
repeat the code and send any bounded remainder uncoded.

### 7.2. Why a sum constraint suffices

Suppose a code violates the NO assertion. Use whole-word variables,
$N=nu$, $\Theta=(X,Y,W)$ and indices

$$
M=f_1(X,Y),\quad K=f_2(X,W),\quad C=(M,K),\quad L_3=f_3(W,Q).
$$

Write $G,A,D$ now for the **correct** values in (28) using the actual
decoder controls. Define

$$
a=\log(|\mathcal M_1||\mathcal M_2|)-2NF,\qquad
\lambda=n(b+2u+1)\le4N.
$$

The only rate inequality we will use is
$\log|\mathcal M_3|\le Nh-a+\lambda$. The excess $a$ may be negative.
We must keep its sign.

In the analysis give the true $Q$ and a correction $E$ consisting of
a bitmap of failed positions and the correct $G,A,D$ at those positions.
It has entropy at most $n+n\delta_0u(F+2h)=2n=:e$. Put $L^*=(L_3,E)$;
$C,Q,L^*$ determine the correct values. No terminal must send or compute
the correction. Disclosing the controls $(\Lambda,R)$ costs at most
$c=2ngl+2N\le(2l+2)N$ bits, since each label is repeated $P$ times.

**First charge: four readings.** Given $C,W$, take a fresh uniform $Q$
independent of $\Theta$ and shift every selector by the same
$0,1,2,3$ modulo four in successive trials. Simulate the four helper
indices. The first two indices do not change. Four corrections suffice
to recover $Y$ from $G,W$ and all of $X$ from the positive reads.
This is where opposite choices at 0 and 1, regardless of labels, are
essential. Since the fresh $Q$ is independent of $(\Theta,C)$,

$$
H(X,Y\mid C,W)\le4e,\quad
H(C\mid W)\ge2NF-4e,\quad
H(W\mid C)\ge NF-a-4e .
\tag{30}
$$

The last inequality subtracts $I(W;C)\le a+4e$ from $H(W)$.

**Second charge: the private observation.** Given $X,M,W,Q$ one can
simulate the other two indices. One correction recovers $Y=G\oplus W$.
Since $(W,Q)$ is independent of $(X,Y,M)$, $H(Y\mid X,M)\le e$.
Consequently $H(W\mid X,G,C)\le e$, by $W=G\oplus Y$, and

$$
H(X,G\mid C)=H(X,Y,W\mid C)-H(W\mid X,G,C)\ge NF-a-e.
\tag{31}
$$

This uses the separation of the first two encoders, not just an
entropy bound on their combined output.

**Third charge: the helper.** Given controls and $D$, at most $NF-Nh$
bits of $W$ are unspecified. This is a support count; conditioning on
the chosen positions need not leave the bits independent. From (30)
and $Q\perp(\Theta,C)$,

$$
\begin{aligned}
H(D\mid C,Q)&\ge Nh-a-4e-c,\\
H(L^*\mid C,Q,D)
 &=H(L^*\mid C,Q)-H(D\mid C,Q)\le\lambda+5e+c .
\end{aligned}
\tag{32}
$$

### 7.3. Two trials, with a common data tape

Conditional on $\Theta$, couple $Q,Q'$ **in any way**, with each
marginal uniform given $\Theta$. Let $U_+,U_-$ count distinct positions
in the unions of the two positive and the two negative reads,
respectively. Compare two estimates of a single entropy:

$$
\begin{aligned}
\mathbb E U_+-a-e-3N-2c
 &\le H(G,A,A'\mid C,Q,Q')\\
 &\le\mathbb E U_- -a+2\lambda+6e+3c .
\end{aligned}
\tag{33}
$$

For the lower bound, the *pair* of query words might reveal data.
But $I(\Theta;Q,Q')=I(\Theta;Q'\mid Q)\le H(Q')\le3N$.
Starting from (31), this pays for both queries even given $C$, a
function of $\Theta$. Given $G,A,A'$, disclose both controls at cost
at most $2c$; only $NF-U_+$ bits of $X$ remain unspecified.

For the upper bound describe $L^*$ at cost at most $Nh-a+\lambda+e$.
This determines $D$ given $C,Q$. Describing $D'$ from $D$ costs at
most $2c+\mathbb E(U_--Nh)$ by disclosing both controls and giving
the previously unread positions of $W$. The rest of the primed helper
costs at most $\lambda+5e+c$ by (32), since the second marginal has
not changed. Both corrected helpers suffice. The signed excess cancels:

$$
\mathbb E(U_+-U_-)\le 2\lambda+7e+5c+3N
\le(35+10l)N\le\alpha JN .
\tag{34}
$$

Couple $S$ conditionally on $(\Theta,\Lambda)$ to a uniform product
word $V$ independent of that pair. Since $S$ is uniform given $\Theta$,
the coupling of Lemma 3 costs at most
$\sqrt{N(2N-H(S\mid\Theta,\Lambda))}\le\sqrt{2Nngl}\le\zeta N$
in mean distance. Fix this joint law. In the coarse comparison of
Section 5.3 sample the queries independently given $\Theta$ and
their respective ideal words; in the fine comparison condition also
on the shared label list. In both, the actual queries have the required
one-trial law given $\Theta$. Thus (34) applies even though the coupling
was chosen using the tape.

Use the coarse union bounds for the first comparison and (9) for
the second. Replacing the two positive words by the ideal ones costs
at most $2(m+w)\zeta N$ after division by $J$. Together with (34)
this proves (11)-(12). Hence there is a $\Theta$-dependent bijection
with fewer than $3\alpha N$ expected mismatches. Yet conditional on
any $\Theta$, the true challenges are still independent and uniform.
Lemma 3 demands at least $16\alpha N$. This contradiction completes
the NO proof.

**Binary loss under scaling.** Group $t$ independent copies as a
letter and take the logical OR of the $t$ losses. In YES the rate
is at most $tB$ at zero distortion. Flattening any grouped code divides
the rate by $t$ and gives scalar average distortion no greater than
the OR distortion. Hence in NO the limiting rate is at least $t(B+1)$.
These inequalities prove (1) by Theorem 1. No equality of rate
functions at positive distortions is assumed. $\square$

**A rate-limited informed terminal.** Add a fourth terminal seeing
the whole hidden source. Give the first three terminals trivial
losses and impose (28), including the correct query, on the fourth
reconstruction. Charge its block log-cardinality $r_4$ at weight
four. In the argument above replace $\lambda$ by
$\lambda-4r_4$ and append its index to **each** correction, replacing
$e$ by $e+r_4$. This includes all four shifted trials: the fourth
index is not presumed simulable. The first upper bound in (34) changes
by $-8r_4+7r_4=-r_4$. YES needs no fourth index. Thus (1) holds for
the minimum of $R_1+R_2+R_3+4R_4$ and for three helpers with $R_4=0$
in closure. At unrestricted unit weight an informed encoder could
simulate the others. The proof also makes no claim about just two
separate observations.

### 7.4. Individual distortions with a growing number of encoders

The preceding loss tests a joint reconstruction. Can each observation
instead have its **own** loss, with no consistency constraint between
the decoder's answers? We first give a construction in which the number
of observations grows. Section 7.5 removes this dependence.

**Individual-loss theorem.** For finite dyadic i.i.d. observations,
separate encoders, a common decoder and individual binary losses,
the minimum unweighted sum at zero distortion satisfies (1) when
the number of encoders is part of the instance.

**Sparse observations.** Write $H_0=(X,Y,W,Q)$ for the uniform hidden
letter of Section 7.1, $a_0$ for its alphabet size and $d$ for that
section's binary loss. Retain the three original observations, with
trivial losses. Add $k_0$ encoders. Each sees $O_i=H_0$ with probability
$p_0$ and an erasure $\star$ otherwise, independently across positions
and observers conditional on the hidden word. Each has its own
reproduction in the old alphabet and its own test

$$
d_i(\star,\hat o)=0,\qquad d_i(h_0,\hat o)=d(h_0,\hat o).
$$

Choose positive integers $b_0,m_0,k_0$ in that order, with

$$
\begin{aligned}
\xi&=1/[32(B+1)],\qquad \theta=\xi/(2a_0),\\
p_0&=2^{-b_0},\qquad b_0\ge1/\theta+(\log a_0)/\xi,\\
(1-p_0)^{m_0}&\le\delta_0/4,\qquad k_0\ge32m_0(B+1).
\end{aligned}
$$

All are computable from the test. In YES the original three indices
give valid reconstructions for every observer at sum $B$. Suppose in
NO there were a length-$n$ code of sum at most $B+1/4$ with every
expected loss at most $\delta_0/(4m_0)$.

**Information in a sparse message.** For $U\perp H_0\mid O_i$,
we claim $I(H_0;U)\le\xi I(O_i;U)$. Let $\mu$ be the uniform hidden
law. Conditional on a value of $U$, let $s_0$ be the probability of
visibility and $\nu$ the visible-letter law. The posterior hidden
law is $(1-s_0)\mu+s_0\nu$, whereas the divergence of the observation
posterior from its prior is

$$
d_{\rm bin}(s_0\Vert p_0)+s_0D(\nu\Vert\mu),
$$

where $d_{\rm bin}$ is binary relative entropy. For $s_0\le\theta$,
using $\ln x\le x-1$ and the variation bound, the divergence of the
hidden posterior from $\mu$ is at most

$$
\frac{a_0s_0^2}{\ln2}\|\nu-\mu\|_1^2
\le2a_0s_0^2 D(\nu\Vert\mu)\le\xi s_0D(\nu\Vert\mu).
$$

For $s_0>\theta$ it is at most $s_0\log a_0$ by convexity, while
$d_{\rm bin}(s_0\Vert p_0)\ge s_0 b_0-1\ge s_0(\log a_0)/\xi$.
Averaging proves the claim. For $J_i=f_i(O_i^n)$, independence
across sites gives

$$
\begin{aligned}
I(H_0^n;J_i)
 &=\sum_t I(H_{0,t};J_i,H_0^{t-1})\\
 &\le\xi\sum_t I(O_{i,t};J_i,H_0^{t-1})\\
 &\le\xi\sum_t I(O_{i,t};J_i,O_i^{t-1})
 =\xi I(O_i^n;J_i).
\end{aligned}
$$

In the second line the one-site chain holds given the current
observation. In the third, the hidden past can be generated from
the observed past by its conditional law. The sparse messages are
independent given $H_0^n$. Thus any sublist $J$ of them satisfies

$$
I(H_0^n;J)\le\sum_{i\text{ in }J} I(H_0^n;J_i)
             \le\xi n(B+1)=n/32 .
$$

**Simulate the loss, not the messages.** Some sparse terminal $i$
has block log-cardinality at most $n(B+1)/k_0$. On the same hidden
word, keep all other messages fixed and redraw just its visibility
mask $m_0$ times. Run the decoder each time. At each position take
the estimate for terminal $i$ in the first trial where it sees the
letter, using an arbitrary estimate if none does. The expected old
loss is at most

$$
(1-p_0)^{m_0}+m_0\,\delta_0/(4m_0)\le\delta_0/2 .
$$

This union bound uses the **unconditional** expected loss in each
trial, not an error guarantee conditional on visibility. Fix a list
of masks attaining this bound on average. An informed fourth encoder
can send all $m_0$ corresponding indices at rate at most $1/32$.

Let $J$ be the other sparse messages. Their entropy may be large.
Regard $H_0^n$ as a superletter and a candidate $j$ as its reproduction.
The cost of $(h_0^n,j)$ is the old average loss obtained by the
preceding rule, substituting $j$ for $J$. This is a fixed bounded
function: the original three indices and all fixed-mask indices are
determined by $h_0^n$. Its expectation under the actual joint law
is at most $\delta_0/2$. Over many independent superletters the
finite-alphabet lossy coding theorem gives cost below $\delta_0$
at rate at most $I(H_0^n;J)+n/32\le n/16$ per superletter. In the
random codebook proof one samples from the product marginal of $J$
at a rate strictly above mutual information. Conditional type counting
gives a jointly typical candidate with probability tending to one,
and joint typicality controls the bounded cost. Faithful recovery
of $J$ is not required.

Run the original three encoders blockwise. The informed encoder now
needs at most $3/32$ bits per scalar letter. The weighted total is
at most $B+1/4+4(3/32)<B+1$, contradicting the four-terminal converse.
This proves a gap of $1/4$ with a positive distortion margin. Grouping
with a separate logical OR for each observer proves the theorem.
Here the number of observers depends on the size of the whole hidden
letter. $\square$

### 7.5. A fixed number of individual losses

**Fixed-count theorem.** The conclusion of Section 7.4 holds for
exactly $262147$ encoders: three with trivial losses and $262144$ with
individual binary losses. The observation alphabets still grow.

The obstacle in Section 7.4 was revealing or erasing the entire
hidden letter. Instead expose groups of at most four bits. One can
then cover every group in a fixed number of trials. But a decoder
can choose **different registries and selectors** in different trials.
We must compare the resulting readings without assuming agreement.

**Groups and weights.** Set $q=8192$, $p_0=2/q$ and $k_0=32q$.
Keep the registry parameters of Section 7.1 through $\alpha,b,L,l,w$.
For an integer $D_0>\max(2q+1,2w)$ put

$$
t_a=D_0^q+D_0^{a-1},\quad T_0=\sum_{a=1}^q t_a,\quad
\omega_a=t_a/T_0\qquad(1\le a\le q).
$$

Each weight is between $1/(2q)$ and $2/q$. If integers $z_a$ with
$|z_a|<D_0$ have $\sum_a\omega_a z_a=0$, they all vanish: multiply
by $T_0$, reduce modulo $D_0$ to get $z_1=0$, divide and repeat.
Any nonzero integer combination has magnitude at least $1/T_0$.
Replace the small parameters in (8) and (27) by

$$
\begin{aligned}
\epsilon_*&=\alpha/(16T_0),&
\tau&=\epsilon_* /(64T_0w),&
\rho&=2^{-68}\tau^2,\\
m&=\lceil(w+2)/\rho\rceil,&
\zeta&=\epsilon_*/[16(m+w)],&
P&=\lceil\max\{1,b,2ql/\zeta^2\}\rceil .
\end{aligned}
$$

Take $J$ large enough that $\epsilon_*J\ge64+16q(l+1)$ and
$2\sqrt{qJ}(\sqrt m+w)\le\epsilon_*J/4$. Replacing $\sqrt m$ by $m$
and squaring suffices to make the choice effective. Define
$u=gP,F,h,B,\delta_0$ as in Sections 5.2 and 7.1.

The original three observations remain, with trivial losses. The
hidden data can be written as independent uniform $(X,W,G,Q)$ since
$G=Y\oplus W$. In each table of $X,W$ group the four private bits at
each common offset, and take each shared pair as a group. Each bit of
$G$ is its own group. Each of $k_0$ additional encoders observes $Q$
and sees each group independently with probability $p_0$, otherwise
an erasure. All masks are independent across encoders and times.
The decoder returns a separate reproduction of the format (28) for
each new encoder. Its loss is one for an incorrect $Q$ or any incorrect
**visible** bit of $G,A,D$. Each read selects one bit per table group,
determined by $Q$ and that reproduction's controls. Thus each loss is
a function only of its own observation and reproduction. In YES the
original three indices suffice, at sum $B$.

**A contraction independent of alphabet growth.** If $U$ is uniform
on $a\le16$ letters, $O$ is its erasure observation with reveal
probability $p_0=1/4096$, and $V$ depends on $U$ only through $O$, then
$4I(U;V)\le I(O;V)$. Indeed, for $z_i=2^{f(i)}$,

$$
\mathbb E\,2^{4\mathbb E(f(U)\mid O)}
=(1-p_0)(\prod_i z_i)^{4/a}+(p_0/a)\sum_i z_i^4
\le (a^{-1}\sum_i z_i)^4 .
$$

In the ordered quadruple expansion on the right, reserve $p_0/a$
of each diagonal coefficient $a^{-4}$. The remaining monomials,
normalized to total weight one, have geometric mean
$(\prod_i z_i)^{4/a}$ by symmetry. This proves the inequality.
For a posterior of $O$ given $V$, use
$D(\nu\Vert\mu)\ge\mathbb E_\nu g-\log\mathbb E_\mu 2^g$ with
$g=4\mathbb E(f(U)\mid O)$ under the prior. The conditional law of
$U$ given $O$ is unchanged by $V$. The display bounds this divergence
below by four times the corresponding variational expression for $U$.
Maximize over $f$ using the log likelihood ratio, with zeros treated
by limits, and average over $V$.

Condition on the entire $Q$ word and apply the chain-rule argument
of Section 7.4 to the independent groups. With $N=nu$, $r_*$ the total
block log-size of the sparse indices and $J_-$ any sublist, conditional
independence given the hidden word gives

$$
I(H_0^n;J_-)\le H(Q^n)+r_*/4\le3N+r_*/4 .
$$

Here $H_0^n$ denotes the whole hidden word. We have not conditioned
on the masks, which would in general invalidate the contraction.

**Combining different readings.** Suppose on NO a code has sum at
most $B+1$ and every loss at most $\delta_0/(8q)$. Choose a cheapest
sparse encoder, with block log-size at most $r_*/k_0$, and let $J_-$
be all the other sparse indices. Hold these fixed and resample the
chosen observer $q$ times. Independently give each group a color $a$
with probability $\omega_a$. Reveal it in trial $a$ and in each
other trial $c$ with probability $(p_0-\omega_c)/(1-\omega_c)$,
using independent extra coins. Each trial has the right marginal.

Keep every trial's registry and $R^a$. Use the bit returned for
each group by its assigned trial, even if other trials also saw it.
For a table group the correct bit is defined by **that trial's**
controls and the true $Q$. For a group of $G$ it is the bit itself.
A position with any incorrect selected bit or query must have had
an individual error in some trial. Thus the expected fraction of bad
positions is at most $\delta_0/8$.

In each table divide the shared pairs into $w$ bins of $J$ pairs
each. For each color sum the absolute deviations of its counts from
$\omega_a Jm$ in the private groups and from $\omega_a J$ in each
shared bin. Let $\Delta$ be the sum over colors and all $2N$ tables.
The binomial variance bound and the sum-of-squares inequality give

$$
\mathbb E\Delta\le2N\sqrt{qJ}(\sqrt m+w)\le\epsilon_* JN/4 .
$$

The two first-moment bounds permit one fixed public choice of colors
and masks with $\Delta\le\epsilon_*JN$ and mean error at most
$\delta_0/2$. In particular the assignment does not depend on the
data. Each label partitions **whole bins**, so these deviations
control the counts for every possible choice of labels.

As in Section 7.4 use a fully informed encoder across independent
superletters. It sends the $q$ fixed-mask indices at cost at most
$r_*/32$ and simulates the *loss* of $J_-$ at cost at most
$I(H_0^n;J_-)+N$ per superletter, making the combined mean error
less than $\delta_0$. Its total cost is at most
$r_{\rm sim}=4N+9r_*/32$. Repeat the three original encoders and
the fixed coloring. Scale $n,N,r_*,r_{\rm sim},\Delta$ by this same
repetition count from now on.

**Comparing the unions.** In (30)-(34) charge the informed message to
every correction. Replace $e$ by $2n+r_{\rm sim}$, $\lambda$ by
$\lambda-r_*$ and $c$ by $q(2ngl+2N)$. Indeed, four cyclic selectors
still recover every group of $X$ regardless of its color's labels.
Given $X,W,Q$ the original second and third indices can still be
simulated. The combined negative read contains exactly one bit per
group, with positions determined by the disclosed controls. Thus the
same proofs give

$$
\begin{aligned}
\mathbb E(U_+-U_-)
&\le 2(4N-r_*)+7(6N+9r_*/32)+10q(l+1)N+3N\\
&=[53+10q(l+1)]N-r_*/32\le\epsilon_* JN .
\end{aligned}
$$

The signed charge matters again. Replacing actual color counts by
their proportions costs at most $\Delta$ in the comparison: for each
group the union contains the first bit and either zero or one extra
bit, with this last choice constant within each color and bin. Write
$\ell_i^{+,a},\ell_j^{-,a}$ for the labels of trial $a$. For the
coarse test use only the private groups and bound shared gains by
$JwN$. For the fine test share every label list between the two
experiments. The two resulting inequalities are

$$
\begin{aligned}
m\,\mathbb E d_H(S,S')&\le
m\sum_a\omega_a\mathbb E d_H(R^a,{R^a}')+(w+2\epsilon_*)N,\\
\mathbb E\sum_a\omega_a\sum_i d_{\ell_i^{+,a}}(S_i,S'_i)
&\le\mathbb E\sum_a\omega_a\sum_j
d_{\ell_j^{-,a}}(R^a_j,{R^a_j}')+2\epsilon_*N .
\end{aligned}
$$

**Why the colors cannot cancel.** Conditional on $\Theta=(X,Y,W)$
the actual $S$ is uniform product. Change every symbol as in the
first test of Section 5.3, sampling the remaining data independently
given $\Theta$ and the respective words. The weighted mean coincidence
probability is at most $\rho$. By (14), for each negative port and
color we can predict its choice by a permuted positive coordinate,
with total weighted expected error at most $\tau N$.

Let $b_i$ be the total weight of predictions pointing to $i$, for
the given $\Theta$. Change exactly the coordinates with $b_i<1$.
The predicted changes have weighted count $\sum_{b_i<1}b_i$. The
coarse inequality, paying both prediction errors, yields
$\mathbb E\sum_i(1-b_i)_+\le(2\tau+\rho)N\le3\tau N$.
Since $\sum_i b_i=N$ and a nonzero deviation costs at least $1/T_0$,
the expected number of coordinates with $b_i\ne1$ is at most
$6T_0\tau N$. On a coordinate of weight one there are at most $2q$
predictions. Apply the integer-combination property to their counts
minus one in each color. There is exactly one prediction of every
color. Keep these and complete a bijection from negative to positive
ports separately in each color. The total weighted prediction error
is now at most $7T_0\tau N$.

Only now share all labels in the fine test. Their entropy is at most
$2qngl$; conditional uniformization as in Section 7.3 costs at most
$\zeta N$ edits per positive word. At each positive coordinate form
the weighted sum of the three-entry difference vectors in (10) for
the corresponding negative ports and predicted permutations. It has
sum zero. If any color has unequal labels, the weighted vector cannot
vanish: each entry before weighting is an integer of magnitude at most
$w<D_0$. Its largest entry is then at least $1/T_0$. Choose the
corresponding perfect matching. Every ideal symbol changes, so the
private cost $m$ cancels as in Section 5.3. Replacing the positive
words costs at most $2(m+w)\zeta N$. In the small negative terms
each prediction now costs, in weighted aggregate, at most
$(7T_0\tau+\zeta)N$ errors per word, since each color uses a bijection.
The expected number of coordinates mismatched in **any** color is
therefore at most

$$
T_0[2\epsilon_*+2(m+w)\zeta+2w(7T_0\tau+\zeta)]N
<3T_0\epsilon_*N<16\alpha N .
$$

Yet even one color contradicts Lemma 3: its bijection depends only
on the data arrays, independent of the true challenges. This proves
the NO separation. The per-terminal OR construction amplifies it
without changing the number of encoders. $\square$

### 7.6. A fixed interior distortion and strictly positive laws

**Interior theorem.** With three separate encoders and one decoder,
the minimum unweighted sum at expected distortion $1/2$ satisfies
(1) in each of the following models:

* a strictly positive dyadic joint law on the observations and a
  binary joint loss;
* a full-support dyadic hidden law, strictly positive dyadic observation
  kernels independent given the hidden letter, and a binary loss on
  the hidden letter and reproduction.

The target is strictly above a distortion achievable at finite rate.
In particular the construction does not just add an unavoidable error
of $1/2$. The order of operations is crucial: **amplify first**, then
move the target into the interior.

**An addressed bit.** Return to the original three-encoder construction
of Theorem 7. Group $k$ clean letters and take the OR $d_k$ of their
losses. In YES the cost is $kB$. In NO every code of rate at most
$R=k(B+1)$ has mean $d_k>\delta_0$, by flattening. Choose dyadics
$0<\sigma\le\delta_0/8$ and $\varepsilon>0$, and a power of two $L_0$,
such that

$$
L_0\ge256(R+1)/\delta_0^2,\qquad
3(1+2ku)\varepsilon\le\sigma/4 .
$$

Independently at each grouped letter, give encoder 1 a vector $H$
of $L_0$ independent fair bits. Give encoder 2 an independent uniform
address $I\in\{1,\ldots,L_0\}$ and an independent skip bit $J_s$
of mean $\sigma$. The decoder returns the old reproductions and a
bit $G_s$. Success requires success of the base check **and** either
$J_s=1$ or $G_s=H_I$. Encoder 1 does not know the address.

For the joint-loss model replace each terminal's grouped base view
independently by a uniform member of its alphabet with probability
$\varepsilon$, leaving the added fields intact. Write the views
as $(X_1,Y_1),(X_2,W_2),(W_3,Q_3)$ besides the added fields. Evaluate
$d_k$ on $(X_1,Y_1,W_2,Q_3)$ even when duplicates disagree. This is
a loss on the observations themselves. Simultaneous replacement gives
full support. In the remote model include the clean base and the
added fields in the hidden letter. Replace each **entire** local view,
including its added fields, independently as above. Evaluate the loss
on the true hidden letter. These are positive conditionally independent
kernels. All uniform replacements are dyadic by the alphabet sizes.
Sending the views raw gives zero loss in the first model and loss at
most $3\varepsilon$ in the second: absent replacement all true fields
are known and any registry with its correct reads suffices.

**YES.** Use the clean code on the observed base views in each
component, ignoring the added fields and guessing zero. The helper
and decoder use the identical registry rule on the entire observed
challenge word. For any tested site it suffices to protect that site
and its matched partners for both signs in each component. At most
$1+2ku$ sites are involved. The local XORs then cancel, the negative
read is correct and the partner read reveals the positive probe.
Changes farther away may change the registry, but labels still match
on every edge for the observed challenges. The loss tests the
**returned** registry, not the registry that would have been chosen
without noise. Thus at rate $kB$ the mean loss is at most

$$
(1-\sigma)/2+3(1+2ku)\varepsilon\le1/2-\sigma/4 .
$$

This estimate is independent of the unknown witness length.

**NO.** Consider a length-$n$ code of sum at most $R$. Realize the
replacements by independent tapes of indicators and replacement values.
Fix the tapes and all added fields. What remains is a deterministic
code on the clean grouped source: each terminal can generate its
modified view locally. Its clean base failure exceeds $\delta_0$.
Average back. For the joint-loss model the checked letter differs from
the clean one with probability at most $3\varepsilon$. This comparison
uses the *same actual reproduction* for both checks. Hence in either
model the actual mean base failure $p$ exceeds $\delta_0-3\varepsilon$.

It would be wrong to multiply $1-p$ by an unconditional guessing
probability. The decoder might select just the easy bits. Let $C$
contain the clean base word and replacement tapes. The first index
$M$ is a function of $(C,H^n)$; the other two are functions of
$(C,I^n,J_s^n)$. Given $C,M,I^n,J_s^n$ the base failure indicator
$F_t$ and the guess are known. The posterior of $H^n$ is the one
given just $C,M$. By the variation bound of Lemma 3 and the independent
uniform address, the mean absolute bias $a$ of the addressed bit from
fair under this conditioning satisfies

$$
a\le\sqrt{\frac1{nL_0}\sum_{t,i} I(H_{t,i};M\mid C)}
\le\sqrt{\frac{H(M\mid C)}{nL_0}}
\le\sqrt{R/L_0}\le\delta_0/16 .
$$

The second inequality uses independence of the bits given $C$, not
independence of their posteriors. Conditional loss is at least
$F_t+(1-F_t)(1-J_{s,t})/2$ minus the conditional bias. Averaging gives

$$
\bar d\ge\tfrac12+\tfrac12(p-\sigma)-a>\tfrac12+\delta_0/4 .
$$

This leaves room for vanishing slack in the target. The limiting
minimum is at least $k(B+1)$ on NO and at most $kB$ on YES. Choose
$k>2E$ and compare to $k(B+1/2)$. This is a gap per grouped letter,
not an identity for OR losses at positive distortion. $\square$

### 7.7. A computable case: independent observations

It is the overlap of the observations, not just the joint loss, that
matters in Theorem 7. Suppose the $m$ observed memoryless sources
$X_1,\ldots,X_m$ are independent, the encoders are separate and a
common decoder reproduces under $d$ bounded joint losses. At feasible
rational targets, for rational laws and loss tables, the minimum sum is
computable. It is the minimum of

$$
\sum_{i=1}^m I(X_i;U_i\mid Q)
$$

over time sharing $Q$ independent of the sources, conditional laws
$\prod_i p_i(u_i\mid x_i,q)$ and a reproduction function of
$(Q,U_1,\ldots,U_m)$ meeting the expected losses. One may take

$$
|\mathcal U_i|\le|\mathcal X_i|+d+1,\qquad
|\mathcal Q|\le m+d+1.
$$

For the converse choose a uniform random position $Q$, take $U_i$
to be encoder $i$'s whole message, and reproduce the actual decoder
output at that position. Conditional on $Q$ the pairs $(X_i,U_i)$
are independent. For each source, independence in time gives
$\sum_t I(X_{i,t};U_i)\le I(X_i^n;U_i)\le H(U_i)$.

Conversely at each time-sharing value use independent covering
codebooks at rates just above the individual informations. An
independent trial word has conditional typicality probability
$2^{-n(I(X_i;U_i)+o(1))}$ at the chosen value, up to arbitrarily
small tolerance in the exponent. With high probability every encoder
finds a jointly typical pair. To see why the joint loss is respected,
choose the first qualifying word using a rule invariant under common
coordinate permutations. Over the design and sources, conditional
on their separate types the pairs are independently uniformly ordered.
The joint frequencies therefore concentrate at the product of these
types by sampling without replacement. The sum of the absolute
deviations of the bounded losses from their target expectations thus
tends to zero in mean. Averaging fixes one design for all constraints;
time sharing gives the conditional formula.

For each $q$ and one encoder at a time preserve the source marginal
($|\mathcal X_i|-1$ numbers), its conditional entropy and all $d$
losses while holding the other pairs fixed. These numbers are averages
over $u_i$. Convex combinations in dimension $p$ need at most $p+1$
points, giving the first bound. Preserve the $m$ rates and $d$ losses
when reducing the time-sharing alphabet. The resulting compact sets
also justify taking limits with vanishing distortion slack. For each
of finitely many decoder functions the constraints are now rational
polynomial conditions. Section 2.1 applies. In Theorem 7 the same
table $X$ is observed twice: the required product law fails.

## 8. Feedback and one-sided adaptation

Granting the transmitter both past outputs changes the optimization.
The no-feedback theorem cannot give a converse for this larger class
of strategies. In particular, a matching chosen from past observations
may now depend on the very challenges it is meant to check.

**Theorem 8 (full output feedback).** In a finite two-receiver
memoryless broadcast channel with dyadic **joint** law, let the input
at time $i$ be an arbitrary function of the independent private
messages and **both** output histories through $i-1$. Each receiver
still sees only its own output. The private sum satisfies (1) under
A, M and Z separately. The construction gives

$$
\begin{array}{ll}
\text{YES:}& C_\Sigma^{\rm Z}=C_\Sigma^{\rm M}=C_\Sigma^{\rm A}=B,\\
\text{NO:}& C_\Sigma^{\rm Z}\le C_\Sigma^{\rm M}
             \le C_\Sigma^{\rm A}\le B-\delta .
\end{array}
$$

There are two new ideas. A random linear observation at receiver 1
limits how much the input tables can adapt to data not known there.
An additional pair of ports lets a fresh random challenge constrain
a later, encoder-supplied registry. We will need an entropy bound on
the fresh challenges, not independence of the claims.

### 8.1. Sending a challenge into the future

Apply the clock substitution of Section 6.1, with $g$ generators
after substitution. At a site let $z$ be a **claimed** challenge
chosen by the encoder. The original $g$ pairs of ports use this
challenge and the encoder's registry. Add one new type of port with
positive label $(\star,Z^\circ)$ for a fresh channel-generated
challenge and negative label $(\star,z)$. These labels are distinct
from all ordinary labels, even on local failure. With $s$ from the
modified words, take $s2^{-b}\le\eta/8$ and replace the constants in
(7) by

$$
G=g+1,\qquad \alpha=\frac{\eta}{64Gs},\qquad
\delta=\left(\frac{\eta}{64s}\right)^2 .
$$

Enumerate the enlarged alphabet of $L$ labels. Use (8)-(10) with
$w=4L$ and

$$
\begin{aligned}
\zeta&=\alpha/[16(m+w)],&
P&=\left\lceil\max\{b,(5+2l)/\zeta^2\}\right\rceil,\quad u=GP,\\
J&=\left\lceil4(64+24l)/\alpha\right\rceil,&
p&=uF+1,\qquad B=p+uh .
\end{aligned}
\tag{35}
$$

The encoder supplies $z$, a registry, $u$ negative selectors $R$,
$u$ tables $\widehat X$ and payloads $T,U$ of $p,uh$ bits. The channel
draws independent fair bits for $u$ tables $X$, a binary $p$-by-$uF$
matrix $K$ and $Q=(Z^\circ,S)$ consisting of the fresh challenge and
$u$ positive selectors. Write $A$ for the positive probes of $X$ at
$S$, and $D$ for the negative probes of $\widehat X$ at $R$. The outputs
are

$$
\begin{aligned}
Y_1&=(X,K,L_1), & L_1&=T\oplus K\widehat X,\\
Y_2&=(Q,D,L_2), & L_2&=U\oplus A .
\end{aligned}
\tag{36}
$$

The matrix acts on the flattened table array over the binary field.
These finite operations specify a dyadic joint kernel. The two
receivers see different functions of the **same** fresh tables.

**YES.** Repeat the entire $q$-layer witness of Section 6.1 as a
superblock, $k$ times. Use the **preceding whole superblock's** fresh
challenges for the current claimed word, with a fixed initial word.
All registry entries, even for endpoints in future layers, can thus
be prepared before the superblock. On ordinary nonwrap edges copy the
earlier $X,S$ to $\widehat X,R$ at the matched head. For the extra
ports copy from the corresponding position one superblock earlier.
Use fixed fillers at unfilled heads. All copies are strictly causal.

Receiver 1 reproduces $\widehat X$ from its own past tables and recovers
every $T$. Receiver 2 pairs each available later $D$ with the earlier
masked chunk in $L_2$, without needing the registry. Freeze ordinary
payloads in the last layer of each superblock and extra-type payloads
in the final superblock. The zero-error rates are
$p$ and $uh-gPh/q-Ph/k$. Let $q,k$ grow independently. Neither is a
parameter of the channel.

### 8.2. What the first receiver forces

Use whole words except when a time index is displayed. Put $N=nu$,
$C=(M_1,K^n)$ and $\Theta=(C,X^n,\widehat X^n)$. For any adaptive
code,

$$
\begin{aligned}
I(M_1;Y_1^n)&\le np-H(L_1^n\mid C,X^n),\\
I(M_2;Y_2^n)&\le I(M_2;D,L_2\mid C,Q)\\
 &\le H(D\mid C,Q)-H(D\mid L_2,C,Q,M_2)\le Nh .
\end{aligned}
\tag{37}
$$

The first line uses independence of $X^n,K^n$ from $M_1$. For the
second, $M_2$ is independent of $C,Q$. Given $C,M_2,Q$ and the past
tables, replay both past outputs. The current payload and all probe
positions are now fixed, while the current table is still fresh.
Thus $H(L_2\mid C,M_2,Q)=Nh$, by the chain rule. This cancels the
possible $Nh$ bits of masked output in the upper entropy.

Suppose the information sum in (37) is at least $n(B-\delta)$.
Then $H(L_1^n\mid C,X^n)\le n\delta$. We claim

$$
e:=H(\widehat X^n\mid C,X^n)\le5n\delta .
\tag{38}
$$

To prove it, take a single pair $(T,E)$, where $E$ is a $uF$-bit
vector, independent **as a pair** of a fresh matrix $K$. With the
same pair and an independent matrix $K'$ the XOR of the two masked
outputs is $(K+K')E$. The sum matrix is injective except with probability
at most $(2^{uF}-1)2^{-p}<1/2$, by a union bound over nonzero vectors.
The two masked outputs given the matrices therefore have joint entropy
at least $H(E)/2$, and at most $2H(T\oplus KE\mid K)$. In particular
$H(E)\le4H(T\oplus KE\mid K)$.

Apply this at time $i$ with $E=\widehat X_i$, conditionally on
$M_1,X^n,K^{i-1},L_1^{i-1}$. The current matrix is still independent
of these data and the current input. First disclose $L_1^n$ when
bounding $e$, then drop conditioning to obtain

$$
\begin{aligned}
e&\le H(L_1^n\mid C,X^n)
   +\sum_i H(\widehat X_i\mid M_1,X^n,K^{i-1},L_1^{i-1})\\
 &\le H(L_1^n\mid C,X^n)
   +4\sum_i H(L_{1i}\mid M_1,X^n,K^i,L_1^{i-1})
 =5H(L_1^n\mid C,X^n).
\end{aligned}
$$

Only in the last equality did we insert the independent future
matrices. Conditioning instead on future **inputs** would not be
legitimate. Nor does (38) say that the entire adaptive input word
can be guessed with small error.

### 8.3. What can be shared by two trials

The selector and label controls cost at most
$H(\Lambda,R)\le c_0N$, $c_0=2+2l$. Since $X^n$ is independent of
$(M_2,Q,C)$, and $D$ is a function of $\widehat X,\Lambda,R$,

$$
I(M_2,Q;\Theta\mid C)\le e,\qquad
I(D;M_2\mid C,Q)\le e+c_0N .
\tag{39}
$$

The second line of (37) is within $n\delta$ of its ceiling.
Subtracting $H(D\mid C,Q,M_2)$ from
$Nh+H(D\mid L_2,C,Q,M_2)$ and using (39) yields

$$
H(L_2\mid D,C,Q,M_2)\le(7+c_0)N .
\tag{40}
$$

Also $H(Z^{\circ n}\mid\Theta)\ge nb-e$ and
$H(S\mid\Theta,\Lambda)\ge2N-e-2nGl$. Couple $S$ to an ideal
uniform product word $V$ independent of $(\Theta,\Lambda)$ at cost
at most $\sqrt{N(e+2nGl)}\le\zeta N$ by Lemma 3. Generate $V$ from
$(S,\Theta,\Lambda)$ alone, not using any further knowledge of $M_2$.

For each comparison in Section 5.3 share $\Theta$ between the trials.
Couple the two ideal words as there, sharing $\Lambda$ only for the
fine comparison. Draw the control tuples $(Q,\Lambda,R)$ and
$(Q',\Lambda',R')$ by the corresponding conditional kernels. Call
their concatenation $L_0$. Complete the two histories by drawing
$M_2,M_2'$ independently given $\Theta,L_0$, each from its law given
$\Theta$ and **its own** tuple. By the construction of $V$ these are
consistent histories with the required one-trial marginals.

Neither second message need be independent of the table tape after
conditioning. Instead, $H(L_0)\le2(3+c_0)N$ since $b\le u$, and

$$
\begin{aligned}
I(X;L_0,M_2,M_2'\mid C)
&\le H(L_0)+I(\Theta;M_2,M_2'\mid C,L_0)\\
&\le H(L_0)+I(\Theta;M_2\mid C,L_0)+I(\Theta;M_2'\mid C,L_0)\\
&\le3H(L_0)+2e\le(28+6c_0)N .
\end{aligned}
\tag{41}
$$

The middle line uses conditional independence of the two draws given
$\Theta,L_0$. The next uses (39) on each marginal, charging $H(L_0)$
for the extra conditioning each time.

### 8.4. Replaying two histories

Let $U_+$ and $U_-$ again count the unions of positive and negative
read positions. For the lower bound **remove** $\Theta$ from the
conditioning: it contains the unknown tape $X$. Before disclosing
the two messages and controls, $H(X\mid C)=NF$. After disclosure
the loss is bounded by (41). Given also $L_2,L_2'$, only $NF-U_+$
further bits are needed. Indeed, given the preceding tables, replay
both histories in order. Each encoder input is fixed before the
current table is read. Subtract the two current payloads to recover
the union of the selected positions, and fill in the unread bits.
This is a conditional support bound, even though conditioning need
not leave a uniform tape.

It follows that $H(L_2,L_2'\mid C,M_2,M_2',Q,Q')$ is at least
$\mathbb E U_+-(28+6c_0)N$. In reverse, disclose both sets of labels
and negative selectors at cost $2c_0N$. The two $D$ words read the
**same** $\widehat X$, so they cost at most $\mathbb E U_-$ bits.
Use (40) for each residual. Thus

$$
\mathbb E(U_+-U_-)\le(42+10c_0)N\le\alpha JN/4 .
\tag{42}
$$

Divide by $J$, use the coarse or same-label union formula and replace
both positive words by their ideal versions at cost at most
$2(m+w)\zeta N$. This proves (11)-(12). The resulting bijection
depends on $\Theta$, not separately on the controls.

### 8.5. How the fresh challenge tests the claimed one

The claimed word need not have any entropy at all. It is the fresh
word that has entropy at least $nb-5n\delta$ given $\Theta$. Couple
it conditionally to a word uniform given $\Theta$ at expected distance
at most $n\sqrt{5\delta}$. Given $\Theta$, decompose the matching of
copies as in Lemma 3. In each component repair all cross-type links
before looking at the challenges. Write $d_1,d_0$ for ordinary and
extra-type mismatches after repair. The extra-type permutation
transports the uniform word to within $d_0$ plus the coupling distance
of the claimed word.

At most $sd_1$ roots are spoiled by bad ordinary edges or local
failures. Each edit of the transported word can affect at most two
endpoint comparisons per tested word. Counting the necessary
collisions in a NO action gives

$$
\eta n\le s\mathbb E d_1+2s\mathbb E d_0
             +sn2^{-b}+2sn\sqrt{5\delta}.
\tag{43}
$$

Hence $\mathbb E(d_1+d_0)\ge\eta n/(4s)$. Summing over $P$ components
requires at least $16\alpha N$ mismatches, contradicting (13).
The information sum is therefore below $n(B-\delta)$ on every NO
block. The decoding inequality gives the average-error converse.
Independent copies in parallel and serialization ignoring within-group
feedback give scaling exactly as for the strictly causal relay.
This proves Theorem 8. $\square$

This is one joint encoder with feedback, **not** two independent
encoders sharing a multiple-access output, and not two terminals each
trying to learn the other's message.

### 8.6. A prediction test for two-way and multiple-access channels

Now the tables are neither fresh channel noise nor an adaptive
broadcast input. They belong to a sender who commits to a whole word.
The other sender earns a large payload by predicting a table reading
**before** seeing the current output. This gives two deterministic
models with the same converse.

**Theorem 8A (one adaptive sender).** Sum capacity satisfies (1) under
average, maximal and zero error separately in each of these models:

1. A deterministic two-way channel. Terminal A sends a word depending
   only on $M_A$. Terminal B can use $M_B$ and its whole strictly past
   observation. Each terminal decodes the other's message using its own.
2. A deterministic multiple-access channel. One receiver decodes both
   messages. Encoder A has no feedback; B sees the receiver's **entire
   past output** noiselessly. There is no separate private observation.

In particular the second assertion concerns the ordinary unweighted sum,
unlike Section 6.5. In neither model is A allowed to adapt.

**Parameters and channel.** Use the clocked test of Section 6.1 and
its ordinary registry, with no extra type. For the resulting $g,s$
choose $b\ge1$ with $s2^{-b}\le\eta/8$, and put
$\alpha=\eta/(64gs)$, $\delta=(\eta/(64s))^2$. Compute the label
alphabet and (8) using these constants. Set

$$
\begin{aligned}
c&=5+2l,\qquad \zeta=\alpha/[512(m+w)],\\
P&=\lceil\max\{b,c/\zeta^2\}\rceil,\qquad u=gP,\qquad N=nu,\\
J&=\lceil 8(22c+10)/\alpha\rceil,\quad F=J(4m+2w),\quad h=J(m+w),\\
L_b&=uh+\left\lceil3((3+uh)/\delta)^2\right\rceil .
\end{aligned}
$$

A supplies $u$ positive tables $W$ and $u$ negative tables $X$.
B supplies a challenge $Z$, registry, selectors $S,R$, a prediction
$G_b$ of $uh$ bits and a bonus word $T$ of $L_b$ bits. Let $P_+$
be the positive reads of $W$ at $S$ and $P_-$ the negative reads of
$X$ at $R$ under the corresponding labels. Call $P_-$ the pilot.
The bonus output is

$$
T'=\begin{cases}
T &\text{if }G_b=P_+,\\
0^{L_b}&\text{otherwise}.
\end{cases}
$$

In the two-way channel A receives $(Z,S,T')$ and B receives $(W,P_-)$.
In the multiple-access channel B also supplies $uh$ free bits $U$.
The common output is

$$
Y=(W,Z,S,T',V_b),\qquad V_b=U\oplus P_- .
$$

Use $\nu=0$ for two-way and $\nu=1$ for multiple access. The printed
benchmark is $B_\nu=uF+b+2u+L_b+\nu uh$. In YES we prove a zero-error
supremum **at least** $B_\nu$; in NO the average-error sum is at most
$B_\nu-\delta$. No equality in the two-way YES branch is required.

**YES: reverse the clock.** Use $q$ layers in decreasing order, so
each nonwrap negative head precedes its positive tail. A sends $W$
freely and copies the tables into their matched positions in $X$.
This can be planned from $M_A$ alone. B chooses $Z,S$ freely, fills
truthful registries and copies $S$ to the matched $R$. It learns each
earlier pilot directly in the two-way channel, or by subtracting
its own earlier $U$ in the multiple-access channel. These pilots give
every current prediction except at the wrap layer. Freeze only the
bonus there. The two-way receivers read their data directly. The
common decoder sees $W,Z,S$, hence can reconstruct the agreed
registries, $X,R$ and every pilot, even at the wrap. All $U$ are
usable. The loss is $L_b/q$ and $q$ is arbitrary.

**Information budget.** Use whole words. Let $f$ be the mean fraction
of failed predictions. A correction $E$ comprises the failure bitmap
and the true positive reads at failed times. Thus

$$
H(E)\le n[h_2(f)+fuh],\qquad
H(T')\le n[h_2(f)+(1-f)L_b].
$$

For two-way put $I_A=I(M_A;W,P_-\mid M_B)$ and
$I_B=I(M_B;Z,S,T'\mid M_A)$. For multiple access put
$I_A=H(Y\mid M_B)$ and $I_B=H(Y\mid M_A)$. In that case
$I_A+I_B-H(Y)=I(M_A;M_B\mid Y)\ge0$ by message independence and
determinism of the whole transcript. In both models

$$
\begin{aligned}
I_A&\le NF+H(E),\\
I_B&\le H(Z,S\mid M_A)+\nu Nh+n[h_2(f)+(1-f)L_b].
\end{aligned}
$$

For the first inequality give $M_B,E$, the $Nh$ pilot bits and
the $N(F-h)$ unread positive bits in chronological order. Run B's
encoder. Its current prediction, corrected using $E$, gives the
selected positive bits. Fill in the remaining table bits. This
reconstructs the next observation, including $T',V_b$ when present,
so B's next input is known. We never infer success from a possibly
zero bonus. For the second inequality use the output alphabets;
in multiple access $W$ is fixed by $M_A$.

Suppose in NO that $I_A+I_B\ge n(B_0-\delta)$ in the two-way case
or $H(Y)\ge n(B_1-\delta)$ in the multiple-access case. Writing
$d=nb+2N-H(Z,S\mid M_A)$ gives

$$
d/n+f(L_b-uh)\le\delta+2h_2(f).
$$

First $f\le3/(L_b-uh)$. Since $h_2(f)\le3\sqrt f$, we have
$h_2(f)+fuh\le(3+uh)\sqrt f\le\delta$. The entropy bound follows
from $-f\ln f\le\sqrt f$ and $-(1-f)\ln(1-f)\le f$. Consequently

$$
d\le3n\delta,\qquad H(E)\le n\delta,\qquad I_A\ge NF-n\delta .
$$

The last bound uses $I_B\le nb+2N+\nu Nh+nL_b$ directly.

**Sharing only the nonadaptive message.** Put
$L_*=(Z,S,R,\Lambda)$, retaining the unreplicated labels. Then
$H(L_*)\le cN$ and $2N-H(S\mid M_A,\Lambda)\le3n\delta+2ngl$.
Couple $S$ conditionally on $(M_A,\Lambda)$ to a product-uniform
word $V$ independent of that pair, at mean distance at most $\zeta N$
by Lemma 3. Generate $V$ using just $(M_A,\Lambda,S)$. In repeated
trials share $M_A$, couple the ideal words, and complete each control
tuple by its conditional law, sharing the labels when the fine test
requires it. Draw B's messages independently given $M_A$ and the
control tuples, each using only its own tuple and $M_A$. This gives
the correct marginal experiment in each trial. Crucially both $W$
and $X$ are the **same words** in all trials.

**Four trials recover the entropy budget.** In multiple access the
receiver alphabet and the lower bound on $H(Y)$ immediately imply
$H(W)\ge NF-n\delta$. In two-way the pilot might itself carry
information. Use four trials conditional on $M_A$, adding $0,1,2,3$
cyclically to every symbol of one ideal word. Let $\mathcal L$
comprise the four control tuples. In trial $a$, write $J_t^a$ for
the positive positions read at time $t$ and $D_t^a=W_{t,J_t^a}$
for their values. The sets are fixed given $\mathcal L$. Then

$$
\begin{aligned}
N(F-h)-(4c+2)N
&\le H(W\mid P_-^a,M_B^a,E^a,\mathcal L)\\
&\le\sum_t H(W_{t,(J_t^a)^c}\mid W^{<t},D_t^a,\mathcal L).
\end{aligned}
$$

The first inequality subtracts the pilot length, correction entropy
and all four control costs from $H(W,P_-^a\mid M_B^a)\ge NF-n\delta$.
For the second use chronological replay: given the conditioning on
the first line and all earlier $W$ tables, the corrected current
prediction determines $D_t^a$. Apply the chain rule and then drop
the remaining conditioning.

At fixed $\mathcal L$ order the bits by time and then within each
slot. Define a bit's deficit to be one minus its conditional entropy
given all earlier bits in this order. The deficits of the unread
bits sum to at most their count minus the conditional entropy above,
since that entropy also conditions on later selected bits in the
slot. Each bit is unread in at least one trial unless its port has
a selector error in some trial: the private chunks are distinct and
selectors 0 and 1 read opposite shared bits even at different labels.
There are at most $4\zeta N$ exceptional ports in expectation. Sum
over trials, average and remove the conditioning on $\mathcal L$.
In either model,

$$
NF-H(W)\le(16c+8)N+4F\zeta N
\le(16c+8)N+\alpha JN/32 .
$$

**Two trials compare the readings.** Use the two couplings of
Section 5.3 with $\Theta=M_A$. Write $L_0=(L_*,L_*')$ for the two
control tuples together. As in (41), conditional independence of
the two B messages given $M_A,L_0$, and independence of the original
message pair in each marginal, give

$$
I(W;M_B,M_B',L_0)
\le H(L_0)+I(M_A;M_B\mid L_0)+I(M_A;M_B'\mid L_0)
\le3H(L_0)\le6cN .
$$

The two pilots cost at most $\mathbb E U_-$ bits given the controls,
since they read a common $X$. The corrections cost at most $2N$.
Supply just the $W$ bits outside the positive union. Replaying B's
two histories chronologically and correcting the predictions
recovers that union, even if a single past error changed every later
choice. Thus the additional cost is at most $NF-\mathbb E U_+$.
Combining these bounds gives

$$
\mathbb E(U_+-U_-)\le(22c+10)N+\alpha JN/32\le\alpha JN/4 .
$$

After division by $J$, replacing the two positive selector words
by their ideal versions costs at most $2(m+w)\zeta N$. The coarse
and fine union formulas now give (11)-(12). The resulting matching
depends on $M_A$ alone. Yet $H(Z\mid M_A)\ge nb-3n\delta$.
Coupling conditionally to a uniform challenge word costs at most
$n\sqrt{3\delta}$ edits on average. Decomposing the matching at each
$M_A$ and counting collisions as in Lemma 3 requires at least
$16\alpha N$ expected mismatches, contradicting (13).

Use the two conditional decoding inequalities for the two-way channel
and the joint decoding inequality against $H(Y)$ for multiple access.
The NO upper bounds follow. Parallel codes and serialization ignore
within-group observations at B and leave A nonadaptive. Theorem 1
therefore applies to all three error conventions. $\square$

## 9. Two relays: a different proof by saturation

Return to the operational broadcast problem of Section 4. In contrast
to Section 6 the two observations may now be independent conditional on
the input. What matters is that the relays compress them **separately**.

Use the product of the two marginals of a broadcast channel $W$ as
the first hop. The source sends one message and has no direct link to
the destination. Relay $i$ maps its own length-$n$ observation $Y_i^n$
to $J_i$ with $\log|\mathcal J_i|\le nc_i$. The destination sees
$(J_1,J_2)$. Let $D_W(c_1,c_2)$ be this primitive diamond capacity.
The $c_i$ are nonnegative rational bit budgets.

### 9.1. A feasibility oracle hidden in the diamond

**Theorem 9 (quantitative saturation).** Put $s=c_1+c_2$,
$D=D_W(c_1,c_2)$ and $\Delta=s-D$. Then $D\le s$ and the closed
private-message broadcast region contains a pair $0\le R_i\le c_i$
with

$$
R_1+R_2\ge D-K\Delta^{1/4},\qquad
K=2(8+\lceil\log|\mathcal Y_1|\rceil+\lceil\log|\mathcal Y_2|\rceil).
\tag{44}
$$

In particular,

$$
D_W(c_1,c_2)=c_1+c_2
\quad\Longleftrightarrow\quad
(c_1,c_2)\in\mathcal C(W).
\tag{45}
$$

Consequently saturation is undecidable and the diamond capacity
satisfies (1), already for integer link budgets, under average or
maximal error.

**From broadcast to the diamond.** The index sizes bound the sum
from above. Split a uniform source message into two independent
indices and use a broadcast code. Forward the local decisions. Take
rates approaching the desired pair from below, trimming message sets
to fit each link by choosing subsets with no larger average error.
The latter choice is possible by averaging over uniform subsets
independently on the two sides.

**From the diamond to broadcast.** Take reliable codes of rates
approaching $D$. By the decoding bound and data processing,
$I(X^n;J_1,J_2)\ge nD-o(n)$. Write
$d_n=s-I(X^n;J_1,J_2)/n$. The link ceilings give
$0\le d_n\le\Delta+o(1)$ and

$$
\begin{aligned}
H(J_1,J_2)&\ge n(s-d_n),&
H(J_1,J_2\mid X^n)&\le nd_n,\\
H(J_i)&\ge n(c_i-d_n),&
I(J_1;J_2)&\le nd_n .
\end{aligned}
\tag{46}
$$

The tempting choice of $J_1,J_2$ as broadcast auxiliaries has a
defect: they depend on the very noise they would be used to predict.
Keep the law of $(J_1,J_2,X^n)$ but pass $X^n$ through a **fresh**
broadcast channel, conditionally independent of the indices given
$X^n$. We claim

$$
H(J_i\mid\widetilde Y_i^n)
\le n(4+\lceil\log|\mathcal Y_i|\rceil)d_n^{1/4}.
\tag{47}
$$

For fixed $x,j$ of positive joint probability the original observation
law given $(x,j)$ is the product output law given $x$ conditioned on
the event that its relay returns $j$. Its divergence from that product
law is $-\log\Pr(J_i=j\mid X^n=x)$. Couple the two by the sequential
construction in Lemma 3. Average over $x,j$. The resulting mean fraction
of disagreements $t_i$ satisfies

$$
t_i\le\sqrt{(\ln2)H(J_i\mid X^n)/(2n)}\le\sqrt{d_n}.
$$

The old word determines $j$. Given the fresh word, the mismatch
indicator vector and the old symbols at mismatches suffice to reconstruct
the old word. Their entropy cost is at most
$n[h_2(t_i)+t_i\log|\mathcal Y_i|]$. Use $h_2(t)\le4\sqrt t$:
$-t\ln t\le(2/\mathrm e)\sqrt t$ and $-(1-t)\ln(1-t)\le t$.
Since $t_i\le\min(1,\sqrt{d_n})$, this proves (47). Only the
$(J_i,\widetilde Y_i^n)$ marginal is used, so these couplings can be
made separately for the two bounds. At saturation the conclusion is
small *conditional entropy per use*, not necessarily a small probability
of incorrectly guessing the whole old index.

The fresh channel gives the required conditional independence for
the inner bound of Section 4.1. Each individual information is at
most $nc_i$, and the block sum bound is

$$
H(J_1,J_2)-\sum_i H(J_i\mid\widetilde Y_i^n)
\ge n(s-d_n)-nK d_n^{1/4}.
$$

The sum score is no larger than the sum of the individual bounds.
If nonnegative, split it between them; otherwise use the origin.
Take a convergent subsequence in the compact rate rectangle. This
proves (44), including the axes. At saturation the point can only be
$(c_1,c_2)$, proving (45).

**Why the conclusion is numerical.** Downward closure and a computable
box, for instance $[0,\lceil\log|\mathcal X|\rceil]^2$, hold for
the broadcast region. Its sum is approachable from below by (6)
and not computable by Input B. Apply the grid argument of Theorem 1
to (45). No effective bound on the deficit of an individual unsaturated
diamond was used.

Packaging $t$ uses of the broadcast hop and multiplying **both** link
budgets by $t$ gives capacity $tD_W(c_1,c_2)$: flatten the block
compressors in one direction, use the scalar codes at lengths $tn$
in the other. Padding the source input to a multiple and ignoring
the surplus observations handles intermediate lengths. A common
denominator converts rational budgets to integers, preserving
saturation, and further integer grouping gives (1). Finally, for a
single message, keeping a better half of the messages changes rate
by at most $1/n$ and maximal error to at most twice the average.
This proves the two error statements. $\square$

**What a supplied broadcast gap buys.** Suppose a separate reduction
provides the promise $C_\Sigma(W)\ge B$ versus $C_\Sigma(W)\le B-4$
for an integer $B\ge4$. Print all nonnegative integer splits of
$s=B-2$. On the high side, round down a broadcast pair of sum
greater than $B-1$ and use downward closure. Some split saturates.
On the low side (44) gives, at every split,

$$
\Delta+K\Delta^{1/4}\ge2,\qquad \Delta\ge K^{-4}.
\tag{48}
$$

Indeed a smaller $\Delta$ would make both terms less than one.
This is a finite list of alternatives, not a computation selecting a
good split from an unknown code. The numerical conclusion of Theorem 9
does not require this additional promise.

**Two distinctions.** The saturation proof never lets a relay see
the other relay's observation. And the destination sees only the
rate-limited indices, not an uncompressed observation as side
information. Removing either condition would break the reverse
argument. Theorem 6 is not a consequence of fusing nodes in Theorem 9.

Nor does (45) say that diamond capacity depends only on the marginal
channels. For example, given a bit $X$, send a fresh fair bit $K$
to one arm and $K\oplus X$ to the other. At two unit links the
destination recovers $X$ exactly. Replacing this hop by the product
of its marginals reduces capacity from one to zero. Neither diamond
saturates the two-bit budget.

### 9.2. Equal integer pipes, full support and a strict last cut

Even on a strictly positive dyadic product hop with equal integer links,
there is no semidecision of **nonsaturation**. This remains true when
one input distribution makes the link sum strictly smaller than every
other cut. Thus neither an irregular support nor an uncertainty about
which cut is smallest explains Theorem 9.

First it suffices to recover the ordinary broadcast sum $S$ on strictly
positive dyadic marginals. Indeed, arbitrary rational rows can be
approximated effectively by such rows: smooth by a little uniform mass
and round on a sufficiently fine dyadic grid preserving the row sums.
The modulus of Section 4.2 transfers any requested accuracy.

Put $m=\lceil\log|\mathcal X|\rceil$ and $L=8m+1$. Add $L$ independent
parallel input symbols in the cyclic group of order eight. Each is
received by both arms with independent additive noises of law

$$
(32,16,8,4,1,1,1,1)/64.
$$

Each marginal has capacity one bit: the noise entropy is two and
uniform input attains output entropy three. Under uniform input the
joint information per symbol is $H(N_1-N_2)-1>9/8$. To check strictness
without rounding, the difference counts over $4096$ are
$(1364,711,382,213,120,213,382,711)$. Their squares sum to $3268524$,
and $3268524^8\,2^{17}<4096^{16}$. Use
$H(P)\ge-\log\sum_x P(x)^2$.

The augmented **broadcast** sum is exactly $S+L$. Time sharing
the new symbols between the two private streams gives the lower
bound. For the converse recouple their outputs to a common copy $V$
on both arms, valid by (5) for broadcast only. Conditional on $V=v$,
the old channel acts freshly given its input, so the two messages,
possibly dependent under this conditioning, are admissible auxiliaries
in (6). Writing $Y_i^n$ for the old outputs, this gives

$$
\sum_i I(M_i;Y_i^n\mid V)-I(M_1;M_2\mid V)\le nS .
$$

Unconditional message independence gives
$\sum_i I(M_i;V)+I(M_1;M_2\mid V)=I(M_1,M_2;V)\le nL$.
Add and use the decoding inequality. The argument proves the exact
increment for these particular symbols without invoking general
product additivity.

For a rational $0\le q\le m$, give each link rate $c=(L+q)/2>m$.
If $S\ge q$, take an old closed rate pair of sum $q$ and split
the $L$ new bits to fill both deficits to $c$. Conversely feasibility
of $(c,c)$ implies $S+L\ge2c$. By (45), on the **actual product** hop,

$$
\text{saturation at }(c,c)\quad\Longleftrightarrow\quad S\ge q.
$$

Uniform new inputs alone give joint information greater than
$9L/8>L+q$ and each individual information at least $L>c$.
The three other cuts, joint information and the two individual
informations each plus the opposite link, are all strictly above
$2c$ simultaneously. Clear denominators by grouping. These inequalities
remain strict using independent copies of the same input law.

A semidecision of nonsaturation would now semidecide $S<q$. The
opposite strict inequality has the finite certificates of Section 4.1.
Enumerate enclosing rational intervals using these two searches,
with the trivial exterior bounds outside $[0,m]$. This would compute
$S$, contradicting Input B. A precision algorithm would give the
forbidden semidecision, and powers preserve all the restrictions.
Thus (1) holds on this restricted family as well.

### 9.3. Saturation with any finite number of separate relays

The geometry extends beyond two arms without a capacity formula for
the corresponding broadcast channel. Take any finite number of
separate block compressors and any joint memoryless first hop. Put
$G=\inf_{R\in\mathcal C}\sum_i|c_i-R_i|$, where $\mathcal C$ is the
closed private-message broadcast region of that hop. With
$\Delta=\sum_i c_i-D$ and $K'=1+\sum_i(4+\lceil\log|\mathcal Y_i|\rceil)$,

$$
\min\{1,(G/K')^4\}\le\Delta\le G .
$$

Clip a nearest point at the individual budgets and forward the
decisions to obtain the upper bound. For the other direction use
the same joint indices, input word and fresh outputs as in Section 9.1.
In any fixed order the following private rates per superletter are
simultaneously achievable:

$$
\left[H(J_i\mid J_{<i})-H(J_i\mid\widetilde Y_i^n)\right]_+,
\qquad [x]_+=\max(0,x).
$$

Here is the independent-message step. Omit nonpositive arms. Across
$a$ independent superletters assign each active arm's index word to
two random bins, independently across arms and words. One is a hint
at rate slightly above $H(J_i\mid\widetilde Y_i^n)$; the other is a
message bin. Choose their total rate $r_i$ strictly below
$H(J_i\mid J_{<i})$, approaching it from below. With the hint and its
fresh outputs a receiver recovers the index word by unique conditional
typicality with vanishing mean error. The conditional list has at most
$2^{a(H(J_i\mid\widetilde Y_i^n)+\xi)}$ entries for arbitrarily small
fixed $\xi>0$ at sufficiently fine typicality tolerance. Other entries
collide with the true hint with probability reciprocal to the bin count.

The joint bin tuple is close to uniform in mean total variation. To
see this, for each nonempty subset $T$ of active arms put
$r_T=\sum_{i\in T}r_i<H(J_T)$ by the chain rule. Take $\xi$ smaller
than all the slacks. Discard a vanishing atypical mass so each
remaining marginal atom on $T$ has mass at most
$2^{-a(H(J_T)-\xi)}$. For any bin tuple the variance of its remaining
mass divided by the square of its uniform mass is at most

$$
\sum_{T\ne\varnothing}2^{a(r_T-H(J_T)+\xi)} .
$$

Indeed, in the second moment two index tuples have independent bin
indicators unless they agree on some entire arms. Agreement on $T$
costs the indicated marginal atom bound and increases the relative
joint bin probability by a factor $2^{ar_T}$ for those arms. Summing
the square-root deviation bounds with uniform weights and restoring
the discarded mass proves the claim.

Fix a design with both errors small. Draw independent uniform bins,
then draw the input from the old conditional law given these bins,
arbitrarily on empty fibers. This changes the experiment by at most
the variation distance just bounded. Each receiver uses its hint to
recover its index and thus its message. Fix the hints by averaging,
then fix the input randomization for each message tuple. The hints
are constants of the code, not extra communication.

The resulting rates lie below the individual budgets. Their sum is
at least the joint index entropy minus the sum of the fresh conditional
entropies, divided by $n$. The first term is at least $D-o(1)$ after
normalization. Each $H(J_i\mid X^n)/n$ is at most $\Delta+o(1)$ by
the joint budget, so (47) applies separately. If $\Delta\le1$ this
gives $G\le K'\Delta^{1/4}$ in the limit; otherwise the asserted lower
bound on $\Delta$ is automatic. In particular saturation is again
equivalent to feasibility, not to equality of capacities under
arbitrary recouplings.

## 10. Noiseless coding: undecidability at the boundary

The preceding saturation theorem used a whole grid to recover an
independently hard number. An equality at just one face need not give
such a grid. This distinction persists even with unrestricted nonlinear
coding at every vertex.

**Theorem 10 (three exact endpoints).** None of the following tests
is decidable. In each case the set of affirmative instances is not
even semidecidable on the stated promise.

1. For a directed single-unicast index instance and integer $k>0$,
   is its asymptotic broadcast rate $\beta=k$, promised $\beta\ge k$?
2. For a finite simple directed acyclic multiple-unicast network with
   noiseless unit edges, is its symmetric capacity $C=1$, promised
   $C\le1$?
3. For just **two** unicast sessions on such a network and a supplied
   positive integer $v$, is $C_2=v$, promised $C_2\le v$?

Each assertion holds for zero error and separately for vanishing
average error. The second test fixes the threshold but allows the
number of pairs to grow. The third fixes the number of pairs but
allows the threshold to grow. Neither gives two pairs at threshold
one. These are questions about limits: asking for one finite exact
solution would be different.

### 10.1. Broadcast fibers are storage sets

An index instance has $v\ge1$ independent uniform $t$-bit messages and one
receiver per message. Receiver $i$ knows exactly the coordinates in
$N_i$, with $i\notin N_i$. Let $\beta$ be the infimum asymptotic
number of **broadcast bits per message bit**: a $b$-bit transmission
costs $b/t$, not $b/(tv)$. The symmetric rate in the reciprocal units
is $1/\beta$.

A storage set is any set of message tuples on which each coordinate
is a function of its neighbors $N_i$. Let $A_t$ be its largest size
and $\gamma=\sup_{t\ge1}t^{-1}\log A_t$. The
[storage duality](https://arxiv.org/abs/1511.01050) here is

$$
\beta=v-\gamma .
\tag{49}
$$

Indeed each broadcast fiber restricted to successful inputs is a
storage set, so $(1-p)2^{tv}\le 2^b A_t$ at joint error $p$.
Conversely, bitwise XOR translates of a largest storage set still
allow local recovery. Take
$\lceil(2^{tv}/A_t)(1+tv\ln 2)\rceil$ independent uniform translates.
The expected number of uncovered tuples is less than one. Broadcast
the index of a covering translate and subtract the shift locally.
This is zero error. Taking direct powers of any one storage set
preserves its normalized log-size and removes the $O(\log t)/t$
overhead. This proves (49) for both conventions; independence is
required of the original messages, not of a uniform point inside
one fiber.

### 10.2. One receiver per circuit share

Let a matroid on $m$ elements have rank function $r(\cdot)$, total
rank $r$, and circuits (minimal dependent sets) $\mathcal C$.
Delete loops and coloops: restriction and extension by constants
and independent fair bits, respectively, preserve almost-entropic
membership. An empty remainder is affirmative and handled directly.
Thus $m>0$, every element lies in a circuit, and all circuits have
at least two elements.

Make one main coordinate $Z_e$ per element and a share $T_{e,C}$
per incidence $e\in C$. Write $T_e$ for the bundle of that element's
shares and $a=\sum_{C\in\mathcal C}|C|$. There is exactly one demand
for each coordinate:

| Demand | Side information |
|:--|:--|
| $Z_e$ | The bundle $T_e$ |
| $T_{e,C}$ | All its siblings in $T_e$ and the main coordinates $Z_{C\setminus\{e\}}$ |

Set $v=m+a$, $D=a-m+r$, $k=v-D=2m-r>0$, and

$$
d=\operatorname{dist}_\infty(r(\cdot),\mathcal K_m),
$$

where $\mathcal K_m$ is the closure of all finite joint entropy
profiles on $m$ variables. We prove the quantitative comparison

$$
\boxed{\quad
\frac d m\le \beta-k=D-\gamma
\le\frac{(r+1+2a)d}{1+d}.
\quad}
\tag{50}
$$

**Extracting the rank profile.** Take a uniform element of an
arbitrary storage set. In this paragraph divide all entropies by $t$.
For a basis $B$, keep $Z_B$ and all but one share per bundle. For
each $e\notin B$ omit the share of the unique circuit in $B\cup\{e\}$;
for $e\in B$ omit any one share. The remaining $D$ coordinates
determine the whole tuple. Recover the missing nonbasis shares and
then their main coordinates; all omitted basis shares can now be
recovered.

Write the joint entropy as $D-y$ with $y\ge0$. Every sublist of
$j$ determining coordinates has entropy at least $j-y$, since the
others contribute at most $D-j$. Any two disjoint sublists have
mutual information at most $y$. These facts hold for **every** allowed
choice of the determining list. In particular $H(Z_I)\ge|I|-y$ for
every independent set $I$, by extending it to a basis.

The share receivers have sibling information that a matroid dependency
does not. To remove it fix $e\in C$, choose $f\in C$ distinct from $e$,
and extend $C\setminus\{f\}$ to a basis. The fundamental circuit of
$f$ is $C$. Omit $T_{e,C}$ and $T_{f,C}$ in this determining list.
Let $U$ be the siblings of $T_{e,C}$. The part of the list outside
$U$ determines $Z_C$: it contains $Z_{C\setminus\{f\}}$ and the
siblings needed to recover $T_{f,C}$ and hence $Z_f$. Consequently
$I(U;Z_C)\le y$. But $Z_e$ can be recovered from
$(U,Z_{C\setminus\{e\}})$, so

$$
H(Z_e\mid Z_{C\setminus\{e\}})
=I(U;Z_e\mid Z_{C\setminus\{e\}})\le I(U;Z_C)\le y .
\tag{51}
$$

Take a basis $I$ of the restriction to any $S$. Each
$e\in S\setminus I$ has a circuit in $I\cup\{e\}$. By (51),

$$
r(S)-y\le H(Z_S)\le r(S)+(|S|-r(S))y.
$$

The normalized entropy profile lies in $\mathcal K_m$: activate
$q$ independent copies simultaneously with probability $1/(qt)$,
and otherwise use a common distinct blank. For every nonempty set
the resulting ordinary entropy is the desired normalized value plus
$h_2(1/(qt))$. Let $q$ grow. Hence $d\le my$; optimizing the
storage set gives the left side of (50). In fact every restriction
has nullity at most $m-r\ge1$, so $d\le(m-r)(\beta-k)$.

**Building exact local recoveries from approximate entropies.**
For $\xi>d$ choose a finite joint law within $\xi$ of the rank
profile, then approximate it by a rational law keeping the strict
inequalities. Use a large multiple $n$ of its denominator. Its
empirical type class has at least $2^{n(r-\xi-o(1))}$ joint words
and at most $2^{n(1+\xi)}$ possibilities at any one element. For
fixed words on $C\setminus\{e\}$ there are at most $2^{2n\xi}$
possible words at $e$: the rank does not change on deleting $e$
from $C$, so the conditional entropy is at most $2\xi$. These
estimates follow by the multinomial count, applied within each
conditioning class for the last estimate.

For each circuit incidence record the ordinal of the element's word
in its conditional list, using a fixed order. Retain the largest
class on which **all** ordinals are fixed. The log-size loss is at
most $2na\xi$. The retained main tuples now satisfy every circuit
recovery exactly. Label the words at each element injectively by
$t=\lceil n(1+\xi)\rceil$ bits. For each tuple allow all assignments
of shares whose XOR in each bundle is its main coordinate. There are
$2^{t(a-m)}$ assignments. A main receiver takes the XOR; a share
receiver computes its main coordinate from the other circuit elements
and subtracts its siblings. Hence

$$
\gamma\ge a-m+\frac{r-(1+2a)\xi}{1+\xi}.
$$

Let $\xi$ decrease to $d$ and apply (49). This proves (50). In
particular $\beta\ge k$ and $\beta=k$ exactly for an almost-entropic
matroid. The graph and $k$ are computable from the finite rank table.
The proof never assumes the existence of an exact entropy realization.

**Sharper distance bounds.** Write $x=\beta-k$. Two different
thinning arguments improve the comparison to

$$
\frac{x}{\beta+1}\le d\le\frac{x}{2}.
$$

For the right inequality we must first eliminate the siblings from
the recovery rules, not just bound their information as in (51).
Let $A_t^\circ$ be the largest family of **main tuples only** in which
each circuit element is a function of the other elements of that
circuit. Let $d_e$ count incidences at $e$ and put $q=2^t$. Then

$$
A_t^\circ q^{a-m}\le A_t\le
A_t^\circ q^{a-m}\prod_e d_e .
$$

The lower bound uses XOR shares. For the upper bound take a maximum
storage set and, independently at each element, order its possible
share bundles uniformly at random. For each incidence and each value
of the other circuit mains, list the bundles appearing with that
value. At most $q^{d_e-1}$ occur since the siblings and those mains
recover the omitted share. Predict $Z_e$ from the first bundle on the
list; every occurring bundle determines its main. Use any prediction
on an empty list.

For a main tuple $z$ in the projection, let $F_e(z)$ be the set of
bundles at $e$ occurring with **all** of $z$. It lies in every relevant
list for $e$. The first bundle in the union of those lists belongs
to $F_e(z)$ with probability at least $|F_e(z)|/(d_e q^{d_e-1})$,
making every prediction at $e$ correct simultaneously. Multiply
over independent orders. Since $\prod_e|F_e(z)|$ is at least the
number of extensions of $z$, summing gives an expected count of at
least $A_t/(q^{a-m}\prod_e d_e)$ tuples satisfying every prediction.
They form a main-only family, proving the upper bound.

Taking powers removes the constant factor. Thus
$x=r-\sup_t t^{-1}\log A_t^\circ$. In a uniform main-only family
of normalized entropy $r-\Delta$, each basis determines everything
and a basis of each restriction determines that restriction. Extending
the latter basis to a full one gives

$$
r(S)-\Delta\le H(Z_S)/t\le r(S).
$$

Append the **same** independent string of $\lfloor t\Delta/2\rfloor$
fair bits to every main variable. Every nonempty subset's normalized
entropy shifts by $\Delta/2+O(1/t)$; the empty subset stays at zero.
These normalized profiles belong to $\mathcal K_m$ by the activation
argument above. Take lengths tending to infinity along a maximizing
sequence. This gives $d\le x/2$.

For the left inequality, if $d<\xi<1$ use the same joint type as in
the construction following (51), but now take
$t=\lceil n(1-\xi)\rceil$ and $L=\lceil 2a\,2^{2n\xi}\rceil$.
Independently at each element, inject its possible words uniformly
into $L$ bins of size $2^t$; there is room by the singleton bound.
Keep tuples in the first bin at every element, with survival probability
$L^{-m}$. Given survival, a different candidate at an element is in
its first bin with probability $(2^t-1)/(L2^t-1)\le1/L$.
Delete a tuple if any incidence has such a rival in the conditional
list. The union bound loses at most half the surviving mass in
expectation. For some design the remaining log-size is therefore at
least $n[r-(1+2m)\xi-o(1)]$, and all circuit recoveries are exact.
Use the within-bin positions and the same XOR shares. It follows that

$$
\gamma\ge a-m+\frac{r-(1+2m)\xi}{1-\xi},\qquad
x\le\frac{(k+1)\xi}{1-\xi}.
$$

Rearrange and let $\xi$ decrease to $d$. For $d\ge1$ the bound is
automatic. Neither comparison gives a computable positive lower
bound on $d$.

**Which elementary bounds are tight?** Both the largest acyclic
induced subgraph bound and the storage polymatroid bound give exactly
$k$ on these instances. To see the latter, relax normalized storage
entropy to a monotone submodular function, zero at the empty set,
at most one on singletons, with zero marginal for each demand given
its side information. The determining list bounds its full value
by $D$. For a subset of coordinates, let $J$ be its main elements and
$s_e$ its number of shares at $e$.
The function

$$
f=\sum_e\min(s_e,d_e-1)+
r\bigl(J\cup\{e:s_e=d_e\}\bigr)
$$

attains $D$. Adding a nonfinal share contributes one; a final share
or a main contributes a rank marginal in an increasing effective set.
These increments are nonnegative and nonincreasing as the set grows.
Each required marginal is zero by bundle completion or circuit
closure. The complement of the determining list is acyclic by the
explicit recovery order. Conversely any acyclic set can be recovered
from its complement by successively removing vertices with no
remaining side-information dependency. Its size is therefore at
most $v-f(\text{all})=k$. Theorem 10 thus also rules out deciding
tightness of either bound, or closed symmetric rate membership at
$1/k$ per message.

### 10.3. From a broadcast to unit edges

On a directed acyclic graph each edge carries an $n$-bit word computed
from the local source message, if present, and the incoming words.
Each sink wants just its own independent $t$-bit message. The symmetric
rate is $t/n$, with a supremum over rates approached at arbitrarily
large edge widths and with the indicated error requirement.

For each of the $v$ messages create a distinct source, splitter and
sink. A single unit edge runs from source to splitter. The splitter
feeds a central encoder and each sink having that message as side
information. Use $k$ unit links from the central encoder to a fan-out
node and $k$ from that node to each sink. Replace each parallel link
by a length-two path with a new internal vertex. These layers give a
simple directed acyclic graph.

At edge width $n$ each message of $t$ bits must traverse its own
single outgoing edge. Even with error $p$, fixing all other messages
and counting successes gives $(1-p)2^t\le2^n$ after averaging.
Broadcasting the $kn$ bits at the central cut of any network code
gives an index code. Each receiver simulates the fan-out and its
direct links from the broadcast and its known messages. Conversely
an index code using $b$ bits runs on the network at edge width
$\max(t,\lceil b/k\rceil)$, by routing the side information and
replicating the broadcast. Both simulations preserve success.
Passing to limits, for either convention,

$$
C=\min(1,k/\beta)=k/\beta,\qquad
1-C=\frac{\beta-k}{\beta}.
\tag{52}
$$

The second equality for $C$ uses the constructed promise. For the
circuit graphs the sharper bound in Section 10.2 gives
$1-C\ge 2d/(k+2d)$. The right-hand side is not an effective gap.
No equivalence of zero and vanishing error on arbitrary distributed
networks has been assumed.

There is even a finite check on the normalization. Let $P_I(t,b)$
be optimal joint success with $t$-bit messages and $b$ broadcast
bits, and $P_N(t,n)$ that on this network at edge width $n$.
For $l=\min(t,n)$,

$$
P_N(t,n)=2^{-v(t-l)}P_I(l,kn).
$$

Label the image of each first edge injectively with $l$ bits. Two
successful tuples cannot have the same label vector; all downstream
observations would coincide. Simulate the network on valid labels
from the central cut and side labels, relabeling the decoded messages.
Every original success gives a distinct index success. Conversely
choose one representative source word for each of the $2^l$ labels
at each source and route the optimal index code on those representatives.
Counting tuples proves equality. An exact finite success formula is
not an effective estimate of the distance to an asymptotic endpoint.

### 10.4. Keeping only two sessions

Use two independent sources $A,B$. Each sends $v$ unit words through
private splitters, denoted by $X_i,Y_i$ respectively. A node seeing
$X$ sends a common $k$-unit transcript $U$ through a fan-out. For
each $i$ include just the following operations:

$$
W_i=f_i(U,X_{N_i},Y_i),\qquad
P_i=p_i(W_i,Y_i),\qquad Q_i=q_i(W_i,X_i).
$$

Each operation has a separate node and a single unit output. Split
$W_i$ after this bottleneck. The $P_i$ go to the sink for $A$, the
$Q_i$ to the sink for $B$. Use separate edges for every copy and
subdivide parallel links privately. Arbitrary recoding along these
paths is absorbed into the displayed functions; no source or sink
is given the other message.

At edge width $t$ let $\mathcal S$ be the set of successful message
pairs. Both $(W,Q)$ and $(X,Q)$ are injective on $\mathcal S$.
Indeed $Q$ gives $B$ and hence $Y$. In the second case $X,Y$ now
give $U,W$; in either case $W,Y$ give $P$ and thus $A$.
Quantify the ambiguity in the last decoder inputs by

$$
d(W,Q)=\prod_i|\{x:q_i(W_i,x)=Q_i\}|.
$$

On successful pairs $d\ge1$. For fixed $W$, summing $d$ over all
$Q$ counts exactly $2^{vt}$ possible input vectors. Injectivity
therefore gives $\sum_{\mathcal S}d\le2^{2vt}$.

For the reverse count fix $(U,Q)$. This also fixes $Y$ on successful
pairs. For each receiver and each possible side-information tuple
$X_{N_i}$, compute $W_i=f_i(U,X_{N_i},Y_i)$ and draw the recovery
of $X_i$ uniformly from the corresponding preimage in the product
above, arbitrarily if empty. Use independent local tables. A successful
pair survives all recoveries with probability $1/d$. Its vector $X$
is distinct from all others in this group, by injectivity of $(X,Q)$.
The surviving vectors form a storage set, so the expected count in
each group is at most $A_t$. Hence

$$
\sum_{\mathcal S}1/d\le2^{(v+k)t} A_t,\qquad
|\mathcal S|^2\le
\left(\sum_{\mathcal S}d\right)\left(\sum_{\mathcal S}1/d\right)
\le2^{(3v+k)t}A_t .
$$

For two uniform $b$-bit messages, $|\mathcal S|=(1-p)2^{2b}$.
Use $\log A_t\le(v-\beta)t$ and the individual source cuts, and
let the joint error tend to zero. This gives

$$
v-C_2\ge\frac{(\beta-k)_+}{4}.
\tag{53}
$$

Conversely if $\beta\le k$, split each source into $v$ independent
equal strings. Use zero-error index codes with broadcast cost at most
$k+o(1)$, padding edge widths as in Section 10.3. The middle node for
$i$ recovers $X_i$ and sends $W_i=X_i\oplus Y_i$. The two final nodes
subtract the side strings and deliver $X_i,Y_i$ respectively. Thus
$C_2=v$ exactly when $\beta\le k$, for either error convention.

**These are also cut equalities.** The ordinary directed cut bound
is the minimum number of outward edges divided by the number of
demands with source inside and sink outside, over cuts with at least
one such demand. It bounds the symmetric rate by conditioning on
the other sources and counting possible outward transcripts. On the
circuit-graph instances it is exactly one in Section 10.3 and exactly
$v$ here.

For the splitter network let $I$ be the set of **crossed** demands.
In the bipartite graph matching receivers in $I$ to known sources
in $I$, add $k$ universal dummy sources. Every $J\subseteq I$ has
at least $|J|$ neighbors now: $J\setminus\bigcup_{i\in J}N_i$ has
no internal edges and hence has size at most $k$ by Section 10.2.
Match all receivers. Use a side path for each real match, and assign
the unused sources bijectively to the dummy matches using distinct
central links. These are $|I|$ edge-disjoint paths from inside to
outside. The pairing need not respect the demands for this **cut**
argument. Applying it to $I$, rather than all terminals, avoids
counting reverse crossings. A single source cut attains the bound.

In the two-session network, for a cut crossing just the first demand
use this matching on all $v$ positions, routing through the $X$ paths
and then $W_i,P_i$. For the second demand use $Y_i,W_i,Q_i$. If
both cross, use the $2v$ disjoint bypass paths from the $X_i$ to
the $Q_i$ and from the $Y_i$ to the $P_i$. Again a source cut
attains the bound. Thus even recognizing equality with the directed
cut bound is subject to Theorem 10.

### 10.5. The direction of the undecidable reduction

There is more information in the proof of Input E than in the word
"undecidable." Start with the fixed finitely presented torsion-free
sofic group of [Theorem 2.11 of arXiv:2206.03465](https://arxiv.org/html/2206.03465v3#S2.SS7)
with undecidable word problem. Name the queried word by a generator
$s$ and triangulate the presentation using defining relations.
[Section 7.2 of the recognition theorem](https://arxiv.org/html/2509.06302v1#S7.SS2)
gives a computable finite list $\mathcal F(G,s)$ of matroids with

$$
s\ne1\text{ in }G
\quad\Longleftrightarrow\quad
\exists M\in\mathcal F(G,s):\ d(M)=0 .
\tag{54}
$$

The forward direction uses almost multilinear approximations. The
reverse direction obtains a quotient separating the marked generator,
not a finite action with a computable failure rate. Triviality of the
word is semidecidable by enumerating finite derivations from the
relators. If any affirmative endpoint in Theorem 10 were
semidecidable, run that procedure on the transformed members of the
finite list and accept upon the first success. This would semidecide
nontriviality on the same promise, deciding the undecidable word
problem. Equations (50)-(54) prove Theorem 10. $\square$

**Why no effective gap can be read off this family.** Suppose a
total procedure supplied a positive rational $c$ on each of these
inputs, guaranteeing $d\ge c$ on the negative branch. The strict
test $d<c/2$ is semidecidable: enumerate rational laws on every finite
alphabet and certify a strict fit to all rank coordinates using
intervals for the logarithms. If $d=0$ a fit exists, and on the
negative branch none does. This would give the forbidden search in
(54). It works even for a common lower bound required only when
**all** members are negative, or for separate bounds per member.

Likewise a computable positive NO separation for $\beta-k$ would
allow an affirmative search using finite storage sets with
$D-t^{-1}\log |S|$ smaller than half that separation. A separation
for $1-C$ gives one for $\beta-k$ by (52) and $\beta\ge1$. For $v-C_2$
search finite zero-error codes near $v$; the construction in Section
10.4 supplies such codes on every affirmative instance. This is an
obstruction to extracting a gap from **this reduction**, not from
every conceivable promise family. A numerical oracle would detect
strict failure of the endpoint, not equality. The orientation in (54)
is precisely why Theorem 10 does not contradict such an oracle.

### 10.6. What would settle the gap question?

There is a sharp **conditional** statement. Fix a rational $q>1$.
The following algorithmic assertions are equivalent:

1. Non-almost-entropic finite matroids can be semidecided.
2. The index broadcast rate is uniformly computable to requested
   precision.
3. One can distinguish $\beta=k$ from $\beta\ge qk$ on this promise
   for directed single-unicast instances with positive integer $k$.
4. One can distinguish $C=1$ from $C\le1/q$ on the corresponding
   **marked splitter networks** of Section 10.3, given the index
   graph and the cut size.

The first implication uses an additional external input:
the [closure-system exponent implication, Theorem 10.3 of arXiv:2610.27892](https://arxiv.org/html/2610.27892v1#S10).
For an index graph the admissible agreement sets $A$ obey
$N_i\subseteq A\Rightarrow i\in A$ for every $i$. They form an
intersection-closed family containing the full set. A collection of
tuples is a storage set exactly when every pair has such an agreement
set. Its size exponent on alphabets of size $2^t$ is $\gamma$:
concatenation makes $\log A_t$ superadditive, so its normalized limit
is the supremum. Thus the cited implication and (49) give assertion 2
from assertion 1. Numerical precision separates the two promised
branches in assertions 3 and 4, using (52) for the latter. Conversely
the splitter construction turns a test in 4 into a test in 3.

To see why 3 implies 1, use the lexicographic product $G[H]$: a
receiver knows the neighboring whole blocks in $G$ and the specified
neighbors within its own $H$ block. For nonempty loopless graphs,

$$
\beta(G[H])=\beta(G)\beta(H).
$$

For the upper bound first encode each block by a zero-error $H$ code,
then encode its output strings by a $G$ code. Repeat to clear lengths.
For the reverse let $m,h$ be the vertex counts and take a maximum
storage set at width $t$. Given neighboring whole blocks, the possible
values of a block form an $H$ storage set of size at most $A_t(H)$.
Independently restrict each block alphabet to a uniform subset of
size $2^l$ with

$$
l=\left\lfloor th-\log(2m A_t(H))\right\rfloor .
$$

This is positive for large $t$ since $\beta(H)\ge1$. Conditional on a
tuple surviving, any different candidate for one block survives with
probability at most $2^{l-th}$. Delete tuples with a surviving rival
in any list. By a union bound some restrictions leave at least
$A_t(G[H])\,2^{-m(th-l)}/2$ tuples. Relabeling the blocks gives a
$G$ storage set at width $l$. Taking logs, using $l/t\to\beta(H)$
and (49), gives the reverse inequality.

Now run the promised test in parallel on all lexicographic powers of
the circuit graph, with thresholds $k^j$ at power $j$. At equality
all calls must report equality. At strict excess some power has
$\beta^j\ge qk^j$. Accept non-membership as soon as **any** call
reports excess. Off-promise behavior cannot cause a false acceptance
at equality. This proves the implication without computing a sufficient
power from a negative instance. None of assertions 1-4 has thereby
been established unconditionally. In particular the reverse direction
from a matroid procedure to a numerical algorithm was not proved for
arbitrary distributed networks.

**A one-way numerical implication for two sessions.** Even an
estimator with one fixed finite error on all the two-session
constructions of Section 10.4 would compute $\beta$ to requested
precision. Take $j$ disjoint index copies without cross knowledge.
Their rate is $j\beta$: storage sets multiply, since products work
and each projection is a storage set. Hardwire an integer $H$ larger
than the error. Try central widths $l=1,\ldots,jv$, stopping at the
first estimate of $C_2$ at least $jv-H$. By the XOR construction
this happens no later than $\lceil j\beta\rceil$. At the stopping
width (53) gives $j\beta-l\le8H$. Consequently $l/j$ has error at
most $\max(1,8H)/j$. This is a reduction between numerical questions,
not a proof that either answer is negative.

### 10.7. Multiple descriptions without external side information

Index coding also gives an endpoint on the source side. For a graph
on $v$ vertices with $a$ arcs $i\to j$ for $j\in N_i$, take a source
letter consisting of $v$ independent fair bits. **One encoder** makes
a common description $J$ and a description $L_{ij}$ per arc. Each
$L_{ij}$ alone must reproduce $X_j$. Decoder $i$ receives $J$ and
its list $L_i=(L_{ij}:j\in N_i)$ and must reproduce $X_i$. Duplicate
decoder subsets can request several bits. There is no external side
information. Each description is charged once.

Let $R_{\rm desc}(D)$ be the infimum sum in bits per vector source
letter at expected mismatch fraction at most $D$ for each demand.
For $0\le D\le1/2$,

$$
\beta+a-(v+a)h_2(D)\le R_{\rm desc}(D)\le\beta+a .
$$

For the upper bound send a zero-error index code and the raw words
once per arc. For the converse let $X$ now denote the whole block
of $n$ vector letters. Conditional on $J$, sample independent local
tables from the laws of $X_i$ given $J,X_{N_i}$. The simultaneous
fixed points form a storage set. As in (19), the sum of the products
of the conditional probabilities is the expected fixed-point count.
Log concavity applied on the actual support and averaging yield

$$
n(v-\beta)\ge\log A_n\ge H(X\mid J)-\sum_i H(X_i\mid J,X_{N_i}).
$$

Writing $p_i,p_{ij}$ for the actual mean bit errors,

$$
\begin{aligned}
H(X_i\mid J,X_{N_i})&\le n h_2(p_i)+\sum_{j\in N_i}H(L_{ij}\mid X_j),\\
H(L_{ij}\mid X_j)&\le\log|\mathcal L_{ij}|-n+n h_2(p_{ij}).
\end{aligned}
$$

For the first, disclose $L_i$ and then the bit-error vector; for the
second, expand the mutual information with the uniform requested
word. Substitute $H(X\mid J)\ge nv-\log|\mathcal J|$ and use concavity
of binary entropy. Pass to the limit, taking the trivial entropy
bound of one at $D=1/2$.

Thus the zero-distortion sum is exactly $\beta+a$ for either exact
reproduction or vanishing expected loss. Testing equality to $k+a$
under the lower promise is undecidable by Theorem 10. The number of
descriptions grows; no assertion about just two descriptions or a
positive numerical separation follows.

## 11. Lean 4: statement, dependency and verification map

There are three distinct objects to verify: the operational definition,
the reduction into that definition, and the computability of the map
on printed inputs. An implication with the reduction as a hypothesis
can be perfectly formal while leaving the main mathematical problem
open. This section separates **audit evidence** from **source
landmarks**. The [mathematical scope ledger](RESULTS-TABLES.md)
treats Input B as an import; its review did not replay the broadcast
certificate. The ledger snapshot used here has SHA-256
`cddcae27924d30da12a1417620a515457a3d7510ef5781b6afda243bbc7d36f8`.

### 11.1. The scope of the broadcast certificate

The supplied *K2.MainTheorem* statement and soundness audit uses the
verdict **Palomar-certified** for the following eight declarations at
`K2/MainTheorem.lean:551-592`. This is the audit's verdict for a
pinned proof closure, not a claim of official registry acceptance,
an independent second kernel implementation, or certification of
the present monograph.

| Line | Declaration in namespace `K2` | Target of the negative result |
|:--|:--|:--|
| 551 | `K2_sum_capacity_uncomputable` | Sum, each fixed positive tolerance |
| 556 | `K2_capacity_region_uncomputable` | Two-sided rational finite net, maximum norm |
| 561 | `K2_capacity_region_uncomputable_L2` | Two-sided rational finite net, $2$-norm |
| 567 | `no_computable_alphabet_family_algorithm` | Region-program generator from the three alphabet sizes |
| 572 | `no_computable_max_alphabet_algorithm_family` | Region-program generator from the maximum size |
| 578 | `no_computable_sum_capacity_alphabet_algorithm` | Sum-program generator from the three sizes |
| 585 | `no_sum_capacity_approximation_scheme` | One sum algorithm at error $1/(m+1)$ on input $m$ |
| 591 | `no_capacity_region_approximation_scheme` | One region algorithm at error $1/(m+1)$ on input $m$ |

In `K2/Defs.lean`, `RationalDMBC` stores two rational marginals
with nonempty finite alphabets. The raw input contains the sizes
and row-major rational entries, not a capacity oracle. For dimensions
$(a,b,c)$ the two lists have lengths $ab,ac$. Exact checks enforce
positive denominators, reduced nonnegative fractions and unit row
sums. The output encoding instead uses a sign, a numerator and the
predecessor of a positive denominator. This distinction is explicit
in the input validation and rational arithmetic. The code is
one map of a message pair to an input word and two local decoders.
The simultaneous success probability averages once over the product
message set. `InCapacityRegion` uses the all-sufficiently-large-lengths
quantifier of Section 1.2. `SumCapacity` takes the supremum of sums
at a common point. The recoupling identity
`inCapacityRegion_iff_anyCoupling` is the operational content of (5).
In particular neither a one-use auxiliary formula nor a repeated game
is the quantity in the first row.

The region lists must approximate **both ways**, using the same
witness point for both coordinates. Maximizing the coordinate sum
on the list then costs at most twice the maximum-norm radius. The
program generators must themselves be computable; the maximum-size
statement tests the generator at the actual maximum of the three
sizes. Evaluating a generated program on the raw channel would give
a uniform algorithm. A nonuniform finite lookup as in Section 4.2 is
not such a generator.

**Proof route recorded in the audit.** The upstream game and action
reductions feed a computable enumeration. In the halting case every
index supplies a high instance. In the nonhalting case **one fixed
index** satisfies the low bound at **all** positive lengths. The audit
traces the following interfaces:

| Step | Pinned source | Obligation |
|:--|:--|:--|
| Program to finite tests | `TailoredMIP.lean`, `K2/ZPCtoFA.lean` | Effectivity, well-formedness, completeness and soundness |
| Family of games | `K2/Catalogue.lean`, `K2/Catalogue/Enumeration.lean`, `K2/PartitionSum.lean` | All high on halting; one index low at all lengths otherwise |
| Printed channel | `K2/TransferBridgeRaw.lean`, `K2/TransferBridge.lean` | Compute the rational table and integer benchmark, including empty winning support |
| Operational gap | `K2/BoolAndTransfer/Booleanization.lean`, `Achievability.lean`, `Converse.lean` | Construct independent messages; bound arbitrary reliable codes |
| Search and consequences | `K2/MainTheorem.lean:344-456,483-592` | Reject exactly on nonhalting, then reduce sum estimation to the other tasks |

Concretely, for a postulated evaluator $f$ of fixed error $E$, hardwire
$m=\lceil E\rceil$ and ask the transfer for gap $\max(4,2m+2)$.
For each candidate table and benchmark $(W,B)$ the test is the exact
rational comparison $f(W)+m<B-1/2$. No high instance passes it; a
low instance passes with room to spare. Searching the indices would
enumerate nonhalting, exactly the polarity of Theorem 1. This is not
a procedure selecting the right index before the search. The quantifiers
are $\exists i\,\forall n$, not $\forall n\,\exists i$.

**Reproducibility identifiers.** The audit reports Lean `4.35.0-rc3`,
an independent consumer checking the expanded propositions, and a
fresh trust-level-zero kernel replay with 124,593 matched declaration
records. The reported axioms of those roots are `propext`,
`Classical.choice` and `Quot.sound`. The audit distinguishes that
transitive closure from unrelated incomplete upstream modules.
It reports private-name conflicts in stock whole-module checking
and export, not a successful whole-library export. The following
SHA-256 identifiers locate the evidence without relying on a moving
source tree.

| Object | SHA-256 |
|:--|:--|
| Statement and soundness audit | `ee050f556830799699677004796d9ba45a807e712a4e0dbef3703c7cae1df465` |
| `K2/Defs.lean` | `727c58089588482ad6f911a6707ce6748f452f4262653a4c5c0697b0745ab0a1` |
| `K2/MainTheorem.lean` | `5863e2d09f8463ef379646332772988df667207ffe0f22027b4396e4dc85254a` |
| `K2/TransferBridge.lean` | `bbdc58cdb55a80a1220c240e2e0ed8d26d837e99a6a8f213ad19b4e1fa535b8b` |
| Main import manifest, 45 project modules | `d7e2493ea824886371188f8b60d07aad9634eb59472b7fd381929bd80b34d0b2` |

### 11.2. Map of the companion development

The following are places to inspect statements and hypotheses, **not**
additional entries in the audit above. The [audit module](lean4/ExtraChannels/MasterAudit.lean)
uses the namespace `Umbrella`. The [Lean 4 sources](lean4/)
are organized by model. In particular a declaration name ending in
`of_...` does not discharge the indicated premise.

| Mathematical step | Source landmarks | What must be distinguished |
|:--|:--|:--|
| Finite menus and powers, Section 2 | `Umbrella.Master`: `GapMenus`, `Powers`, `amplify`, `master`, `inherit_exact` | Natural benchmarks, reciprocal gaps and a computable encoding of identical powers. |
| Strict and enumerated comparisons, Section 2 | `Umbrella.menuSearch`, `strict`, `exclusion` | The strict case takes an undecidable total dichotomy; exclusion takes non-enumerability of its complement. These are not the saturation grid argument. |
| Broadcast input, Sections 3-4 | `K2.MainTheorem`, `K2.TransferBridge`; `Umbrella.Master`: `gameSource`, `broadcastCompiler`, `broadcast` | The latter route references `K2.Catalogue.no_game_separator` and `K2.pointwiseChannelTransfer`; it is not a derivation of the game premise from B. |
| Interference, Section 5 | `IC.Defs`, `IC.Registry`, `IC.RegistryCoupling`, `IC.Probe`, `IC.FourColor`, `IC.Channel`, `IC.MainTheorem` | `four_color`, `computable_detIC2OfFA`, `info_budget_eq5` and `icSumCapacity_group` concern different steps. `icSumCapacityUncomputable_of_faReduction` explicitly takes `ICFAReduction`. |
| Relay, Section 6 | `Relay.Defs`, `Relay.ClockAndReplication`, `Relay.BudgetAndCoupling`, `Relay.ChannelAndConverse`, `Relay.MainTheorem` | `information_budget`, `extract_fixed_bijection` and `relayCapacity_parallel` concern the converse and scaling. `relay_capacity_uncomputable_of_pointwiseFAGap` takes `RelayPointwiseFAGap`. |
| Common action interface | `Umbrella.ActionGap`, `action`, `interference`, `relay` | The two applications take operational gap and power hypotheses. The relay application also takes the comparison of zero and average error. |
| Compression and feedback, Sections 6.5, 7 and 8 | Equations (21)-(43), the individual-loss and interior-distortion reductions and Theorem 8A | Mathematical proofs here. No end-to-end Lean certificate for these extensions is invoked. |
| Diamond, Section 9 | `NetworkCoding.DiamondCoupling`, `DiamondFresh`, `DiamondExtraction`, `DiamondSaturation`, `BroadcastLowerCert` | `diamond_saturation` states (45) for `diamondOfDMBC`. The certificate enumerator and the fresh-channel and thinning arguments address distinct parts of the proof. |
| Diamond assembly | `NetworkCoding.DiamondRelay`, `DiamondDouble`, `GapBridge`, `MainTheorem`; `Umbrella.diamond` | `diamond_saturation_undecidable` and `diamond_numerical_uncomputable` use `diamondSaturationContract`. The latter excludes requested precision. `DiamondCapacityUncomputable` quantifies over fixed tolerances and needs scaling. The separate umbrella implication takes `SplitTransfer` and powers. |
| Circuit graph, Section 10 | `IndexCoding.Defs`, `StorageDuality`, `CircuitGraph`, `MatroidReduction`, `TypeAchievability` in `IndexCoding` | `storage_duality`, `quantitative_sandwich` and `beta_eq_circuitK_iff_almostEntropic` concern the reduction. The undecidability of the source predicate is separate. |
| Splitter network, Section 10 | `NetworkCoding.IndexToDAG`: `computable_rawDagOfIndex`, `symmetricNetCapacity_dagOfIndex`, `zeroErrorSymmetricNetCapacity_dagOfIndex`; `Umbrella.exactBoundary`, `Umbrella.indexToDAG` | The concrete threshold transfer takes index threshold undecidability as input. The equivalences `dag_unit_capacity_iff_almostEntropic` and `zeroError_dag_unit_capacity_iff_almostEntropic` are in `NetworkCoding.MainTheorem`. A theorem taking `NonAlmostEntropicNotRE` adds a hypothesis not proved by the endpoint theorem. |

The action interfaces in the companion files should be read with their
own input promises. In particular a fixed loss in a formal interface
does not justify substituting that constant for the width-dependent
public transfer of Section 3.2. The symmetric, positive-law, weighted,
two-session and other refinements in this paper do not acquire a
certificate by proximity to a related declaration.

For an end-to-end check, expand the target proposition from a separate
consumer, including the raw encodings, error event and all length
quantifiers. Check that no reduction or gap hypothesis is left as an
argument. Then inspect the axiom dependencies and replay the selected
closure, including private dependencies, on pinned inputs. A definition
of uncomputability, a local axiom printout, or the successful compilation
of a conditional implication cannot replace these steps.

## 12. Open problems and the scope of the conclusion

### 12.1. Small alphabets and one fixed law

**Binary-input broadcast.** Is there a requested-precision algorithm
for the ordinary private sum when the input is binary? The input
alphabet bound gives $C_\Sigma\le1$ by the simultaneous decoding
count in Section 4. A sufficiently coarse fixed tolerance is therefore
trivial. Grouping increases the input alphabet; it cannot resolve the
precision question in this class.

**Fixed dimensions.** Is there a specified triple of alphabet sizes
on which the requested-precision problem is uncomputable? No such
theorem, in particular no $17\times17$ or $<10^{11}$ size assertion,
is part of the evidence in Section 11. The fixed-shape, fixed-tolerance
version would contradict Section 4.2. An assertion about a sequence of
tolerances tending to zero would require a different proof.

**One channel.** Does one explicitly specified rational channel
$W_*$ have a noncomputable capacity as a real number? At fixed
positive error a single number always has some rational approximant.
The question concerns a single program producing answers for every
precision for that *one* law. None of the printed families gives it.

### 12.2. Which terminals may combine information?

**Two-way and multiple-access channels.** Theorem 8A leaves open the
ordinary two-way problem with **both** terminals adaptive, and multiple
access with the common past output fed to **both** senders. Fixing
$M_A$ would no longer fix the two table words. Nor can one just
condition on those words. At time $t+1$ sender A could write the
previous $S_t$ into its input table. Even for independent uniform
selectors, only the final $2u$ bits need remain unknown given the
tables. The entropy estimate used to fit one matching would fail.
The no-feedback maximal-error multiple-access sum also remains
unsettled here: independent senders cannot in general implement the
joint permutation choice of Section 4.

**A failed prediction test under two-sided adaptation.** There is
more than a missing entropy estimate. A specific NO test with loss
at least $1/2$ lets both unrestricted versions of the channel in
Section 8.6 reach the printed benchmark with zero error in closure.
For traversal words let $F_w$ mean that $w$ fixes the root. With
generators $d,p,h_0$ set $v=p h_0 p^{-1}$ and require

$$
(F_d\ne F_{p d p^{-1}})\ \land\
\bigl[F_d\lor(F_v\land\neg F_{v^2})\bigr].
$$

In an actual action $F_v$ implies $F_{v^2}$. Thus every passing root
is fixed by $d$ but sent by $p$ outside that fixed set. At most half
the roots can pass. The clock substitution preserves this NO bound.

In each layer place an even number $m_0$ of early sites followed by
as many late sites. Swap the two halves by $p$, transpose adjacent
early sites by $d$ and fix the late sites by $d$. Let $h_0$ fix the
early sites. **After** the early challenges are known, group the late
sites by their early partners' challenges and cycle each group in
index order under $h_0$. Restrict the early challenge word to have
no symbol of multiplicity one or two. For fixed $b$, summing the
binomial probabilities of these counts over $2^b$ symbols shows that
the excluded fraction tends to zero. The rate cost per site vanishes.

At an early site $v$ and $v^2$ both move it, but its $v$-endpoint
has the same challenge. Falsely claim $F_v$ there. All other claims
can be truthful: at late sites $d$ fixes and its conjugate moves.
Truthful suffix entries and proper endpoint paints then pass all
local checks and match all labels. To implement the clock, apply the
permutation of the **tail layer** before advancing; the clock itself
only advances. Thus the substituted words and their inverses act
within the intended layer.

A's message now specifies all negative tables $X$. At each positive
port A transmits the matched negative table as $W$. The only choices
that depend on challenges are at **late** $h_0$ tails. A already
knows the early challenges from its past two-way observations or
the common feedback. B knows its own challenge word in advance.
In reverse layer order the pilots still give every nonwrap prediction.
B, or the common decoder, knows $Z$ and can invert the routing from
$W$ to recover $X$. The common decoder can also recover every $U$.
The wrap loss $L_b/q$ and the challenge restriction both vanish.
There is no contradiction with Lemma 3: the matching was selected
*after* some challenges. This counterexample concerns the gate on the
finite-action promise, not every possible compiler or the image of
any particular reduction from programs.

**Swapping and pooling.** Give each transmitter in (16)
the other receiver's observations and ask it to decode the other
message. The terminal that chose $(S,R,U)$ subtracts $R$ and recovers
$Z,X,T$. The one that supplied the tables sees $S,R$ and computes
$A_S$ to recover $U$. With all these letters free, the zero-error
sum is already $B+2g$ on **both** branches. Even adaptation cannot
increase it in this particular swap: given its own message and past,
each terminal knows its current input, leaving at most $2^{B_1}$ and
$2^{B_2+2g}$ possible received letters, respectively. Apply the
conditional entropy chain rule over time.

Pooling both outputs at one receiver fails as well. Force local
failure by a wrong empty challenge, so the probe labels are fixed.
The two outputs give $Z,X,S,R$, then $T$ by unmasking and $U$ by
reading $X$. In addition, sender 1 can place an independent $h$-bit
packet in each negative table: repeat its private part in all four
chunks and write each shared bit on both sides of its pair. The
negative read gives the packet for every selector. This achieves
$B+2g+gh$ without feedback, exactly the log-size of the pooled output
alphabet after removing the duplicate $S$. These countercodes invalidate
the proposed transfers, not the possibility of a different reduction.

**One primitive relay.** The strictly causal construction exploits a
joint law and a relay input that interacts with the source's hidden
choices. The diamond exploits two separate compression maps. These
proofs leave open the corresponding question for a single observation
relay with only an orthogonal noiseless link to the destination.

**Two encoders and restricted losses.** Theorem 7 uses three distinct
observation maps. Its converse needs one private observation and a
helper that can be simulated given $W,Q$ but not the entire tape.
Its reproduction is deliberately nonunique. The fixed-count argument
uses many sparse individual losses; the three-encoder interior result
still uses a joint loss or a loss on a remote source. Neither a
two-encoder result nor a theorem for three prescribed symbolwise
equality losses follows by changing the names of the variables.

### 12.3. Strong graph powers and noiseless networks

For a nonempty finite simple graph $G$ supplied by its adjacency
matrix, the classical zero-error graph capacity in bits is

$$
C_0(G)=\sup_{n\ge1}\frac1n\log\alpha(G^{\boxtimes n}),
$$

where $\alpha$ is the largest independent-set size. Two distinct
words are adjacent if at each coordinate their letters are equal or
adjacent. Each finite term can be found by exhaustive search. The
unknown is a uniform approximation guarantee for the supremum. This
is **one unrestricted codebook** in powers of **one fixed graph**.
Independent transmitters in (16), whole-word local answer tables
in (19) and functional recovery in (49) impose different constraints.
None of these reductions solves the strong-power problem.

One can locate the mismatch already in two bit columns. For index
coding let $D$ be the set of messages on which two tuples differ.
They are confusable exactly when the side-information graph induced
by $D$ has a sink: some receiver's desired word differs but none
of its known words does. For two columns this test is applied to
$D_1\cup D_2$. Adjacency in the strong square of the one-bit confusion
graph instead tests **each nonempty** $D_j$ separately.

For instance, split a shortest directed cycle into two nonempty
proper subsets. Each has a sink, but the union has none. Thus
strong-square adjacency implies two-bit confusion for all pairs
exactly when the side-information graph is acyclic. In the other
direction a sink $i$ in the union is a sink in each column containing
it. A column omitting $i$ lies outside $\{i\}\cup N_i$. Consequently
two-bit confusion implies strong-square adjacency exactly when every
such exterior is acyclic: a cycle there and the singleton $\{i\}$
are the two columns witnessing failure otherwise. Even containment
can therefore go wrong in both directions.

For index coding and arbitrary unit-edge multiple unicast, does a
uniform numerical algorithm exist? Section 10 identifies the missing
semidecision for the index problem and proves why a promised NO
distance cannot simply be appended to the present reduction. A
different reduction with the opposite orientation could change the
answer. A sharper estimate of an unknown positive distance is not
by itself an algorithm for bounding it away from zero.

The central distinction can now be stated without a channel model.
At a finite blocklength we can count successes, evaluate entropies
and verify a witness. At the limit we may need to certify that **no
later block** can improve a rate appreciably. For the numerical rows
of the table that certificate cannot be produced uniformly, even at
fixed additive accuracy. For the endpoint rows a different question
fails: whether the limiting value lies exactly on a specified face.
Confusing those two failures would erase the computational boundary
that the reductions reveal.
