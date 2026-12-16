# Undecidable asymptotic thresholds and the approximation problem in index coding

## Abstract

Given a directed single-unicast index-coding instance and an integer
lower bound $k$ on its asymptotic broadcast rate $\beta$, it is
undecidable whether $\beta=k$. In fact the equality cases are not
computably enumerable, even when $k$ is both the maximum size of an
acyclic induced subgraph and the polymatroid bound. The result holds
for equal-size messages, unrestricted encoders and decoders, and
either zero error or vanishing average error. It gives an undecidable
rate-one test on noiseless multiple-unicast networks.

The reduction replaces a groupcast instance on $v$ messages by a
single-unicast graph of rate exactly $v+\beta$. For circuit demands
of a matroid, both models have the same excess over their spanning
bounds. The excess vanishes exactly for almost-entropic rank tables
and is at least twice their sup-norm distance to the closed entropy
cone. We compare the two models also at a fixed alphabet size.
Even given an integral unrestricted optimum, vector-linear optimality
and finite zero-error attainment over some alphabet are both undecidable.
Only the latter of these two affirmative classes is enumerable.

**Exact comparison is not numerical approximation.** Uniform numerical
computability of $\beta$ is equivalent to semidecidability of
*non*-almost-entropic matroids. So is distinguishing equality from
an increase by any one fixed positive additive gap or fixed factor
greater than one. We give corresponding criteria for linear rates.
The opposite weak comparison $\beta\ge q$ is equivalent
to validity of one unconditional linear information inequality and to
tightness of several computable coding schemes. An explicit circuit
graph beats the vector-linear optimum over every field by more than
$1/14$ bit per message bit. This example and the obstructions to
transferring gaps from finite actions do not establish numerical
uncomputability of index coding.

## 1. Model, scope and imported results

An instance $\mathcal I$ on $V$ has $v=|V|\ge1$ messages and a finite
list of $s$ requests $(i,N)$, with $N\subseteq V\setminus\{i\}$. Each
message is requested at least once. A single sender observes independent
uniform $t$-bit strings $X_i$ and transmits a common $b$-bit string. The
receiver $(i,N)$ must recover $X_i$ from this string and $X_N$. In
**single unicast** each $i$ occurs once, and we draw arcs $i\to j$ for
$j\in N_i$. In **groupcast** several receivers may request the same
message with different side information. The number of messages is part
of the input. All constructions are effective, not necessarily efficient.

The broadcast rate is the infimum of the limiting upper ratios $b/t$
along codes with $t\to\infty$. Write $\beta_0$ for zero error at each
length and $\beta_{\rm van}$ for joint failure probability tending to
zero under the uniform input law. For each fixed instance, vanishing
mean error over the receivers is equivalent to vanishing joint error.
Independent random tapes can be fixed jointly at success probability at
least the average. We write $\beta$ for the common value proved below,
and $C_{\rm sym}=1/\beta$ for symmetric capacity in message bits per
broadcast bit. Logarithms are to base two unless indicated otherwise.

Here **c.e.** means computably enumerable: a machine halts precisely on
the positive inputs. On a promise domain we require this behavior only
on promised inputs. A numerical algorithm must halt on every valid
instance and positive rational tolerance and give a rational answer
within that tolerance.

| Blocklengths | Comparison | Quantity | Instance class | Status and proof input |
|---|---|---|---|---|
| Fixed finite alphabets and lengths | Existence of a code | Finite feasibility | Unicast or groupcast | Decidable by finite search |
| Some finite alphabet, zero error | $k$ versus $k+1$ given $\beta=k$ | Minimum whole output letters for one letter per message | Unicast or groupcast | Attainment c.e. but undecidable; Section 5.4, [2] |
| Asymptotic, either error convention | $=k$ versus $>k$, promised $\beta\ge k$ | $\beta$; equivalently membership of the diagonal point at $1/k$ | Directed single unicast; also repeated demands | Equality not c.e.; Sections 3-4, [1,2] |
| Asymptotic, closed regions | Zero error versus vanishing average error | Entire centralized rate region | Unicast or groupcast | Always equal; Section 2. No finite attainment implied |
| Asymptotic | Tightness of two computable lower bounds | Acyclic bound and polymatroid bound | Unicast or groupcast with the request selection in Section 4.1 | Equality not c.e.; Section 4 |
| Arbitrary vector lengths | $\beta_F=\beta$ or $\beta_{\rm lin}=\beta$ | Vector-linear optimality, prescribed or varying finite field | Unicast or groupcast, even with integral $\beta$ given | Each equality not c.e.; Section 5, [1,2] |
| Asymptotic, either error convention | $=1$ versus $<1$ | Symmetric network capacity | Unit-edge multiple-unicast directed acyclic networks | Equality not c.e.; Section 4 |
| Asymptotic | Prescribed precision; $=k$ versus $\ge k+c$ or $\ge\lambda k$ for fixed rational $c>0$ or $\lambda>1$ | $\beta$ | Unicast or groupcast | Each equivalent to non-almost-entropic matroids being c.e.; Section 6, [3]. Open here |
| Asymptotic | $=1$ versus $\le 1/\lambda$ | Symmetric network capacity | Marked networks of Section 4.2 | Same open criterion for fixed rational $\lambda>1$; Theorem 13 |
| Asymptotic | Exact representation of a distance, not its evaluation | $\beta=b+\mathrm{dist}_\infty(f,K)$ | Single unicast, integer input table $f$ | Proved transfer; Section 6.7. Also for each finite field with its rank closure |
| Arbitrary vector lengths | Prescribed precision for the linear rate | $\beta_F$ or $\beta_{\rm lin}$ | Unicast or groupcast | Equivalent to c.e. nonmembership in the corresponding normalized rank closure on matroids; Section 6.5 |
| Asymptotic | Equality versus fixed additive or relative loss | Linear optimality | Directed single unicast | Equivalent to computability of both rates; Section 6.6. Not an undecidability assertion |
| Asymptotic versus computable code costs | $\beta\ge q$; upper-bound tightness | Scalar linear, fixed-alphabet one-shot, fractional local, ordinary composite | Directed single unicast | Equivalent to IIP and MaxIIP; co-c.e., undecidable if non-almost-entropic matroids are not c.e.; Section 6 |
| Asymptotic | Strict nonlinear advantage | $73/6\le\beta\le 11+2/\log_2 3<37/3-1/14$; $\beta_F=37/3$ | One 208-vertex circuit graph, any finite field $F$ | Proved example; Section 7.1 and Appendix A.2, [11]. Not a hardness promise |
| Asymptotic | Zero versus positive excess | Circuit thresholds | Simple partial geometries generated by involutions | Decidable with explicit gaps; Section 7, [11] |
| Asymptotic | Fixed additive or factor gap | Vector-linear rate | Circuit reductions and their powers | Conditional on a separate rank-metric hardness premise; Section 8.4 |
| Arbitrary matrix dimensions | Zero versus a supplied positive residual | Optimization over signed permutation profiles | One common basis with diagonal readable signs | Numerically uncomputable by [17,18]; Appendix C. **Not** an index-coding rate |

The main threshold proof is in Sections 2-4. Section 5 separates
attainment from equality of infima. Section 6 treats algorithms with
and without a promised gap. Sections 7-8 and Appendices A and C give
certificates and counterexamples; Appendix B records the finite replays
and the precise extent of the Lean 4 formalization.

### 1.1. Entropy and matroids

For finite $E$, let $K_E$ be the Euclidean closure of the profiles
$(H(X_S))_{S\subseteq E}$ of finite joint laws. It is a cone. Independent
products add profiles. To scale a finite profile $h$ by $c\ge0$, put a
common independent flag of probability $c/n$ in every coordinate, for
integers $n>c$. On success include $n$ independent copies of the original
tuple, and on failure include constants. Each nonempty projection has
entropy $h_2(c/n)+c h(S)$, where $h_2$ is binary entropy. The empty
projection has entropy zero. Pass to the limit and then use closure.
In particular, normalized entropies and normalized conditional profiles
$S\mapsto H(X_S\mid W)/t$ lie in $K_E$: the latter are scaled finite
mixtures of entropy profiles.

A finite matroid $M=(E,R)$ is given by its rank table: $R$ is integer
valued, normalized at the empty set, monotone and submodular, with
singleton ranks at most one. Put $m=|E|$ and $r=R(E)$. A set $I$ is
independent if $R(I)=|I|$; a basis of a set is a maximal independent
subset, of size its rank. A circuit is a minimal dependent set. We use
the elementary basis properties that an independent set extends to a
basis and that for a basis $B$ and $e\notin B$ there is a unique
circuit in $B\cup\{e\}$, the fundamental circuit. Indeed, if two such
circuits existed, the intersection of their supports in $B$ would also
span $e$ by submodularity and independence of $B$, contradicting
minimality. Write $\mathrm{cl}(I)=\{e:R(I\cup\{e\})=R(I)\}$;
a flat is a set equal to its closure.

The matroid is **almost entropic** if $R\in K_E$. Set
$$
d=\mathrm{dist}_\infty(R,K_E).
$$
Remove loops (rank-zero elements) and coloops (elements in every basis).
Restriction and extension by constants and independent fair bits,
respectively, show that even $d$ is unchanged. The empty remainder is
an affirmative case. Otherwise $1\le r<m$, each element lies in a
circuit, and every circuit has at least two elements. All parameters
below refer to this reduced matroid.

### 1.2. Precisely which results are imported

The exact undecidability results use established mathematical inputs,
not a conjecture about approximating the entropy cone. The following
distinctions matter.

* **Recognition.** We use the matroid restriction proved in [1, Section 7,
  proof of Theorem 1]: membership of finite rank tables in $K_E$ is
  undecidable. The displayed theorem for arbitrary integer vectors alone
  would not justify restricting the inputs to matroids.
* **Direction of the reduction.** For the stronger one-sided conclusions we
  use [2, Theorem 2.11, Definition 9.15 and Theorem 9.16] and [1, Section
  7.2 and proof of Theorem 1]. There is a fixed finitely presented,
  torsion-free sofic group with undecidable word problem. From a word
  $w$ one computes a finite family $\mathcal F_w$ of simple rank-three
  matroids such that
  if $w\ne1$, some member has rank arbitrarily well approximated by
  normalized complex linear ranks; if $w=1$, **no** member is almost
  entropic. Here a linear rank on $S$ is the dimension of the joint
  image of the maps indexed by $S$ from a common finite-dimensional
  vector space, and the normalizer is a positive integer. One names
  the word by a generator and introduces intermediate products, an
  identity and inverses to obtain a symmetric triangular presentation.
  Enumerate identifications of generators that keep the marked letter
  distinct from the identity, and completions by triangular relations,
  closed under cyclic shifts and inversion. Retain the consistent
  rank-three tables of [1, Construction 24]; the finite matroid and
  incidence axioms are directly checkable. The negative implication uses
  [1], not just the linear converse of [2]. Section 5.1 proves the
  positive implication over **each prescribed finite field**.
* **Exact entropic representation.** Only Section 5.4 needs [2,
  Problem 1.1 and Theorem 7.3]: it is undecidable whether there is a
  discrete law with profile $\lambda R$ for some $\lambda>0$. There
  is no closure in this input theorem.
* **Computability.** For one proof of the reverse numerical implication
  we use [3, Theorem 10.3]: a machine halting precisely on the finite
  matroids that are not almost entropic implies uniform computability
  of the growth exponents of all finite closure systems. This is an
  implication between two conjectures. We do not import either as
  a fact. Section 6.5 also gives a direct proof for the coding problems.
* **Separation certificates.** Section 7 uses the four-variable entropy
  inequality [11, Theorem 1], stated there in full. Section 8 uses the
  coding lemma [15, Lemma 2] for an almost-entropic extension and
  [16, Theorem A(1)] only for a restriction on possible reductions.
  The finite-action hardness input [17, Theorem 7.3] and [18,
  Theorem 1.1] is used only in Appendix C for a restricted optimization
  problem and a counterexample to a proposed transfer. None of these
  inputs supplies a hard coding gap promise.

In particular, almost-entropic matroids are **not c.e.** Indeed, normalized
linear rank limits are almost entropic [1, Lemma 40]; for a finite field
of order $q$, the entropy of a uniform linear image is just its dimension
times $\log q$. Thus $w\ne1$ iff some member
of $\mathcal F_w$ is almost entropic. A semidecision procedure could be
run in parallel on this finite family. But trivial words are c.e. by
enumerating products of conjugates of relators and their inverses, so
semideciding nontriviality as well would decide the word problem.
This argument gives no conclusion that the *complement* of the
almost-entropic class fails to be c.e.

### 1.3. Relation to earlier coding results

Matroid and network reductions for index coding appear in [4,5], and
groupcast-to-unicast reductions in [6]. The storage duality and the
unicast product formula used here are known [7,8]; we give direct proofs
that allow repeated demands. A strict advantage of nonlinear codes on
individual unicast instances is known [9]. Section 5 concerns the
algorithmic problem of recognizing equality of two **infima**.
Undecidability of exact solvability over some finite alphabet [10] is
different from undecidability of a limiting rate. Neither an optimal
finite block nor a fixed confusion graph whose ordinary graph powers
model long messages is assumed.

## 2. Storage and simultaneous recovery

A **storage set** $\mathcal A\subseteq(\{0,1\}^t)^V$ obeys all implications
$$
x_N=x'_N\quad\Longrightarrow\quad x_i=x'_i
\qquad(x,x'\in\mathcal A,\ (i,N)\in\mathcal I).
$$
Equivalently, there is a recovery function on each realized context;
extend it arbitrarily elsewhere. The stored coordinates need not be
independent. Let $A_t(\mathcal I)$ be the maximum size and put
$\gamma(\mathcal I)=\sup_{t\ge1}t^{-1}\log A_t(\mathcal I)$.
Concatenation gives $A_{t+u}\ge A_t A_u$, so the supremum is a limit.
Indeed, using $\lfloor t/u\rfloor$ copies of an optimal $u$-block and
padding proves the corresponding lower limit for every $u$.

**Lemma 1 (storage duality).** For either request model,
$$
\beta_0=\beta_{\rm van}=v-\gamma,\qquad 1\le\beta\le v. \tag{1}
$$

**Proof.** If the failure probability is $p$, the successful part of
each broadcast fiber is a storage set. Thus
$(1-p)2^{tv}\le2^b A_t$. In particular $1-p\le2^{b-t(v-\gamma)}$,
giving an exponential success bound below the limiting cost, not
just a converse for vanishing error.

Conversely, bitwise XOR translates of a storage set are storage
sets. With $Q=2^{tv}$, take
$L=\lceil(Q/A_t)(1+\ln Q)\rceil$ independent uniform translates of
an optimal one. The expected number of uncovered words is at most
$Q\exp(-LA_t/Q)<1$. Fix a cover and transmit the index of a translate
containing the input. A receiver undoes the side-information shifts,
uses local recovery, then restores its demanded shift. The length is at
most $tv-\log A_t+\log(1+tv\ln 2)+2$. This proves (1) and convergence
of the optimal zero-error length divided by $t$. Deleting any demanded
coordinate is injective on a storage set, giving the lower bound one;
sending everything gives the upper bound. $\square$

There is also an exact success **exponent**. Write $P_{\mathcal I}(t,b)$
for optimal joint success and $z=2^b A_t/Q$. With only $2^b$ random
translates, use a containing translate on covered inputs. The mean
covered fraction and the fiber bound give
$$
\tfrac12\min(1,z)\le 1-(1-A_t/Q)^{2^b}\le P_{\mathcal I}(t,b)
 \le\min(1,z).
$$
The first inequality uses $1-e^{-z}\ge z/(1+z)$. Thus if $b/t\to c$,
then $-t^{-1}\log P_{\mathcal I}(t,b)\to\max(0,\beta-c)$.
Exponent zero is not a finite attainment criterion.

In fact the **closed rate regions** agree. Here the coordinates of a
rate vector are the individual message lengths divided by broadcast
length, with arbitrary nonnegative message lengths; take limits and
downward closure. Translate the entire joint success set of a code, not
a single fiber. A cover takes at most
$\lceil(1+\ln Q)/(1-p)\rceil$ shifts, where $Q$ is now the product of
the message alphabet sizes. Send a shift index and run the original
code on the shifted input. Each individual length is at most
$b-\log(1-p)$ by fixing the other messages and counting successes.
Thus the extra index length is $o(b)$ as $b\to\infty$ and $p\to0$.

A set of positions **spans** the requests if repeatedly adjoining a
demand whose side information is already present produces $V$. A spanning
set of size $b_0$ gives $\gamma\le b_0$ by projection. For a directed
single-unicast graph its complement is acyclic, and conversely: the
order of recovery is successive removal of a vertex with no outgoing
arc in the remaining subgraph.

**Lemma 2 (balanced list pruning).** Let $\mathcal F$ be a set of tuples
with $T$ bits per coordinate. Suppose that for each request and each
fixed side-information value, at most $L$ demanded values occur. For
integers $0\le\ell<T$ with $2^\ell\ge2sL$,
$$
|\mathcal F|\le 2^{1+v\ell} A_{T-\ell}(\mathcal I). \tag{2}
$$

**Proof.** Independently permute each full coordinate alphabet into
$2^\ell$ equal bins. Two distinct letters collide with probability
$(2^{T-\ell}-1)/(2^T-1)\le 2^{-\ell}$. For a fixed tuple, at most
$s(L-1)$ alternatives compete with its correct letters across all its
contexts. The union bound leaves some partitions for which at least
half the tuples have no such collision. On those tuples fix the vector
of bin indices in a largest class. Equal contexts now force equal
demanded letters. Label the letters in each selected bin bijectively
by $T-\ell$ bits. This is a storage set, proving (2). In particular
one fixes a bin per **message**, not per request. $\square$

### 2.1. Repairing all requests for the price of one per message

For a profile $h$ write $h(i\mid N)=h(N\cup\{i\})-h(N)$ and set
$u_i(h)=\max_{N:(i,N)\in\mathcal I}h(i\mid N)$. For any $h\in K_V$
and any real $T\ge\max_i h(i)$,
$$
T\gamma(\mathcal I)\ \ge\ h(V)-\sum_i u_i(h). \tag{2a}
$$
To prove it, first take a rational finite law with entropy profile
$h$ in bits, and $T>0$. At large denominator multiples $n$ the joint
type class (all words of empirical law exactly that law) has log-size
$nh(V)-O(\log n)$. Each marginal alphabet needs at most $\lceil nT\rceil$
bits. For request $(i,N)$ each fixed side word admits at most
$2^{nu_i(h)}$ possible demanded words. Indeed the joint count is
$n!/\prod_x(nP(x))!$ for the law $P$, giving the stated estimate by
the factorial formula. Each admissible marginal or conditional word
has product probability $2^{-nh(i)}$ or $2^{-nh(i\mid N)}$ under the
corresponding marginal or conditional law, giving the upper bounds.

Give each possible word at $i$ an independent uniform label of
$\lceil nu_i(h)+\log(2s)\rceil$ bits. The same collision argument
as in Lemma 2 leaves at least half the tuples good for some labeling.
Freeze the vector of labels on a largest good class. The surviving
words, still at width $\lceil nT\rceil$, give exact storage. Divide
the log-size by $n$ and take the limit. Approximate arbitrary profiles
in $K_V$ by rational finite laws, using the larger of $T$ and their
maximum singleton entropy as width parameter. This proves (2a), also
when $T=0$ by subadditivity. In particular
$$
\gamma(\mathcal I)=
\max_{\substack{h\in K_V\\ h(i)\le1\ \forall i}}
 \left(h(V)-\sum_i u_i(h)\right).
$$
The reverse inequality follows from normalized storage laws with
all $u_i=0$; the displayed feasible set is compact by subadditivity.

### 2.2. An exact single-unicast replacement

Let $d_i$ denote the number of requests for $i$. Form $U(\mathcal I)$
with a main $Z_i$ for each message and a share $T_{ij}$ for each
request $(i,N_{ij})$. The main sees its bundle $T_i$ of $d_i$ shares.
The share sees all its siblings and the mains $Z_{N_{ij}}$, and
nothing else. Then
$$
\boxed{\quad\gamma(U(\mathcal I))=s-v+\gamma(\mathcal I),\qquad
\beta(U(\mathcal I))=v+\beta(\mathcal I).\quad} \tag{2b}
$$

**Proof.** Lift any storage set by taking the XOR of each bundle to
be its main. This adds $s-v$ free coordinates. The main takes that
XOR; each share recovers its main using its original request, then
subtracts its siblings. For the converse, take a uniform point of
any nonempty storage set of $U(\mathcal I)$ and divide entropies by
the bit width. Let $Z,T$ be all mains and shares, and $h$ the main
profile. For any $j$ the siblings $W=T_i\setminus\{T_{ij}\}$ together
with $Z_{N_{ij}}$ determine $T_{ij}$ and then $Z_i$. Thus
$$
\begin{aligned}
H(Z_i\mid Z_{N_{ij}})
&=I(W;Z_i\mid Z_{N_{ij}})\le I(W;Z)\\
&=H(W)-H(T_i\mid Z)\le d_i-1-H(T_i\mid Z).
\end{aligned}
$$
The inequality is the chain rule; the second equality uses recovery
of the omitted share given $W,Z$. The last expression is independent
of $j$. Maximize over $j$ **before** summing over $i$. Conditional
subadditivity and (2a) give
$$
H(Z,T)\le s-v+h(V)-\sum_i u_i(h)\le s-v+\gamma(\mathcal I).
$$
Take suprema and use (1). This is an identity of asymptotic values,
not a claim about finite optimal colorings. Section 5 proves the
same identity for vector-linear coding. $\square$

**A same-width estimate.** Write $A^{\mathcal I}(q)$ for the storage
maximum over a $q$-letter alphabet; $A^{\mathcal I}(2^t)=A_t(\mathcal I)$.
For any $q\ge2$, using cyclic addition in place of XOR,
$$
 A^{\mathcal I}(q)\ \le\
 q^{v-s} A^{U(\mathcal I)}(q)\
 \le \left(\prod_i d_i\right) A^{\mathcal I}(q). \tag{2c}
$$
The lower bound is the lift above. Fix a storage set on the replacement.
For each realized main tuple $z$ let $w_i(z)$ be the number of different
bundles at $i$ over $z$. The fiber has size at most $\prod_i w_i(z)$;
it need not be a product. For request $j$ at $i$ and fixed main
context $x$, let $n_j(x,b)$ count the different sibling strings in
this context with main letter $b$. The context and siblings recover
both the omitted share and the main, so
$$
\sum_b n_j(x,b)\le M_i:=q^{d_i-1},\qquad
n_j(z_{N_{ij}},z_i)\ge w_i(z).
$$
In the second inequality, deleting the share is injective over a fixed
main tuple. In particular, with $f_i(z)=w_i(z)/M_i$ and empty maxima
taken as zero, we have
$$
0<f_i(z)\le1,\qquad
\sum_b\max_{\substack{z_{N_{ij}}=x\\z_i=b}} f_i(z)\le1 .
\tag{2d}
$$
For each $i$ independently order the tokens $(b,l)$, $1\le l\le M_i$,
uniformly at random, **using the same order for all its requests**.
Predict the letter of the first token with $l\le n_j(x,b)$, arbitrarily
if none exists. At $z$ the union of the $d_i$ eligible sets has at
most $d_i M_i$ tokens, with at least $w_i(z)$ correct tokens common
to them all. The first token of the union is uniform, so all requests
at $i$ succeed with probability at least $w_i(z)/(d_i M_i)$.
Multiply over $i$ and sum over $z$. The winning mains for each fixed
choice of orders form a storage set, proving (2c).

**Exact binary identity.** At one bit the factor $\prod_i d_i$ is
unnecessary:
$$
A_1(U(\mathcal I))=2^{s-v}A_1(\mathcal I). \tag{2e}
$$
For each $i,z$, label the $w_i(z)$ possible bundles injectively by
the first $w_i(z)$ positions of $\{1,\ldots,M_i\}$ if $z_i=0$,
and by the last $w_i(z)$ if $z_i=1$. Two mains that conflict on
request $(i,N_{ij})$ use disjoint positions there by (2d). At a
fixed vector of labels, projection to the mains is injective and
its image is groupcast storage. There are $2^{s-v}$ label vectors,
giving the upper bound. The XOR lift attains it. This argument
concerns **one bit**, not arbitrary binary blocklengths.

At the level of codes one may also send a groupcast broadcast on the
mains together with $Z_i\oplus\bigoplus_j T_{ij}$ for each $i$.
This gives the first inequality below, and (2c) and the success
bounds after Lemma 1 give the second:
$$
P_{\mathcal I}(t,b)\le P_{U(\mathcal I)}(t,b+vt)
  \le 2\left(\prod_i d_i\right)P_{\mathcal I}(t,b).
$$

## 3. From matroid rank to a broadcast threshold

Let $\mathcal C$ be the circuits, $d_e$ the number containing $e$, and
$a=\sum_e d_e$. The **circuit groupcast** $G_M$ has messages $Z_e$ and
requests $(e,C\setminus\{e\})$ for every incidence $e\in C$. Its
spanning sets include the bases. The **single-unicast graph**
$U_M=U(G_M)$ has $m+a$ vertices. With $T_e$ denoting the bundle at
$e$, its entire request list is

$$
\begin{array}{c|l}
\text{demand}&\text{side information}\\ \hline
Z_e&T_e\\
T_{e,C}&T_e\setminus\{T_{e,C}\},\ Z_{C\setminus\{e\}} .
\end{array}
$$

These are independent messages in the broadcast problem. Relations
between them below are imposed **only inside storage sets**. Define
$$
D=a-m+r,\quad k=2m-r,\qquad
\Delta_U=\beta(U_M)-k,\quad
\Delta_G=\beta(G_M)-(m-r).
$$

**Theorem 3 (quantitative reduction).** The excesses are identical:
$$
\Delta:=\Delta_U=\Delta_G=D-\gamma(U_M)=r-\gamma(G_M),\qquad
\frac{\Delta}{k+1+\Delta}\le d\le\frac{\Delta}{2}\le\frac r2. \tag{3}
$$
In particular,
$$
\frac d m\le\frac d{m-r}\le 2d\le\beta(U_M)-k
\le\frac{(r+1+2m)d}{1+d}\le\frac{(r+1+2a)d}{1+d}. \tag{4}
$$
Both thresholds are met exactly if and only if $M$ is almost entropic.

### 3.1. Determining lists and removal of the extra side information

The equalities in (3) follow from (1) and (2b).
Normalize the entropies of a uniform point in a nonempty storage set
by $t$, writing $H$ also for the normalized quantities. For $G_M$,
if the joint entropy is $r-\delta$, then for every $S\subseteq E$
$$
R(S)-\delta\le H(Z_S)\le R(S).
$$
Indeed, a basis of $S$ recovers $S$ and extends to a basis of $E$.
The restriction is determined by $R(S)$ coordinates, and extending
to a full basis costs at most $r-R(S)$ more. Now add the profile of
one shared independent fair bit scaled by $\delta/2$:
$$
h'(S)=H(Z_S)+(\delta/2)\mathbf 1_{\{S\ne\varnothing\}}.
$$
This profile belongs to $K_E$ and has error at most $\delta/2$ on
every subset, including the empty set. There is no singleton bound
in the definition of $d$. Taking the infimum of the deficits gives
$2d\le\Delta\le r$. In particular a $kt$-bit broadcast on $U_M$
has success at most $2^{-2td}$, and the optimal success exponent
at this budget is exactly $\Delta$.

There is also a direct finite statement about the **actual mains**
of any storage set for $U_M$, without changing blocklengths. It will
give the acyclic lower bound and identify what a near-optimal code
forces before the asymptotic repair of Section 2.1.

Fix a basis $B$. In the bundle of each $e\notin B$ omit the share of
its fundamental circuit relative to $B$; in each basis bundle omit
any one share. Call the retained shares $W$. The list
$$
\mathcal L=(Z_B,W)
$$
has $D$ coordinates and determines the entire stored tuple on $U_M$.
First recover the missing nonbasis shares from their siblings and
$Z_B$, then the nonbasis mains from their bundles, finally the missing
basis shares. In particular $\gamma(U_M)\le D$.

Let the joint entropy be $D-\delta$. The same deficit applies to
**every** permitted list. Any $j$ entries have entropy at least
$j-\delta$ because the other $D-j$ entries contribute at most $D-j$.
For disjoint sublists $P,Q$, this gives
$I(P;Q)\le |P|+|Q|-H(P,Q)\le\delta$.
Extending independent sets to bases gives $H(Z_I)\ge |I|-\delta$
for every independent $I$.

Fix $e\in C$. Take a basis containing $e$ and omit $T_{e,C}$ at $e$.
Let $U$ consist of its siblings. **All** main coordinates are determined
by $\mathcal L\setminus U$: the first two recovery stages use no
retained share of a basis element. Hence $I(U;Z_E)\le\delta$. But
$U,Z_{C\setminus\{e\}}$ recover $T_{e,C}$ and then $Z_e$. Consequently
$$
\begin{aligned}
H(Z_e\mid Z_{C\setminus\{e\}})
 &= I(U;Z_e\mid Z_{C\setminus\{e\}})\\
 &\le I(U;Z_C)\le I(U;Z_E)\le\delta . \tag{5}
\end{aligned}
$$
The first inequality uses the chain rule, not monotonicity of mutual
information under conditioning. An empty sibling set causes no problem.

For a basis $I$ of $S$, every $e\in S\setminus I$ has a circuit inside
$I\cup\{e\}$. Thus
$$
R(S)-\delta\le H(Z_S)\le R(S)+(|S|-R(S))\delta . \tag{6}
$$
Nullity $|S|-R(S)$ is nondecreasing, so the main profile itself
is within $(m-r)\delta$ of $R$. The stronger $2d\le\Delta$ above
need not use this particular profile.

**How much can the actual mains exceed rank?** Define
$$
\lambda_e=d_e-1-H(T_e\mid Z_E),\quad
\lambda(S)=\sum_{e\in S}\lambda_e,\quad
w(S)=\max_{I\subseteq S\ {\rm independent}}\lambda(I),\quad
\rho_M=\max_{\varnothing\ne S\subseteq E}\frac{|S|}{R(S)} .
$$
By Section 2.2, $\lambda_e\ge0$ bounds every conditional defect at
$e$. In any determining list reveal $Z_B$ and the retained nonbasis
shares first. These already determine $Z_E$, so the remaining shares
cost at most $\sum_{e\in B} H(T_e\mid Z_E)$. Subtracting from $D$
gives $r-H(Z_B)+\lambda(B)\le\delta$ for **every** basis. Extend a
maximum-weight basis of $S$ to one of $E$ for the lower bound below;
for the upper bound charge the elements outside that basis of $S$:
$$
 R(S)-\delta+w(S)\le H(Z_S)\le R(S)+\lambda(S)-w(S).
 \tag{6a}
$$
For any nonnegative weights on $S$, greedily inserting independent
elements in decreasing order takes a basis of each positive level set
$X=\{e:\lambda_e\ge u\}$ in $S$. Integrating $|X|\le\rho_M R(X)$
over $u>0$ yields $\lambda(S)\le\rho_M w(S)$. Since $w(S)\le\delta$,
$$
-\delta\le H(Z_S)-R(S)\le(\rho_M-1)\delta. \tag{6b}
$$
The upper coefficient is sharp when $\rho_M=m/r$ and every $d_e\ge2$.
Take independent uniform mains, set the first share equal to its main,
choose $d_e-2$ shares freely and force zero bundle XOR. Siblings alone
recover each share. Total entropy is $a-m$, so $\delta=r$ and the
excess at $E$ is $m-r$. Three parallel elements of rank one already
give this example. The original mains need not be groupcast storage.

### 3.2. Achievability from the closed cone

Suppose first $d<1$ and take $d<\xi<1$. By closure and then continuity
on a fixed finite alphabet, choose a rational joint law $P$ with
$|H_P(S)-R(S)|<\xi$ for all $S$. Here entropies are in bits, not
normalized. At denominator multiples $n$ the joint type class of
Section 2.1 has log-size at least $n(r-\xi)-O_P(\log n)$ and each
projected alphabet has at most $2^{n(1+\xi)}$ words. Given a word on
$Y=C\setminus\{e\}$, the number of admissible $e$-words is at most
$$
\frac{\prod_y(nP_Y(y))!}{\prod_{y,z}(nP_{Y,e}(y,z))!}
\le 2^{n(H_P(C)-H_P(Y))}\le 2^{2n\xi}.
$$
The middle inequality follows by summing their product conditional
probabilities; the last uses $R(C)=R(Y)$.

Label each coordinate alphabet by $T=\lceil n(1+\xi)\rceil$ bits and
apply (2) to $G_M$ with $\ell=\lceil 2n\xi+\log(2a)\rceil$. For large
$n$ we have $\ell<T$, and $(T-\ell)/n\to1-\xi$. This gives
$$
\gamma(G_M)\ge\frac{r-(2m+1)\xi}{1-\xi},
\qquad \Delta\le\frac{(k+1)\xi}{1-\xi}.
$$
Rearrange and let $\xi\downarrow d$. If $d\ge1$ the left inequality
in (3) involving $d$ is automatic. This proves (3). For (4) use
$(1+d)\Delta\le(k+1+2\Delta)d\le(2m+1+r)d$.
The proof requires neither an exact finite representation nor an
effective sequence of approximating laws. $\square$

### 3.3. Refinement for points on basis lines

**Proposition 4.** Suppose $M$ is simple (no loops or parallel pairs)
and has a basis $B$ such that each nonbasis element lies in the closure
of a pair of basis elements. In any stored tuple of Section 3.1 with
deficit $\delta$, the main profile **conditioned on the retained
shares** for $B$ is within $4\delta$ of $R$ in rank three and within
$5\delta$ in rank four.

**Proof.** Fix one list for $B$ and the single profile
$h(S)=H(Z_S\mid W)\in K_E$. We have $h(B)\ge r-\delta$.
For any other basis $B'$, (5) on its fundamental circuits gives
$H(Z_B\mid Z_{B'},W)\le |B\setminus B'|\delta$. Therefore
$h(B')\ge r-(r+1)\delta$, and extension of an independent subset of
$S$ gives $h(S)\ge R(S)-(r+1)\delta$.

Put $F=\mathrm{cl}(S)$, $I=B\cap F$ and
$P=F\setminus\mathrm{cl}(I)$. Given $Z_I,W$ one recovers all
of $Z_{\mathrm{cl}(I)}$, since the fundamental circuits relative
to $B$ for these nonbasis elements use only $I$. Extend $I$ to a basis
of $F$ using $R(F)-|I|$ points of $P$. Each further point of $P$
costs at most $\delta$ by (5), so
$$
h(S)\le R(S)+\bigl(|P|-R(F)+|I|\bigr)\delta .
$$
Each point of $P$ lies on a basis line with both endpoints outside
$F$: one endpoint in $F$ would force the whole line into $F$. Two
different points of $P$ on the same line would do so as well, by
simplicity. Thus $|P|\le\binom{r-|I|}{2}$ and if $P$ is nonempty at
least one point has already been used in the extension. Combining the
two errors proves the claim. This is a stability estimate
for matroids with the stated cover, not an assertion about arbitrary
rank-four polymatroids. $\square$

### 3.4. Failure probabilities at the threshold itself

At alphabet size $q$, let $p_G,p_U$ be the minimum joint failure
probabilities with respectively $m-r$ and $k$ broadcast letters,
one letter per message. Then
$$
1-p_G=\frac{A^{G_M}(q)}{q^r},\qquad
1-p_U=\frac{A^{U_M}(q)}{q^D},\qquad
p_U\le p_G\le\bigl[1+(1-2/q)\rho_M\bigr]p_U . \tag{6c}
$$
In particular, along any sequence of alphabets, vanishing error at
the **exact budget** transfers in both directions. A statement about
the limiting ratio of lengths would not imply this.

**Proof.** A basis or determining list projects a storage set
injectively. Its translates supported on the complementary positions
are disjoint: agreement on the list would force the two original
words, hence the two shifts, to coincide. Transmit the shift on the
covered inputs. The number of shifts is exactly the broadcast budget
in codewords, so this attains the fiber bound even if the projection
is not onto. The lift gives $p_U\le p_G$.

For the reverse take an optimal unicast family and the scores in
(2d). Put $w_z=\prod_i f_i(z)$ and $W=\sum_z w_z$ over distinct
realized mains. For every basis $B$,
$$
 q^r(1-p_U)\le W\le \sum_z\prod_{i\notin B}f_i(z)\le q^r.
$$
The first bound uses the product of the bundle projection sizes.
For the last, fix $z_B$. Each nonbasis fundamental context is fixed.
Replace each score by its maximum for that context and letter, and
sum over all nonbasis letters. The resulting product is at most
one by (2d). Put $c_i=\sum_z w_z(f_i(z)^{-1}-1)$. Expanding
$\prod_{i\in B}(1+(f_i(z)^{-1}-1))$ gives
$\sum_{i\in B}c_i\le q^r-W$. The greedy argument of (6b) now gives
$\sum_i c_i\le\rho_M(q^r-W)$.

Independently at each $i$ choose a uniform preferred letter and a
uniform $u\in(0,1/2)$, shared across all requests and contexts at
$i$. Keep a main tuple there if its score exceeds $u$ for the
preferred letter, or $1-u$ otherwise. Two different letters with
the same context cannot both pass, by (2d). Thus the tuples passing
everywhere form groupcast storage. A score $f$ passes with probability
$g(f)=f-(1-2/q)\min(f,1-f)$. Since $0\le g(f)\le f$, the product
loss at $z$ is at most $w_z\sum_i(1-g(f_i(z))/f_i(z))$. Consequently
$$
A^{G_M}(q)\ge W-(1-2/q)\sum_i c_i
\ge W-(1-2/q)\rho_M(q^r-W).
$$
Use the lower bound on $W$ to obtain (6c). $\square$

The binary argument does not extend by simply assigning survival
probability $f$ to each letter. Locally, take three four-letter
shares with high bits $x,y,z$ and low bits of even parity. Set the
main to $(a,b)=(x\oplus y,x\oplus z)$. For the three omitted shares
use contexts $a,a\oplus b,b$, respectively. The missing share is
recoverable and each main has eight bundles out of sixteen sibling
positions. Yet any two mains agree in one context, so at most one of
the four can be guessed correctly in all three contexts. Thus the
value $g(1/2)=1/4$ is sharp for this local rule. This is not a
counterexample to equality of global storage maxima.

## 4. Exact comparisons

**Theorem 5.** Under the promise $\beta\ge k$ for a positive input
integer $k$, the equality cases $\beta=k$ are not c.e., for single
unicast and for groupcast. This also holds for membership of a
specified rational diagonal point in the closed capacity region.

**Proof.** Use $U_M$ with $k=2m-r$, or $G_M$ with $k=m-r$.
Theorem 3 and Section 1.2 prove the claim; for an empty remainder
use a fixed affirmative matroid, for example a parallel pair.
Even if every groupcast message must have at least two genuinely
different demands, replace each element by three parallel copies
before forming $G_M$. The new rank of a set is the old rank of its
projection. Restricting to one copy or duplicating variables preserves
almost entropicity, and the two pair circuits at each copy give
incomparable side sets.

On the diagonal the closed region contains $(1/k,\ldots,1/k)$ iff
$C_{\rm sym}\ge1/k$. Indeed, from unequal message lengths one can
truncate to the shortest by fixing extra bits, choosing their values
by averaging so as not to increase average error; then take limits.
The promise turns this membership test into equality. $\square$

### 4.1. Tightness of outer bounds

Let $\mathrm{MAIS}$ be the maximum number of vertices inducing
an acyclic subgraph. In groupcast maximize also over a choice of
one request per message. This equals $v$ minus the smallest size of
a spanning set: use the request that first recovers each missing
message, or conversely peel an acyclic complement in sink order.
Define a polymatroid bound
$$
\beta_{\rm PM}(\mathcal I)=v-\max h(V),
$$
where $h$ ranges over normalized monotone submodular functions on $V$
with $h(i)\le1$ and $h(N\cup\{i\})=h(N)$ for every request. This is
a finite rational linear program. Equivalently, add a broadcast
coordinate $Y$ to independent unit messages and minimize its rank
subject to deterministic encoding and decoding. Indeed, the conditional
rank given $Y$ is $h$, and conversely the joint rank is $|S|$ on
messages $S$ alone and $v-h(V)+h(S)$ on $S\cup\{Y\}$. The marginal
bounds on $h$ give monotonicity and diminishing returns across the two
layers. In either model $\mathrm{MAIS}\le\beta_{\rm PM}\le\beta$
by spanning and (1).

**Proposition 6.** On $U_M$ both bounds equal $k$, whether or not $M$
is almost entropic. On $G_M$ both bounds equal $m-r$.
Consequently testing tightness of either indicated bound is undecidable,
indeed its equality cases are not c.e.

**Proof.** The complement of a determining list in Section 3.1 is
acyclic of size $k$. For $S$ a subset of the vertices let
$s_e=|S\cap T_e|$ and
$P_S=\{e: Z_e\in S\text{ or }T_e\subseteq S\}$. Set
$$
h(S)=\sum_e \min(s_e,d_e-1)+R(P_S).
$$
Adding a nonfinal share contributes one. Completing a bundle, or
adding a main, contributes the marginal rank of its element, zero
if already counted. These increments belong to $[0,1]$ and can only
decrease as $S$ grows, proving submodularity. A main adds nothing
given its bundle. The last share adds nothing given its siblings
and the other circuit mains. Thus $h$ is feasible with $h(V)=D$.
For $G_M$, use $R$ itself and the spanning bound of a basis. Apply
Theorem 5. $\square$

### 4.2. A noiseless network consequence

For a single-unicast graph $G$ and a positive integer $k$, make a
distinct source, splitter and destination for each message. Give each
source one unit edge to its splitter, which has an edge to a common
encoder and one to each destination knowing the message in $G$. A
fan-out node receives $k$ unit edges from the encoder and has $k$
unit edges to each destination. The network is acyclic; parallel
edges can be subdivided through private vertices.

**Proposition 7.** In the block model with noiseless unit edges this
network satisfies, under either error convention,
$$
C_{\rm net}(G,k)=\min\{1,k/\beta(G)\}. \tag{7}
$$
Consequently equality to one is not c.e., even for this family.

**Proof.** For $u$ source bits and $t$ bits per edge, conditioning on
all other messages bounds success by $2^{t-u}$ using the source cut.
Broadcasting the $kt$ bits on the central cut gives an index code:
each receiver can simulate its side links and the fan-out. This
preserves joint success. In the other direction, run an index code
with $u$-bit messages and $b$ broadcast bits at edge length
$\max\{u,\lceil b/k\rceil\}$ by routing the known messages and copying
the broadcast. Passing to limits proves (7). On $U_M$ the second term
is at most one, so apply Theorem 5. This uses neither an error
equivalence for arbitrary distributed networks nor a fixed number of
sessions. $\square$

For the marked circuit network the capacity loss is therefore
$$
1-C_{\rm net}(U_M,k)=\frac{\Delta}{k+\Delta}
 \ \ge\ \frac{2d}{k+2d}.
$$
This is a bound in terms of the unknown distance, not a supplied
positive rational separation.

At matched message and edge widths the two simulations preserve even
the optimal joint success. Thus at $u=t$ the marked circuit network
has failure $p_U$ from (6c) with $q=2^t$, and success at most
$2^{-t\Delta}$. This conclusion concerns the indicated networks,
not arbitrary noiseless directed acyclic networks.

## 5. Linear optimality and finite attainment

For a fixed finite field $F$ write $\beta_F$ for the infimum of $b/t$
over linear encoders with $t$ symbols per message and $b$ broadcast
symbols. Write $\gamma_F$ for the supremum of $\dim W/t$ over linear
storage subspaces $W$ over $F$. Put $\beta_{\rm lin}=\inf_F\beta_F$
and $\gamma_{\rm lin}=\sup_F\gamma_F$: one may vary the field along
a sequence but must use a **single finite field per code**. Then
$$
\beta\le\beta_{\rm lin}=v-\gamma_{\rm lin}\le\beta_F=v-\gamma_F. \tag{8}
$$
The kernel of a valid encoder is a storage space, and a quotient map
by a storage space is a valid broadcast. Linear recovery exists since
the demanded projection factors through the observations. If any
linear observation leaves a nonzero ambiguity in the demanded
coordinate then success under uniform inputs is at most the reciprocal
of the field size, even with a nonlinear decoder. Thus vanishing error
does not change (8). Repeating a field code and injecting binary
messages into field blocks, with rounding at the two ends, proves
the first inequality.

**Theorem 8.** Let $L$ mean either $\beta_{\rm lin}$ or $\beta_F$ for
any prescribed finite field $F$, in particular the binary field.
For directed single unicast and for groupcast:

1. The cases $L=k$ under the promise $L\ge k$ are not c.e.
2. The cases $L=\beta$ are not c.e., even if the integer value of
   $\beta$ is supplied and equals a spanning lower bound.
3. Under the same promise of a supplied integer $\beta$, the least
   whole-letter cost over **all finite alphabets** is either $\beta$
   or $\beta+1$. Attainment of $\beta$ with zero error and arbitrary
   functions is c.e. but undecidable.

The second assertion compares two infima. The third asks for an
actual finite code. Both require instances for which the unrestricted
optimum is fixed in advance.

### 5.1. Linear approximation and exact repair

For a subspace $W$ of tuples write $\pi_S$ for projection onto $S$.
The conditional dimension of $i$ given $N$ is
$$
\dim\pi_{N\cup\{i\}}W-\dim\pi_N W
=\dim\pi_i(W\cap\ker\pi_N).
$$
Let $b_i$ be its maximum over the requests for $i$. In $\ell$ direct
copies of $W$ choose, independently for each $i$, a uniform linear map
from the $i$-coordinate to $\ell b_i+c$ symbols, with $s|F|^{-c}<1$.
For any request the probability of killing a nonzero vector of its
copied ambiguity space is at most $|F|^{-c}$ by a union bound.
Choose maps injective on all the respective ambiguity spaces. Intersect
their kernels on the copied tuple space. This loses at most
$\sum_i(\ell b_i+c)$ dimensions and leaves all requests exact.
Consequently $t\gamma_F(\mathcal I)\ge\dim W-\sum_i b_i$ whenever
all coordinate images fit in $t$ symbols. Apply the converse of
Section 2.2 to a uniform linear storage law, dividing entropies by
$t\log|F|$, and use this dimension bound on the projected mains.
Field addition gives the other direction. Thus **(2b) holds with
subscripts $F$ and also with subscripts $\rm lin$**.

It follows that $\beta_F(U_M)=k$ iff $R$ is a limit of normalized
linear ranks over $F$. Indeed, near-optimal storage spaces for $G_M$
give such ranks by the two-sided groupcast bound in Section 3.1.
Conversely, if the profile error is less than $\epsilon$ with
normalizer $n$, the joint image has dimension at least $n(r-\epsilon)$,
each coordinate fits into $\lceil n(1+\epsilon)\rceil$ symbols and
$b_i\le 2n\epsilon$ by the circuit ranks. The repair just proved gives
the required limit; direct sums allow $n$ to grow before $\epsilon$
decreases. This argument also allows the fields to vary.

**Why a prescribed characteristic works.** We give details of the
permutation argument behind the use of [2, Theorems 9.11 and 9.16].
When $w\ne1$, consider the member of $\mathcal F_w$ obtained by
identifying letters with equal group images and including every true
triangular relation among these images. This choice is for the proof,
not an algorithm. It has three basis points $b_i$ and, on each pair
of joints $i,j$, one point $s_{ij}$ per label $s$, with
$s_{ji}=(s^{-1})_{ij}$. The nontrivial lines are the joint lines
and triples $s_{ij},t_{jk},u_{ki}$ with $stu=1$ in the group.
These lines intersect pairwise in at most one point, by cancellation.
All pairs are independent; a set not on a line and of size at least
three has rank three.

Soficity supplies sequences of permutations $P_s$ on $n$ points
such that each fixed true word fixes $1-o(1)$ of the points and each
nonidentity word fixes $o(1)$ of them, as fractions. This follows
by applying the finite approximate multiplication and separation
conditions to increasingly long words and their prefixes. Take exact
inverse permutations for reversed labels and the identity for the
neutral letter. For a nonidentity word, torsion-freeness makes its
first $a_0$ positive powers nonidentity, for each fixed $a_0$.
The fraction on cycles of length at most $a_0$ is at most the sum of
the fixed-point fractions of those powers. Longer cycles number at
most $n/(a_0+1)$. Letting $a_0$ grow shows there are $o(n)$ cycles.
Over **any** field $\dim\ker(I-P)$ for a permutation matrix $P$ is
its number of cycles: the vectors are constant on each cycle.

Use the maps from $(F^n)^3$ to $F^n$ given by
$b_i:Y\mapsto Y_i$ and $s_{ij}:Y\mapsto Y_i-P_sY_j$. Reversing a
slot changes its map by an invertible factor. To compute a joint
kernel, view selected slots as edges and selected joints as marked
vertices. In each connected component a spanning tree expresses all
unknowns in terms of one root vector; a mark forces it to zero.
An extra edge requires this vector to be fixed by a cycle word.
If all these words are true, the joint fixed space has dimension
$n-o(n)$ by subadditivity of codimension; any false word leaves
dimension $o(n)$. On three vertices a pair of distinct parallel
edges gives a false word, and a triangle gives a true word exactly
on a listed line. Thus the ranks divided by $n$ converge to the
specified table: a tree on $j$ joints contributes $j-1$, rising to
$j$ with a mark or an inconsistent cycle. This proves the desired
positive implication, rather than assuming complex ranks specialize
to a prescribed characteristic. When $w=1$ the unrestricted converse
in Section 1.2 excludes every member. The finite disjunction now
proves part 1 of Theorem 8.

### 5.2. A fixed alternative that is optimal only without linearity

For $p=2,3$ let $F_p$ be the rank-three column matroid over
$\mathbb F_p$ with columns
$$
A,\ B,\ C,\ D=A+B,\ E=A+C,\ F=B+C,\ H=A+B+C ,
$$
where $A,B,C$ are the standard basis. The six triples
$ABD, ACE, BCF, CDH, BEH, AFH$ are circuits in both. Any two of
$A,B,C$ together with $H$ form a basis. The determinant of $D,E,F$
has absolute value two over the integers, so this triple is a
circuit in $F_2$ and a basis in $F_3$.

**Lemma 9 (characteristic obstruction).** For the circuit requests of
$F_2$ over a field of odd characteristic, or of $F_3$ in characteristic
two, every linear storage space of symbol width $t$ has dimension at
most $8t/3$.

**Proof.** Write $\dim W=3t-z$ and use the coordinate names also for
the projections. The $ABC$ projection is injective. The three
subspaces on which only the $A$, $B$ or $C$ axis, respectively, can
be nonzero in that projection have dimensions at least $t-z$.
On each, $H$ is injective by the basis property. Their three $H$-images
therefore intersect in dimension at least $t-3z$. If this is positive,
choose axis lifts $a,b,c$ of the same nonzero value of $H$.

The circuits give
$D(a)=D(b)\ne0,\ D(c)=0$:
the first equality follows from recovery from $C,H$, nonvanishing
from recovery of $H$ from $C,D$, and the zero from $A,B$.
Likewise $E(a)=E(c)\ne0,\ E(b)=0$ and
$F(b)=F(c)\ne0,\ F(a)=0$. In characteristic two the nonzero vector
$a+b+c$ vanishes on the required basis $DEF$ of $F_3$. In odd
characteristic $a-b-c$ vanishes on $D,E$ but not $F$, contrary to
the circuit of $F_2$. Hence $3z\ge t$. $\square$

Let $N=F_2\oplus F_3$, with disjoint ground sets and additive rank.
It is almost entropic: uniform linear images give the two rank
profiles scaled by $\log p$, and the cone permits separate rescaling
and independent products. But over each finite field one component
loses at least $1/3$ in normalized linear storage dimension. The
dimension of the whole space is at most the sum of its projected
dimensions. Thus $\gamma_{\rm lin}(G_N)\le6-1/3$.

### 5.3. Selection between two storage problems

Pad $M$ and $N$ to a common rank $r_*$, if necessary by direct sums
with pairs of parallel nonloop elements of rank one. Such a pair
stores one symbol in every field. Padding preserves the two positive
implications for $M$ and the obstruction for $N$; a non-almost-entropic
restriction still prevents almost entropicity.

Form a groupcast $\mathcal J$ with the circuit demands on $X_e$ for
$M$ and $Y_f$ for $N$. For each pair $e,f$ introduce $P_{ef}$ with
the three requests, written demand $\leftarrow$ side information,
$$
P_{ef}\leftarrow (X_e,Y_f),\qquad
X_e\leftarrow P_{ef},\qquad Y_f\leftarrow P_{ef}.
$$
Pairing two bases bijectively gives $r_*$ coordinates $P_{ef}$ spanning
everything. Conversely, use an optimal sequence for $G_N$, make every
$X_e$ constant and copy $Y_f$ to $P_{ef}$. Thus
$\gamma(\mathcal J)=r_*$, independently of $M$.

In contrast,
$$
\gamma_F(\mathcal J)
=\max\{\gamma_F(G_M),\gamma_F(G_N)\}. \tag{9}
$$
Either component can be used alone. For the upper bound take any
linear storage space $W$ and let $W_0=W\cap\ker X$, where $X$ denotes
the full $X$ projection. Put $u=\max_e\dim X_e W$ and
$w=\max_f\dim Y_f W_0$. For every pair,
$$
\dim X_e W+\dim Y_f W_0
\le\dim(X_e,Y_f)W\le\dim P_{ef}W\le t .
$$
So $u+w\le t$. The projected spaces $XW$ and $YW_0$ solve their
respective storage problems with widths $u,w$ by injectively relabeling
each coordinate image linearly. Zero width contributes zero dimension.
Since $P$ is determined by $X,Y$,
$$
\dim W=\dim XW+\dim YW_0
\le u\gamma_F(G_M)+w\gamma_F(G_N).
$$
This proves (9), and taking suprema gives the version with subscript
$\rm lin$. Thus unrestricted saturation is automatic but linear
saturation requires the $M$ alternative.

If $\mathcal J$ has $v$ messages and $s$ requests, its unrestricted
rate is $v-r_*$ and that of $U(\mathcal J)$ is $2v-r_*$ by (2b).
Both are spanning bounds: in the latter case keep the $r_*$ spanning
mains and all but one share per bundle, omitting in each nonspanning
bundle the share used next in the original recovery order. For either
linear convention the corresponding rate equals the supplied integer
precisely when the padded $M$ alternative stores $r_*$. For $w\ne1$
some member meets this condition; for $w=1$ none does by (3), (8)
and restriction. A semidecision would semidecide $w\ne1$. This proves
part 2 of Theorem 8.

### 5.4. Attainment over an unspecified finite alphabet

Here the input includes the integer value of $\beta$. A block of
$t$ letters at exact cost $t\beta$ can be bundled into one letter of
the product alphabet. Thus the question is equivalent to finite
zero-error attainment over some alphabet, and enumeration of alphabet
sizes $q\ge2$ and finite codes semidecides it. On the negative
instances the least whole-letter cost is at least $\beta+1$ by
integrality. Conversely, bundle a binary zero-error code of ratio
less than $\beta+1$ and pad the output to $\beta+1$ letters. This
is a unit gap for a **different quantity**, not a gap for the
asymptotic rate. The whole-letter cost is not the infimum of
fractional logarithms of color counts over alphabets: that infimum is
always $\beta$ by repetition and alphabet conversion.

**The exact input problem.** Reduce from the discrete-law theorem
in Section 1.2. Simplify parallel classes and remove loops and then
coloops. These operations preserve existence of a profile $\lambda R$:
reverse them with copies, constants and independent variables of the
same entropy. An empty remainder is trivial. Every remaining element
is on a circuit of size at least three. Two letters in such a circuit
are independent, and each is independent of the remaining letters of
the circuit taken together. Conditional on those remaining letters,
the two are bijective functions of each other on their supports.
Consequently any two marginal atoms, one in each letter, have equal
mass: independence lets them occur together, and conditioning on a
realized context preserves the marginals. Thus each letter is uniform
on a finite alphabet of the same size $q=2^\lambda$. Any basis takes
all $q^r$ values, and determines the tuple. Conversely, a $q$-ary
circuit storage set of size $q^r$ gives exactly this law, by Section
3.1 in units of $\log q$.

**An alternative that cannot attain its limit.** The matroid $N$ in
Section 5.2 admits no such common $q$. In each component write $J$
for the last column $H$ of Lemma 9. If full storage were possible,
each of the six common circuit triples would be a Latin square:
either input with the output determines the other input, and all
input pairs occur. In particular $J(a,b,c)$ factors through each of
$(D(a,b),c)$, $(E(a,c),b)$ and $(a,F(b,c))$.

Choose origins on $A,B,C$ and call the corresponding value of $J$
zero. Identify the three input alphabets with the output alphabet
via $J(a,0,0),J(0,b,0),J(0,0,c)$. These maps are bijections. Relabel
$D,E,F$ by their $J$ outputs with the remaining input zero. Thus
$D(a,b)=J(a,b,0)$, $E(a,c)=J(a,0,c)$, $F(b,c)=J(0,b,c)$, and zero
is a two-sided identity for all three operations. In the factorization
through $(D,c)$, taking $b=0$ or $a=0$ identifies the outer operation
with both $E$ and $F$. The factorization through $(a,F)$ similarly
gives $D=E$. Call the common operation $+$. The two factorizations
give associativity; the third gives $(a+c)+b=(a+b)+c$, hence
commutativity. Bijectivity supplies inverses.

At $D=E=0$ we have $b=c=-a$ and $F=-2a$ in this abelian group.
In the binary component $DEF$ is a circuit, so $2a=0$ for all $a$
and translation by a nonzero element pairs the alphabet into twos.
In the ternary component $DEF$ is a basis, so doubling is injective
and inversion pairs the nonzero elements into twos. The same $q$
cannot be both even and odd. The argument does not assume linear
decoders or even a common group law on the two components.

**A sharp distinction at binary widths.** On the circuit instances
themselves, over any alphabet of size $q$, the following are equivalent:
an exact $k$-letter unicast code, a unicast storage set of size $q^D$,
a groupcast storage set of size $q^r$, and an exact $(m-r)$-letter
groupcast code. The fiber bound and spanning give the implications
from codes to storage. In (5)-(6) with $\delta=0$ the mains obey
every circuit and a basis has full entropy; conversely lift by cyclic
sums. A full storage set projects bijectively onto its spanning list.
Translations on the complementary coordinates alone partition the
input space, giving the codes.

In particular, let $b_t^0$ be the minimum zero-error bit length at
width $t$. For the ternary variant $F_3$ of Lemma 9,
$$
b_t^0(G_{F_3})=4t+1,\qquad b_t^0(U_{F_3})=11t+1
\qquad(t\ge1).
$$
Indeed the preceding parity obstruction excludes equality at $q=2^t$.
For the upper bound use the same column sums modulo $q$, splitting
the values of $a$ into the two intervals of length $q/2$. On either
half, $D,E,F$ recover $2a=D+E-F$, then $a,b,c$. Every other basis
has determinant $\pm1$, and the six three-circuits have unit
coefficients in their dependencies. These determinant facts follow
by expansion of the seven columns. Thus on each half all circuit
requests hold, since removing an element of a four-circuit leaves
a basis. Use the list with basis $ABC$, and for unicast lift by XOR.
Send the half bit and the complementary shifts. Every list value
in the indicated half occurs exactly once.

At the lower budgets $4t,11t$ one can nevertheless succeed on at
least $(1-1/q)^3$ of the inputs: use sums modulo the odd number
$q-1$ on the mains, embedded in the $q$-letter alphabet, with full
width for the free shares. All basis determinants are units (for
$q=2$ simply use constant mains). Complementary shifts cover the
inputs with the three basis letters in the smaller alphabet. For
$F_2$, binary repetitions give the exact lower budgets at every width.

**Keeping the obstruction after the share construction.** Pad $M,N$
as in Section 5.3 to common rank $r_*\ge2$. Parallel pairs store a
single arbitrary letter twice. In the selector $\mathcal J$ add,
for each pair, the request
$$
P_{ef}\leftarrow (X_{C_e\setminus\{e\}},Y_f), \tag{9a}
$$
where $C_e$ is a fixed circuit through $e$. This request is redundant
on groupcast storage but useful after the conversion. Write $v,s$ for
the new message and request counts. The same spanning and achievability
arguments give the two rates $v-r_*$ and $2v-r_*$.

If $M$ has an exact law, take the corresponding full storage set, set
$Y$ constant and copy $X_e$ to $P_{ef}$. In the unicast lift use
cyclic sums in each bundle. In both cases projection to the spanning
list is bijective, by injectivity and cardinality. Translations on the
remaining coordinates alone therefore **partition** the input space:
for each spanning value there is a unique stored word and a unique
shift to the given input. Broadcasting the shift attains the rate.

Conversely suppose a unicast code attains $2v-r_*$ over $q$ letters.
A largest fiber has size at least $q^{s-v+r_*}$, hence exactly that
size by spanning. On its uniform law write $Z=(X,Y,P)$ for the mains
and $u_i$ for the largest request defect as in Section 2.1, now in
units of $\log q$. For any matching $B$ between bases, Section 2.2
and the spanning order give
$$
r_*+\sum_i u_i\ \le H(Z)
\le H(P_B)+\sum_{i\notin B}u_i\le r_*+\sum_{i\notin B}u_i.
$$
Every pair belongs to some such matching. Thus every $P_{ef}$ has
zero defect, including for (9a), and all inequalities are equalities.
The same conclusions hold for a full groupcast fiber, with all
defects zero.

Write $u_e,v_f$ for the defects of $X_e,Y_f$, and put
$x=\max_e(H(X_e)-u_e)$, $y=\max_f(H(Y_f\mid X)-v_f)$. For every pair,
$$
H(X_e)+H(Y_f\mid X)\le H(X_e,Y_f)\le 1+u_e+v_f
$$
by the requests from $P_{ef}$. Thus $x+y\le1$. Expanding on any two
bases and using fundamental circuits off them gives
$$
H(X)\le r_*x+\sum_e u_e,\qquad
H(Y\mid X)\le r_*y+\sum_f v_f .
$$
Their sum is at least $H(Z)=r_*+\sum_e u_e+\sum_f v_f$, since $P$
is determined by $X,Y$. Hence every bound is tight. Every element
lies in a basis, so all adjusted singleton values equal their maxima.
Each $X$-basis has independent entries. Taking a basis omitting $e$
and expanding $e$ last gives $H(X_e\mid X_{-e})=u_e$, where $-e$
denotes all other indices of $X$. If $x=0$, then $y=1$, all $v_f=0$
and $H(Y\mid X)=r_*$. This gives the impossible full realization of
$N$. Thus $x>0$.

Equality in the pair bound now gives $I(Y_f;X\mid X_e)=0$ for every
$e$. The conditional law of $Y_f$ given $X$ is a function of each of
two independent basis entries, so it is constant. Fix $f$, write
$P_{ef}=p_e(X_e,Y_f)$, and define the random row
$$
Q_e=(p_e(X_e,b): b\in\mathrm{supp}Y_f).
$$
Independence gives full product support between $X$ and $Y_f$, so
(9a) makes $Q_e$ a function of $X_{C_e\setminus\{e\}}$ as well as of
$X_e$. Therefore
$$
x\le H(P_{ef}\mid Y_f)\le H(Q_e)\le I(X_e;X_{-e})=x .
$$
The first inequality uses $H(X_e\mid P_{ef})\le u_e$ and independence.
For any subset $S$ of the padded $M$, expansion on a basis of $S$
gives $H(X_S)\le R(S)x+\sum_{e\in S}u_e$. For each $e\in S$ the
**whole** tuple $Q_S$ is determined by $X_{-e}$. The chain rule thus
gives $H(X_S\mid Q_S)\ge\sum_{e\in S}u_e$. It follows that
$H(Q_S)\le R(S)x$, with the reverse bound by independence on the
basis. Restricting away the padding yields the desired exact law.
This proves part 3 of Theorem 8 without assuming that (2b) by itself
preserves finite attainment. $\square$

### 5.5. A graph with a prescribed scalar solution

For an $n$-vertex graph $G$ and integer $s\ge1$ make $s$ rows of pairs
$(X_{ji},T_{ji})$, $1\le i\le n$. Denote a row by $X_j,T_j$ and the
full arrays by $X,T$. In the graph $P_s(G)$ the side sets are
$$
\begin{array}{c|l}
T_{ji}&T_j\setminus\{T_{ji}\},\ X_{ji}\\
X_{1i}&T,\ X_{s,N_i}\\
X_{ji}\quad(j>1)&T,\ X_{j-1,i}.
\end{array}
$$
Each pair is a bidirected clique. Sending its sum for every pair
costs $ns$ scalar transmissions in any field.

**Lemma 10.** For $L=\beta,\beta_F$ or $\beta_{\rm lin}$ and
$z_+=\max\{0,z\}$,
$$
L(P_s(G))=ns-(n-s-L(G))_+. \tag{10}
$$

**Proof.** For a normalized uniform storage law put
$\lambda=\max\{0,\max_j H(T_j)-(n-1)\}$. Then $0\le\lambda\le1$ and
$H(T)\le s(n-1)+s\lambda$. Choose a maximizing row $j$. For every
$i$, $H(T_j\mid X_{ji})\le n-1$ by share recovery. Therefore
$H(X_{ji}\mid T)\le1-\lambda$, trivially so if $\lambda=0$.
Given $T$, this row determines all of $X$ by proceeding cyclically.
It also satisfies the $G$ recoveries: starting at its $N_i$ positions
proceed to row $s$ there, recover $X_{1i}$, then proceed at $i$.
The conditional row profile belongs to $K_V$ and has zero defects.
By (2a), $H(X_j\mid T)\le(1-\lambda)\gamma(G)$. For linear storage
the same argument uses $\gamma_F(G)$: take the kernel of projection
to $T$ and compress each row coordinate to its image dimension,
padding to the largest dimension. All fibers are translates of the
kernel. If this largest dimension is zero the bound is immediate.

The total storage is thus at most
$s(n-1)+s\lambda+(1-\lambda)\gamma(G)$, or its fixed-field analogue.
Both endpoints occur in the supremum: take all $T$ free and each
$X_{ji}$ the sum of row $T_j$, or constrain every row sum to zero
and repeat a stored $G$ tuple in all $X$ rows. Subtract the larger
value from $2ns$. The formula for $\beta_{\rm lin}$ follows by
continuity and monotonicity in the fixed-field value. $\square$

## 6. The numerical frontier

### 6.1. Approximation and semidecision

**Theorem 11.** The following are equivalent:

1. Non-almost-entropic finite matroids are c.e.
2. The broadcast rate of directed single-unicast graphs is uniformly
   numerically computable.
3. The broadcast rate of finite groupcast instances is uniformly
   numerically computable.

In either coding assertion one may replace $\beta$ by $C_{\rm sym}$.

**Proof.** From a numerical algorithm use Theorem 3 and refine certified
intervals until the lower endpoint for $\beta(U_M)$ is greater than
$k$; on an empty remainder run forever. This halts exactly off the
almost-entropic class. Equivalently
test that the upper endpoint for $C_{\rm sym}$ is below $1/k$.
Inversion is effective on the known intervals $[1,v]$ and $[1/v,1]$.

Conversely form
$$
\mathcal M_{\mathcal I}=\{S\subseteq V:
   \text{for every }(i,N),\ N\subseteq S\Longrightarrow i\in S\}.
$$
This is a finite intersection-closed family containing $V$, including
when some side sets are empty. A tuple family is a storage set iff the
agreement set of each pair belongs to $\mathcal M_{\mathcal I}$.
Thus $A_t=m(2^t,\mathcal M_{\mathcal I})$, where $m(q,\mathcal M)$ is
the maximum size of a family over a $q$-letter alphabet satisfying that
agreement condition [3, Definition 2]. The exponent
$\alpha(\mathcal M)=\lim_{q\to\infty}\log_q m(q,\mathcal M)$ exists
[3, Theorem 3.3]; here it equals $\gamma$ by taking powers of two.
Equivalently, monotonicity sandwiches arbitrary alphabet sizes between
consecutive powers of two. Use [3, Theorem 10.3, direction
Conjecture 10.2 implies Conjecture 10.1] and subtract from $v$ by (1).
This includes groupcast, which contains single unicast. $\square$

The rate $\beta$ is always upper semicomputable: enumerate finite
zero-error codes and keep the best ratio. There is **no** total
computable positive rational $g(M)$ such that every non-almost-entropic
input of the full reduction satisfies $\Delta_U\ge g(M)$. Otherwise
the search for a finite code of ratio less than $k+g(M)$ would halt
exactly on almost-entropic inputs, contrary to Section 1.2. By (3) the
same obstruction holds for a promised lower bound on $d$ on all such
negative inputs. This does not rule out a different promise reduction.

For perspective, let $x_e=1$ if program $e$ never halts and let
$x_e=1-2^{-j}$ if it first halts at step $j\ge1$. Simulating $n$
steps suffices for error at most $2^{-n}$, although equality to one
is not c.e. The direction of semidecision in Theorem 11 is essential.

### 6.2. What amplification can and cannot do

For instances $\mathcal I,\mathcal H$ on $v,h$ messages, respectively,
form their lexicographic product by replacing each outer coordinate
with a block of $h$ inner coordinates. For each outer request $(i,N)$
and inner request $(j,L)$, demand $(i,j)$ with side information all
blocks in $N$ and the positions $L$ in block $i$.

**Lemma 12.** With $\sqcup$ denoting disjoint union without cross
information,
$$
\beta(\mathcal I\sqcup\mathcal H)=\beta(\mathcal I)+\beta(\mathcal H),
\qquad
\beta(\mathcal I\circ\mathcal H)=\beta(\mathcal I)\beta(\mathcal H).
\tag{11}
$$

**Proof.** For disjoint union the two projections of any storage set
are storage sets and their product is feasible, so $A_t$ multiplies.
For the product, encode each inner block first and apply an outer code
to the resulting strings. Outer side blocks allow their encodings to
be computed locally. Their length tends to infinity and the optimal
normalized lengths converge by Lemma 1.

For the converse take a product storage set at width $t$. Given the
outer side blocks for $(i,N)$, the possible values of block $i$ form
a storage set for $\mathcal H$, of size at most $A_t(\mathcal H)$.
Apply Lemma 2 to the outer problem with $T=ht$ and
$\ell=\lceil\log(2s A_t(\mathcal H))\rceil$. Here $\ell<T$ for large
$t$ since $\beta(\mathcal H)\ge1$. Divide the log bound by $t$ and
pass to the limit:
$$
\gamma(\mathcal I\circ\mathcal H)
\le v\gamma(\mathcal H)+(h-\gamma(\mathcal H))\gamma(\mathcal I).
$$
Equation (1) gives the required converse. For directed graphs these
identities are [8, equations (5) and (7)]. $\square$

Both formulas hold over each fixed finite field. For addition use
projection and direct products of storage spaces, synchronizing widths
by repetition. For multiplication the same inner-then-outer construction
works, repeating the inner code to match the outer message width.
For the converse let $W$ be a product storage space and $b_t$ the
largest inner storage dimension at width $t$. The ambiguity space
of block $i$ given any of its outer contexts is an inner storage
space, by restricting to the kernel of the context projection. Use
the linear maps of Section 5.1 with $\ell=b_t+c$ output symbols per
block, $s|F|^{-c}<1$. For large $t$, $\ell<ht$ since $b_t\le(h-1)t$.
Extend each row span to dimension $\ell$ if needed; this preserves
injectivity on each ambiguity space. The remaining storage space has
dimension at least $\dim W-v\ell$ and fits the outer problem at width
$ht-\ell$ by compressing the kernels. Thus
$$
\dim W\le v\ell+(ht-\ell)\gamma_F(\mathcal I).
$$
Repeat $W$ to arbitrarily large widths and use
$b_t/t\le\gamma_F(\mathcal H)$ to conclude. For repeated copies or
powers of **one** instance, taking the infimum over fields commutes
with multiplication by an integer or raising to a positive integer
power. This need not be assumed for distinct instances.

**Theorem 13 (fixed-gap equivalences, not fixed-gap hardness).**
Fix rationals $c>0$ and $\lambda>1$. Each of the following
algorithmic assertions, separately, is equivalent to Theorem 11(1):

1. One can distinguish $\beta=k$ from $\beta\ge k+c$ on that promise.
2. One can distinguish $\beta=k$ from $\beta\ge\lambda k$ on that promise.
3. One can distinguish $C_{\rm net}=1$ from $C_{\rm net}\le1/\lambda$
   on the marked networks $(G,k)$ of Section 4.2 on that promise.

The first two assertions hold as equivalences for either single unicast
or groupcast. The second is equivalently a multiplicative promise for
$C_{\rm sym}$, **not** an absolute constant separation in $C_{\rm sym}$.
The decision procedures may be partial outside the promise.

**Proof.** Numerical approximation solves each promise by using error
smaller than half its separation, using (7) for the third. Conversely
start with $G=U_M$ and $k$ from Theorem 3. For the first test use $n$
disjoint copies and threshold $nk$. For the second use the $n$-fold
lexicographic power and threshold $k^n$. For the third apply (7) to
that power, obtaining $(k/\beta(G))^n$.

Run the tests for all $n\ge1$ by dovetailing, halting on any negative
answer. When $\beta=k$ every call is promised and affirmative. When
$\beta>k$ all sufficiently large $n$ are promised and negative.
Smaller off-promise calls need not terminate or be correct. This
semidecides precisely non-almost-entropic matroids, as required.
There is no need, and no general way from the original reduction, to
select a sufficiently large $n$ in advance. $\square$

In particular, a single uniform fixed-additive-error algorithm for the
unbounded quantity $\beta$ would give arbitrary precision by disjoint
union and rescaling. A uniform approximation within any fixed finite
factor $K\ge1$ for $\beta$ or $C_{\rm sym}$ would decide the second
promise for $\lambda>K^2$. These are equivalences, not disproofs of
the existence of such algorithms.

**Conditional transfer.** If an undecidable promise family supplied
$d=0$ versus $d\ge\eta>0$ with a computable rational $\eta$ on each
input, (3) would give an excess of at least $2\eta$ in both models.
One could then choose $n$ effectively by $2n\eta\ge c$ or, for the
unicast threshold, $(1+2\eta/k)^n\ge\lambda$. Before amplification
the drops in $C_{\rm sym}$ and $C_{\rm net}$ from their thresholds
are respectively
$$
\frac{\Delta_U}{k(k+\Delta_U)},\qquad
\frac{\Delta_U}{k+\Delta_U}.
$$
Even a constant distance bound need not give a constant drop through
these formulas as $k$ grows. No such hard separated family is used
in any preceding proof.

### 6.3. Why the opposite comparison is a different problem

Write **MaxIIP** [14] for the following validity problem: given a
nonempty finite list of rational homogeneous linear forms in joint
entropies, is their maximum nonnegative for every finite joint law?
**IIP** is the one-form problem. There are no hypotheses of exact
independence or exact recovery. Continuity permits testing on the
closed cone instead.

**Theorem 14.** The following decision problems are mutually reducible
by computable transformations of individual inputs:

1. $\beta(G)\ge q$ for a directed single-unicast graph and rational $q$;
2. IIP;
3. MaxIIP;
4. tightness of each of the following upper bounds on $\beta$, taken
   separately: scalar minrank over a prescribed finite field or minimized
   over finite fields, one-shot whole-symbol cost over a fixed alphabet,
   one-shot logarithmic cost over a fixed prime-power alphabet,
   fractional local coloring, and the ordinary centralized composite
   bound specified below.

All are co-c.e. They are undecidable **if** non-almost-entropic matroids
are not c.e. Theorem 5 alone does not imply this: on its promised
inputs the test $\beta\ge k$ is identically affirmative.

**Graphs to inequalities.** For $0\le q\le v$, by (2a) and the
normalized storage laws, $\beta\ge q$ iff universally
$$
H(X_V)-\sum_i H(X_i\mid X_{N_i})
 \le (v-q)\max_i H(X_i). \tag{12}
$$
This is a maximum of linear forms after moving the left side to the
right, including when all singleton entropies vanish. Thresholds
outside the range can be mapped to the fixed inequalities $H(X)\ge0$
or $-H(X)\ge0$ as appropriate.

In fact one can remove the maximum. Put $s_0=v-q$. Introduce variables
$K,Y_1,\ldots,Y_v$ and replace the right side of (12) by
$$
s_0\left[H(K)+\sum_i\{I(X_i;Y_i)+H(X_i\mid K,Y_i)\}\right]. \tag{12a}
$$
This is a single linear expression, with no constraints on the new
variables. The bracket dominates each $H(X_i)$, since in its chain
rule expansion $I(X_i;K\mid Y_i)\le H(K)$. Conversely if $\beta<q$
there is a storage set of $t$-bit tuples with log-size greater than
$s_0t$. Use its uniform law, one independent uniform $t$-bit key $K$,
and $Y_i=X_i\oplus K$ for all $i$. Each $Y_i$ separately is independent
of $X_i$ and $(K,Y_i)$ recovers it. The bracket is $t$ while the left
side of (12) is the log-size. This violates the single inequality.
The number of variables has increased; no claim about combining the
original forms with rational multipliers is needed.

**Inequalities to groupcast.** Negate the forms. A counterexample
requires them all to be **strictly positive on the same law**. Write
$X$ for the entire tuple. Clear denominators with a common multiplier.
In each negated form replace each positive copy of $H(X_S)$ by
$H(X)-H(X_{S^c}\mid X_S)$; a negative copy is a subtracted conditional
entropy with empty conditioning. Pad by $H(X)-H(X)$ to a common
positive coefficient $D$ and by zero costs to a common length $p$.
Thus the negated, scaled forms are
$$
 \Lambda_\ell(h)=D H(X)-\sum_{j=1}^p h_{\ell j},\qquad
 h_{\ell j}=H(X_{A_{\ell j}}\mid X_{B_{\ell j}}),\qquad
 1\le\ell\le b. \tag{13}
$$
Here $D,p,b$ are positive integers local to this construction,
$h$ is the entropy profile on the index set $E$ of $X$, and
$A_{\ell j}\cap B_{\ell j}=\varnothing$. Put
$$
\rho=\max_{h\in K_E,\ h(E)\le1}\min_\ell\Lambda_\ell(h).
$$
The section is compact and includes zero. By homogeneity, continuity
and the strict sign of a counterexample, validity is exactly $\rho=0$.

Use a storage coordinate for each $X_i$ and each $U_z$ with
$z\in(\{1,\ldots,p\}\times\{0,\ldots,D\})^b$. Give $X$ one joint
coordinate $J$ determined by $X$ and require each $X_i$ from $J$.
Give each $U_z$ a private duplicate, with reciprocal one-coordinate
requests. For every $\ell,j,c$ define
$$
R_{\ell jc}=\{z:z_\ell=(j,c'),\ c'\ne c\}.
$$
Add one distinct helper determined by all of $(X,U)$. For $c>0$
require every entry of $U_{R_{\ell jc}}$ to be recoverable from its
helper alone. For $c=0$ require every entry of
$(U_{R_{\ell j0}},X_{A_{\ell j}})$ to be recoverable from that helper
and $X_{B_{\ell j}}$. These are all single-coordinate requests.

Set $B=p(D+1)/D$. We claim the resulting instance $\mathcal H$ has
$$
\gamma(\mathcal H)=B+\rho/D. \tag{13a}
$$
On any normalized storage law $H(X)=H(J)\le1$. At fixed $\ell$
the sets $R_{\ell jc}$ cover each $z$ exactly $D$ times. Expand each
conditional entropy in the same order, conditioning additionally on
all earlier positions. This gives
$$
D H(U\mid X)\le\sum_{j,c} H(U_{R_{\ell jc}}\mid X)
 \le p(D+1)-\sum_j h_{\ell j}.
$$
Indeed each helper has entropy at most one. For $c=0$ the joint
conditional entropy of its requested tuple given $X_{B_{\ell j}}$
is at most one, of which $h_{\ell j}$ is used by $X_{A_{\ell j}}$.
Total entropy is $H(X,U)$, giving the upper bound in (13a).

Conversely approximate a maximizer by a finite rational law with
profile $h$ within $\epsilon>0$ in every coordinate. Put $T=1+\epsilon$,
so $h(E)\le T$. For $x=h_{\ell j}/T$ set
$$
w_{\ell j0}=\frac{1+(D-1)x}{D},\qquad
w_{\ell jc}=\frac{1-x}{D}\quad(1\le c\le D).
$$
For this pair $\ell,j$, omitting entry zero gives sum $1-x$;
omitting any other entry gives one. Write
$W_\ell=\sum_{j,c}w_{\ell jc}$ and
$W=\min_\ell W_\ell=B-(DT)^{-1}\max_\ell\sum_j h_{\ell j}$.
Every $W_\ell\ge p$. The common array
$$
u_z=W\prod_{\ell=1}^b\frac{w_{\ell,z_\ell}}{W_\ell}
$$
has total $W$ and marginal $Ww_{\ell jc}/W_\ell\le w_{\ell jc}$
at each entry. In particular $0\le u_z\le1$.

At denominator multiples $n$ take the joint type for $X$ at width
$\lceil nT\rceil$. Its ordinal fits in $J$. Give each $U_z$
independently $\lfloor nTu_z\rfloor$ free bits. For $c>0$ the required
free bits fit in the helper. For $c=0$ at least $nh_{\ell j}$ bits
remain, enough for the ordinal of the $X_A$ word given its $X_B$ word
by the conditional type bound; the remaining space is integral. The
helpers are functions of the base tuple. Normalized log-size tends to
$h(E)/T+W=B+\min_\ell\Lambda_\ell(h)/(DT)$. Let $\epsilon$ tend to
zero to obtain (13a). With $m_0$ messages, (2b) gives
$$
\beta(U(\mathcal H))=2m_0-B-\rho/D .
$$
The test $\beta\ge2m_0-B$ is therefore MaxIIP, and IIP is its
one-form special case. No size bound on a violating law was needed.

**Numerical consequence.** Uniform approximation of $\rho$, even
restricted to single rational forms, is equivalent to Theorem 11(1).
One direction follows from (13a), undoing the common multiplier.
Conversely let $\rho_s$ be the maximum of the left side of (12)
minus (12a) with coefficient $s\in[0,v]$, on the extended cone
normalized to total entropy at most one. By (2a) and the shared-key
construction,
$$
\frac{(\gamma-s)_+}{v+1}\le\rho_s\le(\gamma-s)_+ .
$$
For the lower bound the extended tuple has entropy at most $(v+1)t$,
so divide its profile by that number and take suprema. For the upper
bound use the largest singleton entropy of $X$, at most one. On a
rational grid in $[0,v]$ of mesh at most $\epsilon/2$ including both
endpoints, approximate each $\rho_s$ to error $\epsilon/(4(v+1))$.
The first estimate at most that tolerance has $|s-\gamma|\le\epsilon/2$.
This proves the equivalence, not that the support values are computable.

### 6.4. Tightness of computable coding schemes

Let $U$ be a computable rational cost on directed graphs satisfying
$\beta_{\rm lin}\le U$ and bounded above by the cost of any partition
into bidirected cliques. Then tightness is equivalent to
$\beta\ge U$. For the converse reduce the arbitrary positive rational
test $\beta(G)\ge a/d_0$ with integers $a,d_0>0$. A nonpositive
threshold maps to the tight one-vertex graph. The graph $U_N$
of Section 5.2 has $14$ mains and matroid rank six, so
$\beta(U_N)=22$ and $\beta_F(U_N)\ge22+1/3$ for **every** $F$ by
(2b) and Lemma 9. Take
$$
Q=d_0G\sqcup 3aU_N,\qquad n=|V(Q)|,\qquad s=n-67a,
$$
with coefficients denoting disjoint copies. There are at least $28$
vertices in $U_N$ since every bundle is nonempty, so $s>0$.
The disjoint-union identity in (11) also holds for each fixed field
by projection and direct products, synchronizing widths by repetition.
Thus $\beta(Q)=d_0\beta(G)+66a$ while $\beta_{\rm lin}(Q)\ge67a$.
We have not interchanged an infimum over fields with a sum. By
Lemma 10 and the partition into pairs,
$$
\beta_{\rm lin}(P_s(Q))=U(P_s(Q))=ns,\qquad
\beta(P_s(Q))=ns-(a-d_0\beta(G))_+. \tag{14}
$$
Hence equality answers the required comparison.

Here are the precise upper bounds to which this applies.

**Scalar minrank.** A fitting matrix has diagonal ones and zeros
outside the diagonal and permitted side positions. Sending a row
basis works; conversely the linear decoders give such rows in the
encoder row span. For a prescribed field exhaustive search suffices.
For minimization over all finite fields, impose the zero and unit
entries and vanishing of all minors of order one more than the trial
rank. Dovetail finite-field solutions with integer-polynomial
identities expressing $1$ in the ideal of these equations. One search
must succeed: a proper ideal lies in a maximal ideal with finite
residue field. Indeed a field finitely generated as a ring is integral
over a polynomial ring over its prime ring with one nonzero element
inverted. Take a maximal algebraically independent subset over the
prime field and clear the finitely many leading coefficients and
denominators. The localized ring must be a field, by the integral
equation for each inverse. In characteristic zero some rational prime
would still be noninvertible; in positive characteristic with a
variable some irreducible polynomial would be noninvertible. Hence
the field is finite. The scalar cost is at least $\beta_{\rm lin}$,
and a sum per clique is a scalar code.

**Fractional local coloring** [12]. Give bidirected cliques nonnegative
rational weights covering each vertex to weight at least one. Minimize
the maximum over $i$ of the total weight of cliques meeting
$V\setminus N_i$. This is a finite rational linear program. Clear
denominators, giving every clique copy its own color. Assign the
required number of distinct incident colors to symbols of each
message. Sum within colors, and encode the sums by distinct columns
of a Vandermonde matrix over a sufficiently large field, with as many
rows as the maximum local count. Each receiver subtracts the known
colors; the remaining columns are independent. From each of its own
colors it subtracts the other clique members. This realizes the cost
vector-linearly, and any clique partition is feasible.

For the lift of Section 2.2 this cost is exactly $2v-1$ if all
side sets in the original instance are nonempty, and $2v$ otherwise.
Indeed the only maximal bidirected cliques are the $v$ singleton
mains and the $v$ share bundles. A main's closed interference
neighborhood contains every part except its own bundle, so the
covering constraints force load at least $2v-1$. A share with no
side mains meets every part, including itself in its bundle, forcing
$2v$. The partition into these parts attains the indicated bounds,
since a share knowing a main misses at least that part.

**Ordinary centralized composite coding** [13, Theorem 2]. For each
receiver choose $i\in D_i\subseteq V\setminus N_i$. With nonnegative
message lengths $R_l$, composite lengths $S_K$ for nonempty $K\subseteq V$
and budget $b$, use the closed inequalities
$$
\sum_{K\not\subseteq N_i}S_K\le b,\qquad
\sum_{l\in A} R_l\le
 \sum_{\substack{K\subseteq D_i\cup N_i\\ K\cap A\ne\varnothing}}S_K
 \quad(\varnothing\ne A\subseteq D_i).
$$
Minimize the symmetric budget at unit message lengths, either directly
or allowing finite time sharing of rate vectors. These are rational
optimizations: at unit budget there are finitely many rational
polytopes, and time sharing takes their convex hull.

Clear denominators and take $S_K$ generic linear rows supported on
the symbols in $K$. For each receiver the second inequalities give
the matching conditions from columns in $D_i$ to usable rows: a
partial set of columns is covered by the inequality for the messages
it touches. A matching gives a square minor with a distinct nonzero
matching monomial. The product of the chosen minors is nonzero, so
there is a simultaneous nonzero evaluation over a sufficiently large
finite extension of any prime field. Encode all rows by a Vandermonde
matrix of height $b$, or send them directly if fewer. After subtracting
known-only rows, the first inequalities let each receiver recover the
remaining composites and then solve for $D_i$. Rational time sharing
works over a common extension. A composite per clique with $D_i=\{i\}$
is feasible. This proof does not cover arbitrary enhanced nonlinear
schemes.

**One-shot unrestricted coding in whole symbols.** For a fixed
alphabet of size at least two the cost is the minimum integral output
length for one input symbol per message, with zero error. It is
computable by finite search and dominates $\beta$ by repetition and
alphabet conversion. It need not be assumed to dominate $\beta_{\rm lin}$,
so we use one more step. For two graphs their join adds every cross arc
in both directions. Its rate is the maximum of the rates: restrict
to either side for the converse and add padded broadcasts for
achievability, since each side knows the other input. The same
construction works in any fixed alphabet using cyclic sums.

The bidirected pentagon has $\beta=5/2$. In cyclic order, a normalized
storage law of total entropy $h$ has $h\le H(12)+1$ since $124$ spans,
and $h+H(12)\le H(123)+H(125)\le4$ by submodularity: $1235$ spans
and the middle vertex in each of $123,125$ is recovered from the
other two. Thus $h\le5/2$, attained by putting one independent bit
on each edge and storing the two incident bits at each vertex.
For $C=ns$ in (14), join $P_s(Q)$ with the disjoint union of this
pentagon and $C-3$ isolated vertices. The resulting rate is in
$[C-1/2,C]$ and reaches $C$ exactly when (14) does. It has integral
one-shot cost exactly $C$: the pentagon is partitioned into two
edges and a singleton, and the other graph into pairs. This is not
a statement about the fractional logarithm of a one-shot color count.

**One-shot logarithmic cost.** For a fixed alphabet of size $q_0\ge2$
let $\chi$ be the minimum number of different broadcasts in a one-shot
zero-error code. To force cost $\log_{q_0}\chi=C$, replace the pentagon
above by the graph $R_h$ on $3h-1$ cyclic positions, each knowing
the $h-1$ positions in either direction, $h\ge2$. Its rate is $3-1/h$.
Indeed, split each message among the $h$ intervals of length $h$
containing it and send a sum per interval. For the converse use a
feasible storage polymatroid $f$ of Section 4.1 and put
$g(S)=|S|+f(V\setminus S)-f(V)$. This is monotone and submodular;
adding $i$ to a set of other messages unknown to $i$ increases $g$
by one, by the recovery constraint. Average over rotations and let
$g_j$ be the value on a length-$j$ interval. Shift an interval by one
in the submodularity inequality to see that $g_j$ is concave. We have
$g_1=1$, $g_{h+1}\ge2$ from the mutually unknown endpoints and
$g(V)\ge1+g_h$ from the interval of other unknowns at one receiver.
Interpolation gives $g_h\ge2-1/h$ and proves the claim.

Take $h=q_0^4$. Since $(1+1/(q_0^3-1))^h>q_0$ by the binomial
theorem, $q_0^{3-1/h}>q_0^3-1$. Repetition gives
$\chi(R_h)\ge q_0^{3-1/h}$; three interval cliques give the upper
bound $q_0^3$. The $C-3$ isolated messages multiply the count by
$q_0^{C-3}$, since different assignments require disjoint broadcast
sets. Restricting a join to this side cannot increase the minimum
count. Sending padded cyclic sums of the two broadcasts attains
$q_0^C$ on the join. Its rate is $\max\{\beta(P_s(Q)),C-1/h\}$,
so tightness still answers (14).

For the reverse reduction, with $A$ the largest one-shot storage size,
$\beta\le v-\log_{q_0}A\le\log_{q_0}\chi$ by repetition, translation
and the fiber bound. Equality requires $A\chi=q_0^v$, testable by
finite search. If this fails return a fixed negative instance. If it
holds and $q_0$ is a prime power, $\chi$ is a power of the same prime,
so the logarithmic threshold is rational. For other alphabet sizes
we assert only the reduction **to** tightness, not its converse.

Finally $\beta<q$ is witnessed by a finite zero-error code, proving
co-enumerability. A decision algorithm for $\beta\ge q$ would compute
$\beta$ by bisection and thus imply Theorem 11(1). The converse
inference from numerical approximation to exact comparison is not
made. This completes Theorem 14. $\square$

### 6.5. Numerical criteria for linear and unrestricted storage

Let $\mathcal K$ denote either $K_E$, the closure of linear rank
profiles divided by positive integers over a prescribed finite field,
or the closure allowing finite fields to vary between profiles.
The corresponding rates are $\beta,\beta_F,\beta_{\rm lin}$.
The last closure need not be treated as convex.

**Theorem 15.** For each of these three choices the rate is uniformly
computable iff there is a machine halting exactly on matroids whose
rank is **outside** the corresponding closure. The criterion is the
same for groupcast and single unicast. For the linear rates this
also characterizes decidability of the additive and factor promises
in Theorem 13(1)-(2) with the corresponding rate in place of $\beta$.

**Proof.** The forward direction is the circuit reduction, using
Section 5.1 in the linear cases. Loops and coloops are handled there
by zero and independent subspaces. The linear promise version follows
from the same dovetailing as Theorem 13, since (11) holds for copies
and powers of a single instance. We give a common reverse proof,
independent of [3, Theorem 10.3].

**From rational profiles to matroids.** Each closure is homogeneous,
by repetition, integer normalization and limits in the linear cases.
Reject violations of the polymatroid axioms by arithmetic; otherwise
clear denominators to obtain an integer polymatroid $f$ on $E$.
Replace each $i$ by a disjoint set $D_i$ of $f(i)$ clones, and put
$D_S=\bigcup_{i\in S}D_i$. Its free expansion is
$$
R_f(T)=\min_{S\subseteq E}\{f(S)+|T\setminus D_S|\}. \tag{14a}
$$
This is a matroid rank: it is normalized, integral and monotone
with increments at most one. For submodularity take the union and
intersection of two minimizers as candidates for the union and
intersection of the clone sets; the inequality for uncovered counts
holds separately for each clone. Also $R_f(D_S)=f(S)$ by bounding
each missing increment by its singleton value. Hence membership of
$R_f$ implies membership of $f$ by grouping.

For the converse, any profile $h\in\mathcal K$ permits adjoining a
clone $c$ of an old coordinate $i$, preserving all old entries and
giving on each old set $S$
$$
h'(S\cup\{c\})=\min\{h(S)+1,h(S\cup\{i\})\}. \tag{14b}
$$
For a linear approximant with divisor $l$, apply $l$ generic rows
to the observation at $i$. Modulo the rows for $S$ they span the
smaller of $l$ and the available dimension. For each $S$ individually
this is attained by a basis choice, so a corresponding maximal minor
is a nonzero polynomial. Their product is nonzero and has a nonzero
evaluation over a sufficiently large finite extension. Restriction
of scalars back to the original field multiplies all ranks and the
divisor by the same degree. Now take limits.

For entropy first take a rational law with profile $h$ and use the
uniform joint type at length $l$. Given a realized $S$-word, the
$i$-word is uniform on a list of size
$L_S=2^{l h(i\mid S)+O(\log l)}$: position permutations act transitively
on each projected type and the list size is the ratio of the two
projected type sizes. Assign independent uniform $l$-bit labels to
the $i$-words. For two independent draws conditional on the same
context, the expected label collision probability is
$1/L_S+(1-1/L_S)2^{-l}$. By Markov's inequality and a union bound,
some fixed table simultaneously bounds the context-averaged collision
probabilities by $2^{|E|+1}$ times these expectations. Conditional
entropy is at least minus the log of the averaged collision probability
by Jensen's inequality, and at most $\min(\log L_S,l)$. Divide by $l$
and pass to the limit, then approximate arbitrary $h$ by rational
laws. This proves (14b) in all cases.

Apply (14b) successively to the original coordinates, keeping them
until the end. Expanding the minima, each clone either costs one or
includes its original in the old set. Once an original is included
all its clones can use it at no further cost. Restriction to clones
therefore gives exactly (14a). This proves the equivalence and hence
semidecision of rational nonmembership, including zero coordinates.

**Obtaining numerical upper bounds on storage.** For the instance on
$V$ let $\mathcal M$ be the closed sets of Section 6.1, and
$\mathrm{cl}_{\mathcal I}(S)$ the least closed superset of $S$.
Call a profile compatible if it has the same value at every $S$
and its closure. By submodularity this is exactly vanishing of all
request defects. The storage supremum is the maximum of $h(V)$ on
compatible members of $\mathcal K$ with $h(i)\le1$. For one direction
take a converging subsequence of stored profiles, bounded by
subadditivity. The other follows from (2a), or in the linear cases
from Section 5.1: pad each approximant to the larger of its divisor
and its largest coordinate dimension, then repair the vanishing
normalized defects.

For each proper closed set $F$ write $w_F(S)=\mathbf1_{\{S\not\subseteq F\}}$.
This is compatible. A nonnegative multiple of $w_F$ can be added to
any member of $\mathcal K$: use one independent shared bit or line
outside $F$, with constants or zeros inside, and rescale. In the
varying-field case do this in the field of each approximant, repeating
to clear denominators. Every compatible $h$ with $h(\varnothing)=0$
has a **signed** expansion $h=\sum_F\theta_F w_F$. Indeed solve
downwards on proper closed $C$ for
$$
h(V)-h(C)=\sum_{F\supseteq C,\ F\ne V}\theta_F .
$$
At $C=\mathrm{cl}_{\mathcal I}(\varnothing)$ the sum is $h(V)$,
giving the expansion on all sets. If there is no proper closed set
the storage supremum is zero.

With $p=|\mathcal M|-1>0$, take rational $0<u<1$ and $l=\lceil p/u\rceil$.
Round the maximizing profile's coefficients **up**, even when
negative, to multiples of $1/l$. This only adds nonnegative multiples
of the $w_F$. The resulting compatible profile belongs to $\mathcal K$
and increases every entry by at most $p/l\le u$. Without knowing it,
enumerate all compatible grid polymatroids with this denominator
and singleton values at most $1+u$. The list is finite; after clearing
denominators each expansion uses at most $v(l+p)$ clones since
$\lfloor lu\rfloor=p$. Dovetail
the rejection procedures on the list. The largest surviving total
always bounds storage from above and eventually exceeds it by at most
$vu$, by rescaling the actual members by $1/(1+u)$. Independently
enumerate finite storage sets or spaces for lower bounds. Choose
$vu$ smaller than half the requested tolerance, and stop when the
bounds are sufficiently close. No test of whether the list has
stabilized is needed. Subtract from $v$ to finish. $\square$

### 6.6. Fixed gaps in optimality

**Theorem 16.** On nonempty single-unicast graphs let $A$ be $\beta_F$,
$\beta_{\rm lin}$, or any computable rational upper bound between
$\beta_{\rm lin}$ and the cost of every bidirected clique partition.
For fixed rationals $c>0$, $0<\eta<1$, each of the following, separately,
is equivalent to uniform numerical computability of **both** $\beta$
and $A$:

1. A partial promise decider for $\beta=A$ versus $\beta\le A-c$.
2. A partial promise decider for $\beta=A$ versus $\beta\le(1-\eta)A$.

For the computable bounds only Theorem 11(1) is required. For a
linear rate the corresponding semidecision in Theorem 15 is also
required. There is no undecidability conclusion without further input.

**Proof.** Numerical algorithms suffice because $A\ge1$. Conversely
both strict comparisons from below, $\beta<q$ and $A<q$, are c.e.
by finite codes or computability. We show how to semidecide the
opposite strict comparisons for rational $q\ge0$; rational brackets
of arbitrarily small width then follow.

Choose an integer $c_0\ge\max(1,c)$ for the additive test and $c_0=1$
for the relative test. For each positive multiple $d_0$ of the
denominator of $q$, take $a=d_0q+c_0$ in (14). Its output $P$ has
$A(P)=C=ns$, witnessed by the pair partition and the matching linear
lower bound in every field. On the $h$-fold lexicographic power
$A(P^{\circ h})=C^h$ as well: partitions multiply and so do the
fixed-field costs. This requires no product formula for a general $A$.
Use $h=1$ for the additive test; for the relative test choose $h$
by rational arithmetic so $(1-c_0/C)^h\le1-\eta$.
If $\beta(G)\le q$, every call is a promised strict improvement.
If $\beta(G)>q$, all sufficiently large $d_0$ give promised equality.
Dovetail the calls and accept **equality** to semidecide $\beta(G)>q$.

It remains to handle $A(G)>q$ when $A$ is linear. Use the fixed
graph $K=P_{n_0-67}(3U_N)$, $n_0=3|V(U_N)|$, and
$C_0=n_0(n_0-67)$. By Lemma 10 and Section 6.4,
$\beta(K)=C_0-1$ and $\beta_F(K)=C_0$ in every finite field.
For $G$ on $v$ vertices put $b=d_0v$, $p=d_0q+bC_0$ and
$$
H=(d_0G\sqcup bK)\vee I_p ,
$$
where $\vee$ is the join and $I_p$ has $p$ isolated vertices.
The sum and maximum rules apply over each field. The same-field
value of $K$ is constant, so taking the field infimum gives
$$
\beta(H)=p,\qquad A(H)=p+d_0(A(G)-q)_+ .
$$
Use $h=1$ or a power with $(p/(p+c_0))^h\le1-\eta$. This time
accept **strict improvement**: if $A(G)\le q$ every call is a promised
equality, and otherwise sufficiently large $d_0$ force the indicated
gap. In both searches off-promise calls cannot create false positives.
This proves the theorem. $\square$

### 6.7. A graph whose excess is the distance itself

There is a second way to encode a table. It uses more coordinates
than the circuit construction but needs no matroid hypothesis or
comparison constants. For **any** integer table $f$ on a nonempty
ground set $E$, with $f(\varnothing)=0$, one can compute one graph
$G$ and positive integer $b$ such that
$$
\boxed{\ \beta(G)=b+\mathrm{dist}_\infty(f,K_E),\qquad
\beta_F(G)=b+\mathrm{dist}_\infty(f,K_{E,F})\ }. \tag{14c}
$$
Here $K_{E,F}$ is the fixed-field closure in Section 6.5. The same
graph works simultaneously for every finite field. Taking the infimum
over fields gives the formula for the varying-field closure, without
assuming that closure convex.

**One parity constraint for several costs.** On an index set $V$
write a nonempty list of integer forms as
$$
\Lambda_l(h)=k h(V)-\sum_j h(i_{lj}\mid S_{lj}),\qquad
M=\max_{h\in K_V,\ h(i)\le1}\min_l\Lambda_l(h).
$$
As in (13), replace each positive term by the full entropy minus
a conditional entropy, pad to a common positive $k$ with copies of
$h(V)-h(V)$, and expand each cost by the chain rule into singletons.
Call each cost a column $(l,j)$, with $i_{lj}\notin S_{lj}$, and
let $p$ be the total number of columns. We may take $p\ge1$.

Use $k$ rows. In row $r$ give each $X_{ri}$ a private duplicate,
with reciprocal requests. For each column add two coordinates
$D_{rlj},U_{rlj}$ and the following requests, where $X_r$ denotes
the whole original row:
$$
\begin{array}{rcl}
U_{rlj}&\leftarrow&X_r,D_{rlj},\\
X_{r,i_{lj}}&\leftarrow& U_{rlj},X_{r,S_{lj}},\\
D_{rlj}&\leftarrow& U_{rlj},(D_{slj}:s\ne r),
                        (D_{sl'j'}:l'\ne l).
\end{array}
$$
This groupcast instance has $w=2k(|V|+p)$ messages and storage
exponent $kp+M$. Indeed, for a normalized storage law let $D$ be
the whole array of dummy coordinates and put
$h_r(S)=H(X_{r,S}\mid D)$, $\bar h=k^{-1}\sum_r h_r$.
Each $h_r$ is in the indicated box. Fix $l$ and select in each
of its columns a row maximizing $h_r(i_{lj}\mid S_{lj})$. Reveal
all unselected dummies first, then the selected ones. Given the
previous dummies $P$, each selected entry is recovered from its
helper and $P$, so
$$
H(D_{rlj}\mid P)
\le 1-H(U_{rlj}\mid D)
\le 1-h_r(i_{lj}\mid S_{lj}).
$$
The first inequality expands $H(D_{rlj},U_{rlj}\mid P)$ in both
orders; the second uses the extra request for $X_{r,i_{lj}}$.
Adding $\sum_r h_r(V)$ bounds total entropy by $kp+\Lambda_l(\bar h)$.
The same $\bar h$ works for every $l$.

For the reverse, approximate a maximizer within $\epsilon$ by a
rational law of profile $g$. Use independent joint type words in
each row at width $t=\lceil n(1+\epsilon)\rceil$. Put
$b_{lj}=\lceil n g(i_{lj}\mid S_{lj})\rceil\le t$. Store in
$U_{rlj}$ the corresponding conditional ordinal in $b_{lj}$ bits
and the last $t-b_{lj}$ bits of $D_{rlj}$. For every $(r,l)$
concatenate the first $b_{lj}$ bits of its dummies in column order
and pad on the right with zeros to $B=\max_l\sum_j b_{lj}$ bits.
Require the XOR of **all** these strings to be zero. It costs exactly
$B$ independent bits because one longest string can be solved for.
On a missing prefix's interval, within its group only the same
column in other rows contributes. All other groups are supplied.
Thus every prefix is recovered and the suffix is in the helper.
The log-size is $kpt-B+kn g(V)-O_g(\log n)$. Divide by $t$ and
pass first to large denominator multiples, then to $\epsilon=0$.

For fixed $F$, conditioning on $D$ uses the projection ranks in
the fiber $D=0$, and direct sums realize the average. For the lower
bound repeat linear approximants with large divisor $n$; each ordinal
is replaced by a linear map injective on the corresponding ambiguity
space, with output length its dimension. Extend the map to the full
coordinate and use field sums in the parity constraint. This proves
the same formula with $K_{V,F}$. In either model the unicast lift has
rate $2w-kp-M$ by (2b).

**Choosing the forms.** Use $V=E\cup\{Z\}$, $z=h(Z)$,
$R=\max\{1,\|f\|_\infty+\max_i f(\{i\})_+\}$ and
$$
Rz\ \pm\bigl(Rh(S)-f(S)z\bigr)\qquad(S\subseteq E).
$$
For the relevant distance $d_f$, the minimum is at most
$(R-d_f)z\le R-d_f$ by homogeneity, including at $z=0$.
Conversely a nearest profile $g$ exists by closedness and finite
dimensionality. Each $g(i)\le f(\{i\})+d_f\le R$ since zero is
feasible. Take $g/R$ and adjoin an independent unit coordinate $Z$.
This gives $M=R-d_f$. Choose $k\ge R$ and set $b=2w-kp-R>0$.
This proves (14c). Rational tables can first be multiplied by a
common denominator, which scales the distance by the same factor.

For example, $f(1)=f(2)=0$, $f(12)=1$ has distance $1/3$:
subadditivity gives the lower bound and two independent bits scaled
by $1/3$ attain it. With $k=2$, retaining both forms even at the
empty set, the construction has $p=40$, $w=172$ and $424$ vertices
after adding $w+kp$ shares. At width three use one free bit for
each original coordinate and three for $Z$ per row. The longest
prefix string has eight bits; including the free shares, storage
dimension is $2\cdot5+3\cdot80-8+3\cdot80=482$. Thus the rate is
$263+1/3$. The identity transfers an unknown distance exactly;
it does not give a computable positive separation from zero.

## 7. Explicit separations and limitations of gap reductions

Constant separations **can** be certified on particular families.
We give an example in which they rule out a proposed identification
of finite group actions with entropy witnesses, rather than proving
undecidability. We use only local incidences, not quantitative
stability of any representation theorem.

### 7.1. A four-variable certificate

Write $AB$ for the union of two groups of coordinates, or for their
joint observation. We use [11, Theorem 1] on arbitrary tuples:
$$
F=I(A;B)+I(A;CD)+3I(C;D\mid A)+I(C;D\mid B)-2I(C;D)\ge0. \tag{15}
$$
The positive entropy coefficients are $3$ on $AC,AD,CD$ and $1$ on
$BC,BD$; the negative part is
$-H(A)-2H(C)-2H(D)-H(AB)-4H(ACD)-H(BCD)$. This holds on the closed
cone by continuity. Suppose the four groups each have rank two, $AB$
has rank four, the other five pair unions have rank three, and
$ACD,BCD$ have rank four. Then $F(R)=-1$. The coefficient norm is
$22$, so $d\ge1/22$.

For the circuit storage problem one can do better than this norm
estimate. For any $S\subseteq T$, adjoining a basis extension costs
at most $R(T)-R(S)$ in normalized entropy, since it recovers $T$.
In (15) charge the negative singleton groups to positive pairs
containing them: charge $A$ once and $C$ twice to $AC$, and $D$
twice to $AD$. Each difference costs at most one. The remaining
positive weight is six, on sets of rank three. The remaining negative
weight is six, on sets of rank four. By Section 3.1,
$$
0\le F(H)\le 5+6\cdot3-6(4-\delta)=-1+6\delta .
$$
Thus **$\Delta\ge1/6$ in both models** by (3).

For linear ranks one also has
$$
I(C;D\mid A)+I(C;D\mid B)+I(A;B)-I(C;D)\ge0 .
$$
Indeed let $K$ be the intersection of the row spaces for $C,D$.
Its dimension is $I(C;D)$ in rank units. Modulo $A$ the image of
$K$ has dimension at most $I(C;D\mid A)$, and similarly for $B$.
The sum of the two lost dimensions is at most
$\dim K+\dim(A\cap B)$, using row spaces for $A,B$ as well.
Expanding gives unit positive weights on the same five pairs and
unit negative weights on $C,D,AB,ACD,BCD$. Charge $C,D$ to $AC,AD$
respectively. The upper estimate becomes $2+3\cdot3-3(4-\delta)$,
so the vector-linear excess is at least $1/3$ in every field.

For the eight-point matroid with these paired ranks in Appendix A.2
the linear inequality is tight, but the linear rate is not optimal.
The single-unicast graph has $208$ vertices and
$$
12=\mathrm{MAIS}=\beta_{\rm PM}
<\frac{73}{6}\le\beta\le 11+\frac{2}{\log 3}
<\frac{37}{3}-\frac{1}{14}<\frac{37}{3}=\beta_F
\quad\text{for every finite }F. \tag{15a}
$$
The two lower bounds use $k=12$ and the preceding estimates.
Appendix A.2 constructs the upper witnesses and characterizes the
unknown unrestricted value by a four-variable section of $K$.
This is a separation on **one** graph, not a promise reduction.

### 7.2. Involutions on the lines of a basis

Use the following partial Dowling geometries [1, Definition 21].
There are independent unit-rank joints $b_1,\ldots,b_r$ and a common
label set with an inversion involution and identity $e=e^{-1}$.
For each $i<j$ there is a rank-one point $s_{ij}$ per label on the
line of $b_i,b_j$, independent of each endpoint. Write
$s_{ji}=(s^{-1})_{ij}$. For every distinct $i,j,k$ the triple
$s_{ij},(s^{-1})_{jk},e_{ki}$ has rank two. A witnessed product
$st=u$ means that $s_{ij},t_{jk},(u^{-1})_{ki}$ has rank two on
every oriented triangle. Use simple matroids unless explicitly
allowing real polymatroids.

Edges of a forest are independent: adding one joint per component
recovers all joints there, by propagation along the edges. Thus two
edges of a triangle recover the third in a witnessed relation. In a
simple geometry there can be only one third label: two distinct points
on its slot recover both endpoint joints, hence all three joints in
rank two, a contradiction. In particular a witnessed square $s^2=e$
forces $s=s^{-1}$.

**Proposition 17.** Suppose $x,y$ are distinct nonidentity self-inverse
labels in a simple geometry. Then
$$
\begin{array}{c|cc}
 & d & \Delta\\ \hline
r\ge4 & \ge1/22 & \ge1/6\\
r=3   & \ge1/132 & \ge1/34 .
\end{array} \tag{16}
$$
The inequalities are certificates, not claims of optimal constants.

**Proof for $r\ge4$.** Restrict to four joints and take
$$
A=(x_{12},x_{34}),\quad B=(y_{12},y_{34}),\quad
C=(e_{13},e_{24}),\quad D=(e_{14},e_{23}).
$$
The two doubled slots of $AB$ recover all four joints. Every other
pair is a four-cycle, of rank three: any three edges form a tree
and force the fourth. For example $e_{13},x_{12}$ give $x_{23}$,
which with $e_{24}$ gives $x_{34}$. Interchanging joints or labels
gives the others, using only the identity for $CD$. Now $CD$
produces $e_{12}$, so adding $A$ or $B$ recovers both joints on that
slot and hence all four. These are exactly the grouped ranks of
Section 7.1. No identification of the ungrouped matroid is needed.

### 7.3. A rank-three certificate by conditional copying

In rank three put $a=b_1$, $L=(e_{12},e_{13},e_{23})$ and write
$f$ for the target profile. Allow also the real polymatroid axioms
above, and set
$$
p=f(e_{23},x_{23})-1,\quad q=f(e_{23},y_{23})-1,\quad
z=f(x_{23},y_{23})-1.
$$
We will show that any such almost-entropic geometry satisfies
$$
11p+q+z\le12,\qquad p+11q+z\le12. \tag{17}
$$
To obtain a distance certificate it is essential to start with an
arbitrary $h$ in the cone, **not** one already satisfying the
incidences. Make a conditionally independent copy of all variables
outside $L$ over $L$, denoting copies by primes and the extended
profile by $H$. For finite laws this is conditional resampling. For
limits pass to a convergent subsequence of the enlarged profiles,
bounded by the sum of the singleton entropies. For off-$L$ tuples
$U,V$ and $k'\in L$,
$$
\ell(U,V):=h(V)+h(LU)-h(L)\ \le H(UV')
\le h(Uk')+h(Vk')-h(k')=:u_{k'}(U,V). \tag{18}
$$
For the lower bound condition $U$ additionally on $L$ and use copy
independence; for the upper insert $k'$ and use submodularity.
The lower bound with $U,V$ interchanged is equally valid.

For $s=x,y$ use (15) with
$$
A=(a,a'),\quad B_s=(x_{23},s'_{23}),\quad
C_s=(x_{12},s'_{12}),\quad D_s=(x_{13},s'_{13}).
$$
Bound the sum of these two instances **from above**. For the positive
terms $AC_s,AD_s,B_sC_s,B_sD_s,C_sD_s$, respectively, use $u_{k'}$
with $k'=e_{12},e_{13},e_{13},e_{12},e_{23}$. For negative terms
except $AB_s$ use $\ell(U,V)$ with unprimed part $U$ and copied
part $V'$. For the two exceptions first use submodularity with
$W=(a,x_{23})$:
$$
\begin{aligned}
H(AB_x)+H(AB_y)&\ge H(Wa')+H(Wa'x'_{23}y'_{23})\\
 &\ge h(W)+h(La)-h(L)\\
 &\quad +h(a,x_{23},y_{23})+h(LW)-h(L).
\end{aligned} \tag{19}
$$
Call the resulting linear upper bound $\Phi(h)$. This specifies
every term and proves $\Phi(h)\ge0$ on the entire cone.

Evaluate this expression at $f$, without presuming $f$ has a copy.
Write $p_x=p,p_y=q$. The identity triangle has rank two.
The identity edges transport $s$ between slots by the defining
triangles, so $f(Ls_{ij})=2+p_s$: $e_{12}$ adds one to
$(e_{23},s_{23})$ since it is independent of $(b_2,b_3)$.
Also $f(s_{12},s_{13},s_{23})=2+p_s$ since $s_{12},s_{13}$ yield
$e_{23}$ and conversely $s_{12},e_{23}$ yield $s_{13}$. We have
$f(a,x_{23},y_{23})=2+z$. Thus every positive substitution is
$2+2-1=3$. The lower substitutions for $A,C_s,D_s,AC_sD_s,B_sC_sD_s$
are respectively $2,1+p,1+p,4,2+p+p_s$, and (19) gives $6+z$.
Consequently
$$
\Phi(f)=\sum_{s=x,y}(9-5p-p_s)-(6+z)=12-11p-q-z.
$$
Interchange $x,y$ for the other inequality in (17).

In the simple case $p=q=z=1$ and $\Phi(f)=-1$. Each unit of
coefficient weight in the two copies of (15) became three units,
including (19). The norm is at most $132$, equally divided between
the signs before cancellations. This gives $d\ge1/132$.

For exact circuit groupcast storage the deficits $f(S)-h(S)$ are
nonnegative, at most $\delta$ and nondecreasing under inclusion, by
the basis-extension argument in Section 7.1. In an upper bound on
$\Phi(h)-\Phi(f)$, match a negative unit on a set to a positive
unit on any superset at zero cost. The negative singleton weights
on $e_{12},e_{13},e_{23}$ are $8,8,6$, matched to the $22$ positive
copies of $L$. Match two units each on $x_{12},x_{13},y_{12},y_{13}$
to the triples $\{a,e_{ij},s_{ij}\}$ in the positive $AC_s,AD_s$
substitutions. Two units on $a$ also fit on $\{a,e_{12},x_{12}\}$,
which has weight nine. Only $66-22-8-2=34$ negative units remain.
Hence $0\le\Phi(h)\le-1+34\delta$. The equality of the two asymptotic
excesses in (3) proves $\Delta\ge1/34$ for both graphs, completing
Proposition 17. $\square$

There is a sharp fractional consequence. If $p=1$, (17) forces
$q+z\le1$; submodularity gives the reverse inequality. All points
of this segment occur. Use independent uniform ternary vectors $B_i$
and the forms $B_i-SB_j$ on the slots, taking $S=I,-I$ for $e,x$,
and a diagonal sign matrix with fraction $q$ of minus signs for $y$.
Divide by the entropy of one vector, then take limits from rational
$q$. Coincidences here are allowed; this is not the simple case.

### 7.4. A decidable family and a failure of completeness

Suppose the labels are generated by self-inverse labels, meaning
that these and $e$, under inversion and **witnessed** products,
exhaust the labels. If there are not two distinct nonidentity
involutions, the only possibilities are $e$ or $e,x$: triangle
uniqueness forces all witnessed products to stay in that list.
The geometry is then ternary linear. Send $b_i$ to the standard
vector $u_i$ and $s_{ij}$ to $u_i-\sigma(s)u_j$, where
$\sigma(e)=1,\sigma(x)=-1$. Indeed, in any connected component of
selected edges a tree of order $j$ has rank $j-1$ and spans the
path-product edge between any two vertices, by the triangles.
A selected joint, or an edge with the opposite sign from its tree
path, raises the rank to $j$ by propagation. Otherwise the tree
spans everything there. Distinct components lie in the closures of
disjoint parts of the joint basis, so their ranks add. This also
computes the ranks of the displayed vectors. Consequently on this
promised class one can decide saturation just by counting labels.

For a concrete negative example adjoin an identity to the nine
points of $\mathbb F_3^2$. Declare every point self-inverse, and
put $uv=-u-v$ for distinct points, with the right side in the affine
plane. Each multiplication row is a permutation and $u(uv)=v$.
For $x=(0,0),y=(0,1),z=(1,0)$ the products $(xy)z$ and $x(yz)$
are different. Retain the eight labels
$e,x,y,z,xy,yz,(xy)z,x(yz)$ and all products staying in this list.
On three joints take the three joint lines and the transversal triples
for these products. The inverse property and commutativity ensure the
triangle conditions in every orientation; uniqueness of each missing
factor means two distinct lines meet in at most one point. This gives
a simple rank-three matroid with $27$ points and $52$ transversal
lines. All its rank axioms hold, but (16) gives $d\ge1/132$ and
$\Delta\ge1/34$ without having to estimate an associativity defect.

A finite action can have perfect success while all literal simple
encodings of its equations have the excess (16). Let $X$ swap two
basis vectors, $Z=\mathrm{diag}(1,-1)$, with subscripts for
the two tensor factors. Consider the square
$$
\begin{pmatrix}
X_1&X_2&X_1X_2\\
Z_2&Z_1&Z_1Z_2\\
X_1Z_2&Z_1X_2&(X_1Z_2)(Z_1X_2)
\end{pmatrix}.
$$
The entries square to the identity, commute within each line and
have product $I$ on each row and column except the last column,
where it is $J=-I$, by $XZ=-ZX$. They permute the eight signed basis
vectors and the central involution $J$ acts freely. But no assignment
using only $I,J$ satisfies these requirements: multiplying all six
products counts each entry twice and would give both $I$ and $J$.
Any triangle encoding that witnesses these squares and products and
keeps $J$ distinct from $e$ must therefore keep at least one more
nonidentity involution. Proposition 17 already separates this
**affirmative** finite-action instance from saturation. Such an
encoding fails completeness, not just a quantitative converse.

The opposite relaxation, allowing arbitrary linear involutions with
only the designated readable ones diagonal, can fail **soundness**.
Appendix C gives a finite test with strictly positive minimum loss
but an exact integral matrix solution. Over odd finite fields this
gives a fractional geometry at distance zero from the entropy cone,
even with the central involution fully separated. It is not a simple
rank-four matroid and so does not contradict (16).

Nor can a reduction taking halting to affirmative instances and
nonhalting to negative ones use an enumerable rejection certificate
on every negative output: this would enumerate nonhalting. For example,
solvability of finitely many equations and inequations in an arbitrary
abstract group is co-c.e. Present the group by the equations; if any
inequation is forced trivial there is a finite normal-closure proof,
and otherwise this group works. Finite disjunctions retain this
property. This is why extracting an abstract group, as opposed to a
finite approximate action, does not by itself give such a reduction.

### 7.5. Other losses of structure

**Entropy fraction is not domain fraction.** For a uniform binary
vector of length $n$, fixing $j$ coordinates retains a fraction
$1-j/n$ of the entropy but only $2^{-j}$ of the vectors. For
$j=\lfloor\sqrt n\rfloor$ the first tends to one and the second to
zero. Even deleting a single coordinate leaves no nonempty invariant
set of coordinates under cyclic shift. Thus the pruning used in
Section 2 does not by itself yield a permutation model on almost all
points of the original alphabet.

**Idempotence does not imply orthogonal projection.** The real matrices
$$
P=\begin{pmatrix}1&0\\0&0\end{pmatrix},\qquad
Q=\begin{pmatrix}1&1\\0&0\end{pmatrix}
$$
are idempotent. Yet $(P-Q)^2=0$ while
$\mathrm{tr}((P-Q)^\top(P-Q))=1$. A test using positivity
for self-adjoint operators cannot simply replace them by arbitrary
algebraic idempotents.

**Linear changes of basis need not transport pointwise tests.** In a
finite permutation action let $k(v)$ count how many of $a,b,ab$ fix
the point $v$. Test $k(v)\in\{0,3\}$ and $k(tv)=1$. At most half of
uniform roots pass, since the passing set and its image under $t$ are
disjoint. This is sharp even for commuting involutions $a,b$ and an
involution $t$. For the four-element group generated by $a,b$ take
action $A$ on a regular orbit and two fixed points, and action $B$ on
the three two-point coset spaces of its order-two subgroups. Their
counts lie in $\{0,3\}$ and $\{1\}$ respectively. Exchange the layers
of the disjoint union by $t$.

Over the ternary field these permutation modules are isomorphic:
both have three trivial characters and each nontrivial sign character
once, by the character basis on the regular orbit and sums and
differences on the pairs. If $T:A\to B$ is an intertwiner, take
$A_g\otimes I$ for the group operators and the linear involution
$u\otimes v\mapsto T^{-1}v\otimes Tu$ for $t$. Conjugation gives
$I\otimes B_g$. The two triples of queried operators are permutation
matrices whose fixation bits now pass at every product basis vector.
Only the transporter was relaxed. Thus this relaxation fails for
general pointwise tests, not necessarily for every specific test.

**Whole-word recovery does not force symbol alignment.** Relabeling
each stored alphabet by any bijection preserves all agreement sets
and joint entropies. On a directed two-cycle store two copies of a
uniform even-length word over $\mathbb F_4$, then relabel one copy
on successive pairs by
$$
(u,v)\longmapsto (u+v,u+\omega v),\qquad \omega^2+\omega+1=0.
$$
This is invertible and each new symbol is independent of each original
symbol. The storage rate is optimal, yet any fixed coordinate matching
and symbol permutations have mean error $3/4$, the worst possible
best error by random guessing. If each input symbol is replaced by
an independently chosen different symbol, each output symbol agrees
with its old value with probability $1/3$, by counting the two nonzero
increments. This too is maximal over bijections: the replacement
kernel has eigenvalues $1,-1/3$, so its product has largest nonconstant
eigenvalue $1/9$ for lengths at least two. Apply the quadratic-form
bound to the four output-class indicators of mean $1/4$ and sum to
obtain $1/4+(3/4)/9=1/3$. This rules out inference about the **given**
symbol positions, not about hidden coordinates with further structure.

## 8. Quantitative certificates from group relations

There is a second source of **individual** lower bounds on $d$.
They depend on a supplied derivation of a group equality, not just
on the input size. We give the argument because it explains how a
finite rejection certificate for each trivial word can coexist with
the impossibility result in Section 6.1. The construction quantifies
the incidence arguments of [1, Sections 4-6]. We maintain all ordered
triangles rather than propagate an unordered relation by rotations.

### 8.1. Two local estimates

Use the geometry of Section 7.2. Write $h$ also for entropy expressions
in an almost-entropic extension. In a rank-four diagram with error
$\tau$, every subset of the joints has entropy within $\tau$ of its
size. For an edge on slot $ij$, its entropy, its entropy with either
endpoint, and its entropy with both endpoints are within $\tau$ of
$1,2,2$, respectively. The **coherence** triples
$(a_{ij},a_{kj},e_{ki})$ have entropy at most $2+\tau$ for every
label $a$ and all distinct indices. This also covers common tails
by inverting $a$. No lower bound on separation between different
labels is required in the extended diagram. A relation
$\mathcal R(a,b,c)$ of error $\eta$ means
$$
h(a_{ij},b_{jk},c_{ki})\le2+\eta
$$
on **every ordered triple**. Equality $a\sim b$ of error $\eta$
means $h(a_{ij},b_{ij})\le1+\eta$ on every ordered slot.

**Intersecting two planes.** Given one endpoint and the edge, the
other endpoint costs at most $2\tau$ in conditional entropy. Two
adjacent edges therefore have entropy at least $2-6\tau$: supply
one joint and recover the other two. On three joints take three rim
edges, with conditional costs $c_1,c_2,c_3$ given their respective
endpoints. Join the three joints by spokes to the fourth joint.
Suppose the spokes obey the preceding edge estimates and each face
of two spokes and the corresponding rim edge has entropy at most
$2+\eta_i$. Then the rim triple has entropy at most
$$
2+25\tau+\sum_{i=1}^3(c_i+\eta_i). \tag{20}
$$
Indeed, rim plus its three joints costs at most $3+\tau+\sum c_i$.
Rim plus spokes costs at most $3+3\tau+\sum(\eta_i+6\tau)$.
Their union has entropy at least $4-3\tau$ by recovering the fourth
joint. Use submodularity. With ordinary rim edges the surcharge in
(20) is $31\tau$ besides the three face errors. In particular moving
one vertex of a labeled triangle to the unused index costs at most
$33\tau$: as spokes take the two old edges incident to the replaced
vertex and the identity edge between old and new vertices. Two faces
are coherence triples. This move keeps the order of the labels fixed.

**Creating a missing rim edge.** Let $i,j,k$ be the rim and $o$ the
hub. Suppose only the rim edges $ij,jk$ are given, with their two
face errors at most $\tau$. Write $L_1=(b_i,b_k)$, $L_2$ for the two
spokes from $i,k$ to $o$, and $L_3$ for the given rim edges. In an
almost-entropic extension there is a new point $p$ satisfying
$$
h(p\mid L_2L_3)=0,\qquad
h(U\mid p)=h(U\mid L_1)\quad(U=L_2,L_3,L_2L_3).
$$
Indeed [15, Lemma 2] gives a function of the repeated $L_2,L_3$
with the three conditional entropies correct up to sublinear errors
for independent copies of a finite law. Retain all original coordinates
in those repetitions. Divide by the number of copies and use closure
and compactness; $h(p)\le h(L_2L_3)$ bounds the extra coordinate.
Taking approximating laws and a second limit gives the assertion
throughout the cone, with the entire old profile unchanged.

For brevity write $ij$ in the next array for $L_iL_j$. The entries
are nominal values and maximum downward and upward errors in units
of $\tau$:
$$
\begin{array}{c|ccc}
 &\text{value}&\text{down}&\text{up}\\ \hline
L_1&2&1&1\\
L_2,\ L_3&2&6&2\\
12,\ 13&3&5&5\\
23&3&8&17\\
123&4&5&9
\end{array}
$$
For $12,13$ even one endpoint and both edges suffice to propagate
along the two-edge path; for the upper bound use its three joints.
For $23$ use a spanning tree on four joints for the lower bound
and the three spokes plus two face recoveries for the upper bound.
For $123$ recover the other two joints from the endpoints and edges,
or start with all four joints and add the four edges.

Put $d_i=I(L_j;L_k\mid L_i)$ for $\{i,j,k\}=\{1,2,3\}$. The array
gives $(d_1,d_2,d_3)\le(16,33,33)\tau$ componentwise. The extension
identities give
$$
h(p)=h(23)+h(L_1)-h(123),\qquad
h(p\mid L_j)=d_j\ (j=2,3),\qquad
h(p\mid L_1)\le d_1+d_2+d_3.
$$
The last bound follows by submodularity on $L_1L_2p,L_1L_3p$.
Consequently $1-18\tau\le h(p)\le1+23\tau$, the line cost is at most
$82\tau$, and $h(p,L_j)\le2+35\tau$ for $j=2,3$. For either endpoint
$b$ we have
$$
h(b,p)\ge h(b,L_2)-h(L_2\mid p)
=h(b,L_2)-h(12)+h(L_1)\ge2-11\tau .
$$
With both endpoints the upper bound is $2+83\tau$. This constructs
the missing edge with control of **both** faces containing its two
possible paths, through $j$ and through $o$.

### 8.2. Simultaneous products and the fourth joint

**One product round.** For old labels $a,b$ introduce a fresh symbol
$p$ for $ab$ and a formal inverse. For each ordered $i,k$ create
$p_{ik}$ as above, taking rim edges $a_{ij},b_{jk}$ and spokes
$a_{io},e_{jo},b_{ok}$ at $i,j,k$. Both old faces are coherence
triples. Both paths now give $\mathcal R(a,b,p^{-1})$ with error
$35\tau$. Thus one creation per ordered pair covers all ordered
triples. Put $(p^{-1})_{ki}=p_{ik}$. To obtain coherence for the new
label at a common head $k$, use spokes $a_{io},a_{jo},b_{ok}$
for the rim $p_{ik},p_{jk},e_{ij}$. For a common tail $k$ use
$b_{oi},b_{oj},a_{ko}$. In (20) the total error in units of $\tau$
is at most
$$
25+82+82+2+35+35+1=262 .
$$
Each extension keeps all earlier ranks and all its inputs are old.
Hence any finite number of products of old labels can be adjoined
in one round with new diagram error $262\tau$.

**Starting in rank three.** Suppose $h$ is within $\epsilon$ of the
given rank-three table on all subsets. Copy over
$A=\{b_1,b_2\}\cup\{a_{12}:a\text{ a label}\}$ as in Section 7.3,
calling the copy of joint three joint four. We have
$h(A,b_3,b_4)=2h(A,b_3)-h(A)$ within $3\epsilon$ of four, and
$h(A\mid b_1,b_2)\le2\epsilon$. Thus the four joints have entropy
at least $4-5\epsilon$. For a subset containing both $b_3,b_4$,
remove the unwanted subset of $\{b_1,b_2\}$ at cost at most its
size plus $\epsilon$; the upper bound follows by subadditivity.
Every other joint subset is in an original or copied triangle.
All joint subsets and the old edges and triangles, excluding slot
$34$, therefore meet the estimates with $\tau=6\epsilon$.

Create $a_{34}$ with rim path $e_{31},a_{14}$ and spokes
$a_{32},a_{12},e_{42}$ at $3,1,4$. This gives the faces
$(a_{34},a_{32},e_{42})$ and $(a_{34},e_{31},a_{14})$ with error
$35\tau$. For clarity, these are all the other coherence checks
involving slot $34$, up to reversing labels. The spokes in the last
column correspond to joints $3,4,u$, in that order:
$$
\begin{array}{c|c|c|c}
\text{rim}&u&\text{hub}&\text{spokes}\\ \hline
a_{34},a_{31},e_{41}&1&2&a_{32},e_{42},e_{12}\\
a_{34},e_{32},a_{24}&2&1&e_{31},a_{14},e_{21}\\
e_{34},a_{3u},a_{4u}&u\in\{1,2\}&v\in\{1,2\}\setminus\{u\}
 &e_{3v},e_{4v},a_{vu}
\end{array}
$$
In the last row use the direct face for the **identity** on slot
$34$. Thus in every row two faces are old and the third is direct.
Equation (20) gives error at most
$(25+82+2+2+35+1+1)\tau=148\tau$. The lifted diagram therefore has
error at most $888\epsilon$, independently of the number of labels.
Each original relation is available on $123$ and $124$ in all orders;
one vertex move supplies every missing order with error at most
$34\cdot888\epsilon$.

### 8.3. What a finite derivation certifies

**Proposition 18.** Start with a simple rank-three or rank-four
geometry, its witnessed relations and a label $s\ne e$. Allow $D$
rounds adjoining products as above. Suppose a derivation tree using
the rules below proves $s\sim e$ with $L$ internal nodes. Then
$$
\Delta/2\ge d\ge
\begin{cases}
 [1+(33L+1)262^D]^{-1}&(r=4),\\
 [1+888(99L+34)262^D]^{-1}&(r=3).
\end{cases} \tag{21}
$$
Repeated subproofs are counted with multiplicity. This is a bound
from a **given proof**, not a bound on the length of a shortest proof.

**Proof.** For a profile within $\epsilon$ take the final diagram error
$\tau=262^D\epsilon$ or $888\cdot262^D\epsilon$, respectively. Initial
relations, coherence, reflexivity and introduced product relations
cost at most $\tau$ in rank four and $34\tau$ in rank three.
The rules add the errors of their premises and the following costs:

* Symmetry and inversion of equality, and cyclic rotation or reversed
  inversion of a relation, cost nothing. Rotate the **labels and
  vertices together**. Transitivity or substitution of an equal label
  in one position costs at most $\tau$ more by the chain rule.
* Uniqueness, from $\mathcal R(a,b,c)$ and $\mathcal R(a,b,c')$
  to $c\sim c'$, costs $22\tau$ more. Indeed put $T=c_{ij}$,
  $T'=c'_{ij}$, $U=a_{jk}$ and $V=b_{ki}$. Then
  $h(T,T',U)\le2+14\tau+\eta_1+\eta_2$ by conditioning on $U,V$.
  On the other hand $h(U\mid T,T')\ge1-8\tau$: condition also on
  $b_i,b_j$, use $h(b_i,b_j,U)\ge3-3\tau$ by recovering $b_k$,
  and $h(b_i,b_j,T,T')\le2+5\tau$.
* Associativity, from $\mathcal R(x,y,a^{-1})$,
  $\mathcal R(y,z,b^{-1})$ and $\mathcal R(a,z,c)$ to
  $\mathcal R(x,b,c)$, costs $31\tau$ more. For each target triangle
  $i,j,k$ take the three spokes $a_{io},y_{jo},z_{ok}$ in (20).
  All three faces are premises on the required orientations.

There are at most $2L+1$ leaves. Thus the root error is at most
$(33L+1)\tau$ or $(99L+34)\tau$, respectively. But
$h(s_{12},e_{12})\ge2-\epsilon$, since all extensions preserved the
original restriction. Comparing with the root bound and taking the
infimum over $\epsilon$ proves (21). $\square$

Such a finite derivation always exists if the marked letter is trivial
in the presented group. Here the presentation takes $e$ as identity,
the involution as inversion, and each listed triple as a product equal
to the identity. To see the claim, formally adjoin products of all
available pairs in successive finite rounds. On the countable union
identify labels when their equality has a finite derivation. The
rules make this an equivalence relation respecting inversion. The
operation $[a][b]=[p]$ for $\mathcal R(a,b,p^{-1})$ is total by
construction and well defined by substitution and uniqueness. The
last rule gives associativity, and coherence and its rotations give
the identity and inverses. This group satisfies the presented relations.
Hence a forced equality already holds by a finite derivation, using
only finitely many rounds. This certifies the negative branches
coming from a trivial word in Section 1.2. It does **not** enumerate
all non-almost-entropic matroids, or even assert that every failed
branch for a nontrivial word has such a proof.

### 8.4. Two restrictions on possible gap arguments

**Reversing the direction with torsion-free groups.** Suppose a
computable construction of marked torsion-free finite presentations
had some almost-entropic member of the full family of Section 1.2
on halting inputs and none on nonhalting inputs. Triviality of the
mark is c.e. and excludes all members. It therefore cannot hold on
every nonhalting input. On some nonhalting input the mark is nontrivial
but the group cannot be linear sofic over $\mathbb C$. Indeed, by
[16, Definition 1.1 and Theorem A(1)], a torsion-free group admitting
asymptotically multiplicative invertible complex matrices with fixed
positive normalized rank separation on finite tests admits such
approximations with separation tending to one. Apply this on the
true label images and all products and inverses needed in Section
5.1. The identity image can be set to $I$, and inverse pairs made
exact, at vanishing normalized rank cost by approximate multiplication
and bi-invariance. In the spanning-tree argument, a true cycle word has
$\mathrm{rank}(I-P)=o(n)$ and a false one has kernel dimension
$o(n)$, now by rank separation rather than cycle counting. This
gives an almost multilinear member, hence an almost-entropic one
by [1, Lemma 40], a contradiction. In particular the group cannot
be sofic. The implication does not provide the proposed construction.

**A conditional linear transfer.** Here is a sufficient premise for
the *linear* gap problem. We give the quantitative argument directly
for circuit storage, without attributing a group approximation
constant to a qualitative representation theorem.

Suppose there is an undecidable promise on symmetric triangular
presentations, with marked letter $s$ and computable rational
$\eta>0$, satisfying:

1. In the affirmative case the mark survives in a torsion-free sofic
   quotient.
2. In the negative case, for every positive integer $t$ and assignment
   of invertible $t$-square matrices $A_a$ over a finite field with
   $A_e=I$ and
   $\mathrm{rank}(A_aA_bA_c-I)/t<\eta$ on every listed triple,
   one has $\mathrm{rank}(A_s-I)/t<1/2$.

Inverse letters here are tested by the listed relations, not assumed
to be exact matrix inverses. Use all finite fields for $\beta_{\rm lin}$
or only the prescribed field for $\beta_F$. Then on the affirmative
side some branch of Section 1.2 has linear rate $k$ by Section 5.1.
On the negative side **each** branch satisfies
$$
L(U_M)-k=L(G_M)-(m-3)\ \ge\ \min\{\eta/6,1/4\}
\qquad(L=\beta_F\text{ or }\beta_{\rm lin}). \tag{22}
$$

To prove it, project a linear circuit storage space at width $t$ onto
its three joints $Y_i$. This is injective; write the dimension as
$3t-z$ and $\delta=z/t$. The edge $a_{ij}$ is a linear observation
on the projected pair. Its kernel on that pair has dimension at
least $t-z$. Both endpoint projections of the kernel are injective
by recovery. Thus the kernel is the graph of a partial isomorphism
$Y_i=P_{a,ij}Y_j$. Extend to an invertible matrix and use the inverse
for the reversed slot with inverse label. On the stored space
$Y_i-P_{a,ij}Y_j$ factors through the original edge observation,
since its kernel contains the original kernel.

For distinct labels on one slot the two partial domains intersect
in codimension at most $2z$. On this intersection the two matrices
can agree only at zero: two zero edge observations recover both
endpoints. Their normalized rank distance is therefore at least
$1-2\delta$. For a true triangle the three new observations together
have rank at most $2t$ on storage and hence at most $2t+z$ on the
ambient joint space. Eliminating along two edges gives ambient rank
$$
2t+\mathrm{rank}(I-P_{a,ij}P_{b,jk}P_{c,ki}).
$$
Consequently each such product is within $\delta$ of the identity
in normalized rank distance.

Change joint bases so that $P_{e,12}=P_{e,13}=I$; the identity
triangle then puts $P_{e,23}$ within $\delta$ of $I$. The metric is
invariant under invertible multiplication on either side. Coherence
therefore bounds the distance between two matrices with the same
label and a common head or tail by $\delta$ plus the identity-edge
error on the opposite slot. In moving to slot $12$, the path
$23,13,12$ costs at most $3\delta$ and $31,32,12$ at most $2\delta$.
Putting $A_a=P_{a,12}$ gives product errors at most $6\delta$ on
all relations, and separation of the mark at least $1-2\delta$.
Pull this assignment back through any label identifications of the
branch. The negative premise excludes $\delta<\min\{\eta/6,1/4\}$.
Now use the linear version of (2b).

With such a premise, disjoint copies or lexicographic powers as in
Section 6.2 would give undecidable fixed additive or factor promises
for the linear rate. Choose the exponent effectively on each branch
using (22). Run the tests in parallel, accepting on any affirmative
answer and rejecting when all reject (including the empty list).
An affirmative input has a promised equality branch; on a negative
input all branches are promised negatives. This also works for partial
deciders. The linear version of (7) follows by the same two linear
simulations in field symbols and would give a fixed capacity gap on
the marked networks. Neither the premise nor an analogous result for
unrestricted storage is proved.

## 9. Scope of the conclusions

The exact comparisons in Sections 4 and 5 use the stated recognition
results and no gap conjecture. Sections 3 and 5 give explicit stability
and repair arguments; they do not give a computable lower bound on
the distance of a general negative instance from the entropy cone.

Theorems 11, 13, 15 and 16 leave open whether the relevant complements
of matroid classes are c.e. This is the missing input for the
approximation and fixed-gap questions, not for the exact lower-bound
test. Theorem 14 identifies a separate open comparison with inequality
validity. The unit gap in Section 5.4 concerns whole output letters,
and the positive constants in Sections 7-8 concern decidable families,
supplied proofs or explicit hypotheses. None proves a hard numerical
gap for unrestricted index coding. Appendix C gives a hard gap only
after restricting the admissible profiles; the restriction is essential
to the proof. In particular we do not conclude
that an individual capacity is a noncomputable real, that a fixed
absolute error for $C_{\rm sym}$ is impossible, or that the converse
numerical implication extends to arbitrary distributed networks.

## Appendix A. Explicit finite certificates

### A.1. Elementary checks and normalized support

For a small example take the binary columns $A,B,A+B,A+B$ with
$A,B$ independent. The circuits in column order are $123,124,34$.
Here $m=4$, $r=2$, $a=8$. A binary storage word for the groupcast is
$(x,y,x+y,x+y)$; there are four such words. Each bundle in the
single-unicast graph has two shares, so the extension has $64$ words
on $12$ coordinates. The respective rates are $2$ and $6$: quotient
by the indicated subspaces achieves them at width one and the spanning
converses apply at every width.

For a nonmatroid example, take the two forms
$H(X_1,X_2)-H(X_i)$, $i=1,2$, as the $\Lambda_i$ of (13).
Their minimum at joint entropy at most one is at most $1/2$ by
subadditivity. Independent equal-entropy coordinates attain it after
scaling. Here $D=p=1$, $b=2$, $B=2$. At width six give $X_1,X_2$
three free bits each. The four $U$ entries in row order take
$4,2,2,1$ free bits, respectively, from the product of the prescribed
margins. The helper omitting index zero along an axis stores the
three bits on the opposite slice and the three bits of the corresponding
$X_i$; the other helper stores six bits on its slice. The $15$ base,
joint, duplicate and helper coordinates thus store $15$ independent
bits. This is $\gamma=5/2$ as predicted by (13a), with $25$ requests.
The replacement (2b) gives $40$ vertices and rate $55/2$.

### A.2. Rank tables with different coding behavior

The following values refer to the **single-unicast** graph. Write
$S$ for the minimum scalar-linear cost over finite fields, and
$\ell=\log_2 3$. In the last two rows $\beta_F=\beta_{\rm lin}$
for every finite field $F$, not just in one suitable characteristic.
$$
\begin{array}{c|r|r|r|c|c|c}
\text{rank table}&m&a&k&\beta&\beta_{\rm lin}&S\\ \hline
\text{binary plane of Lemma 9}&7&49&11&11&11&11\\
\text{ternary variant of Lemma 9}&7&62&11&11&11&11\\
\text{eight-point rank four}&8&200&12&[73/6,11+2/\ell]&37/3&13\\
\text{nine-point rank three}&9&336&15&15&15&16
\end{array}
$$
The interval is a pair of bounds, **not** an exact unrestricted value.
The first two rows follow from their column representations and the
sum-of-shares construction. A trit contributes $\log 3$ bits; alphabet
conversion is asymptotic. The local fractional costs of the last
two graphs are $15,17$, respectively, by Section 6.4.

**Eight points (Vamos).** In the notation of Section 7.1 take
$C=12,D=34,A=56,B=78$. Rank is $\min(4,|S|)$ except on the five
pair unions other than $AB$, of rank three. These exceptional sets
meet pairwise in at most two elements, so exchanging a basis element
has at most one forbidden replacement; this gives basis exchange.
There are five circuits of size four and $36$ of size five.
Section 7.1 gives both lower bounds.

**Reduction to four variables.** On the four pair labels define
$f_t$ by singletons two, the five exceptional pairs three, and
$AB$, all triples and the full set equal to $t$, with empty
value zero. For $3\le t\le4$, adjoin two clones per label by (14b)
and then forget the parents. With $D_J$ the union of the pairs in
$J$, the resulting profile is
$$
\min_J\{f_t(J)+|S\setminus D_J|\}=\min\{R(S),t\}. \tag{A1}
$$
Indeed a singleton term cannot improve on the empty-set term.
A three-valued term improves the minimum only on its complete
four-set: if there is an outside element it costs at least four.
The full-set term offers $t$. No integrality of $f_t$ was used
in (14b). Thus membership of $f_t$ in $K_4$ gives a profile in
$K_8$ with singletons one and **all** circuit equalities, so
groupcast storage is at least $t$ by (2a). The same argument works
in the fixed-field closure by Section 6.5.

Write $(s,b,u,v,t)$ for a symmetric profile with singleton values
$s$ on $C,D$ and $b$ on $A,B$, value $u$ on $CD$, value $v$ on
the four cross pairs, and value $t$ on $AB$ and every larger set.
The following component profiles are linear over every field.
Average uniformly over the choices in a row. A common symbol is
placed at all the indicated positions, with constants elsewhere;
parity means two independent symbols and their sum.
$$
\begin{array}{l|ccccc}
 &s&b&u&v&t\\ \hline
\text{common on }ABCD &1&1&1&1&1\\
\text{common on }AC,AD,BC\text{ or }BD&1/2&1/2&1&3/4&1\\
\text{common on }ACD\text{ or }BCD&1&1/2&1&1&1\\
\text{parity on }ABC\text{ or }ABD&1/2&1&1&3/2&2
\end{array}
$$
On the hyperplane $u+4v=2s+3t$ the coefficients in this ordered
basis are
$$
2b-t,\qquad \tfrac43(2u-v-s),\qquad 2s-u-2b+t,\qquad
\tfrac23(2v-u-s). \tag{A2}
$$
Substitution for $f_{11/3}$ gives $1/3,4/3,2/3,2/3$.
Consequently (A1) and the linear converse of Section 7.1 give
$\gamma_F(G_M)=11/3$ and $\beta_F(U_M)=16-11/3=37/3$.

**A strict nonlinear gain.** Give the bits $(A,B)$ values
$00,01,10,11$ with masses $(2,1,1,2)/6$. Put
$C=A\wedge B$, $D=A\vee B$. The profile is
$$
(\ell-2/3,\ 1,\ \ell,\ 2/3+\ell/2,\ \ell+1/3).
$$
Indeed $CD$ is uniform on three outcomes, a cross pair has masses
$1/2,1/3,1/6$, and each triple determines the atom. Add weight
$p=\ell/2-2/3$ of the common symbol on $ABCD$ and of **each**
parity on $ABC,ABD$. Add weight $q=1-\ell/2$ of **each** common
symbol on $ACD,BCD$. These are positive weights in the closed
entropy cone. The table gives
$(\ell,\ell,3\ell/2,3\ell/2,5\ell/2-1)$. Dividing by $\ell/2$
gives $f_{5-2/\ell}$. By (A1) and (2b),
$$
\beta(G_M)\le3+2/\ell,\qquad \beta(U_M)\le11+2/\ell .
$$
The saving over the linear optimum exceeds $1/14$ since
$3^{53}>2^{84}$. This proves (15a) using exact recovery on a
sequence of blocks, not an irrational number of copies in one block.

**An exact characterization, not an evaluation.** In fact
$$
\gamma(G_M)=\max\{t\in[11/3,23/6]: f_t\in K_4\}. \tag{A3}
$$
One direction follows from (A1). For the other take storage laws
approaching $t=\gamma(G_M)$, group the eight coordinates into pairs,
take a converging subsequence and average over independent exchanges
of $A,B$ and $C,D$. This preserves cone membership. The set $AB$
and all triples of groups span, so their values are $t$. Write
the averaged profile as $g=(2-i,2-j,3-x,3-y,t)$. By the circuit
constraints $i,j,x,y\ge0$, $i\le\min(x,y)$ and $j\le y$: each
exceptional union costs at most one more than either of its groups.

The case $t=11/3$ follows from (A2). Otherwise set
$w=(x+4y-2i)/(3t-11)$. Since $t\le23/6$ by Section 7.1,
$w\ge2(x+2y)$. The vector $(1+w)f_t-g$ lies on the hyperplane
of (A2), with coefficients
$$
(4-t)w+2j,\quad \tfrac43(w+2x-y-i),\quad
(t-3)w+2i-x-2j,\quad \tfrac23(w+2y-x-i).
$$
All are nonnegative: use $x+2j,x+i,y+i\le x+2y$ and $t-3\ge2/3$.
Add this linear profile to $g$ and divide by $1+w$ to get
$f_t\in K_4$. Closedness gives the maximum in (A3).

**A finite linear certificate.** Use four ordered lists
of six rows in $\mathbb F_{17}^{11}$, indexed by $j=0,1,2,3$ in
the order $C,D,A,B$. Numbers denote standard unit rows:
$$
\begin{array}{c|cccccc}
0&1&2&3&4&5&6\\
1&1&2&3&7&8&9\\
2&1&2&4&7&10&11\\
3&2&3&5&8&e_6+e_{10}&e_9+e_{11}
\end{array}
$$
For a list $v_0,\ldots,v_5$ use $\sum_{q=0}^5 x^qv_q$ at
$x=j+1,j+2,j+3$ for the first element of the pair and at
$j+4,j+5,j+6$ for the second. The finite rank test is as follows:
every triple gives rank nine; the five exceptional quadruples give
rank nine and the other $65$ give rank eleven. Every larger set
contains a basis. This gives $\min(3R(S),11)$ for each projection,
hence all circuit recoveries at width three. Lifting and taking
the quotient realizes the linear optimum at this finite width.

**Nine points (non-Pappus).** Take rank $\min(3,|S|)$ except on
$$
123,\quad456,\quad157,\quad247,\quad168,\quad348,\quad269,\quad359,
$$
of rank two. Include the $78$ four-circuits as well as these eight
triples. Over $\mathbb F_3$ let
$$
A=\begin{pmatrix}0&1\\2&1\end{pmatrix},\quad
B=\begin{pmatrix}0&2\\1&1\end{pmatrix},\quad
C=AB^{-1},\quad D=(A-I)(B-I)^{-1}.
$$
For independent two-vectors $x,y,z$ use the nine observations
$$
x,\ x+z,\ x+Az,\ y,\ y+z,\ y+Bz,\ x+y+z,\
x+Cy+Az,\ x+Dy+(A+D)z .
$$
For each subset the joint rank is twice the prescribed rank. One
can check this either by stacking the indicated two-row blocks or
by counting the projections of the $3^6$ words. Thus this example
attains the unrestricted bound over a finite field at vector width
two. It is not a violation of an entropy inequality.

To see why **every** base field works, regard $A,B$ as matrices of
indeterminates and use the same rational formulas for $C,D$. The
eight listed triples have rank at most four by substitution; e.g.,
the last observation equals both $(x+z)+D(y+Bz)$ and $(x+Az)+D(y+z)$.
For each basis except $789$, specialize to $A=aI,B=bI$. Up to
nonzero rational factors the determinant is the square of a minor
of the scalar chart
$$
(1,0,s)\ (s=0,1,a),\quad (0,1,s)\ (s=0,1,b),\quad
(1,1,1),\quad (b,a,ab),\quad (b-1,a-1,ab-1).
$$
Each of the $75$ indicated minor polynomials has coefficient gcd one,
so none vanishes identically in any characteristic. A finite test is
to expand the six signed products on each triple and collect powers
of $a,b$; alternatively interpolate in each variable from $0,1,2,3$
over the rationals before reducing. The eight exceptional triples
and $789$ give zero polynomials in this chart.

For $789$ eliminate $x$ using observation 7. Put
$W=(A-B)^{-1}(A-I)$. The kernel equations read
$$
y=-BWz,\qquad y=-(B-I)WB(B-I)^{-1}z .
$$
Multiply the difference matrix on the right by $B-I$ to obtain
$WB-BW$. Since $W=I+(A-B)^{-1}(B-I)$, invertibility is equivalent
to that of $BA-AB$. Its determinant is not identically zero in
any characteristic: specialize $A$ to diagonal with distinct entries
and the two off-diagonal entries of $B$ to one. The product of the
nonzero numerator determinants and all required denominators is
nonzero, hence has a nonzero evaluation over the algebraic closure,
already in a finite extension. Every pair extends to a basis, so
the triple tests give the full doubled rank table. Restriction of
scalars and the share lift give attainment over the base field.

Scalar attainment of $k$ would force the main projections of the
encoder kernel to represent the matroid, by (6) with $\delta=0$.
The lines $123,456$ meet in a point distinct from all six listed
points. Use it as third coordinate direction. Rescale to put the
two triples in the forms $(1,0,a_i)$ and $(0,1,b_i)$, $i=1,2,3$.
For each $i<j$ the intersection of the two cross lines is represented
by $(b_j-b_i,a_j-a_i,a_jb_j-a_ib_i)$. These are exactly points
$7,8,9$ for the three pairs, and the vectors telescope, contrary to
independence of $789$. For both examples a scalar solution of cost
$k+1$ uses a rank-$(r-1)$ Vandermonde matrix on distinct elements
of $\mathbb F_{11}$: every circuit has at least $r$ points so its
other points span the missing one. Lift by scalar sums. This gives
the claimed scalar costs, with integrality used in the eight-point
case.

**One-bit comparison.** At one bit the first three examples instead
give the following exact data. The last column is joint success at
the lower budget $k$, not success at the optimum zero-error length.
$$
\begin{array}{c|rrrr}
 &A_1(G_M)&\log A_1(U_M)&b^0_1(U_M)&1-p_U\\ \hline
F_2&8&45&11&1\\
F_3&4&57&12&1/2\\
\text{eight points}&8&195&13&1/2
\end{array}
$$
Here is a short reproducible finite certificate. Translate a family
to contain the zero word. Two binary words are compatible precisely
when their agreement set is a flat, by the circuit implications.
Start with all nonzero words compatible with zero. For a candidate
set $S$ let $P(S)$ count its compatible subsets by size, including
the empty one. For $x\in S$ and its compatible neighbors $N(x)$,
$$
P(\varnothing)=1,\qquad P(S)=P(S\setminus\{x\})+zP(S\cap N(x)),
\quad x\notin N(x).
$$
The coefficient lists in ascending degree are respectively
$(1,15,21,35,35,21,7,1)$, $(1,17,12,8)$ and
$(1,78,573,571,180,96,28,4)$. Add one to each degree for the
initial zero. Linear witnesses are the binary sums of Lemma 9,
the same sums with the first input fixed to zero, and, in pair
order $A,B,C,D$ for eight points,
$(x,x+z,y,y+z,z,z,x+y,x+y+z)$. Apply (2e), the fiber bound,
quotients by the lifted subspaces and (6c). In particular identical
one-bit success $1/2$ coexists with **zero** asymptotic excess in
one case and **positive** excess in the other.

### A.3. A second example with a calibrated linear cost

In $\mathbb F_2^4$ choose $32$ of the $(15\cdot14)/(3\cdot2)=35$
two-dimensional directions. Take the four triples in each of the
four parallel affine planes per direction. The $512$ triples are
distinct since three distinct binary points span a unique plane.
Let $A$ be the bidirected graph joining triples with intersection
size one; let $\bar A$ be its loopless complement. For the triple
incidence matrix $B$, $BB^\top$ fits $A$ over $\mathbb F_2$ and
$BB^\top-\mathbf1\mathbf1^\top$ fits $\bar A$ over $\mathbb F_5$
after diagonal rescaling. Each rank is at most $16$, since
$B\mathbf1=3\mathbf1$. The triples from each direction form a
clique in $\bar A$, giving a partition into $32$ cliques.

In every field $x=\beta_F(A)$ and $y=\beta_F(\bar A)$ satisfy
$xy\ge512$. Stack the linear decoding maps after their encoders:
this gives fitting block matrices with identity diagonal blocks of
widths $t,u$ and ranks at most the respective broadcast lengths.
Restrict their tensor product to the row and column pairs $(i,i)$.
This is the identity of order $512tu$, since each off-diagonal block
has a zero factor. Divide and take the two infima separately. Thus
for $J=A\sqcup A\sqcup\bar A$,
$$
\beta(J)\le48,\qquad \beta_F(J)=2x+y\ge2\sqrt{2xy}\ge64,
\qquad \beta_{\mathbb F_2}(J)=\beta_{\rm lin}(J)=64.
$$
The last equality uses the clique partition. The unrestricted upper
bound permits different alphabets on disjoint components, while a
linear code must work in one characteristic. This is a fixed
separation, not a hard promise problem. Applying Lemma 10 with
$n=|V(J)|$ and $s=n-64$ gives a second calibration for Theorem 16:
every field costs $ns$, whereas unrestricted coding costs at most
$ns-16$.

## Appendix B. Reproducibility and formal proof status

The following independent pairs use integer or rational arithmetic,
Q80 enclosures and native 256-bit MPFR (`libmpfr.so.6`). They require
only the Python standard library and that shared library. From the
directory containing this manuscript:

```sh
export CUDA_VISIBLE_DEVICES='' OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
nice -n 19 python3 -B -I -O ../verify/ix-companion manuscript-r1-a.py --replay
nice -n 19 python3 -B -I -O ../verify/ix-companion manuscript-r1-b.py --replay
nice -n 19 python3 -B -I -O ../verify/ix-companion manuscript-r2-a.py --replay
nice -n 19 python3 -B -I -O ../verify/ix-companion manuscript-r2-b.py --replay
nice -n 19 python3 -B -I -O ../verify/ix-companion manuscript-r1-direct.py --replay
nice -n 19 python3 -B -I -O ../verify/ix-companion manuscript-r1-dual.py --replay
nice -n 19 python3 -B -I -O ../verify/ix-companion manuscript-r1-ranks.py --replay
nice -n 19 python3 -B -I -O ../verify/ix-companion manuscript-r1-minors.py --replay
nice -n 19 python3 -B -I -O ../verify/ix-companion manuscript-r1-a.py --replay
nice -n 19 python3 -B -I -O ../verify/ix-companion manuscript-r1-b.py --replay
nice -n 19 python3 -B -I -O ../verify/ix-companion manuscript-r1-enumerate.py --replay
nice -n 19 python3 -B -I -O ../verify/ix-companion manuscript-r1-ranks.py --replay
```

The two `companion manuscript` pairs compare rank and basis constructions, determining
lists and types, then token orders, centered deficits, grid rounding
and the finite binary examples. The `companion manuscript` pair expands (15) and the
copy substitutions independently, including the cancellations in
Section 7.3. It tests the square, transport, word and Appendix C
examples by global integral matrices versus local signed actions and
word reductions. The `companion manuscript` pair checks Appendix A.2 by modular
elimination versus integer minors and explicit projection fibers,
and A.3 by two enumerations of the triples. It also checks the
augmented selector, cyclic intervals, free expansion and product
codes. The `companion manuscript` pair checks the small loop geometry by line
intersections versus dependent triples on four-sets and verifies
the local entropy certificates. The `companion manuscript` pair checks Appendix A.1,
the products, selector, characteristic obstruction, shared key and
pentagon by decoder tables versus ranks and peeling. It checks the
specific constants and orientations in Section 8 by interval endpoints
and enumerated triangles versus signed forms and free words, and
the linear identities by word images versus block elimination.
Replay outputs beyond these claims are not hypotheses of the paper.
Finite controls do not replace the arguments for arbitrary inputs,
limits, or undecidability.

**Lean 4 cross-reference.** The following summarizes the reported
public-import and axiom inspections in the
companion verification record and
companion verification record build records, not
an independent kernel rebuild. Unless otherwise indicated the namespace
is `IndexCoding`. The formal model is single unicast.

* `IndexCoding.Defs` records the model in Sections 1-2, including
  `StorageSet`, `BroadcastRate`, `ZeroErrorBroadcastRate`,
  `FiniteMatroid.entropyDistance`, `AlmostEntropic` and
  `normalized_uniform_mem`. Definitions of decision and approximation
  predicates are not proofs of them.
* `IndexCoding.StorageDuality` reports checked declarations
  `IndexCode.fiber_converse`, `StorageSet.xor_cover`,
  `StorageSet.cartesian_power`, `broadcastAchievable_iff` and
  `storage_duality` for Lemma 1, `tendsto_storageRate` and
  `eventually_exists_zeroError` for convergence along all lengths,
  and `IndexCode.success_le_of_gap` for the exponential converse. Its
  arbitrarily-large-block formulation agrees with the sequence
  formulation by taking tolerances tending to zero.
* `IndexCoding.CircuitGraph` includes `card_determiningList`,
  `determiningList_determines`, `outside_siblings_determines`,
  `sibling_removal` and `storage_rank_bounds` for Section 3.1,
  including (5)-(6). The two `broadcastRate_lower_sandwich` and
  `zeroErrorBroadcastRate_lower_sandwich` declarations give the
  $d/m$ bound and the deficit identity. The corresponding
  `broadcastRate_nullity_lower_bound` and
  `zeroErrorBroadcastRate_nullity_lower_bound` give $d/(m-r)$,
  **not** the centered $2d$ bound of (3).
* `IndexCoding.TypeAchievability` reports `circuitD_sub_gamma_le`,
  `quantitative_sandwich`, `quantitative_sandwich_nullity` and
  `zeroError_quantitative_sandwich`. These use the last upper bound
  in (4), with one ordinal per incidence rather than balanced bins.
  `gamma_eq_circuitD_iff_almostEntropic`,
  `beta_eq_circuitK_iff_almostEntropic` and
  `zeroErrorBeta_eq_circuitK_iff_almostEntropic` give the exact
  equivalences of Theorem 3 for reduced single-unicast inputs.
* `NetworkCoding.IndexToDAG` records `rawDagOfIndex_spec`,
  `computable_rawDagOfIndex`, `symmetricNetCapacity_dagOfIndex`
  and `zeroErrorSymmetricNetCapacity_dagOfIndex` in namespace
  `NetworkCoding` for (7). The recorded axiom inspections for the
  preceding results report only `propext`, `Classical.choice` and
  `Quot.sound`.
* `IndexCoding.MatroidReduction` and `IndexCoding.MainTheorem` are
  the designated locations for raw input conversion and the
  computability argument of Section 4. An announced interface or
  module import is not a checked undecidability theorem. No completed
  build of that implication is assumed here.

In particular no Lean certification of (2a)-(2c), the strengthened
bound (3), the external recognition results, the one-sided
computability conclusions, or the gap and comparison results is assumed.

## Appendix C. What survives a finite-action gap

This appendix concerns a **restricted** family of entropy profiles.
The obstruction is that a matrix can preserve every required local
linear relation without permuting any common set of basis vectors.
We give the finite counterexample first, and then quantify what a
common signed basis would buy.

### C.1. The two models and the external input

In a tailored game [17, Definitions 6.22 and 7.1] each vertex has
its own bits, some designated readable. An edge uses the readable
answers at its endpoints to select a list of parity equations on all
their bits. A constant one is denoted by $J$; the equation with $J$
alone rejects. We discard edges of zero probability. In the associated
finite-action test, assign permutations of a common finite nonempty
set to the bits and $J$. A word is tested by whether it fixes a uniform
root. On a sampled edge require:

1. $J$ moves the root; its square and its commutators with all endpoint
   bits fix the root.
2. Each endpoint bit squares to the identity at the root, and the
   commutators within each endpoint fix the root.
3. For each readable bit $X$, either $X$ or $JX$ fixes the root,
   giving answer zero or one respectively.
4. Each selected parity word fixes the root, in a prescribed order
   within and between the endpoints, with the constant first.

The tests are at the **same** root. Loss is rejection probability.
The conjunction over all supported edges still uses one root; its
loss dominates the average loss. No relation is assumed globally of
arbitrary candidate permutations.

For comparison use an **exact matrix model** over a finite field of
odd characteristic. In dimension $n\ge1$ take $J=-I$ and involutions
commuting within vertices and across each edge. The readables are
diagonal signs in one common basis. Require the game predicate on
every nonzero simultaneous sign eigenspace of each edge, with minus
sign denoting one. Such decompositions exist because the involutions
commute there and have split, square-free minimal polynomials.

A perfect aligned, edge-commuting permutation strategy as in [17]
gives such matrices. The free central $J$ partitions its points into
pairs. On differences of paired basis vectors the operators are
signed permutations, with diagonal readable signs. The forbidden
joint sign projectors vanish: over the reals their normalized traces
are the probabilities of the forbidden outcomes. Their entries have
only powers of two in the denominators, so these identities survive
reduction to any odd characteristic.

**Exact input for the hardness statements below.** By [18, Theorem
1.1] a machine effectively gives a tailored game with such a perfect
permutation strategy if it halts, and synchronous quantum value at
most $1/2$ otherwise. By [17, Theorem 7.3 and proof of Corollary
7.5], finite-action loss $\epsilon$ gives a quantum strategy of loss
at most $C_*\Lambda^4 2^{6\Lambda}\epsilon$, where $\Lambda>0$ is
the maximum answer length and $C_*$ may be fixed as an integer upper
bound on the universal constant. Unused bits can pad a zero answer
length. Thus nonhalting gives a computable positive lower bound
$\eta=1/(2C_*\Lambda^4 2^{6\Lambda})$ on loss, also for the
conjunction. The arguments below do not need a uniform constant gap
in these tests.

### C.2. A finite test with a perfect integral model but positive loss

**Frames.** A label is a rank-one integral idempotent on $\mathbb Z^3$.
A frame is a triple of mutually annihilating labels with sum $I$.
Frame occurrences are indexed, but a repeated matrix always has the
same label. Begin with the coordinate frame $P_i=e_i e_i^\top$,
$1\le i\le3$. For each $i=2,3$ construct the path
$$
 P_1,\quad (e_1+e_i)e_1^\top,\quad (e_1+e_i)e_i^\top,\quad P_i .
$$
Each step uses the following block of eight frames. For a unimodular
basis $(u,v,w)$ with dual rows $(f,l,m)$ put $A_t=(u+tv)f$ for
$t=0,1,2$. For $t=0,1$ let $g=l-tf+tm$. For each of $s=u+tv,u+w$
put $R=I-sf-vg$ and take
$$
 (sf,vg,R),\qquad ((s+v)f,v(g-f),R). \tag{C1}
$$
These are frames since $f(s)=g(v)=1$, $f(v)=g(s)=0$ and the first
two summands have unchanged sum. With $k$ the remaining index, use
the successive bases $(e_1,e_i,e_k)$, $(e_1,e_i-e_1,e_k)$,
$(e_i,e_1,e_k)$. Transpose the entire middle block and traverse
the last step backwards. The indicated path steps are then the
$A_0,A_1$ pairs. There are $1+6\cdot8=49$ frames.

For vectors $x_p$ in a real Hilbert space and a target $b$ let
$e_F=\|\sum_{p\in F}x_p-b\|$. Subtract the frame sums in (C1) for
each $s$ and then subtract between the two choices of $s$. The
terms from $v$ cancel, giving $x_{A_{t+1}}-x_{A_t}$ equal to
$x_{(u+w+v)f}-x_{(u+w)f}$ up to the sum of the four errors.
Subtracting between $t=0,1$ gives
$$
\|2x_{A_1}-x_{A_0}-x_{A_2}\|\le E,\qquad
E=\sum_{F\text{ in the block}}e_F . \tag{C2}
$$
This holds also after transposition. In particular no Boolean
assignment sums to one on every frame: a Boolean midpoint forces
three equal values, hence the base frame would be constant.

For unit vectors and unit $b$, the sum of the squares of the two
distances from $x_{A_1}$ to the endpoints is at most $2E$ by taking
the inner product in (C2) with $2x_{A_1}$. Writing $e_0$ for the
base error and $S=\sum_F e_F$, the two paths and Cauchy-Schwarz give
$$
2\le\|3x_{P_1}-b\|\le e_0+\sqrt{12(S-e_0)},\qquad S\ge1/3 .
$$
Indeed for $e_0<2$, $S\ge e_0+(2-e_0)^2/12\ge1/3$.

**The game.** Use one readable vertex with three bits $Z_1,Z_2,Z_3$.
Every other bit is unreadable. Use global single-bit vertices $U_p$
for labels and $T_F$ for frames. For each slot $p=F_j$ introduce
fresh global single-bit vertices $B,C,D,E,F',G,H,P$. Write
$U=U_p,T=T_F$. The seven even-parity rows are
$$
TBC,\quad DUE,\quad TDF',\quad BUG,\quad F'GH,\quad CEHP,\quad PUZ_j .
\tag{C3}
$$
For each of the first six rows use a vertex with fresh copies of
its bits. Join it to each corresponding global vertex, checking
row parity and equality of the incident bit and copy. The last row
has copies of $P,U$ with consistency edges to their globals, and
an edge to the readable vertex checking $PUZ_j$ and **exactly one**
readable bit equal to one. Order row letters as printed, row before
global. Sample the $N=49\cdot3(5\cdot3+4+3)=3234$ edges uniformly.

The intended consequence is $UT=TZ_j$. Indeed the row substitutions
and commutations give
$$
P=CEH=CEF'G=TBDUTDBU=TUTBDDBU=TUTU,\qquad Z_j=PU . \tag{C4}
$$
Move the first $U$ left through $D,B$ and the second $T$ left
through $D,B$. Each of the first four rows supplies one commutation.

**Finite-action bound.** Use normalized Hamming distance, invariant
under left and right multiplication. Write $\ell_e$ for loss on an
edge. A copy and its global agree at every successful root by equality
and the square tests, so their distance is at most $\ell_e$. For one
of the first six rows let $L,m$ be the sum and minimum of incident
losses. Substituting the preceding global letters for the last costs
at most $L+2m$: change the copies, use row parity and the final square.
Commuting the first two globals costs at most $2L+m$ by changing
copies both ways and using their commutator. Together these cost at
most $4L$, since $3m\le L$. The last row costs at most
$\ell_P+\ell_U+2\ell_Z$ for $Z_j=PU$, with subscripts denoting edges.
In $TZ_j$ expanded by (C4), the four square cancellations of
$D,B,T,U$ can be charged to distinct global incidences of the first
two rows. Hence
$$
d_{\rm Ham}(UT,TZ_j)+\ell_Z
 \le5\sum_{e\text{ in this slot}}\ell_e . \tag{C5}
$$
Color $p$ by whether $U_p$ moves a uniform root $r$. For frame $F$
apply the readable checks at $y=T_F^{-1}r$, also uniform. On success
exactly one $Z_j$ moves $y$. If all three intertwinings hold there,
exactly one $U_{F_j}$ moves $r$. No coloring works on all frames.
A union bound in (C5) gives mean loss at least $1/(5N)=1/16170$.

**Synchronous quantum bound.** In the normalized-trace model of
[17, Definitions 6.3-6.5] use the Hilbert-Schmidt norm normalized by
the square root of dimension. Vertex observables are commuting unitary
involutions within each vertex. For signs at opposite endpoints the
squared distance is four times their disagreement probability, by
expanding the trace; this applies also to parity signs. Now let $L,m$
refer to sums and minima of $\sqrt{\ell_e}$ for game loss. Replacing
the final bit costs at most $2L+2m$ and commuting two bits costs
at most $4L$ using the commuting row copies. The last row costs
at most $2L$, and $\|\sum_j Z_j-I\|_2\le4\sqrt{\ell_Z}$ by its
exact-one check. Squares are exact. By (C4), conjugating all three
slots by the same $T_F$ gives
$$
\left\|\sum_{p\in F}U_p-I\right\|_2
\le7\sum_{e\text{ in }F}\sqrt{\ell_e}.
$$
The unit-vector bound above gives $1/3\le7N\sqrt{\bar\ell}$ for the
mean loss, hence $\bar\ell\ge1/67914^2$. No commutation between
different vertices was used for this bound.

**Integral solution.** On $\mathbb Z^3\otimes\mathbb Z^3\otimes
\mathbb Z^2$ use $I-2p$ on the first factor for $U_p$ and $I-2P_j$
on the second for $Z_j$. For a frame the three images split
$\mathbb Z^3$ into free rank-one summands. Let $S_F$ have their
generators as columns. On the first two factors put
$$
T_F(a\otimes b)=S_F b\otimes S_F^{-1}a .
$$
This involution interchanges $U$ and $Z_j$ by conjugation. Put
$P=UZ_j$, commuting with both $T,U$. Let $B$ flip the two slices
of the last factor and $D=\mathrm{diag}(I,P)$ on those slices.
Then $BD=PDB$, $TU=PUT$, and $B,D$ commute with $T,U$. Use
$C=TB,E=DU,F'=TD,G=BU,H=F'G$. The two factors of $P$ cancel on
commuting $C,E$ or $F',G$. Since $CEH=P$, the four entries of
the sixth row also commute. Use identical copies. This proves all
parities and commutations, including those with all readables at the
last edge. In the first-factor basis $S_F$ the operators for that
frame are even signed permutations. These local bases need not agree.

Over any finite odd field, for invertible labels $M_s$ of dimension
$n$ use four independent uniform vectors $V_i$ and the slot variables
$V_i-M_sV_j$, normalizing by $H(V_i)$. Include $M_e=I,M_J=-I$,
inverse labels and the desired products. This is a fractional geometry
as in Section 7.2: the endpoints and edge determine one another in
pairs and multiplication gives the triangle identities. On one slot
$$
h(s_{ij},t_{ij})=1+\mathrm{rank}(M_s-M_t)/n .
$$
Thus $h(e_{ij},J_{ij})=2$. The integral example has $n=18$ and
distance zero to $K$ despite the finite-action gap. Even splitting
the observations into scalar rows gives a representable matroid:
each slot row is in a circuit with joint rows, and the identity slots
cover all joint rows. Its circuit instances attain their thresholds.
This does **not** give a simple rank-four matroid with these labels.

### C.3. A guarded choice and a common-basis condition

**Why the counterexample is not confined to easy inputs.** Take
disjoint copies of a game from C.1 and the game in C.2, sharing $J$.
Give every vertex an extra readable selector $s_x$ and join it to a
new center with readable bit $s$, requiring equality. On old edges
reject mismatched selectors; otherwise run the old parity checks only
in the selected game. Use zero for the first game and one for the
second. Conjoin supported tests. On a halting input take all selectors
trivial and the original perfect strategy, making the inactive bits
trivial. On **every** input the matrix model can instead set the
selectors to $-I$ and use the dimension-18 solution.

If the conjunction loses $\epsilon$, partition roots by whether $s$
moves them. At good roots $s_x$ acts as $s$ by readability and the
center test. For an old bit $a$ at $x$,
$$
d_{\rm Ham}(as,sa)\le2d_{\rm Ham}(s_x,s)+d_{\rm Ham}(as_x,s_xa)
\le3\epsilon .
$$
The same bound holds for $J$ by its commutator test. Thus a generator
crosses the partition on at most a $3\epsilon$ fraction of roots.
On a class of size at least half, restrict the selected permutations
by keeping every internal arrow and completing the partial bijections.
For a generator and its inverse the changed fraction in this class
is at most $6\epsilon$. Follow the repaired path up to its first
change: every prefix preserves uniformity, so a word of length $l$
changes on at most a $6l\epsilon$ fraction. For $W$ the sum of lengths
of all old queries, including every controlled choice, the selected
conjunction now loses at most $(2+6W)\epsilon$. On nonhalting inputs
this proves
$$
\epsilon\ge\frac{\min(\eta,1/16170)}{2+6W}.
$$
It is this **modified** hard family, not necessarily the unmodified
outputs of [18], that always has the exact matrix solution.

**A sufficient depth test.** For an exact matrix model over a finite
odd field let $\mathcal R_h$ consist of $g^{-1}Xg$ for readable $X$
and words of length at most $h$ in the game generators. In dimension
$n$, pairwise commutation in $\mathcal R_{n-1}$ suffices for perfect
finite-action success. The increasing unital algebras generated by
$\mathcal R_h$ have dimension at most $n$ through that depth by
simultaneous diagonalization. A scalar initial algebra is stable;
otherwise it starts in dimension at least two, so consecutive algebras
must coincide. This implies invariance under conjugation by every
generator. All conjugates therefore commute. The finite orbit of a
nonzero common eigenvector, including its negative, consists of
eigenvectors of all readables. Here $J=-I$ acts freely. Decomposing
an orbit vector in the joint sign spaces of an edge preserves its
readable bits on every nonzero component. Thus each selected word
fixes the vector, proving all four checks.

Aligned signed models have every such conjugate diagonal. Consequently
existence of an exact model satisfying this dimension-dependent test
in some dimension over a fixed finite odd field is c.e.-complete:
enumerate matrices for membership and use C.1 for hardness. This is
not a bound on the dimension of a witness.

**Why bounded depth does not suffice.** For $h\ge1$ take (C3) with
$V$ in place of $Z_j$, all seven rows ordinary unreadable parity
rows with consistency edges. Call this 22-edge test a link $(T,U,V)$.
As in (C5) it bounds $d_{\rm Ham}(UT,TV)$ by five times its summed
loss. Commuting involutions $U,V$ interchanged by $T$ admit the
solution of C.2 with $P=UV$ and the same last two-state factor.

Use a readable vertex with copies of global bits
$Q_0,\ldots,Q_h,Z^0_1,Z^0_2,Z^0_3$. On each equality edge require
exactly one $Q$ bit and as many $Z^0$ bits as the $Q_0$ bit.
For each $1\le i\le h$ add links $(S_i,Q_i,Q_{i-1})$ and
$(S_i,Z^i_j,Z^{i-1}_j)$ for $j=1,2,3$. Add the 49 frames with
links $(T_F,U_{F_j},Z^h_j)$ and, per frame, a two-copy row for
$T_F,Q_h$ with two consistency edges and no parity. All globals are
unreadable. The edge count is
$N_h=h+4+88h+3234+98=3336+89h$.

Take $h+1$ blocks of the dimension-18 model. Let $Q_i$ negate block
$i$ alone, $Z^i_j$ be the old readable sign on that block alone and
$S_i$ swap blocks $i-1,i$. Use the old $T_F,U_p$ on the final block
and identity elsewhere. Each link uses the common last factor as in
C.2. Every generator of a swap link transports block and data signs
by the adjacent swap or not at all; its other permutation can only
flip the last factor. Terminal generators preserve block signs and
all earlier data signs. Thus through depth $h$ every conjugate is
diagonal. At depth $h+1$ the swaps followed by frame conjugation
produce the $U_p$. The reflections for $P_1$ and
$(e_1+e_2)e_1^\top$ do not commute in any odd characteristic.

For soundness let $a,b,c,d'$ be summed edge losses on readable
edges, swap links, two-copy rows and frame links, respectively.
Let $p_i$ be the probability that $Q_i$ moves a root. Then
$\sum p_i\ge1-a$. Each link transports the movement bit along its
$T$ except on the bounded error set. Following the same path of
uniform roots for all four bits gives
$$
p_h\ge (1-a)/(h+1)-5b,\qquad
\Pr\left[\sum_j\mathbf1_{\{Z^h_jr\ne r\}}\ne
               \mathbf1_{\{Q_hr\ne r\}}\right]\le a+5b .
$$
The two-copy rows charge at most $3c$ for commuting $Q_h$ past
the frame operators (change copies twice and use the commutator).
If $Q_h$ moves $r$, apply the coloring argument at $T_F^{-1}r$ for
each frame. It forces $p_h\le49(a+5b)+3c+5d'$. Combining gives
$1/(h+1)\le250(a+b+c+d')$. Thus mean loss under uniform edges is
at least $1/[250(h+1)N_h]$ although depth $h$ passes in dimension
$18(h+1)$. The sufficient depth is of the right order in the worst
case; nothing here asserts stability for approximate equations.

### C.4. A quantitative transfer restricted to signed permutations

Fix a finite odd field and a conjoined test. List the required
fixation words $(w,z)$ of checks 1, 2 and 4, with $z$ a readable
assignment for a controlled word and empty otherwise. Include $J^2$.
Let $M_a$ be arbitrary invertible $n$-square matrices with $M_J=-I$
and diagonal readable signs, $M(w)$ their word product, and $D_z$
the coordinate projection for pattern $z$ ($D_\emptyset=I$).
Suppose in this same basis that each generator is within normalized
rank $\alpha$ of a signed permutation, keeping $J$ and readables
unchanged. There is then a finite action of loss at most
$$
2\sum_{(w,z)}
\left(\frac{\mathrm{rank}((M(w)-I)D_z)}n+|w|\alpha\right).
\tag{C6}
$$
Indeed use the signed permutations on the $2n$ signed basis vectors.
Check 3 and nonfixation of $J$ hold automatically. Substituting into
a word costs at most $|w|\alpha$ by bi-invariance of rank distance,
also under inversion. For a signed permutation $A$ the number of
moved selected columns is between the rank of $(A-I)D_z$ and twice
that rank. A proper selection on a cycle of length $l\ge2$ gives
independent differences; a full selection has rank at least $l-1$.
A negative fixed sign contributes one in odd characteristic. Positive
transpositions attain the factor two. A union bound proves (C6).

The common basis is substantive. In C.2 take $p=P_1$ and
$q=(e_1+e_2)(e_1^\top+e_3^\top)$ from the transposed middle block.
Then $pq-qp=e_1e_3^\top-e_2e_1^\top$ has rank two. In any basis
keeping the readables diagonal, if all $T_F$ were within $\alpha$
of signed permutations, every $U_p=T_F Z_j T_F^{-1}$ would be
within $2\alpha$ of a diagonal sign. Comparing the products in both
orders gives $2/3\le8\alpha$ by the normalized rank of
$U_pU_q-U_qU_p$. Thus $\alpha\ge1/12$, also after direct repetitions.

**Encoding the residuals by linear forms.** Use the four-joint
profiles of C.2 with formal labels, exact inverse matrices and
additional labels for word prefixes and $JX$ for readable $X$.
Stored product matrices need not equal the intended products.
For each multiplication $ab=c$ use residual
$$
h(a_{12},b_{23},c_{13})-2
=\mathrm{rank}(M_c-M_aM_b)/n .
$$
This follows by eliminating the middle joint. On one slot let $S_z$
contain the identity and the labels $X$ or $JX$ for each specified
readable, according as $z(X)=0$ or $1$. Use the additional residual
$$
h(S_z\cup\{w\})-h(S_z)=\dim (M_w-I)(\ker B)/n ,
$$
where $M_w$ is the **stored** word matrix and $B$ stacks $M_s-I$
for $s\in S_z$. Subtracting the identity slot from every other one
proves the formula.

Let $\tau$ be the maximum residual,
$C=\sum_{(w,z)}(1+|w|+|\mathrm{dom}z|)$ and $W=\sum_{(w,z)}|w|$.
Intersecting $\mathrm{im}D_z$ with $\ker B$ costs at most
$|\mathrm{dom}z|\tau n$ dimensions, since each intended sign
product is identity there. Also $M_w$ is within normalized rank
$|w|\tau$ of $M(w)$ by telescoping. Thus if every finite action has
loss at least $\eta$, (C6) gives
$$
\eta\le2C\tau+2W\alpha . \tag{C7}
$$
Such profiles are at sup distance at least
$(\eta-2W\alpha)_+/(4C)$ from any profile satisfying all the target
equalities, since each residual changes by at most twice the distance.
The bound persists under limits.

**Restricted numerical conclusion.** Require signed permutations
for the generators, in the basis of the diagonal readables. The
infimum of $\tau$ over all dimensions is not uniformly computable:
on the halting inputs of C.1 it is zero with actual products, whereas
on nonhalting inputs (C7) gives $\tau\ge\eta/(2C)$. One can even sum
the residuals, homogenizing each constant $2$ as $2h(e_{12})$. For
this sum $R(h)$ the single rational form
$$
(2C/\eta)R(h)-h(e_{12})/2
$$
has minimum $-1/2$ on halting inputs and is at least $1/2$ on
nonhalting inputs, on the normalized signed profiles. Consequently
validity on their closed conic hull is not c.e., since it would
semidecide nonhalting. The coefficients depend on the input: this
is not a fixed distance after normalizing the form. On the guarded
nonhalting examples in C.3 arbitrary linear matrices instead attain
$R=0$. Thus the restricted result is neither an IIP result on the
full entropy cone nor a numerical hardness result for index coding.

## References

1. G. Yashfe, [*On the recognition problem for limits of entropy functions*](https://arxiv.org/html/2509.06302v1#S7), arXiv:2509.06302v1, Theorem 1, Definition 21, Construction 24, Lemma 40 and Section 7.
2. L. Kühne and G. Yashfe, [*On entropic and almost multilinear representability of matroids*](https://arxiv.org/html/2206.03465v3#S9.SS3), arXiv:2206.03465v3, Problem 1.1, Theorems 2.11, 7.3, 9.11 and 9.16, Definition 9.15.
3. A. Kupavskii and N. Terekhov, [*Almost entropic matroids and $(k,L)$-systems*](https://arxiv.org/html/2610.27892v1#S10), arXiv:2610.27892v1, Sections 3 and 10.
4. S. Y. El Rouayheb, A. Sprintson, and C. N. Georghiades, [*On the Index Coding Problem and its Relation to Network Coding and Matroid Theory*](https://arxiv.org/abs/0810.0068), arXiv:0810.0068.
5. M. Effros, S. El Rouayheb, and M. Langberg, [*An Equivalence between Network Coding and Index Coding*](https://arxiv.org/abs/1211.6660), arXiv:1211.6660.
6. H. Maleki, V. R. Cadambe, and S. A. Jafar, [*Index Coding - An Interference Alignment Perspective*](https://arxiv.org/abs/1205.1483), arXiv:1205.1483.
7. F. Arbabjolfaei and Y.-H. Kim, [*Three Stories on a Two-sided Coin: Index Coding, Locally Recoverable Distributed Storage, and Guessing Games on Graphs*](https://arxiv.org/abs/1511.01050), arXiv:1511.01050.
8. F. Arbabjolfaei and Y.-H. Kim, [*Generalized Lexicographic Products and the Index Coding Capacity*](https://arxiv.org/html/1608.03689v2#S3.SS4), arXiv:1608.03689v2, Section III.
9. A. Sharififar, P. Sadeghi, and N. Aboutorab, [*Broadcast Rate Requires Nonlinear Coding in a Unicast Index Coding Instance of Size 36*](https://arxiv.org/abs/2102.01526), arXiv:2102.01526v2.
10. C. T. Li, [*Undecidability of Network Coding, Conditional Information Inequalities, and Conditional Independence Implication*](https://arxiv.org/abs/2205.11461), arXiv:2205.11461v3, Theorem 22.
11. R. Dougherty, C. Freiling, and K. Zeger, [*Non-Shannon Information Inequalities in Four Random Variables*](https://arxiv.org/html/1104.3602v1#Thmtheorem1), arXiv:1104.3602v1, Theorem 1.
12. K. Shanmugam, A. G. Dimakis, and M. Langberg, [*Local Graph Coloring and Index Coding*](https://arxiv.org/abs/1301.5359v2), arXiv:1301.5359v2.
13. F. Arbabjolfaei, B. Bandemer, Y.-H. Kim, E. Sasoglu, and L. Wang, [*On the Capacity Region for Index Coding*](https://arxiv.org/html/1302.1601v2#S5), arXiv:1302.1601v2, Theorem 2.
14. M. Abo Khamis, P. G. Kolaitis, H. Q. Ngo, and D. Suciu, [*Decision Problems in Information Theory*](https://arxiv.org/html/2004.08783v2#S4.SS3), arXiv:2004.08783v2, Sections 3 and 4.3.
15. T. Kaced, [*Equivalence of Two Proof Techniques for Non-Shannon-type Inequalities*](https://arxiv.org/html/1302.2994v1#Thmlemma2), arXiv:1302.2994v1, Lemma 2.
16. K. Mallahi-Karai and M. Mohammadi Yekta, [*Optimal Linear Sofic Approximations of Countable Groups*](https://arxiv.org/html/2112.10111v3#Thmthm1), arXiv:2112.10111v3, Definition 1.1 and Theorem A.
17. L. Bowen, M. Chapman, A. Lubotzky, and T. Vidick, [*The Aldous-Lyons Conjecture I: Subgroup Tests*](https://arxiv.org/html/2408.00110v1#S7), arXiv:2408.00110v1, Sections 6-7, especially Definition 7.1, Theorem 7.3 and the proof of Corollary 7.5.
18. L. Bowen, M. Chapman, and T. Vidick, [*The Aldous-Lyons Conjecture II: Undecidability*](https://arxiv.org/html/2501.00173v1#S1.Thmtheorem1), arXiv:2501.00173v1, Theorems 1.1 and 2.31.
