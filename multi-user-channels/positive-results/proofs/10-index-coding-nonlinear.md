# Noiseless index coding: nonlinear savings, exact optima and receiver splitting

**What can we achieve?** On a directed graph with **nine receivers**,
nonlinear coding saves more than $1/14$ broadcast bit per bit of one
message compared with the vector-linear infimum over **any** finite
field. The same guarantee holds on a 208-vertex circuit construction
and its 48-vertex reduction. On a different graph the two minimum
costs are **exactly 184 and 185**. Both costs there are attained by
finite zero-error codes. A single integer matrix gives the optimal
linear construction at width **three** over every finite field,
including the binary field.

**What is impossible?** On the 208-vertex graph, even arbitrary codes
at the acyclic and polymatroid lower bound of 12 have joint success
at most $2^{-t/6}$ for $t$-bit messages. Linear encoders cannot
approach the nonlinear cost even with nonlinear decoders.

**What does this not settle?** These are explicit separations, not
hardness instances. They give neither an estimator for arbitrary graphs
nor a gap in an exact-threshold decision problem. The unrestricted
optima of the initiating examples are **bounded, not evaluated**.

Let $`\ell=\log_2 3`$. Smaller broadcast cost is better. Both linear
columns hold separately for every prescribed finite field $F$, hence
also for the infimum over fields.

| Directed single-unicast graph | Vertices | Unrestricted $`\beta`$ | Vector-linear $`\beta_F`$ | Scalar linear $`S_F`$ |
|---|---:|---:|---:|---:|
| Full main-and-share graph $`V_{208}`$ | 208 | $`[73/6,\,11+2/\ell]`$ | $37/3$ | $13$ |
| Closure-preserving graph $`V_{48}`$ | 48 | Same optimum as $`V_{208}`$ | $37/3$ | $13$ |
| Nine-request graph $`V_9`$ after splitting | 9 | $`[25/6,\,3+2/\ell]`$ | $13/3$ | $5$ |
| $`(15V_{208})\vee I_{184}`$ | 3,304 | $184$ | $185$ | $195$ |
| $`(15V_{48})\vee I_{184}`$ | 904 | $184$ | $185$ | $195$ |
| $`(15V_9)\vee I_{64}`$ | 199 | $64$ | $65$ | $75$ |
| $`((15V_9)\vee I_{64})\sqcup I_{120}`$ | 319 | $184$ | $185$ | $195$ |

Here $`\sqcup`$ is disjoint union, $rV$ denotes disjoint copies, $`I_k`$
has $k$ vertices and no arcs, and a join $`\vee`$ gives each receiver
the entire opposite input.
In particular $`I_{184}`$ is edgeless **within** its part; its vertices
are not isolated in the join.

There is also a different nine-vertex graph $`P_9`$ (Section 6) where vector
coding **suffices**: $`\beta=\beta_F=6`$ but a scalar linear encoder
needs seven symbols. The distinction between these two examples is
why a scalar lower bound is not enough to prove a nonlinear saving.

## 1. Operational conventions and a coding tool

There is one noiseless sender. Every message is an independent uniform
$t$-bit word. A request $i:N$ asks for message $i$ knowing exactly
the messages in $N$, with $`i\notin N`$; arcs point to known messages.
In groupcast each of $`m\ge1`$ messages has $`d_i\ge1`$ requests, indexed by
$j$, with known sets $`N_{ij}`$; $`s=\sum_i d_i`$. In single unicast
each $`d_i=1`$. Cost is broadcast bits divided by $t$, **not** by $mt$;
the symmetric rate per broadcast bit is its reciprocal. We take the
asymptotic infimum. All logarithms are binary.

For an instance $G$ let $`\alpha_q(G)`$ be the largest cardinality of
a *storage set* of tuples of $q$-letter symbols: on that subset,
agreement on $`N_{ij}`$ forces agreement at $i$. Storage coordinates
need not be independent. Put

```math
\gamma(G)=\lim_{t\to\infty}\frac{\log\alpha_{2^t}(G)}{t}.
```

The limit equals the supremum by products and padding. The successful
inputs in each fiber of any $b$-bit broadcast form storage, so joint
success is at most $`2^{b-mt}\alpha_{2^t}`$. Randomness can first be
fixed by averaging. Conversely, for storage of size $M$, choose
$`\lceil(1+mt)2^{mt}/M\rceil`$ independent uniform XOR translates.
The expected number of uncovered inputs is at most
$`2^{mt}\exp(-1-mt)<1`$. Send the index of a containing translate.
Each receiver subtracts the corresponding shifts from its known
letters, applies storage recovery and restores the demanded shift.
Consequently

```math
\beta_0(G)=\beta_{\rm van}(G)=\beta(G)=m-\gamma(G).
```

In particular the optimal zero-error cost converges along **all**
widths, and joint success at length $b$ is at most $`2^{b-t\beta(G)}`$
even at finite width. Vanishing average error here is for independent
uniform inputs; with finitely many receivers individual and joint
vanishing error are equivalent.

More precisely, write $`P_G(t,b)`$ for optimal joint success and put
$`z=2^{b-mt}\alpha_{2^t}(G)`$. Sending a containing index when possible
among just $2^b$ random translates gives

```math
\tfrac12\min(1,z)\le 1-e^{-z}\le P_G(t,b)\le\min(1,z).
```

Indeed the expected uncovered fraction is at most $e^{-z}$, and
$`1-e^{-z}\ge z/(1+z)`$. Thus when $`b/t\to c`$, the success exponent
$`-t^{-1}\log P_G(t,b)`$ tends to $`\max(0,\beta(G)-c)`$. Exponent
zero alone does not imply a perfect code at that budget.

For $`\beta_F`$ use $t$ symbols per message and a linear encoder of
length $b$ over the **same field throughout**; block lengths are
unbounded. Even with arbitrary decoders, a nonzero ambiguity in a
linear observation gives success at most $`1/|F|`$ at that receiver,
by uniformity on affine fibers. Thus the kernel of a successful
zero-error encoder is linear storage; conversely a syndrome modulo
linear storage suffices. This gives $`\beta_F=m-\gamma_F`$ with
dimension in place of log-cardinality. Repetition and separate
rounding of input and output bit lengths simulate any fixed finite
alphabet asymptotically. Write $`\beta_{\rm lin}=\inf_F\beta_F`$,
and $`S=\min_F S_F`$ for the **scalar** linear minimum ($t=1$).

The error equivalence, guessing games and storage interpretation are
classical; see
[*Network Coding: Is zero error always possible?*](https://arxiv.org/abs/1102.3162v2),
[*Information flows, graphs and their guessing numbers*](https://doi.org/10.37236/962),
[*Graph Entropy, Network Coding and Guessing games*](https://arxiv.org/abs/0711.4175),
[*Graph-theoretical Constructions for Graph Entropy and Network Coding Based Communications*](https://arxiv.org/abs/1010.2619v2),
[*Bounding Multiple Unicasts through Index Coding and Locally Repairable Codes*](https://arxiv.org/abs/1402.3895),
[*Storage capacity of repairable networks*](https://doi.org/10.1109/TIT.2015.2472521)
and [*Three Stories on a Two-sided Coin: Index Coding, Locally Recoverable Distributed Storage, and Guessing Games on Graphs*](https://arxiv.org/abs/1511.01050).

## 2. Three exact groupcast-to-unicast transformations

The following laws concern **equal-width costs**, not a claim that
optimal finite nonlinear colorings transfer in both directions.
All new positions are independent messages in the broadcast problem.

* **Mains and shares $`U(G)`$:** use a main $`Z_i`$ knowing its bundle
  $`T_i=(T_{ij})_j`$. Share $`T_{ij}`$ knows the rest of $`T_i`$ and the
  mains $`Z_{N_{ij}}`$.
* **Clones only $`C(G)`$:** clone $`X_{ij}`$ knows its siblings in $`X_i`$
  and **all clones** of each message in $`N_{ij}`$. There are no mains.
* **Auxiliaries $`D_k(G)`$, integer $`k\ge2`$:** start from $`C(G)`$ and
  add a bundle $`Y_i`$ of $k-1$ auxiliaries per original index. Every clone also
  knows all auxiliaries. Each auxiliary at $i$ knows all clones and
  auxiliaries **outside** $i$ and nothing at $i$.

For every
$`B\in\{\beta,\beta_F,\beta_{\rm lin},S,\operatorname{MAIS},\beta_{\rm PM}\}`$
the laws are

| Graph | Order | Cost $B$ |
|---|---:|---:|
| $`U(G)`$ | $m+s$ | $`m+B(G)`$ |
| $`C(G)`$ | $s$ | $`B(G)`$ |
| $`D_k(G)`$ | $`s+(k-1)m`$ | $`\max\{k,B(G)\}`$ |

Here $`\operatorname{MAIS}`$ is the largest size of an acyclic induced
set, choosing one request per selected message in groupcast.
Equivalently, its complement has minimum size among sets that recover
everything by successively applying requests (peel sinks).
The polymatroid bound $`\beta_{\rm PM}`$ is $`m-\max h([m])`$ over
nondecreasing submodular $h$ with $`h(\varnothing)=0`$, singleton
caps one and $`h(i\mid N_{ij})=0`$, where $`h(i\mid T)=h(T+i)-h(T)`$.
Spanning and normalized storage entropies give
$`\operatorname{MAIS}\le\beta_{\rm PM}\le\beta`$.

### Finite storage estimates and the unrestricted identities

For every alphabet size $`q\ge2`$ the following estimates suffice:

```math
\begin{aligned}
\alpha_q(G)&\le q^{m-s}\alpha_q(U(G))
                    \le \left(\prod_i d_i\right)\alpha_q(G),\\
\alpha_q(G)&\le q^{m-s}\alpha_q(C(G))
                    \le \left(\prod_i(1+d_i)\right)\alpha_q(G).
\end{aligned}
```

The **first lower inequality is equality at $q=2$**, i.e. one bit,
not a statement for all binary block lengths. For both lower bounds
prescribe the cyclic sum of each bundle to be the stored letter of
$G$, leaving $s-m$ free letters. In $U$ also retain the stored
letters as mains. Each missing share is recovered by subtraction.
Operationally, for $C$ broadcast the old code on the bundle sums;
for $U$ broadcast it on the mains plus the $m$ checksums
$`Z_i-\sum_j T_{ij}`$. These are actual codes on independent inputs.

For the $U$ converse fix storage $`\mathcal S`$. For each realized main
tuple $z$, let $`w_i(z)`$ count its possible bundles at $i$. The fiber
size is **at most** $`\prod_i w_i(z)`$, with no product assumption.
Put $`M_i=q^{d_i-1}`$. For each request and fixed side-main context,
let $`n_j(b)`$ count distinct sibling strings with main value $b$.
The context and siblings recover the omitted share and then the main,
so $`\sum_b n_j(b)\le M_i`$. Deleting that share is injective over a
fixed $z$, so $`n_j(z_i)\ge w_i(z)`$ in every corresponding context.

At each $i$ order the tokens $`(b,r)`$, $`1\le r\le M_i`$, uniformly at
random, independently across $i$ but with **one order for all its
requests**. Each request predicts the first eligible token's letter,
where $`r\le n_j(b)`$. At $z$ the union of the eligible sets has size
at most $`d_i M_i`$ and at least $`w_i(z)`$ correct tokens belong to
every set. Thus all those predictions are correct with probability
at least $`w_i(z)/(d_iM_i)`$. Multiply over $i$ and sum over $z$.
For fixed orders the winning mains form groupcast storage, proving
the upper bound. At $q=2$ instead label the possible bundles over
each $z$ injectively by the first $`w_i(z)`$ slots of $`[M_i]`$ for
letter zero and the last $`w_i(z)`$ for letter one. Mains conflicting
at any request have disjoint slots there. At a fixed vector of slots
projection onto mains is injective and gives groupcast storage.
There are just $2^{s-m}$ such vectors.

For $C$, fixing the neighbor bundles of request $ij$ leaves a list
of at most $`q^{d_i-1}`$ possible **whole** bundles $`X_i`$: its other
entries determine entry $j$. Independently at each $i$ sample $q$
ordered bundles with replacement from the $`M=q^{d_i}`$ possibilities.
For a fixed storage tuple the union of its lists at $i$ has size
$`1\le h\le d_i q^{d_i-1}`$. The probability the first sample hitting
the union is the true bundle is

```math
\frac{1-(1-h/M)^q}{h}\ \ge\ \frac{q}{M+qh}
\ge\ \frac{1}{(1+d_i)q^{d_i-1}}.
```

The first inequality uses $`(1-x)^q\le e^{-qx}\le(1+qx)^{-1}`$.
On simultaneous success, encode the tuple by the $m$ first-hit
indices. This is injective since indices specify bundles. A receiver
reconstructs known bundles from the indices and uses **its own**
list: its first hit is exactly the common index. Taking expectations
proves the second upper bound.

Passing to storage exponents gives $`\gamma(U)=\gamma(C)=s-m+\gamma(G)`$.
Subtract from the respective numbers of messages. In particular the
$m$-unit offset is a property of the first graph, **not** a price
that must be paid to eliminate repeated demands.
The same-width estimates also give

```math
P_G(t,b)\le P_U(t,b+mt)\le 2\Big(\prod_i d_i\Big)P_G(t,b),\qquad
P_G(t,b)\le P_C(t,b)\le 2\Big(\prod_i(1+d_i)\Big)P_G(t,b).
```

For the lower bounds use the code lifts (sums of independent uniform
bundles are independent uniform letters); for the upper bounds use
the finite success inequalities of Section 1.

### Linear and polymatroid converses

Here is a common argument for both graphs. Let $h$ be a feasible
storage polymatroid on a replacement, including as a special case
the projection dimensions of linear storage divided by width $t$.
Write $f$ for its restriction to mains in $U$, or its profile on
unions of whole bundles in $C$. There exist nonnegative $`u_i`$ with

```math
f(i\mid N_{ij})\le u_i,\qquad f(i)-u_i\le1,\qquad
 f([m])-\sum_i u_i\ge h(\text{all positions})-(s-m).
```

For $C$ take $`u_i=d_i-1`$ by recovery from siblings. For $U$ take
$`u_i=d_i-1-h(T_i\mid Z)`$, where $Z$ contains all mains. With
$`W=T_i\setminus\{T_{ij}\}`$, the context $`Z_{N_{ij}}`$ and $W$
determine $`Z_i`$. Therefore

```math
f(i\mid N_{ij})\le h(W)-h(W\mid Z)
                \le d_i-1-h(T_i\mid Z).
```

Indeed the conditional mutual information with $W$ given the context
equals the left side, and $W,Z$ recover the omitted share. Conditional
subadditivity gives the last total-rank inequality.

For linear storage, $`tu_i`$ are integers. At position $i$ the
ambient dimension $`n_i`$ is $t$ for $U$ and $`d_i t`$ for $C$.
The possible values of the projected entry when the side entries
of request $ij$ vanish form a subspace $`A_{ij}`$ of dimension
$`t f(i\mid N_{ij})\le tu_i`$, by rank-nullity.
Over a field of order at least $`\max_i d_i`$, choose a subspace
$`K_i`$ of dimension $`\max(0,n_i-tu_i)`$ disjoint from every $`A_{ij}`$
except at zero. Indeed, while growing $`K_i`$ by one dimension,
avoid the union of the $`d_i`$ proper subspaces $`A_{ij}+K_i`$.
At most $Q$ proper subspaces cannot cover a vector space over a
field of order $Q$: each has at most a $1/Q$ fraction of the
vectors, and they all contain zero.

Requiring every projected entry to lie in $`K_i`$ loses at most
$`t\sum_i u_i`$ dimensions. The survivors give storage for $G$:
two rows agreeing on the prescribed side entries have demanded
difference in $`K_i\cap A_{ij}=\{0\}`$. Each $`K_i`$ fits in $t$ symbols.
The total-rank inequality now bounds the replacement's storage
dimension by that of $G$ plus $`(s-m)t`$. The sum lifts attain this
offset. Over smaller fields extend scalars first, then restrict
scalars to the base field, multiplying length and width equally.
For $S$ keep the extension at width one, since the field is free.

For general polymatroids put

```math
r(S)=\min_{L\supseteq S}\left(f(L)-\sum_{i\in L}u_i\right).
```

This is nondecreasing, and submodular by union and intersection of
minimizers. Adding $i$ to a minimizer costs at most one, and costs
at most zero if it already contains $`N_{ij}`$ but not $i$, by
diminishing returns. Thus $`r-r(\varnothing)`$ is feasible on $G$,
with total at least $`f([m])-\sum_i u_i`$, since $`r(\varnothing)\le0`$.
Conversely lift any feasible storage rank $`h_0`$ on $G$ by assigning
to a set $S$ the value

```math
\sum_i\min\{|S\cap T_i|,d_i-1\}
 +h_0(\{i: T_i\subseteq S\ \text{or}\ Z_i\in S\}),
```

using $`T_i=X_i`$ and ignoring the main condition for $C$. A nonfinal
share adds one; a final share or main adds the corresponding
decreasing rank increment, or zero if already represented.
This proves the polymatroid axioms, and the last increment is zero
at each required recovery. For $`\operatorname{MAIS}`$ at most one
share per bundle can be selected. In $C$ such choices are precisely
the groupcast choices. In $U$ a cycle among indices having both a
main and a selected share would lift to an alternating cycle. This
gives the upper bound $`m+\operatorname{MAIS}(G)`$, attained by taking
all mains and the shares for an acyclic selection.

### The auxiliary version

Restrict to the induced clone graph, or to one clone with its $k-1$
auxiliaries (acyclic), for the two lower bounds. An acyclic set
meeting an auxiliary cannot meet another index, by bidirected arcs.
For an unrestricted groupcast zero-error code on the sums, pad its
output to $`b'=\max(b,kt)+\lceil\sqrt t\rceil`$. XOR it with one mask
per $i$, indexed by $`Y_i`$, using independent uniform table entries.
Clones remove all masks. The auxiliaries at $i$ remove other masks
and can list at most $2^t$ old broadcasts by varying the unknown
sum. Each wrong $`Y_i`$ passes this list test with probability at
most $2^{t-b'}$. The joint error averaged over tables is at most
$m2^{kt-b'}$. Fix good tables and apply the error equivalence.
For linear codes each message contribution has rank $t$ by recovery
with everything else known. Inject the $`(k-1)t`$ auxiliary symbols
at $i$ into a complement of that contribution in length $`\max(b,kt)`$.
This also works at width one.

For the polymatroid upper bound use the equivalent broadcast profile
$`g(S)=|S|+h_0([m]\setminus S)-h_0([m])`$. This involution replaces a
marginal by one minus the complementary marginal, so $g$ has unit
increment at $i$ over the interfering set $`[m]\setminus(N_{ij}+i)`$.
Minimize $`g([m])`$ and use on the new graph, with $Y$ all auxiliaries,

```math
\min\{\max(k,g([m])),\,|S\cap Y|+g(\{i:S\cap X_i\ne\varnothing\})\}.
```

Parallel copies, free elements and truncation preserve diminishing
returns. Clone increments survive; an auxiliary sees interference
of rank $1+k-2$ since $`g(i)=1`$. This proves the table.

**A finite version for the auxiliaries.** Put $`N=s+(k-1)m`$ and
$`a=\alpha_q(G)/q^m`$. Then

```math
\frac{a}{1+m(q^k-q)a}
\le \frac{\alpha_q(D_k(G))}{q^N}
\le \min\{\alpha_q(C(G))/q^s,q^{-k}\}.
```

For the upper bounds fix the auxiliaries or project away the
acyclic $k$-set. For the lower bound take maximum storage $`\mathcal A`$
on $G$. For each auxiliary tuple $y$ independently choose a uniform
offset $`r_y`$ on the $m$ cyclic letters. Consider candidates
$`(y,x)`$ with $`x\in\mathcal A`$ and bundle sums $`x+r_y`$.
Two candidates conflict if their auxiliaries differ at exactly one
index $i$ and their sums agree off $i$. The expected degree of
each candidate is
$`m(q^{k-1}-1)|\mathcal A|/q^{m-1}=m(q^k-q)a`$.
In a random ordering retain candidates earlier than all their
conflicting neighbors. Conditional on degree $d$, each is retained
with probability $`1/(1+d)`$. By convexity the expected fraction is
at least the reciprocal of one plus the expected degree. This is
the classical independent-set bound of *New results on the
independence number* (1979) and *A lower bound on the stability
number of a simple graph* (1981); see
[Theorem 1.2 and references 12, 44](https://arxiv.org/html/2609.00210v1#S1.E3).
Allow all $q^{s-m}$ fillings for each retained candidate. At fixed
$y$ the clones undo the offset and recover from storage, and the
absence of conflicts determines every $`Y_i`$ from the outside
auxiliaries and sums. This proves the lower bound and gives another
proof of the asymptotic clipping law, since the lower bound is at
least $`\min(a,q^{-k})/(m+1)`$.

### Which finite linear lengths are preserved?

Write $`b_F(G,t)`$ for the minimum **length** at width $t$. The
subspace argument and the auxiliary complement construction prove,
when $`|F|\ge\max_i d_i`$, that at every $t$

```math
\begin{aligned}
b_F(U(G),t)&=mt+b_F(G,t),\\
b_F(C(G),t)&=b_F(G,t),\\
b_F(D_k(G),t)&=\max\{kt,b_F(G,t)\}.
\end{aligned}
```

Moreover $`S_F(U(G))=m+S_F(G)`$ with **no** field-size condition:
at width one, for a main, take the whole line if $`u_i=0`$ and
zero otherwise. These choices already have the required dimensions
and trivial intersections.

The size condition for clones cannot simply be dropped. Over a
field of order $Q$ use $Q+2$ messages. Orient the complete graph on
the first $Q+1$ to include a directed cycle through them. For each
edge $`i\to j`$ request $i$ knowing **all but** $i,j$. The last
message has one such request against each earlier $j$. Every pair
occurs, so all scalar encoder columns must be nonzero and pairwise
nonparallel. There are only $Q+1$ lines in $F^2$, and $F^3$ has
enough: $`S_F(G)=3`$. On $`C(G)`$ give the first $Q+1$ bundles distinct
lines in $F^2$, reusing one column throughout each. Each clone of
the last message can choose any line different from its sole
interfering bundle's line; no earlier demand is missing this
last bundle. An acyclic pair forces $`S_F(C(G))=2`$. Here
$`\max_i d_i=Q+1`$. Even $`D_2`$ can fail the scalar formula:
first adjoin one isolated message to $G$. The old scalar cost
becomes four. On the clones send the isolated column in a third
dimension; each auxiliary can use a column outside the span of
its own bundle, which has dimension at most two. The induced
clones already need three, so the augmented scalar cost is three.

At $Q=2$ the original example is
$`1:34,\ 2:14,\ 3:24,\ 4:23,\ 4:13,\ 4:12`$.
Even **unrestricted one-bit** broadcast length drops from three to
two under cloning. Each singleton and pair is a forbidden support
of a nonzero difference, so distinct storage rows must have
distance at least three. Translating a row to zero leaves room for
at most one other row: any two four-bit words of weight at least
three differ in at most two coordinates. Thus $`\alpha_2(G)=2`$
(use the two constant rows), forcing three bits, attained by a
syndrome. The scalar code and acyclic pair on the six clones give
$`\alpha_2(C(G))=16`$ and length two. This does not contradict
asymptotic preservation.

**Attribution.** The clone construction and the broad equivalence
are prior work. In [*Index Coding - An Interference Alignment Perspective*](https://arxiv.org/html/1205.1483v1#Thmtheorem2),
Section 4.1, Construction 1 uses one auxiliary per original message
at a complementary rate. Theorem 2, Property 1 is one-way for
unrestricted codes and Property 2 two-way for linear codes in that
augmented construction.
For the two-way capacity equivalence see [*On a capacity equivalence
between multiple multicast and multiple unicast*](https://doi.org/10.1109/Allerton.2013.6736710)
and [*A Study of Communication Networks through the Lens of Reduction*](https://doi.org/10.7907/Z9348HFK),
Sections 4.1-4.4. In the latter, the mapping repeats each rate on
independent sources. Theorem 4.2.1 and Corollary 4.4.1 (p. 28)
give the unrestricted index-region equivalence in part 1 and the
linear one in part 2. The distinctions of interest here are the
three cost laws, their matching lower-bound transformations, the
finite storage estimates and the fixed-field boundary, not priority
for converting groupcast to unicast.

## 3. The graphs and the converse

Use the rank-four V&aacute;mos matroid on $`E=\{1,\ldots,8\}`$, grouped as

```math
C=12,\qquad D=34,\qquad A=56,\qquad B=78.
```

Write $`R(S)=\min(4,|S|)`$ except that $AC,AD,BC,BD,CD$ have rank
three. These exceptional four-sets meet pairwise in at most two
points, so at most one exchange from a fixed three-set can be
forbidden; this gives basis exchange. There are 65 bases. The circuits
are the five exceptions and the $`56-5\cdot4=36`$ five-sets containing
no exception. Form the groupcast $G$ of **all** incidences
$`i:L\setminus\{i\}`$ for circuits $L$ and $`i\in L`$. This gives
$`5\cdot4+36\cdot5=200`$ requests. Thus $`V_{208}=U(G)`$; the bundle
sizes are $24,24,24,24,26,26,26,26$ and the graph has 5,788 arcs.

**Reducing to 48 vertices.** Keep all 20 directions on the exceptional
sets. For each transversal $`A_i B_j C_l D_h`$, using subscripts $0,1$
in the displayed order within a pair, keep the demand with that
known set whose head is digit $8i+4j+2l+h$ of `6668774388412255`
(zero-based digit positions). Add

```math
1:5678,\quad 5:1378,\quad 7:1356,\quad 3:1257 .
```

All 40 rules are circuit requests. A transversal gains a double
pair. A basis meeting at least three pairs with one doubled fills
every represented pair, since the exceptional-pair graph on them
is connected. Each triple of filled pairs has a rule to the fourth;
the two-pair basis $AB$ first gains point 1. The only nontrivial
closures in lower rank start from triples inside exceptional sets,
whose rules were kept. Thus closure on every subset is unchanged.
Agreement sets of two storage rows are closed under the rules, so
the storage families, also the linear ones, coincide before lifting.
The new main-and-share lift $`V_{48}`$ has the same two costs.

Within **closure-preserving directed circuit sublists** the 40
requests are necessary. Each of the 20 exceptional triples and 16
transversals has no smaller nonclosed premise, so needs its own rule.
Each of the four six-sets missing an entire pair needs a rule leaving
it: exceptional triples cannot leave it, transversals are not inside
it, and the four missing pairs require different heads. The lift
also minimizes arcs within this class:
$`\sum_i d_i^2+\sum_{ij}|N_{ij}|\ge40^2/8+20(3+4)=340`$,
attained with all $`d_i=5`$. This is **not** a lower bound for
preserving a separation alone.

**Reducing to nine receivers.** Instead keep just this sublist $W$
of $G$:

```math
\begin{gathered}
 1:256,\quad 2:5678,\quad 3:5678,\quad 4:123,\quad 5:1378,\\
 6:345,\quad 7:2356,\quad 8:127,\quad 8:347 .
\end{gathered}
```

Use $`V_9=C(W)`$: split 8 into two mutually known clones and give
both to anyone who knew 8. We need not preserve all closures now.
In $W$ the sets $AB,ACD,BCD$ span in orders $2314,78,56$,
respectively. In particular $AB$ gives $`\operatorname{MAIS}\ge4`$;
$R$ certifies $`\beta_{\rm PM}\le4`$. Both bounds equal four for
$`W,G,V_9`$ and twelve for the two lifts with mains.

Write a set of letters for its normalized entropy under uniform
storage, and $h$ for the total. The five exceptional unions each
cost at most three by the retained requests. In particular,

```math
AC\le A+1,\qquad CD\le C+1,\qquad AD\le D+1
```

by requests 1, 4, 6. Consider the two expressions

```math
\begin{aligned}
 J&=I(C;D\mid A)+I(C;D\mid B)+I(A;B)-I(C;D),\\
 Z&=J+I(C;D\mid A)+I(C;A\mid D)+I(D;A\mid C).
\end{aligned}
```

The Ingleton inequality $`J\ge0`$ holds for linear ranks: map the
intersection of the row spaces for $C,D$ to the two quotients
modulo $A$ and $B$. Its dimension is $`I(C;D)`$, the two image
dimensions are bounded by the conditional informations, and the
joint kernel has dimension at most $`I(A;B)`$.

The Zhang-Yeung inequality $`Z\ge0`$ holds for arbitrary entropies.
For a direct certificate draw $P$ from the law of $A$ given $CD$,
conditionally independently of $AB$. With this copy, $Z$ is the
sum of the following nonnegative conditional mutual informations:

```math
\begin{aligned}
 &I(A;P\mid C)+I(A;B\mid P)+I(CD;P\mid AB)\\
 &+I(B;P\mid D)+I(C;D\mid PB)+I(B;P\mid C)\\
 &+I(P;A\mid D)+I(C;D\mid AP)+I(A;P\mid CDB).
\end{aligned}
```

Indeed, before enforcing the copy, expanding the sum and subtracting
$Z$ gives $`2I(AB;P\mid CD)+I(A;P\mid CD)`$ plus the change under
$`A\mapsto P`$ in $`I(C;D\mid A)+I(C;A\mid D)+I(D;A\mid C)`$.
All vanish by construction. See [*Representation of matroids*,
in *Combinatorial Mathematics and its Applications* (1971), 149-167](https://userhome.brooklyn.cuny.edu/skingan/matroids/biblioI-L.html),
[*On characterization of entropy function via information inequalities*](https://doi.org/10.1109/18.681320)
and [*Non-Shannon Information Inequalities in Four Random Variables*](https://arxiv.org/abs/1104.3602),
Theorems 1 and 3.

Using the three spanning sets to expand the expressions gives

```math
\begin{aligned}
0\le J&=AC+AD+BC+BD+CD-C-D-3h\le11-3h
       &&\text{(linear only)},\\
0\le Z&=3(AC+AD+CD)+BC+BD-A-2C-2D-6h\le23-6h
       &&\text{(unrestricted)} .
\end{aligned}
```

Pair each negative singleton term with a copy of the corresponding
one-extra-letter inequality; bound every remaining positive pair by
three. These bounds apply to $W$ and hence $G$. Subtracting the
storage ceilings from eight yields $`\beta_F\ge13/3`$ and
$`\beta\ge25/6`$ before the main-and-share offset. In particular
$`\beta(V_{208})\ge73/6`$, giving the finite success bound above.

## 4. Achievability by splitting four observations

Write $`E_J`$ for the points in groups $`J\subseteq\{A,B,C,D\}`$.
In units of bits or field symbols, for $`3t\le z\le4t`$ put
$`b_J=\min(tR(E_J),z)`$. Two outputs of width $t$ per group will
use the identity

```math
d(S):=\min_J\{b_J+t|S\setminus E_J|\}=\min(tR(S),z).
```

Indeed the empty and full choices offer $`t|S|`$ and $z$.
A singleton group cannot improve the empty choice; an exceptional
pair with even one outside point costs at least $4t$. Otherwise
it improves only its complete exceptional four-set. Thus
$`d(L)=d(L\setminus\{i\})`$ for every circuit incidence.

### Finite vector-linear codes over every base field

Over a finite extension $K/F$, place one independent symbol in
common on each of

```math
ABCD,\ AC,\ AD,\ BC,\ BD,\ ACD,\ BCD .
```

Independently on each of $ABC,ABD$ put two new symbols and their
sum, one observation per listed group. Each common symbol contributes
one dimension precisely when its set meets $J$; each triple contributes
the minimum of two and its intersection size with $J$. Hence the
parent ranks are $`b_J`$ for $`(t,z)=(3,11)`$: six on singletons,
nine on exceptional pairs, eleven on $AB$ and larger sets.

Map each parent independently twice by uniform linear maps to $K^3$.
Fix $S$, put $`Q=|K|`$, and let $`r_S`$ be its output rank for fixed maps.
The collision probability of two independent uniform inputs there
is $`Q^{-r_S}`$. If their exact parent agreement set is $J$, collision
over the maps costs $`Q^{-3|S\setminus E_J|}`$; agreement on at least
$J$ has probability $`Q^{-b_J}`$. Thus

```math
\mathbb E Q^{-r_S}\le 16 Q^{-d(S)},\qquad
 \Pr(r_S<d(S))\le16/Q .
```

Also $`r_S\le d(S)`$ by revealing any chosen parents and the other
outputs. For $`Q>256\cdot16`$ a union bound gives the required ranks
on **all** subsets simultaneously. The image is exact storage of
dimension 11 at width three. Its syndrome length is $24-11=13$.
Since extension degree at most 13 suffices even in characteristic
two, restriction of scalars gives exact attainment at width at most
39 over every finite base field. The share checksums give cost
$37/3$, and bundle sums give $13/3$ for $`V_9`$.

**An integral certificate at the minimum width.** In fact no
extension is needed. The following map works at width three over
**every** field. Use eleven free symbols $`a,\ldots,k`$. In order
$C,D,A,B$, give each parent a pair of three-vectors $`(u,v)`$:

```math
\begin{array}{c|c|c}
 &u&v\\\hline
C&(a,b,c)&(d,e,f)\\
D&(a,b,c)&(g,h,i)\\
A&(a,b,d)&(g,j,k)\\
B&(b,c,e)&(h,f+j,i+k)
\end{array}
```

This realizes the same common symbols and parity triples as above.
At point $r$ of that parent store $`v+M_r u`$ (column convention).
Each three-character word in the following table is a **row** of
$`M_r`$, with `+`, `-`, `0` meaning $1,-1,0$.

| Parent | First point | Second point |
|---|---|---|
| $C$ | 1: `00+ ++0 -+0` | 2: `-0+ +00 00-` |
| $D$ | 3: `00- -0- +00` | 4: `+0- +-- 00-` |
| $A$ | 5: `0++ ++- +0-` | 6: `-++ +0+ 0-0` |
| $B$ | 7: `00+ +++ 0+0` | 8: `+0+ 00- ++-` |

Here are small determinant checks proving recovery.

1. The determinants of first minus second matrices in parent
   order are $1,-1,1,-1$. Thus a double recovers the parent.
2. On an exceptional pair, one whole parent and either half of
   the other recover both. The whole parent supplies three common
   entries of the other list. In the other half's matrix $`[M_r\ I]`$
   the remaining columns are either the last three, columns
   $`3,5,6`$, or (for $`r\le4`$) columns $`1,4,6`$. These determinants
   are $`1,(M_r)_{13},-(M_r)_{21}`$, respectively, all units.
   This proves all four-circuit requests. A basis on three groups
   now fills all three by connectivity, and any three parents
   determine the eleven symbols. So do $A,B$ alone.
3. For the remaining bases order the transversal choices by
   $C,D,A,B$ with the first point coded by zero, the last bit
   changing fastest. Stack the corresponding four three-row
   matrices of coefficients of $`a,\ldots,k`$, giving twelve rows.
   Delete row **11** (one-based) at zero-based transversal indices
   $2,4,9,10$, and row **12** otherwise. The determinants in order
   are `-++++-++----+++-`. Hence every basis determines the input,
   giving every five-circuit recovery.

Equivalently, for each of the 56 triples the nine rows have a
$`9\times9`$ minor of determinant $`\pm1`$; each of the 65 bases has
an $`11\times11`$ such minor. Each exceptional four-set involves at
most nine distinct parent entries. This independently checkable
test gives the full profile $`\min(3R(S),11)`$, not just recovery.

To encode independent messages, choose eleven rows with a unit
minor, solve for the eleven free symbols that match the input
there, and send the other thirteen input symbols **minus** their
predicted values. Subtracting these discrepancies puts the input
in storage, where every decoder works. Together with the checksum
and clone constructions this attains the fieldwise optima at
width three. Their reduced denominators force a multiple of three;
repetition realizes every such width.

For comparison, a separate witness over $`\mathbb F_{17}`$ takes independent
$`a,\ldots,k`$. In group order $C,D,A,B$ use coefficient lists
in increasing degree

```math
(a,b,c,d,e,f),\quad(a,b,c,g,h,i),\quad
 (a,b,d,g,j,k),\quad(b,c,e,h,f+j,i+k).
```

For list $j=0,1,2,3$ evaluate at $`j+1,\ldots,j+6`$ and split
three and three. The projection ranks are $`\min(3R(S),11)`$.

**Scalar and one-bit comparisons.** The scalar linear optimum of $`V_9`$
is five over **each** field:
integrality gives the lower bound, and the five bidirected cliques
$15,27,36,4$ and the clone pair give one sum apiece.
Label the two clones $8,9$ in request order. The set $24569$ meets
each bidirected clique in at most one point. Thus even nonnegative
fractional weights on such cliques covering each vertex to weight
at least one have minimum total five.
For the two share graphs the scalar linear optimum is 13 over every field.
Indeed store the following eight letters in point order, with
$x,y,z$ free:

```math
(z,z,\ x+y,x+y+z,\ x,x+z,\ y,y+z).
```

Any three letters in an exceptional set give the fourth: a complete
pair supplies $z$. Every basis supplies $z$ (by a complete pair
or a member of $`C`$) and meets at least two of $`A,B,D`$, supplying
two of $x,y,x+y$. Thus the five-circuit requests also hold.
The syndrome and checksums cost $5+8$; the lower bound follows by
rounding $37/3$ up. This is storage, not a matroid representation.

In fact $`\alpha_2(G)=8`$. The preceding construction attains eight.
Distinct rows must differ in at least four places since any five
points span. At distance four the agreement set must be exceptional,
so the difference belongs to the eight-word binary subgroup of
unions of an even number of whole pairs. Within each coset at most
four rows are possible: toggling $CD$ pairs up its words and is
forbidden since $AB$ spans. Among nine rows at most
$`2\binom42=12`$ pairs could lie within cosets. The sum over all 36
distances would thus be at least $`4\binom92+24=168`$, whereas each
coordinate contributes at most $`4\cdot5`$, giving at most 160.
By the binary identity in Section 2 the storage maxima for the
208- and 48-vertex graphs are $2^{195}$ and $2^{35}$. At one bit
per message, joint success with 12 broadcast bits is therefore at
most $1/2$ and is attained by omitting one of the 13 independent
syndrome bits and guessing it. Neither this one-bit calculation
nor scalar integrality evaluates the unrestricted asymptotic cost.

### A nonlinear construction with finite accounting

Let $n$ grow through multiples of six, $`t=\lfloor n\ell/2\rfloor`$,
$z=5t-n$ and $`L=4\lceil\log(n+1)\rceil`$. Take sufficiently large
$n$ so that $`2n/3\le t\le n`$. Use the four-atom source

```math
\Pr(AB=00,01,10,11)=(2,1,1,2)/6,\qquad
 C=A\wedge B,\qquad D=A\vee B .
```

Here the probability notation lists the four masses in order.
The single-copy projection entropies are

| Projection | $A$ or $B$ | $C$ or $D$ | $CD$ | Cross pair | $AB$ or any larger set |
|---|---:|---:|---:|---:|---:|
| Entropy | $1$ | $`\ell-2/3`$ | $`\ell`$ | $`2/3+\ell/2`$ | $`\ell+1/3`$ |

For instance the cross-pair masses are $1/2,1/3,1/6$, and every
triple determines the atom. Use the uniform length $n$ type with
the indicated counts. Each projection is uniform on its marginal
type by permutation symmetry. For projected entropy $`H_J`$ its
log-size lies between $`nH_J-L`$ and $`nH_J`$: each word has probability
$`2^{-nH_J}`$ under the product marginal, and these integer counts
are a multinomial mode (moving a surplus count to a deficit increases
probability) among at most $`(n+1)^4`$ types.

Independently add $p=t-2n/3$ copies **each** of a common bit on
$ABCD$ and of the two binary parity triples on $ABC,ABD$.
Add $r=n-t$ copies **each** of a common bit on $ACD$ and on $BCD$.
Every parent projection remains uniform. Substituting $2t/n$ for
$`\ell`$ in $`nH_J`$ and adding the ranks of these components gives
exactly $`b_J`$: $2t$ on singletons, $3t$ on the five exceptional
pairs and $5t-n$ on the remaining nonempty sets. The coefficient
of $`\ell`$ in $`H_J`$ lies in $[0,1]$, and $`0\le n\ell-2t<2`$.
Thus the actual parent support sizes $`M_J`$ satisfy

```math
2^{b_J-L}\le M_J\le 2^{b_J+2}.
```

These are integer block constructions, not irrational numbers of
copies. The four-atom family is classical; no extremality of this
distribution is assumed. See [*Non-Shannon Information Inequalities
in Four Random Variables*](https://arxiv.org/abs/1104.3602),
[*Entropy region and convolution*](https://arxiv.org/abs/1310.5957)
and [*Violations of the Ingleton inequality and revising the four-atom
conjecture*](https://doi.org/10.14736/kyb-2020-5-0916).

For each of the eight children independently assign a uniform
$t$-bit label to every possible value of its parent, independently
across entries. For fixed tables let $`P_S`$ denote the probability
mass function on the outputs $`X_S`$. Revealing parents gives
$`|\operatorname{supp} P_S|\le 2^{d(S)+2}`$. Grouping two independent
draws by exact parent agreement, as in the linear argument, gives

```math
\mathbb E_{\rm tables}\sum_x P_S(x)^2
 \le\sum_J M_J^{-1} 2^{-t|S\setminus E_J|}
 \le 16\cdot 2^{L-d(S)}.
```

For a draw and the random tables, the probability that

```math
2^{-d(S)-12}\le P_S(X_S)\le 2^{-d(S)+L+14}
```

fails is at most $2^{-10}+2^{-10}$, by the support bound for the
left tail and Markov's inequality for the right tail. A union bound
over the 256 subsets leaves some tables for which good rows have
mass at least $1/2$. By the full-set upper bound there are at least
$2^{z-L-15}$ **distinct** good rows.

For a request $i:N$, each side context among these rows admits at
most $2^{L+26}$ demanded letters: divide the upper probability of
the context by the lower probability of each extension, using
$`d(N)=d(N+i)`$. Assign independent uniform labels of $L+35$ bits to
the possible letters at each coordinate, sharing one table across
its requests. For each row the probability of a collision with
an alternative in any list is at most $`200\cdot2^{-9}<1/2`$.
Fix tables keeping at least half the distinct rows collision-free.
Freeze the most frequent vector of eight labels on these rows.
Equal contexts now imply equal demanded letters, so the survivors
are **exact** storage of log-size at least

```math
z-K_n,\qquad K_n=L+16+8(L+35).
```

The translate cover in Section 1 consequently needs at most

```math
3t+n+K_n+\lceil\log(1+8t)\rceil
```

bits for $G$. This integer bound follows by using
$`(1+8t)2^{8t-z+K_n}`$ translates. All choices can be made by finite
search; no efficient search or small lookup tables are asserted.

Dividing by $t$ gives $`\beta(G)\le3+2/\ell`$. Deleting requests
and applying Section 2 yields every unrestricted upper bound in
the first three rows. The guaranteed saving is

```math
\beta_F-\beta\ \ge\ \frac43-\frac2\ell\ >\ \frac1{14},
 \qquad\text{since }3^{53}>2^{84}.
```

This is a **lower bound** on the saving, not its exact value.
The converse in Section 3 gives $`\beta_F-\beta\le1/6`$ on each seed.
For the full groupcast $G$, Section 2 also gives the groupcast
costs, without the offset, on $`C(G)`$ (200 vertices) and $`D_4(G)`$
(224 vertices), since both costs exceed four. In contrast, on
$`D_5(G)`$ (232 vertices) both costs are exactly five.

**Finite witness bound.** Take $`n=60\,000\,000`$. The integer
comparisons $3^{80000}>2^{126797}$ and $3^{15601}<2^{24727}$
bracket $`\ell`$ and give $`t=47\,548\,875`$. Then $L=104$,
$`K_n=1232`$, and the cover needs at most $`202\,647\,886`$ bits.
Adding the eight checksums for $`V_{208}`$ gives

```math
\frac{583\,038\,886}{47\,548\,875}<\frac{37}{3}-\frac1{14}.
```

This is a zero-error **existence bound** at a specified width, not
the length of a stored or enumerated codebook.

### A shorter finite block by injecting whole parents

The special form of the four-atom construction permits a second
proof without the final labels. Write $`H=\{A,B,C,D\}`$ for the
parent labels. Given a realized projection on $`J\subseteq K\subseteq H`$,
the number of extensions to $K$ is at most

```math
2^{b_K-b_J+2}.
```

For the type block, every extension of the given word has product
conditional probability $`2^{-n(H_K-H_J)}`$ under the original
memoryless law. Thus its count is at most $`2^{n(H_K-H_J)}`$.
The independent linear components contribute the difference of
their projection ranks to the log-count. The rounding error in the
**difference** is at most two since both individual errors are in
$`[0,2)`$. No polynomial factor from a lower type bound is needed.
Also, $AB$ or any three parents determine all four, separately for
the atom and for each added component.

Use width $w=t+8$ for each child. Inject the values of each parent
uniformly at random into ordered pairs of $w$-bit words, independently
between parents. This fits since $`M_{\{i\}}\le 2^{2t+2}`$. Two distinct
values of one parent match at a specified child with probability
$`(2^w-1)/(2^{2w}-1)<2^{-w}`$. Fix a parent tuple and discard it
if either of these events occurs:

1. In an exceptional pair, a different value of one parent possible
   given the other parent matches at either half. There are five
   pairs, two directions, two halves and at most $2^{t+2}$ alternatives
   per choice. Total probability is at most $`20\cdot 4/2^8`$.
2. Some other tuple gives the same four selected children on a
   transversal. For a fixed transversal and exact set $J$ of agreeing
   parents we have $`j=|J|\le2`$. There are at most
   $`2^{z-b_J+2}\le 4\cdot2^{(4-j)t}`$ alternatives and the $4-j$
   matching halves on different parents cost at most $`2^{-(4-j)w}`$.
   Sum over transversals and agreement sets to bound the probability
   by $`16\sum_{j=0}^2\binom4j 4\cdot 2^{-8(4-j)}`$.

The sum is less than $1/2$. Some injections therefore retain at
least half the parent tuples, all with distinct child rows. These
rows are storage for **all** 200 requests. A double determines its
parent; exclusion of the first event lets one propagate along any
exceptional pair to a parent with one known child. This handles
exceptional triples and all bases meeting three groups. The basis
$AB$ determines the tuple directly. Exclusion of the second event
handles the remaining bases. Thus every five-circuit request works
as well.

The fourth atom count is fixed by the first three; there are at
most $`(n+1)^3`$ types. With $`L'=3\lceil\log(n+1)\rceil`$ the retained
log-size is at least $z-L'-1$. Take $`n=3\,840\,000`$. The same integer
logarithm bracket gives $`t=3\,043\,128`$, $`w=3\,043\,136`$ and
$`z=11\,375\,640`$. The groupcast cover length is at most

```math
8w-z+L'+1+\lceil\log(1+8w)\rceil=12\,969\,540 .
```

For either share graph the bound including checksums is now
$`37\,314\,628`$ bits. The strict margin is certified by
$`515w-42\cdot37\,314\,628=664>0`$. This smaller witness is again
an existence argument with finite search, not a practical encoder.

### What remains unknown about the two share graphs

There is an exact characterization using just four variables. Let
$`K_4`$ be the closed cone generated by the entropy vectors of finite
four-tuples. In the order $C$ or $D$, $A$ or $B$, $CD$, a cross
pair, and $AB$ or any larger set, let $`f_u=(2,2,3,3,u)`$; the
empty entry is zero. For the **full** circuit groupcast,

```math
\Gamma:=\gamma(G)=
 \max\{u\in[11/3,23/6]:f_u\in K_4\},\qquad
 \beta(V_{208})=\beta(V_{48})=16-\Gamma .
```

This is a section of a closed cone, not a numerical evaluation or an
algorithm to decide membership. No such equality is needed for $`V_9`$.

First, if $`3\le u\le4`$ and $`f_u\in K_4`$, approximate it by finite
nonnegative rational combinations of profiles of rational laws,
using continuity. For each approximation take a common multiple
$t$ large enough for all counts: a term with weight $a$ contributes
an independent uniform joint type of length $ta$ (omit zero terms).
The projections are uniform and the logarithms of their sizes differ
from $`b_J=t f_u(J)`$ by at most $`L_t=o(t)`$ along a sequence: each
fixed approximation has only $`O(\log t)`$ type losses and we can
increase $t$ before improving the approximation. Use the first
random labeling proof with $z=tu$. The support and mean collision
bounds are now $`2^{d(S)+L_t}`$ and $`16\cdot2^{L_t-d(S)}`$.
Rounding $`L_t`$ up, use probability cutoffs
$`2^{-d(S)-L_t-10},2^{-d(S)+L_t+14}`$ and final labels of
$`2L_t+33`$ bits. The same two union bounds give exact storage of
log-size $`tu-o(t)`$, proving $`u\le\Gamma`$.

Conversely group a normalized full storage profile of total $h$
by pairs and average over the two independent exchanges of $A,B$
and $C,D$. The result belongs to $`K_4`$ and has entries
$`(2-i,2-j,3-x,3-y,h)`$ in the above order. Here $AB$ and all
triples span. All deficits are nonnegative and $`x\ge i`$,
$`y\ge i,j`$ because in each exceptional union one pair plus
either point of the other determines both. Use these four
profiles, averaging uniformly over alternatives in each row:

```math
\begin{array}{l|ccccc}
 & C & A & CD & AC & AB\\\hline
\text{common on }ABCD &1&1&1&1&1\\
\text{common on }AC,AD,BC\text{ or }BD &1/2&1/2&1&3/4&1\\
\text{common on }ACD\text{ or }BCD &1&1/2&1&1&1\\
\text{parity on }ABC\text{ or }ABD &1/2&1&1&3/2&2
\end{array}
```

Add them in order with weights $`2j,4(x+y-i),4y-2j,4y-2i`$.
These are nonnegative. With $`L=x+4y-2i\ge x+2y`$, the first four
entries become $`(1+L)(2,2,3,3)`$ and the last becomes $h+4L$.
Dividing by $1+L$ gives $`f_u\in K_4`$ for $`u=(h+4L)/(1+L)`$.
Monotonicity and subadditivity imply $`3\le u\le4`$. Hence

```math
4-h\ge(1+L)(4-\Gamma).
```

Along a sequence with $`h\to\Gamma`$, Section 3 gives
$`4-\Gamma\ge1/6`$, so $`L\to0`$ and $`f_\Gamma\in K_4`$ by closure.
The width-three linear code gives $`\Gamma\ge11/3`$. This proves
the characterization without assuming a maximizing finite block.

## 5. Fixing the optima without computing the initiating optimum

Costs add on disjoint unions: both projections of storage are storage
and products attain the product of their sizes. For linear storage
use dimensions and direct sums. Synchronize widths by repetition.
On a join, fixing the opposite inputs gives the two lower bounds;
add the padded broadcasts since each part can subtract the other
one. Thus the cost is the maximum. These operations hold separately
for $`\beta`$ and each $`\beta_F`$; no interchange of a field infimum
and a sum is needed. See also [*Generalized Lexicographic Products
and the Index Coding Capacity*](https://arxiv.org/abs/1608.03689v2).

For $`V=V_{208}`$ or $`V_{48}`$,

```math
15\beta(V)<15(37/3-1/14)=184-1/14,\qquad
 15\beta_F(V)=185 .
```

The part $`I_{184}`$ alone needs and achieves 184, so joining it
with $15V$ gives **exactly 184 unrestricted and 185 linearly**.
The same arithmetic with $`V_9`$ and $13/3$ gives **64 and 65**
on 199 vertices. As an immediate corollary, disjointly adding
$`I_{120}`$ to that last graph also gives **184 and 185 on 319
vertices**. In each case the internally edgeless part, together
with any isolated vertices, already witnesses the matching acyclic
and polymatroid lower bounds for the unrestricted cost. No
minimality assertion is made.

The strict slack and convergence of zero-error lengths give binary
attainment of the joined unrestricted optimum at every sufficiently
large width. Either explicit finite bound above already suffices
at its specified width.

**Linear attainment has a divisibility condition even on the
integer-valued examples.** At fixed width $t$ direct sums and
projection prove additivity of linear **length** on disjoint
unions. Restriction and padded addition give the maximum on joins.
For a seed of cost $a/3$, $a=37$ or $13$, the part with 15 copies
therefore needs at least $`15\lceil at/3\rceil`$ symbols. This exceeds
$5at$ by ten for $`t\equiv1\pmod3`$ and five for $`t\equiv2\pmod3`$.
The extra 120 isolated vertices, when present, just add $120t$.
The integral code attains the optimum at **every** positive multiple
of three over every field, so these are exactly the attaining widths.
At width one the scalar codes attain the rounded bound, giving
195 or 75 as in the table. We do not use finite-length additivity
of unrestricted zero-error colorings.

## 6. A nine-vertex comparison where linear coding suffices

For contrast, consider this directed single-unicast sublist from
the non-Pappus configuration:

```math
\begin{gathered}
1:23,\quad 2:47,\quad 3:789,\quad 4:38,\quad 5:46,\\
6:29,\quad 7:15,\quad 8:16,\quad 9:35 .
\end{gathered}
```

Call it $`P_9`$, **not** $`V_9`$. From $789$ recover $342165$ in
order. The acyclic bound is at least six. To attain it over every
field use the following integer matrices, writing $I$ for the
four-dimensional identity:

```math
A=\begin{pmatrix}
 0&1&1&0\\1&1&0&1\\0&0&0&1\\0&0&1&1
 \end{pmatrix},\qquad
 B=A^\top,\quad C=AB^{-1},\quad D=(A-I)(B-I)^{-1}.
```

The determinants of $A,B,A-I,B-I$ are all one. With three free
four-vectors $x,y,z$, store

```math
\begin{gathered}
x,\quad x+z,\quad x+Az,\quad y,\quad y+z,\quad y+Bz,\\
x+y+z,\qquad x+Cy+Az,\qquad x+Dy+(A+D)z .
\end{gathered}
```

Writing $`v_i`$ for the entries, we have
$`v_7=v_1+v_5=v_2+v_4`$,
$`v_8=v_1+Cv_6=v_3+Cv_4`$ and
$`v_9=v_2+Dv_6=v_3+Dv_5`$.
These identities give requests $2,4,6,7,8,9$; requests $1,5$
use invertibility of $A-I,B$. Finally

```math
\det\begin{pmatrix}I&I&I\\ I&C&A\\ I&D&A+D\end{pmatrix}=1 ,
```

so $789$ recovers everything, including 3. The syndrome has
length 24 at width four, giving
$`\operatorname{MAIS}=\beta_{\rm PM}=\beta=\beta_F=6`$.

For the scalar obstruction one must use the **retained requests**,
not simply nonrepresentability of the whole matroid. Suppose scalar
storage has dimension three. A recovered linear form must lie in
the span of its side forms since it vanishes on their joint kernel.
In addition to $789$, the triples
$236,235,239$ span, in orders $184579,179684,168457$ respectively,
so each triple is a basis of coordinate forms. Use $`v_2,v_3,v_6`$
as axes. By $1:23$, $6:29$ and $9:35$, after normalizing the
nonzero last entries of $`v_5,v_9`$ to one we have

```math
v_1=(a,d,0),\quad v_4=(h,j,l),\quad
 v_5=(b,c,1),\quad v_9=(b,0,1).
```

Write $`v_7=xv_1+yv_5`$ and $`v_8=rv_1+sv_6`$. From $5:46$, $4:38$,
$2:47$ obtain $`(b,c)=\theta(h,j)`$, $hs=lar$ and
$`jy=l(dx+cy)`$, respectively, the last two by vanishing minors.
Writing $v=dx+cy$, we get

```math
\det(v_7,v_8,v_9)=bsv-arcy
=\theta\big[v(hs-lar)+ar(lv-jy)\big]=0 ,
```

contradicting the basis $789$. Repeating one symbol on $1,2,4,8$
and a second on $3,9$, with zeros elsewhere, realizes dimension
two. Thus $`S_F(P_9)=7`$ in every field. For the earlier non-Pappus
vector-versus-scalar construction see [*On the Index Coding Problem
and its Relation to Network Coding and Matroid Theory*](https://arxiv.org/html/0810.0068v1#Thmtheorem10),
Example 10 and Section V-A. The instance there is not this sublist.

## 7. Scope, provenance in the literature and verification

The quantitative claims here are the **specific graphs, common
fieldwise optima, nonlinear certificates and calibrated integer
pairs**. Neither nonlinear advantage itself nor the basic matroid
or unicast conversion principles are new. No priority claim about
the smallest graph or best possible saving is required.

* The model, acyclic bound, scalar rank and asymptotic comparisons
  have antecedents in [*Coding on demand by an informed source
  (ISCOD) for efficient broadcast of different supplemental data
  to caching clients*](https://doi.org/10.1109/TIT.2006.874540),
  [*Index coding with side information*](https://doi.org/10.1109/TIT.2010.2103753),
  [*Broadcasting with side information*](https://doi.org/10.1109/FOCS.2008.41)
  and [*Broadcasting with side information: Bounding and approximating
  the broadcast rate*](https://doi.org/10.1109/TIT.2013.2264472).
  For related graph formulations and coloring benchmarks see
  [*Bipartite index coding*](https://doi.org/10.1109/ISIT.2012.6283853),
  [*Local graph coloring and index coding*](https://doi.org/10.1109/ISIT.2013.6620407)
  and [*Fundamentals of Index Coding*](https://doi.org/10.1561/9781680834932).
* For matroid and network reductions see [*On the Index Coding Problem
  and its Relation to Network Coding and Matroid Theory*](https://arxiv.org/abs/0810.0068),
  [*An Equivalence between Network Coding and Index Coding*](https://arxiv.org/abs/1211.6660)
  and [*Lexicographic products and the power of non-linear network
  coding*](https://doi.org/10.1109/FOCS.2011.39),
  [Section 5 of the full version](https://arxiv.org/html/1108.2489v1#S5). The
  latter uses all rank-implied demands; the circuit demands suffice
  because every nontrivial implied demand contains a circuit premise.
  [*The V&aacute;mos Network*](https://doi.org/10.1109/WIOPT.2006.1666528)
  and [*Networks, Matroids, and Non-Shannon Information Inequalities*](https://doi.org/10.1109/TIT.2007.896862)
  concern related network examples, not the graphs evaluated here.
* Distinguish the antecedents [*Insufficiency of linear coding in
  network information flow*](https://doi.org/10.1109/TIT.2005.851744)
  and [*Nonlinear index coding outperforming the linear optimum*](https://doi.org/10.1109/TIT.2009.2023702)
  from the unicast broadcast-rate examples [*Broadcast Rate Requires
  Nonlinear Coding in a Unicast Index Coding Instance of Size 36*](https://arxiv.org/abs/2102.01526v2)
  and [*On the Optimality of Linear Index Coding over the Fields with
  Characteristic Three*](https://arxiv.org/abs/2201.10057v2). Our
  comparison is against a **vector infimum**; merely ruling out a
  perfect finite block at one threshold would not suffice.

The proofs are analytic with finite exact certificates. The companion
checks reconstruct the requests, compare all 256 closures, enumerate
binary storage up to translation, test the scalar recoveries, expand
the copy and rank inequalities, and check all 16 parent profiles and
256 child minima. They verify both finite loss budgets, the integer
minors, decoder ranks over the binary and 17-element fields, the
calibration arithmetic and the separate non-Pappus certificates.
They do not materialize the nonlinear tables, infer an all-fields
statement from a sample field, or replace the general proofs of
Section 2 with finite tests. The separately reported Lean 4 declarations
`circuitAsymptoticStorageRate_vamos_le`,
`polymatroidBroadcastBound_vamos_eq` and `broadcastRate_vamos_ge`
concern the full groupcast storage ceiling $23/6$, the full share
graph's polymatroid bound 12 and its converse $`\beta\ge73/6`$,
respectively. They do **not** certify the nonlinear saving, the
integer optima or the general transformation laws.
