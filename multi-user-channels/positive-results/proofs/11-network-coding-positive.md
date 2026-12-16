# Network coding: exact regions, probabilities of joint success, and shallow decision tests

There are two useful ways to exploit a set of decodable inputs. A central encoder can
cover the entire input space by translates of that set. Separate sources generally
cannot select a common translate. For them the size of the set still determines a
success exponent. A second construction below uses **two** local decoding
constraints to count the set, then uses an acyclic part of the network to assign
the rate loss to either source. This gives a whole two-unicast region, not just
its diagonal.

| Model | Positive conclusion | What is needed to evaluate it |
|---|---|---|
| Splitter and broadcast panel | Exact finite success reduction, vector exponent, both operational regions | A finite storage search at fixed widths; a regularized index cost in the limit |
| Two unicasts with acyclic padding | Cut square with one corner removed; finite success within a factor $12/7$; exact exponent | One index cost for the region; the actual width $t$ storage maximum for the finite bounds |
| Two unicasts with $a$-clique rows | Exact sum loss $`a[\beta-b]_+/(a+1)`$, all splits and the exponent | A different padding and a factor-four finite bound, not the $12/7$ claim |
| Two unicasts without a panel | Exact priority value on one graph; exact common and sum values on a different depth-five family | Index cost; no general two-unicast formula |
| Three unicasts at depth four | Whole padded region; several exact panel-free optima and faces; two generally different finite bounds | Index cost, matching, or a specified fractional cover, depending on the question |
| Simple unit DAGs of depth at most two, or at most three with one source exit | Routing attains the region; polynomial feasibility tests | Paths and bipartite flow |
| One sender with selectable fan-out pipes | Exact region for private traffic plus one additional multicast | A polynomial-size LP for rational bit budgets; not general groupcast |
| Two unicasts, depth three | Unit target decidable; an explicit graph has common capacity $5/3$ despite an ordering-cut ceiling of $2$ | The unit test is classical; the higher-rate region is for that graph only |
| Arbitrary unit DAG | Exact optimum success count and limiting exponent; exact capacity with a positive coordination link | The zero set without coordination describes an **outer** region |
| Circuit panels with faults | Exact response to specified side budgets or unknown side erasures; finite rank prices on binary representations; common-code bounds and exact matched exponent for arbitrary erasures | Weighted main storage or contraction; masks specified in advance are different |
| Matched non-Fano panel | Failure exponent one despite no perfect binary block | Explicit odd-alphabet code and a counting converse, not a positive success exponent |
| Protected panel transcript | Exact deterministic rate under a leakage budget | One specified determining tuple, not ordinary multiple unicast |
| Unicast row networks | Exact common value and a piecewise-linear success exponent on specified rate intervals | Groupcast cost, independent of how many times an identical request is repeated |
| Marked circuit products followed by the padded two-user construction | Relative upper estimate at any fixed accuracy | Nonuniform finite advice; not a generator for varying accuracies |
| Two-user gain over fractional routing | Exact clipped improvement on an explicit family, even at bounded depth | Groupcast or single-unicast index cost; no general routing optimality test |
| Three- and four-user gains over fractional routing | Exact common and sum values; a separate finite three-user estimate | Priced row families only; their additional sources do not have the roles in the depth-four construction |
| Separate independent noisy edges | Exact exponent replacement with a residual pipe exponent | A computable minimization for one unicast with only such edges, not a general multi-unicast capacity algorithm |
| Common-input noisy diamonds | Exact exit-saturation test, exponent above the exit rate, promise tests on special slices | Private broadcast region or specified tractable substitutes, not the sum alone for private pipes |
| Bit-pipe DAG after a broadcast hop | Polynomial test for universal equivalence to private exits | The graph test does not compute the equivalent diamond's capacity |
| Shared noisy exit | Exact saturation criterion under support, row and MAC-region hypotheses | Intersection with a specified polymatroid, not a capacity formula away from the cut |

**Conventions and attribution.** Sources are distinct indegree-zero vertices,
terminals distinct outdegree-zero vertices disjoint from the sources, with one
independent uniform message per pair. A deterministic block code on a finite
directed acyclic graph (DAG) uses $t$ bits per unit edge and $`u_i`$ bits at source
$i$. Every output may be an arbitrary function of the local inputs. A word used
in several places first passes through **one** bottleneck and then a splitter;
the branches may recode separately. A bundle can be replaced by private
two-edge paths: compose unary maps to contract them. Depth counts edges, including
subdivisions. $`P^{\ast}`$ maximizes the probability that **all** decisions are correct;
randomized block designs can be fixed by averaging. Write $`\log=\log_2`$,
$`h_2`$ for binary entropy, $`[x]_+=\max(x,0)`$ and $`E=\lim -t^{-1}\log P^{\ast}`$. This is a **success**
exponent, not an error exponent. Rates are limits with $`t\to\infty`$;
$`\mathcal R_0,\mathcal R_{\rm av}`$ are the closed zero-error and vanishing
joint average-error regions. $C$ and $`C_\Sigma`$ denote the common and sum
optima, with a session subscript when useful. The ordinary cut region imposes
the sum of the rates of pairs separated by each directed cut, not all ordering
cuts. A closed optimum need not have a finite attaining code.

Network coding, its linear and nonlinear models, index coding, the guessing
interpretation, and entropy outer bounds are prior work [ACLY, LYC, DFZ, DZ,
HKL, BK, BY, AHLSW, ESG, Riis, Gad, AK, EEL, CG08, CG, LE]. So are the unit double-unicast
criterion [WS, ShD], the generalized network sharing (GNS) bound and its
possible looseness [KTA, KATW], and the index half-rate test [BKL, MCJ].
The contributions claimed here are the
specific quantitative transfers, codes, converse bounds and restricted instances
proved below, **not** those ingredients or priority for the general phenomena.
The formulas containing a limiting index cost are identities, not terminating
precision algorithms unless an additional evaluation argument is given.
In particular [EEL, Theorem 1] compares fixed blocks; its Corollary 1
uses colocated sources. The reductions between demand patterns in
[DZ, WLE, Wong, MCJ] are not a license to replace separated encoders by one
central encoder. In particular [MCJ, Theorem 2] distinguishes the direction
valid for arbitrary codes from equivalence for linear codes.
All network constructions here specify which words are
available, not what an optimizing processor must do with them.

**Proof status.** The arguments below are mathematical proofs, not a
claim of blanket formalization. The accompanying Lean 4 development
includes the **common-length** success reduction, unit-rate exponent
and common capacities in (10), the matched circuit success identity in
(32), and the original two-source graph's common $1/4$ converse,
sharpness and threshold in (12). At index level it includes (33),
the small-error repair implication in (32a) at binary-power alphabets
and the full share graph's unrestricted converse in (33a), **not**
its nonlinear construction. It also covers the qualitative capacity
test for two private exits with a **product physical first hop** and
rational marginals (the comparison broadcast coupling can be arbitrary).
Its noiseless threshold-undecidability corollaries require an external
undecidability premise. It does not certify the unequal-rate padded
region, its rounding constant, the shallow classifications, or the
general noisy formulas. Finite replays test specified instances only.

## 1. Storage, covering and the meaning of a zero exponent

An index instance $G$ has $`v\ge1`$ positions unless explicitly empty;
receiver $i$ knows the positions
$`N_i\subseteq[v]\setminus\{i\}`$. A storage set is a set of tuples on which
each letter is a function of its indicated neighbors. In the groupcast variant
there may be several requests $`i\leftarrow N_{ij}`$ and **each** must
hold. Unless stated otherwise there is at least one request per position
and no side list contains the requested position.
Write $`A_G(\mathbf l)`$ for its maximum size at coordinate bit lengths $`l_i`$,
$`A_t(G)`$ at equal lengths, and $`A_0=1`$. Put

```math
S_G(\mathbf x)=\lim_t t^{-1}\log A_G(\lfloor t\mathbf x\rfloor),\qquad
 B_G(\mathbf x)=\sum_i x_i-S_G(\mathbf x),\qquad
 \gamma=S_G(\mathbf1),\qquad \beta=v-\gamma.
```

Concatenation and rounding down give superadditivity, hence the limit is a
supremum [Fekete]. Increasing one length by $d$ increases $`\log A`$ by between $0$ and
$d$: pad, or freeze the extra bits on a largest class. Thus the limits hold
along all converging length ratios, are homogeneous, and $`B_G`$ is nondecreasing
and 1-Lipschitz in the sum norm. In a nonempty instance with a request for each
position, $`1\le\beta\le v`$ by dropping one recoverable coordinate. Disjoint
unions multiply $A$ and add $`\beta`$ by projection and products.

**Classical covering argument with finite constants.** Let $`M=2^{\sum l_i}`$,
$`A=A_G(\mathbf l)`$, $L=2^b$, and $`P_I^{\ast}(\mathbf l,b)`$ be the optimal index
success with $b$ broadcast bits. Then

```math
\tfrac12\min(1,LA/M)\le 1-(1-A/M)^L\le P_I^*(\mathbf l,b)
 \le\min(1,LA/M).                                                   \tag{1}
```

Every successful broadcast fiber is storage. Conversely choose $L$ independent
uniform XOR translates of a largest set; the middle expression is the expected
covered fraction. A receiver uses the translate label to shift its side data
and undo the shift of its answer. Use $`1-e^{-z}\ge z/(1+z)`$ for the first
inequality. Taking $`\lceil(M/A)(1+\ln M)\rceil`$ translates leaves fewer than
one uncovered point in expectation. Thus the shortest perfect broadcast length
$`\ell_t`$ at equal widths satisfies

```math
D_t:=vt-\log A_t(G)\ \le\ \ell_t\ \le\ \min\{vt,D_t+O(\log(t+1))\}.
```

In particular $`\ell_t/t\to\beta`$ and the two asymptotic broadcast costs agree
[AK, LE]. If projection on a fixed list of coordinates is injective on every
storage set, shifts supported on its complement are **disjoint**: an intersection
first identifies the original row, then the shift. Thus the upper count $LA$
is attained for any $L$ up to the size of the complementary alphabet product.
This packing works also over $q$ letters by cyclic shifts.

**Entropy version.** Let $K$ be the closure of finite joint entropy vectors
on the indicated variables. It is a convex cone: independent products add,
and a common flag of probability $`\lambda/n`$ selecting $n$ copies instead
of constants implements scaling by $`\lambda`$ up to $`h_2(\lambda/n)`$ on each
nonempty set. Conditioning a profile on further variables also gives a
profile in $K$ by averaging and closure. Write $`h(i\mid J)`$ for an increment.
Two useful inequalities are

```math
\begin{align}
 H(X\mid U)-\sum_i H(X_i\mid U,X_{N_i})&\le\log A_t(G),             \tag{2}\\
 h(i)\le b_i+s,\quad h(i\mid N_{ij})\le b_i\ \text{for all }i,j
 &\ \Longrightarrow\ h([v])\le\sum_i b_i+s\gamma(G).              \tag{3}
 \end{align}
```

In (2) each $`X_i`$ is a $t$-bit word; no independence is required. At $U=u$
draw local prediction table entries independently from their conditional laws.
The probability of getting $x$ right is $`w(x)=\prod_i P(x_i\mid u,x_{N_i})`$.
The sum of these probabilities is at most $`A_t`$. Apply Jensen to
$`\log(w(X)/P(X\mid u))`$ on the support, then average over $u$.

For (3), $`b_i,s\ge0`$ and the profile is in $K$. Approximate by a rational
law with arbitrarily small slack. In a joint type [CK] of length $n$ divisible by
its denominator, there are $`2^{nh([v])-o(n)}`$ tuples, at most $`2^{n(b_i+s)}`$
marginal words and at most $`2^{nb_i}`$ words on each conditional list at $i$.
These are multinomial bounds, with slack absorbed into the budgets. Pad the
marginals and randomly partition into $`2^{\lceil nb_i\rceil+c}`$ equal bins of
size $`2^{\lceil ns\rceil}`$. Two distinct words collide with probability at
most the reciprocal of the bin count. Take $2^c$ at least twice the total
number of requests. By a union bound at least half the tuples can be retained
without competitors on any list. Freeze a largest joint bin and relabel
within bins. This gives exact storage with log loss at most
$`1+\sum_i(\lceil nb_i\rceil+c)`$ in addition to the type overhead. Divide by
$n$ and remove the slack. This argument pays the **largest**, not the sum,
of the request costs at a position.

The same type argument gives the exact weighted identity (compare the
closure formulation [Gad, KT])

```math
S_G(\mathbf x)=\max\{h([v]):h\in K,\ h(i)\le x_i,\
                             h(i\mid N_{ij})=0\ \forall i,j\}.       \tag{4}
```

For the lower bound use the preceding bin proof with individual residual
widths $`x_i`$ and conditional costs tending to zero, then use continuity.
The reverse follows from uniform storage laws, normalization and compactness
under the singleton caps. These statements concern closure **before**
imposing the constraints, not finite realizability of an optimizer.

For vector-linear coding over a fixed finite field, count dimensions in
field symbols. A broadcast kernel is storage and a storage subspace gives a
quotient encoder; local linear recovery extends from the subspace. Write
$`\gamma_F,\beta_F`$ for the resulting limiting dimension and cost. For (3)
with rank profiles use many direct sums, restricting each coordinate to a
random subspace of codimension $`\lceil nb_i\rceil+c`$ or to zero if smaller.
Every nonzero difference possible at zero side data survives with probability
at most $`|F|^{-\lceil nb_i\rceil-c}`$ in the former case; a union bound excludes
all such differences. The loss is at most the sum of codimensions. Conditional
dimensions are dimensions on kernels. This does not replace a general
successful set by a subspace.

### 1.1. An arbitrary noiseless DAG

Let $N$ have $k$ sources and $m$ edges. Form $`J_N`$ with a position for each
message and edge. An edge knows all words entering its tail and any message
there; a message knows the words entering its terminal. Call these sets $`D_j`$.
Use widths $`(\mathbf u,t\mathbf1_m)`$. Then

```math
\begin{split}
 P_N^*(\mathbf u,t)&=2^{-\sum_i u_i} A_{J_N}(\mathbf u,t\mathbf1_m),\\
 E_N(\mathbf x)&=\sum_i x_i-\max\{h(\mathrm{all}):h\in K,\
       h(j\mid D_j)=0,\ h(e)\le1,\ h(i)\le x_i\},\\
 E_N(\mathbf p/q)&=\frac{\beta(J_N(\mathbf p,q))-qm}{q}.           \tag{5}
 \end{split}
```

The caps in the middle line are on edges $e$ and messages $i$, respectively.
In the last line split each message into $`p_i`$ and each edge into $q$ equal
coordinates, replacing each known position by its full bundle, with **no**
sibling knowledge; omit zero bundles. Use cost zero for an empty graph.

Append the edge words to every winning input. This is storage. Conversely,
extend the local storage rules arbitrarily off their domains and evaluate in
topological order. The message projection is injective and all projected rows
win. This is the guessing-game argument [Riis]; the normalization is by the
message cube alone. Now use (4) and, at rational rates, group the bundles
at widths divisible by $q$. The increment bound extends the result to all
converging sequences. Concatenation gives convexity, and

```math
[\sum_i x_i-m]_+\le E_N(\mathbf x)\le\sum_i x_i .
```

The exponent is nondecreasing and 1-Lipschitz in the sum norm. By acyclicity
the total entropy in (5) is that of the messages. A maximum entropy of
$`\sum x_i`$ forces independence and all prescribed message entropies. Therefore

```math
\mathcal R_0\subseteq\mathcal R_{\rm av}\subseteq
 \mathcal R_{\rm out}=\{\mathbf x:E_N(\mathbf x)=0\}.              \tag{6}
```

Here $`\mathcal R_{\rm out}`$ is precisely the closure-first entropy outer
region. If source entropies are allowed to exceed the requested rates,
apply (5) at the actual entropy vector and then use monotonicity; projection
limits follow by continuity. The vanishing-error characterization
[YYZ; CG, Theorem II.1, (22)]
imposes independence and local encoding **before** closing the conic hull,
then imposes recovery. The outer bound [Yeung; CG, Corollary II.1, (23)]
imposes all three conditions **after** closure.
The colocated-source theorem [CG, Theorem III.1] is not a theorem for
arbitrary separated sources. Success $`2^{-o(t)}`$ need not supply a large
Cartesian product of winning inputs. We do **not** infer operational
achievability from (6) in general; compare [KK].

For linear encoders and decisions the analogous exponent, defined by
minimum codimension of a winning subspace, satisfies

```math
[R-C_F(N)]_+\le E_{N,F}(R\mathbf1)\le k[R-C_F(N)]_+.            \tag{7}
```

Indeed a codimension $d$ subspace intersects each length $u$ message axis
in dimension at least $`[u-d]_+`$. Their direct sum still wins. Conversely
start with perfect codes and append guessed zeros to each message. This also
explains why the corresponding all-DAG linear calculation cannot simply be
reused for nonlinear codes.

**A constructive lower certificate without assistance.** A width $t$ block
of joint error $`p<\delta<1/4`$ certifies the achievable average-error vector

```math
R_i=\frac{[(1-2\delta)u_i-h_2(2\delta)]_+}{t}.                 \tag{8}
```

Over $a$ repetitions use a separate outer code for each source of distance
$`>2\delta a`$. Greedy deletion of Hamming balls [Gilbert] gives (8) in the limit.
Independently permute each inner alphabet in each repetition and invert at
the sinks. For each fixed outer tuple the error indicators over the random
permutations are independent with mean $p$. The probability of more than
$`\delta a`$ bad positions tends to zero. Average over tuples and fix the
permutations. A zero-rate coordinate uses a singleton before permutation.
Enumerating finite tables and rational $`\delta`$ gives all strict lower
estimates in the limit, as $`\delta,p\to0`$ along reliable codes. For zero
error enumerate perfect blocks directly. Neither procedure gives a general
stopping rule for an upper estimate.

**A baseline with a guaranteed factor.** For $k$ demands let $`\lambda_i`$
be the individual minimum cuts. Then
$`\min_i\lambda_i/k\le C_{\rm rout}\le C\le\min_i\lambda_i`$:
schedule the $k$ individual maximum flows in equal time shares. More
generally $`\mathbf R/k`$ is routable whenever $`0\le R_i\le\lambda_i`$.
The fractional multicommodity flow LP can only improve the guarantee.
This is an elementary classical comparison [FF], not a constant-factor
claim for unbounded $k$. In the different model of a **single** origin
for all private messages, a common supersink with capacities $`R_i`$ from
the individual terminals gives an exact test: all of those arcs must be
saturated. A deficient cut violates a demand cut, and flow decomposition
routes the messages. No such identification of sources is used in (5).

### 1.2. What positive-rate coordination buys

For rational $`\rho>0`$ give each new source two separate links of integral capacity $`L>m+\rho`$
to its old site and to a collector. The collector sends **one** transcript
of rate $`\rho>0`$ to a fan-out serving all old source sites and sinks.
For $`\max_i x_i\le L`$ the resulting graph satisfies

```math
E_{N^\rho}(\mathbf x)=[E_N(\mathbf x)-\rho]_+,\qquad
 \mathcal R_0=\mathcal R_{\rm av}=\mathcal R_{\rm out}
       =\{\mathbf x\ge0:E_N(\mathbf x)\le\rho\}.                 \tag{9}
```

Fixing the transcript leaves an unassisted code on the inputs winning
with that transcript; sum over its at most $`2^{\lfloor\rho t\rfloor}`$
values. Conversely use that many independent translates of a maximum
winning **message** set, notifying encoders as well as decoders of the
chosen shift. The coverage calculation (1) proves the exponent. For
$`E_N<\rho`$ the perfect cover fits eventually. At equality shrink the rate
vector toward zero and use convexity. No point beyond the feed caps was
lost: the old edge words and the transcript identify a successful tuple.
In particular the common capacity is the unique $s>0$ with
$`E_N(s\mathbf1)=\rho`$. Convexity through zero and the volume bounds give

```math
\rho/k\le s\le(m+\rho)/k,\qquad
 |R-s|\le\frac{m+\rho}{k\rho}|E_N(R\mathbf1)-\rho|.
```

This is a bisection algorithm **given** index cost evaluations by (5);
use a certified sign or stop on a small residual. As $`\rho\downarrow0`$
the roots approach the outer common rate, not a proved general formula
for the unassisted operational rate.

## 2. A panel with separate sources

For $`N(G,h)`$, source $i$ has one edge to its private splitter. Each splitter
feeds the encoder and each terminal for which its letter is side information.
The encoder sends $h$ unit words to a fan-out which sends $h$ words to each
terminal. There are no other links. The simple subdivision has depth six;
alternatively use $h$ separate one-input relays from the encoder to all
terminals, giving depth four. Both implementations have the same finite
optimum. With $`l_i=\min(u_i,t)`$ and $`y_i=\min(x_i,1)`$,

```math
\begin{split}
 P_N^*(\mathbf u,t)&=2^{-\sum_i(u_i-l_i)}P_I^*(\mathbf l,ht),\\
 E_N(\mathbf x)&=\sum_i[x_i-1]_+ +[B_G(\mathbf y)-h]_+,\\
 \mathcal R_0=\mathcal R_{\rm av}=\mathcal R_{\rm out}
   &=\{\mathbf x\in[0,1]^v:B_G(\mathbf x)\le h\},\\
 C_0=C_{\rm av}&=\min(1,h/\beta),\qquad
 E_N(R\mathbf1)=v[R-1]_+ +[\beta\min(R,1)-h]_+.               \tag{10}
 \end{split}
```

This is a **multiple-unicast DAG** built from a single-unicast *index*
instance; it is not the one-message max-flow theorem.

**Proof.** Broadcast the ordered words **leaving the encoder**, not one
terminal's observation. A receiver with its indicated side messages can
simulate its bypasses, the fan-out and all final recodings. For an overlong
source label the image of its first-edge map injectively by $t$ bits; for
short sources retain their original letters. Winning tuples inject into
these label vectors because all decisions factor through the first edges.
Expand valid labels, simulate the network, and relabel each terminal's
estimate. No uniformity of actual labels was assumed. In reverse send
prefixes, run the index code, and guess all discarded suffixes as zero.
Exactly one suffix tuple wins per winning prefix. Apply (1), then use a
**perfect** cover with $`o(t)`$ extra edge width for achievability at the
boundary. For $h=0$ the only reliable vector is zero, since
$`B_G(\mathbf x)\ge\max_i x_i`$ by puncturing. This proves (10).

At positive common demand and error tolerance $p<1-2^{-v}$ the minimum width for $h>0$
is $`\max(u,\lceil b_p(u)/h\rceil)`$, where $`b_p`$ is the finite minimum
index length at that error: even $u=t+1$ limits success to $2^{-v}$.
A broadcast with success $s>0$ and
$`b-\log s<hu`$ certifies perfect matched blocks at every sufficiently large
multiple of $u$: power a largest successful fiber and absorb the logarithmic
cover overhead. Strict slack is essential to this argument.

**Helper to sinks only.** Here a helper seeing all messages can send just
to the sinks at rate $`\rho\ge0`$. The exponent is $`[E_N-\rho]_+`$ and both
regions are $`E_N\le\rho`$. Spend its bits on discarded suffixes first and
then on the prefix broadcast. This attains the exponent by (1) and the
boundary by perfect covering and a vanishing rate backoff. The converse
fixes the helper transcript. The same converse applies to arbitrary added
acyclic links of total budget $`\rho t`$ bits, so sublinear extra traffic
does not enlarge either region here. The exact helper cost at all unit
rates is $`[\beta-h]_+`$. In contrast, (9) tells the old encoders the shift.

**Computable comparisons.** Routing gives exactly $`\min(1,h/v)`$ since
every demanded path uses the panel. For $0<h<v$ it is optimal iff $G$ is
acyclic: a cycle stores a free common word, whereas successive recovery in
an acyclic graph forces every coordinate constant. A perfect broadcast of
length $`\ell`$ gives the actual code rate $`u/\max(u,\lceil\ell/h\rceil)`$
for $h>0$; repetitions can remove lane rounding. A cost estimate is not
itself a code. For example the classical polynomial upper estimate
$`\beta\le\tau\le O(v\log\log v/\log v)\beta`$ of [BKL, Theorem 2]
gives a lower estimate $`\min(1,h/\tau)`$ within the same factor, not a new
index approximation theorem.

For a separate LP benchmark replace $K$ by polymatroids (normalized,
monotone submodular functions). Maximize storage rank with singleton caps one
and the recovery equations to get $`\gamma_{\rm PM}`$, and write
$`b=v-\gamma_{\rm PM}`$. The **full** Shannon LP on sources and edges has
value $`\min(1,h/b)`$ on the common ray. Conditioning on the panel and
dividing by the common source rank gives the converse. Conversely for an
optimal storage rank $r$ and $`s=\min(1,h/b)`$ use on source subset $S$
and lane subset $T$

```math
p(S,T)=\min\{s|S|+|T|,\ s(b+r(S))\}.
```

The difference $`d(S)=s(b+r(S)-|S|)`$ decreases to zero. A lane increment
is $`\min(1,[d(S)-|T|]_+)`$, a source increment
$`\min(s,sr(i\mid S)+[d(S)-|T|]_+)`$. They are nonnegative and decreasing.
All lanes together reveal the second branch of the minimum. Name feeds
and copies by their source or lane, taking unions of names. This realizes
every local constraint in a single polymatroid, **not** necessarily a code.

**Two tools for comparing the LP with codes.** First, (3) also holds
for a polymatroid $h$ with $`\gamma_{\rm PM}`$ on the right. For $s=0$
use subadditivity. Otherwise, on the position set $V$ put

```math
g(S)=\sum_{i\in S}(s+b_i)+h(V\setminus S)-h(V),\qquad
 g'(S)=\min_{T\subseteq S}\{g(T)+s|S\setminus T|\}.
```

Complementing the increments of $h$ against their caps gives a
polymatroid. The minimum is monotone by deleting a new element from
a minimizer, and submodular by taking unions and intersections of
minimizers. Its increments are at most $s$. For each request
$`i\leftarrow N`$, the increment of $g$ at $i$ over $`V\setminus(N\cup\{i\})`$
is at least $s$, hence the corresponding increment of $g'$ equals $s$
whether or not a minimizer includes $i$. Thus
$`|S|+(g'(V\setminus S)-g'(V))/s`$ is feasible storage rank. This gives
$`s\beta_{\rm PM}\le g'(V)\le g(V)`$, as needed.

Second, if two polymatroids $`r_1,r_2`$ on $`V_1,V_2`$ agree on a **modular**
restriction $w$ on $`I=V_1\cap V_2`$, join them by

```math
r(S)=\min_{T\subseteq I}\left\{
 \sum_{j=1,2} r_j((S\cap V_j)\cup T)-w(T)\right\}.
```

The other term covers $`w(T)`$ when restricting to one side, with equality
at $`T=S\cap I`$. Monotonicity is immediate and submodularity follows by
union and intersection of minimizers since the weights cancel. In
particular one element can be split into independent pieces of prescribed
ranks adding to its rank: join on it a model in which it names the tuple
of pieces. Names of tuples are evaluated by unions. There is no analogous
unrestricted gluing step for almost-entropic profiles.

**Ordered products.** In the lexicographic product a receiver knows
its inner sides together with whole outer neighboring blocks; the
classical cost is $`\beta(G\circ H)=\beta(G)\beta(H)`$ [AKP]. Requiring
the two kinds of recovery **separately** instead multiplies $`\gamma`$:
each inner projection is storage and is determined by its outer sides;
conversely embed an outer letter in an inner storage set. Round its
log size up in the converse and down for the code.

More generally put a system $`H_i`$ of order $`m_i`$ on each of $d$ axes.
At a position of the product a side on axis $i$ fixes the earlier
coordinates, uses any one specified request at coordinate $i$, and
leaves later coordinates arbitrary. Impose recovery from the union of
these sides for every set of axes accepted by an increasing Boolean
function $`\phi`$ and every choice of the respective requests. In each
of the ordinary, fixed-field and polymatroid models, write $`z_i`$ for
the corresponding cost divided by $`m_i`$. The normalized cost is exactly

```math
\Pr\{\phi(J)=1\},\qquad \Pr\{i\in J\}=z_i
                 \quad\text{independently}.                    \tag{10a}
```

Constant zero imposes nothing; constant one includes empty sides. With
identical factors and threshold $k$ the result is a binomial upper tail.
This is an evaluation of the **product given the factor costs**, not an
algorithm for the latter. For groupcast factors use the conversion to
one request per receiver in Section 6.1 before building a panel.

For the converse split into blocks along the first axis. Let $A,D$ be
the inner storage optima per unit width with that axis respectively
absent and present, $`A\ge D`$. Block ranks are at most $A$. Given any
one outer side, each conditional block satisfies the second set of
inner recoveries, so has rank at most $D$; use (4), zero fibers of
subspaces or conditioning of polymatroids. Apply (3) to the blocks
with costs $D$ and residual $A-D$. The total is at most
$`m_1D+\gamma(H_1)(A-D)`$ in the chosen model. Taking normalized
complements gives the recursion in (10a).

For attainment, complete a perfect broadcast on $`\ell`$-bit letters by
the within-fiber index. Its two parts have lengths
$`\beta\ell+o(\ell),\gamma\ell+o(\ell)`$; in a field use complementary
measurements. Starting with the raw letter in dimension zero, produce
this complete description **recursively** in every inner block.
For each inner segment labeled by a subset $J$ of the remaining axes,
apply the outer broadcast and completion across blocks, labeling the
two parts $`J\cup\{1\},J`$. Send only accepted segments. If $`\phi(J)=1`$
both parts are sent and that segment is recovered everywhere. If the
request uses axis one, its neighboring blocks supply the side segments,
so the broadcast alone suffices whenever $`\phi(J\cup\{1\})=1`$.
This gives all inputs to the required inner decoder. There are finitely
many segments for fixed axes; sublinear segments can be sent raw.
The relative lengths multiply. Exact finite optima also compose after
clearing denominators: in an attaining perfect block the volume bound
forces all fibers to have the same size.

For the LP, a unit storage rank $r$ on $m$ positions gives independent
units $`X_i`$ and one broadcast $B$ by
$`h(X_S,B)=m-r([m])+r(S)`$, $`h(X_S)=|S|`$. These increments decrease and
give every recovery. Adjoin an independent element of rank $`r([m])`$,
then truncate total rank at $m$. Truncation preserves diminishing
returns. The two description parts are now independent and mutually
determining with the input tuple. Join the inner and outer models
on the independent inner description parts as above. This proves LP
attainment, without asserting the existence of corresponding codes.

**Values which can actually be computed.** If $a$ is the largest acyclic
induced order and $`\theta_f,\theta`$ the fractional and integral covers by
mutually informed cliques, then

```math
a\le b\le\beta\le\theta_f\le\theta .
```

The complement of an acyclic set determines the tuple by successive
recovery. For the code clear denominators, trim excess by moving weight
to subcliques, and send one sum per clique occurrence. Thus
$`\min(1,h/\theta_f)`$ is achievable and $`\min(1,h/a)`$ is an upper bound.
Neither combinatorial optimization is claimed polynomial in general.

For one lane, the rational common capacities for nonempty $G$ are
**exactly** $1$ and the rationals in $(0,1/2]$. A missing arc gives
$`a\ge2`$; otherwise one sum suffices. To realize $q/n$ with $`2q\le n`$,
$`q\ge1`$, use the classical neighboring-antidote instance
[MCJ, Theorem 5]: know the other positions at cyclic distance $<q$.
Use all cyclic length $q$ intervals as cliques, one distinct bit per
occurrence. For the matching LP bound take an optimal storage rank $u$
and the complementary rank
$`p(S)=|S|+u(S^c)-u([n])`$. Its increments are in $[0,1]$ and decrease;
recovery gives $`p(i\mid J_i)=1`$ for the missing other positions $`J_i`$.
Average over rotations. The resulting ranks $`h_d`$ of successive intervals
are concave in length by submodularity and $`h_1=1`$. Here $`J_i`$ is a
length $a'=n-2q+1$ interval; adjoining $i$ fits within length $a'+q$.
Thus $`h_{a'+q}-h_{a'}\ge1`$, so every earlier increment is at least
$1/q$ and $`b=h_n\ge 2+(a'-1)/q=n/q`$. This proves coincidence with the
full edge LP. When $`q\nmid n`$, even the two flanks are strict:
$`a=\lfloor n/q\rfloor`$ by cyclic spacing, $`\theta=\lceil n/q\rceil`$
by partitioning into intervals and using the integral lower bound.
Finally scaling **every** edge by $p$ scales capacity and the LP by $p$
(bundle all corresponding words; repeat blocks to clear divisibility).
Hence every positive rational $p/q$ occurs on a simple unit DAG by
scaling the one-lane panel with $q$ positions and no sides. These are
realizations, not a rationality assertion for all DAGs.

There is also a low-degree implementation of the **linear** guarantee.
For $`v,h\ge2`$ put a binary copying tree after each source's first edge,
with a leaf per lane and side. In each lane merge the contributions by a
binary tree, send one word, then fork it to the terminals. Merge all
inputs of each terminal by its own tree ending in one edge. Use separate
trees with balanced depths; internal vertices have total degree three.
Linear maps are sums of separate input contributions. Apply the maps at
the leaves and add partial sums, so every vector-linear broadcast fitting
the budgets works at the same widths. Conversely the raw panel still
simulates the network, including the bounded first exits. The common
capacity lies between $`\min(1,h/\beta_F)`$ and $`\min(1,h/\beta)`$ at
logarithmic depth. There is no claim that an arbitrary nonlinear map
factors through the merge trees.

## 3. Two independent unicasts

### 3.1. The unpadded comparison and its sharp constants

In $`T(G,h)`$, sources $A,B$ send $v$ words each to private splitters,
$`X_i(A),Y_i(B)`$. Feed the $X$'s to the panel encoder as in Section 2.
At position $i$ use one common mixer word and two separate final processors:

```math
W_i=f_i(U,X_{N_i},Y_i),\qquad
 P_i=p_i(W_i,Y_i),\qquad Q_i=q_i(W_i,X_i).                     \tag{11}
```

Here $U$ is the $h$-word raw panel, and the two terminals see $P$ and $Q$,
respectively. Both uses of $`W_i`$ pass through the same unit word. In the
depth-five version $`T_5`$ let $A$ supply the panel relays directly, so
$`U=U(A)`$ need not factor through $X$. The remaining layers are splitters
and relays, mixers, $W$ splitters, final processors, sinks. This is a
butterfly construction in the spirit of [KATW]; their exact finite reduction
is not an unrestricted asymptotic converse for (11).

Let $`e=[\beta(G)-h]_+`$. For **each** operational convention on either graph,

```math
e/4\le v-C_2\le e,\qquad e/2\le 2v-C_{\Sigma,2}\le e .          \tag{12}
```

Thus the full pair is in either closure iff $`\beta\le h`$. These are **bounds**,
not a general unpadded region or a general zero/average-error equivalence.

**Counting converse.** On the successful pairs $`\mathcal S`$ set
$`d=\prod_i|\{x:q_i(W_i,x)=Q_i\}|`$. The pair $`(W,Q)`$ identifies the messages:
$Q$ gives $B$, hence $Y$, then $W,Y$ give $P$ and $A$. At fixed $W$ the sum
of $d$ over all $Q$ is $2^{vt}$. Thus $`\sum_{\mathcal S}d\le2^{2vt}`$.
Now fix $`(U,Q)`$. The successful $X$ vectors in this class are distinct:
$Q$ gives $Y$, and $U,X,Y$ compute $W$. Predict each $`X_i`$ from its
neighbors by forming $`W_i`$ and choosing a uniform preimage of $`Q_i`$
independently per local table entry. Fill empty lists arbitrarily. A winning
pair survives with probability $1/d$; for fixed predictions the surviving
$X$'s are storage. Hence

```math
\sum_{\mathcal S}1/d\le 2^{(h+v)t} A_t(G),\qquad
 |\mathcal S|^2\le 2^{(3v+h)t} A_t(G)\le 2^{(4v+h-\beta)t}.     \tag{13}
```

The last step uses Cauchy-Schwarz and $`\log A_t\le t\gamma`$. In $`T_5`$
the second injection is **within** a class; $`(X,Q)`$ alone need not suffice.
The individual ceilings $v$ follow by fixing the other message and counting
terminal words. Since $`\log|\mathcal S|=u_A+u_B+\log P`$, this even bounds
the zero-exponent region.

There is a stronger finite comparison at the full corner for the original
$T$, where $`U=U(X)`$:

```math
P_I^*(t\mathbf1,ht)\le P_T^*(vt,vt;t)\le\sqrt{P_I^*(t\mathbf1,ht)} .
```

Use the full-width XOR protocol for the first inequality. For the second,
fix $Q$ and use $`X\mapsto U(X)`$ as the index encoder. The random predictors
above are now index decoders with $Q$ hardwired. Winning $X$'s at this
$Q$ are distinct even across $U$. The sum over $Q$ of expected correct
counts is at least $`\sum_{\mathcal S}1/d\ge|\mathcal S|^2/2^{2vt}`$.
Average over $2^{vt}$ choices and divide by $2^{vt}$. In particular the
finite perfect tests coincide. This argument does not require, or give,
$`U=U(X)`$ in $`T_5`$.

**Code.** In a shortest perfect width $t$ broadcast, fix $`[\ell_t-ht]_+`$
bits on a largest class. At least $`2^{vt-[\ell_t-ht]_+}`$ choices of $X$
remain and all $vt$ bits of $Y$ are free. The first source alone chooses
the $X$ tuple. Each mixer decodes $`X_i`$ and sends $`X_i+Y_i`$; the arms
subtract the corresponding side word. This approaches $`(v-e,v)`$, proving
(12). One cannot fix a joint high-density class of two separate messages
and count it as a product codebook.

**Sharpness.** With no side information, given $B$ the first decision uses
$A$ only through $U$, so the larger losses in (12) are attained. For the
smaller losses take the acyclic five-position instance with side sets
$`\varnothing,\varnothing,\{2\},\{1\},\{3\}`$ and $h=1$. Then $`\beta=5`$.
Over the binary field send

```math
X=(a,d+r,b,a+r,b),\quad Y=(i,0,j,k,l),\quad U=X_2+X_1+X_4=d,
 \quad W=(0,d,r,a,b)+Y.
```

Take $P=W-Y$ and subtract $X$ from $W$ only at $2,4,5$ for $Q$.
This gives $`Q=(i,r,r+j,r+k,l)`$, a perfect $`(4,4)`$ code. In particular
the constants $1/4,1/2$ cannot be increased. With $`j\ge1`$ disjoint copies
of this index component added to $G$, $b+5j$ lanes and $`b+3j\ge v`$, the
two optima are $`n-e_b/4,2n-e_b/2`$ where $n=v+5j$ and $`e_b=[\beta-b]_+`$.
Run the old tracks at full rate with broadcast cost $`B\le v`$ approaching
$`\beta`$. Use the one-lane code on each added component for fraction
$`[B-b]_+/(4j)`$ and send all five first words otherwise; clear denominators.
Equation (13) gives the reverse bounds. The next construction gives more
than these two optima.

### 3.2. The full padded region and a uniform finite-block estimate

Choose integers $`b,j\ge0`$ with $`2j\ge v-b`$. Append a **disjoint** component
$`D_s`$ on $s=1+2j$ positions in order $`0,L_1,R_1,\ldots,L_j,R_j`$; each
knows all earlier positions of this component. Use $T$ or $`T_5`$ on the
union with $b+s$ lanes. Put $n=v+s$ and $`e_b=[\beta(G)-b]_+`$. Then

```math
\boxed{\ \mathcal R_0=\mathcal R_{\rm av}=\mathcal R_{\rm out}
   =\{(R_A,R_B)\in[0,n]^2:R_A+R_B\le 2n-e_b/2\}\ }.             \tag{14}
```

The ordinary cut square is $[0,n]^2$. The common and sum capacities are
$`n-e_b/4`$ and $`2n-e_b/2`$. At edge width $t$, put

```math
N=nt,\quad g=[D_t-bt]_+/2,\qquad
 Z=\max\{0,u_A-N,u_B-N,u_A+u_B-2N+g\}.
```

One has

```math
\boxed{\quad (7/12)\,2^{-Z}\le P^*(u_A,u_B;t)\le 2^{-Z}\quad}   \tag{15}
```

and the **exact exponent** is

```math
\max\{0,R_A-n,R_B-n,R_A+R_B-2n+e_b/2\}.                       \tag{16}
```

The $7/12$ is a certified uniform lower factor, not an asserted optimum.
Replacing $`D_t`$ by $`t\beta`$ inside (15) is not justified.

**Converse and cuts.** The added letters are successively constant in
storage. Equation (13) therefore bounds the successful count by
$`2^{2N-(D_t-bt)/2}`$, while $`(W,Q)`$ contributes a bound $2^{2N}$.
The individual counts give the other two terms of $Z$. For the first
cut use a panel path to each old position, a side path from each added
splitter to the next mixer and a panel path from the last to the first;
$`b+s\ge v+1`$. For the second use the $Y,W,Q$ paths. For a joint cut use
the disjoint cross paths $`X\to Q`$ and $`Y\to P`$ at all positions. These
are cut witnesses, not simultaneous routes of the demands.

**Constructive proof.** Work one binary plane at a time. A pair is idle,
charged to $`A`$ (repeat $`X_R=X_L`$), or charged to $`B`$ (set $`Y_L=0`$).
All other data are free. Write

```math
F_i=\sum_{k\ge i:\, B\ {\rm charged}}(X_{L_k}+X_{R_k}),\quad
 F_{j+1}=0,\qquad U_0=X_0+F_1 .
```

Send just $`U_0`$ and the two raw $X$ symbols of each idle pair on the
padding part of the panel. Form $W=Z'+Y$ and $P=W-Y$ using this table:

| Position | $Z'$ | $Q$ |
|---|---|---|
| $0$ | $`U_0`$ | $`W_0-X_0`$ |
| Idle | $`(X_L,X_R)`$ | $`(W_L-X_L,W_R-X_R)`$ |
| Charge $A$ | $`(0,X_L)`$ | $`(W_L,W_R-X_R)`$ |
| Charge $B$ | $`(F_i,X_L)`$ | $`(W_L,W_R+X_R)`$ |

A charged left mixer can compute its suffix from $`U_0`$ by subtracting
$`X_0`$ and all earlier contributions. Both sinks see $`F_i`$ at the left
of each $B$ pair; the suffix is unchanged elsewhere. The first sink
recovers $`X_0=U_0-F_1`$ and $`X_R=F_i-F_{i+1}-X_L`$ there. The second
subtracts $`F_1`$ at the guard and $`F_i-F_{i+1}`$ on the corresponding
right positions. The other free letters are exposed directly. Thus
activating $r$ of the $jt$ pair-bit positions, $x$ charged to $A$, gives
lengths $`(N-x,N-r+x)`$ and leaves $bt+2r$ bits for the old broadcast.
The old tracks use full $X,Y$ with the code after (13).

For perfect codes choose $`r=\lceil[\ell_t-bt]_+/2\rceil\le jt`$. Since
$`r/t\to e_b/2`$, every split is obtainable in the limit. Restrict the
message sets for the downward closure. This proves all of (14) by (6)
and the converse, even if $`\beta`$ is not finitely attained.

For finite success the original tracks get at least $`1-\exp(-z)`$ by
(1), with $`z=2^{bt+2r-D_t}\ge4^{r-g}`$. Restriction to smaller independent
alphabets can preserve mean success by averaging. Guessing extra suffixes
costs a factor two per bit. Put $`a=\sum_{i=A,B}[N-u_i]_+`$ and
$`K=\sum_{i=A,B}[u_i-N]_+`$. Charge unused slots first; the minimal number
of guesses is $`K+[r-a]_+`$, whereas $`Z=K+[g-a]_+`$. If $`g\le a`$ choose
$`r=\lceil g\rceil`$ and use $1-e^{-1}>7/12$. Otherwise choose the first
integer $`r\ge0`$ with $`z_0=4^{r-g}\ge39/64`$. Then $`a\le r\le jt`$ and
$`39/64\le z_0\le39/16`$. The ratio to $2^{-Z}$ is at least
$`(1-e^{-z_0})/\sqrt{z_0}`$. The derivative has the sign of
$1+2z-e^z$, so the minimum on this interval is at an endpoint. With
$`P_d(z)=\sum_{i=0}^d z^i/i!`$, rational arithmetic gives

```math
144(P_d(z)-1)^2>49zP_d(z)^2
 \quad\text{at }(z,d)=(39/64,4),(39/16,6).
```

Use $`e^z\ge P_d(z)`$ to conclude (15). Taking limits proves (16).

For a fixed field the same region uses $`\beta_F`$. The signs in the table
are valid in any characteristic. For the converse return to the
$v$-position, $`h`$-lane notation of (11). Let $`H_{\ast}`$ be the dimension
of a perfect message space (or the entropy on the successful pairs).
Then $`H(W,Q)=H(U,X,Q)=H_{\ast}`$ and

```math
H(X\mid U,Q)\ge H_*-(v+h)t,\qquad
 \sum_i H(X_i\mid U,Q,X_{N_i})\le
 \sum_i H(X_i\mid W_i,Q_i)\le 2vt-H_* .
```

Indeed $`W_i`$ is determined by $`(U,Q,X_{N_i})`$ since $Q$ recovers $B$.
The last step uses $`H(X_i,W_i,Q_i)\le2t`$ and subadditivity on $`(W,Q)`$.
Use (3) on the conditional profile with $s=t$ and the local costs,
or its dimension version, to get $`2H_{\ast}\le(3v+h+\gamma_F)t`$
in the linear case. The disjoint padding contributes zero storage
dimension, so the same allocation proves (14) over the field.
Linear encoders with unreliable decisions
cannot evade a nonzero residual dimension: a uniform affine fiber then
has correct probability at most $`1/|F|`$ for that message.

**Changing the slope by replacing positions by cliques.** There is a
second, tunable version. Fix integers $`a\ge1`$, $`b,J\ge0`$ with
$`(a+1)J\ge v-b`$. Put

```math
s=a+(a+1)J,\quad F=G\sqcup D_s,\quad n=a(v+s),\quad
 h=b+s,\quad \lambda=a/(a+1).
```

Replace every position of $F$ by a row of $a$ mutually informed
positions; each also knows the entire rows on its old side list.
Use (11) on this graph, with $h$ lanes. The cut square is $[0,n]^2$.
The three regions in (14) are exactly this square clipped at sum
$`2n-\lambda e_b`$. The common capacity is $`n-\lambda e_b/2`$.
With $N=nt$, $`g=\lambda[D_t(G)-bt]_+`$ and $Z$ as in (15) using
these values,

```math
2^{-Z-2}\le P^*\le2^{-Z}.                         \tag{16a}
```

Thus the exact exponent is (16) with $`\lambda e_b`$ in place of $`e_b/2`$.
For $`a=1`$ use the better (15). For $`a>1`$ cycle within each row for
the first individual cut; the other cut paths are unchanged.

For the converse partition the weight $`d`$ of (13) as $`\prod_{i=1}^a d_i`$
by column. In fact, for **any** set $I$ of positions, fix
$`(U,Q,X_{I^c})`$ and apply the same preimage prediction just inside $I$.
If $`D_t(I)`$ denotes the cost at width $t$ on the induced graph, then

```math
\sum_{\mathcal S}\frac1{\prod_{j\in I}
      |\{x:q_j(W_j,x)=Q_j\}|}\ \le\ 2^{2N+ht-D_t(I)} .
```

There are at most $`2^{ht+N+(n-|I|)t}`$ classes and at most
$`2^{|I|t-D_t(I)}`$ compatible projections per class in expectation.
Each column induces $F$ with $`D_t(F)=D_t(G)+st`$. Apply Holder to the
$a+1$ weights $`d,1/d_1,\ldots,1/d_a`$ whose product is one. Together
with $`\sum d\le2^{2N}`$ this proves the sum count $2^{2N-g}$; use
the individual counts as before. This proof also works in $`T_5`$.

Here is the matching code. Broadcast an old index code on the $v$
row sums, which are independent and uniform before any restriction.
On index success the old mixers subtract their row mates and use
the ordinary sum protocol. In one padding plane let $`S_V`$ be the
sum of the $X$ entries of row $V$. Order the padding rows as $a$
guards $`H_i`$ and then $J$ groups $`(L_p,R_{p1},\ldots,R_{pa})`$.
Slot $`(p,i)`$ uses one left entry $`X_{L_p,i}`$ and the entire right
row $`R_{pi}`$. Either leave it idle, charge $A$ by imposing
$`X_{L_p,i}=S_{R_{pi}}`$, or charge $B$ by imposing $`Y_{L_p,i}=0`$.
All restrictions are internal to a source. Put

```math
\delta_{pi}=S_{R_{pi}}-X_{L_p,i},\qquad
 F_{pi}=\sum_{k\ge p:\,(k,i)\ {\rm charged\ to}\ B}\delta_{ki}.
```

Send $`S_{H_i}+F_{1i}`$ for each guard, every idle right row sum, and
the sum of a left row iff it has an idle slot. In $W=Z'+Y$, use:

* At guard $i$, subtract the other entries of the same row from
  its panel word, giving $`Z'=X+F_{1i}`$.
* At idle entries use $Z'=X$ by subtracting the other row entries.
  At a charged left entry use $0$ on an $A$ charge and $`F_{pi}`$ on
  a $B$ charge; subtract the guard sum and preceding contributions
  from the guard word to obtain the latter.
* At every charged right entry subtract its row mates from
  $`X_{L_p,i}`$, giving $`Z'=X-\delta_{pi}`$.

Use $P=W-Y$ and $Q=W-X$ except that charged left entries send $Q=W$.
Both sinks read each $B$ suffix at its charged left entry, so backward
differences recover the offsets there. On $A$ charges the offset is
zero. Remove the guard offsets and add the right offsets. The first
sink now reconstructs the missing left entries from the right sums;
the second has the left data directly or knows they are zero.

Pack $`r\le aJt`$ charges into whole groups and at most one partial
group. Each saves one right sum and each full group a further left
sum. Thus $`\sigma(r)=r+\lfloor r/a\rfloor=\lfloor r/\lambda\rfloor`$
bits are saved, with **any** split between sources. For perfect codes
take $`r=\lceil\lambda[\ell_t-bt]_+\rceil`$, within budget; pass to
closure as in (14). For success take $`r=\lceil g\rceil`$ instead.
The extra guesses compared with $Z$ cost at most $`\theta=r-g`$ bits
in the logarithm. The old index loss by (1) is at most
$`1+[1-\theta/\lambda]_+`$ since $`\sigma(r)\ge r/\lambda-1`$.
Their sum is at most two. This proves (16a), without estimating
the convergence rate of $`D_t/t`$.

### 3.3. More messages, and a separate variable-rate message

**Any fixed $`r\ge2`$.** Take $q=2ra$ disjoint copies of $G$ with integer
$`a\ge1`$, $`0\le k\le\beta(G)`$ integral, $b=qk$, $`2j=q(v-k)`$,
$`n=q(2v-k)+1`$. Use the $`T`$ implementation of (14). For $`r>2`$ pool the
first $r-1$ sources at its first source and distribute from its first sink. Use $n$
private paths into and out of the pool per pair and $`(r-2)n`$ private
bypass paths between the pool endpoints. The last pair is unchanged.
For $r=2$ use the core. With $`\Delta=\beta(G)-k`$ the two operational
regions and the closure-first outer region are all

```math
\{\mathbf R\in[0,n]^r:\ \sum_i R_i\le r(n-a\Delta)\}.           \tag{17}
```

More precisely (15) holds with
$`Z_r=\max\{\sum_i[u_i-nt]_+,\sum_i u_i-rnt+q(D_t-kt)/2\}`$.
Indeed initial outputs identify successes; fixing the bypass gives (13)
per class and at most $`2^{(r-2)nt}`$ classes. Conversely cap all lengths at
$nt$ by guessing suffixes; bypass as much as possible of the first pool,
then apply (15) to the residual and the last message. Since
$`q(D_t-kt)/2\le nt`$, the resulting exponent charge is exactly $`Z_r`$.
Explicitly put $N=nt$, $`J=(r-2)N`$, $`w_i=\min(u_i,N)`$ and
$`g=q(D_t-kt)/2`$. The core lengths are $`[\sum_{i<r}w_i-J]_+,w_r`$,
both at most $N$. If the first is zero no extra guesses are needed
since $`g\le N`$; otherwise the extra charge is $`[\sum_iw_i-rN+g]_+`$.
Thus the limit exponent is
$`\max\{\sum_i[R_i-n]_+,\sum_i R_i-r(n-a\Delta)\}`$.
The zero set is (17) by (6); $`ra\Delta\le q(v-k)/2\le n`$.
The same allocation with (14) gives perfect achievability in closure.
For the cut use private bypasses for up to $r-2$ separated first pairs
and the core cut paths for the rest. The symmetric loss $`a\Delta`$ is
absolute, not a uniform relative separation.

**A different three-source transfer.** Take a single-unicast index instance $H$ on $v$
old positions of width $t$ and one distinguished position of width $w'$.
Use the two-source core with $s=1+2j$ padding positions and $b+s$ lanes.
Add a separate source $S$ with one $t$-bit exit to a splitter supplying the
encoder and exactly the mixers knowing $S$. Its terminal sees the panel and
its own indicated old sides. The other side sets on old positions are as in
$H$. Let $n=v+s$, $`w'=\min(u_S,t)`$, and

```math
D_{t,w'}=vt+w'-\log A_H(t\mathbf1_v,w'),\qquad
 F(r)=[B_H(\mathbf1_v,r)-b]_+ .
```

Assume $b,j$ are nonnegative integers and $`D_{t,w'}\le(b+2j)t`$
for every $t$ and $`0\le w'\le t`$; $`2j\ge v+1-b`$
suffices. In (15) replace $`D_t`$ by $`D_{t,w'}`$ and add $`u_S-w'`$ to $Z$.
For the **limiting** statements alone it suffices that
$`B_H(\mathbf1_v,1)\le b+2j`$.
Thus the exponent is

```math
[R_S-1]_+ +\max\{0,R_A-n,R_B-n,
             R_A+R_B-2n+F(\min(1,R_S))/2\}.                   \tag{18}
```

Both operational regions and $`\mathcal R_{\rm out}`$ equal its zero set.

Indeed, when $`u_S>t`$ use the old exit word as a new $t$-bit message,
send it unchanged, and apply the old source map to the third terminal's
old estimate. With $A,B$ fixed two winners cannot share that word.
The resulting injection preserves **counts**, not input distributions.
Conversely run the shorter code and guess a fixed missing suffix. Hence
the exact optimum is multiplied by $`2^{w'-u_S}`$, even for a lossy
first edge. At the capped width $`(W,Q)`$ identifies
$A,B$ but has multiplicity at most $2^{w'}$. At fixed $`(U,Q)`$ the winning
$`(X,S)`$ are distinct; the actual third decoder provides the extra storage
recovery. In detail, for $d$ as in (13) the two weighted sums are at
most $2^{2nt+w'}$ and $`2^{(n+b+s)t} A_H(t\mathbf1_v,w')`$,
respectively. The predictors for $X$ use the splitter word computed
from $S$ only where it is known. The third decoder uses $U$ and its
own sides, never the whole $X$ tuple. Hence
$`|\mathcal S|^2\le 2^{(3n+b+s)t+w'}A_H(t\mathbf1_v,w')`$.
Subtract twice the total message length: both copies of $w'$ cancel against
the size term in $`D_{t,w'}`$. Together with the two individual counts
and $`|\mathcal S|\le2^{2nt+w'}`$ this proves the finite upper bound.
Use (1) jointly on the old and third inputs, with the third decoder
using only the indicated sides. Each of the $jt$ pair slots frees two
bits as before. Since $`g_t=[D_{t,w'}-bt]_+/2\le jt`$, the rounding
and alphabet restrictions proving (15) apply verbatim. This proves
the lower bound with $7/12$ as well.

Put $`r=\min(1,R_S)`$. The length-increment bound of Section 1 gives

```math
|D_{t,w'}-D_{t,\lfloor tr\rfloor}|\le|w'-\lfloor tr\rfloor|=o(t).
```

By the very definition of $`S_H`$, $`D_{t,w'}/t\to B_H(\mathbf1_v,r)`$.
This proves (18), including at either width endpoint. For a perfect
code take $`w'=\lfloor tr\rfloor`$ and charge
$`r_t=\min(jt,\lceil g_t\rceil)`$ slots.
A perfect cover costs at most $`D_{t,w'}+O(\log(t+1))`$ bits. If its
length exceeds $`bt+2r_t`$ by $d>0$, run the network at
width $`t+\lceil d/(b+s)\rceil`$: leave the old data and pair assignments
unchanged, zero-pad nonpanel words and use the extra panel bits through
to **all** its recipients. Under the weaker limiting hypothesis
$`[g_t-jt]_+=o(t)`$ by monotonicity and the two-width limit. Thus
$`d=o(t)`$ and the relative dilation vanishes. The exponent proof also
survives: whenever $`g_t>jt`$ activate all slots. This costs no more
guesses than the charge in $Z$; by (1) the old success is at least
$`(1-e^{-1})\,2^{-2(g_t-jt)}`$, using concavity of $1-e^{-z}$ on
$[0,1]$. Only the exponent, **not** the original uniform lower factor,
follows under this weakening. Splitting the charges and restricting the alphabets now
achieves every point in the zero set. No finite attaining index code
or uniform convergence modulus was required.

If $F$ is supplied computably, (18) is computable, and downward rounding of
$`R_S`$ and the sum ceiling gives Hausdorff approximations of the entire
region: $F$ is nondecreasing and 1-Lipschitz, and its sum constraint
can be tightened by $`\epsilon`$ at a cost of at most $`\epsilon`$ in the
first two coordinates combined. This does not supply an exact last zero of $F$.
For $`F(0)=0`$
and rational slack $`0<d\le n`$ in **each** of $`R_A,R_B`$ at their cuts, the
third endpoint is $`\max\{r\in[0,1]:F(r)\le4d\}`$. Use an $`\epsilon`$-mesh,
keeping estimates within $`\epsilon`$ of $F$ that are at most $`4d+\epsilon`$.
Scaling a survivor by $`4d/(4d+2\epsilon)`$ restores feasibility by convexity;
rounding an optimizer down gives a survivor. No delayed-selector hypothesis
or noncomputability assertion about an exact face is needed here.

### 3.4. Removing the panel altogether

Write $`D_m\to G`$ for an ordered prefix of $m$ positions, each knowing all
earlier prefix positions, with all of $G$ also knowing the entire prefix.
In storage the prefix is constant. In (19),(20),(28)--(31) the optima
hold in both operational regions and in the closure-first outer region.
For $`T_5(D_v\to G,0)`$ with $2v$ tracks,

```math
\max\{R_A:(R_A,2v)\in\mathcal R\}=(3v-\beta(G))/2.              \tag{19}
```

The bound is (13). Put a shortest old broadcast in the prefix $X$ slots
and send $W=Y$ there. All old $X,Y$ are free. Equalize the unused slots
over prefix positions by rotating the allocation across repetitions. Double
the block and pair the unused slots at each position in the first half with
those of its cyclic successor in the second. In each pair write the earlier
position as $l$, the later as $r$. Put one fresh $X$ bit in both slots,
$`W_l=Y_l`$, $`W_r=Y_r+X_l`$; subtract $`X_r`$ on the second arm only at $r$.
This adds $`(v-\beta)/2`$ to the old first rate. For $v=1$ there is no spare
slot. The same point also meets the sum bound $`(7v-\beta)/2`$ in (13).
The priority formula does not determine the common optimum.

**Equal individual cuts without a panel.** For integer $`0\le k\le\beta(G)`$
there is a simple unit-edge depth-five two-unicast graph with individual cuts $L=13v-k$ and

```math
C_2=13v-\beta(G),\qquad C_{\Sigma,2}=2C_2.                     \tag{20}
```

Here is a precise construction. Use $`T_5(F,0)`$ with four copies of $G$;
the first $v-k$ positions of copy two also know the corresponding position
in copy one. Prepend $4k$ triples $`a\to b\to c`$ (arrows indicate
splitter-to-mixer links), with $c$ a carrier. Add $v-k$ groups, each with
three such triples and $`d_1,d_2,d_3`$, where $`d_i`$ knows $`c_i`$ and, if
$i>1$, $`d_{i-1}`$. The carriers of a group are $`c_1,c_2,c_3,d_3`$.
All old mixers know all $4v$ carriers. Delete the $Y$ splitters and their
incident links at the middle $b$ of every original prefix triple only.

There are $16v$ positions. The prefix is acyclic and, conditioning copy
two on copy one, $`A_t(F)=A_t(G)^4`$. Restore missing inputs as constants
in (13): $`\log|\mathcal S|\le26vt-2D_t`$. Exactly $3v+k$ mixers have
no first side input. The others give the first cut $L$: match $`a\to b`$,
$`b\to c`$ in each triple and $`c_1\to d_1\to d_2\to d_3`$ per group.
Use the $v-k$ one-way links and the remaining $3v+k$ free carriers to
match all old mixers. The retained $Y$ tracks give the other cut; cross
paths supply the joint cut. For the code take $P=W-Y$ and the following
binary rules, with $u$ a broadcast bit and other lowercase letters free:

| Path | $X$ | $Y$ | $W$ | $Q$ |
|---|---|---|---|---|
| Active triple | $`(a,b,u)`$ | $`(i,0,j)`$ | $`(i,a,j+b)`$ | $`(i,b,j+b)`$ |
| Idle path | $`(a,b,c,c)`$ | $`(i,0,j,l)`$ | $`(i,a,j+b,l+c)`$ | $`(i,b,j+b,l)`$ |
| Pair | $`(a,a)`$ | $`(i,j)`$ | $`(i,j+a)`$ | $`(i,j)`$ |

These require only predecessor $X$ and local $Y$ at a mixer, and local
$W,X$ at a second arm. The second sink gets $b$ before undoing $j+b$.
On the old tracks take independent $X,Y$. Each old mixer reads the
chosen carriers, decodes its $X$ using its old sides, and sends $X+Y$;
the two arms subtract $Y,X$, respectively. The one-way links between
copies are for the cut matching, not needed in this code.
Use the $4k$ triples actively. In each group three idle paths ending at
$`d_i`$ give nine free bits per source. Switching to four active triples
(the fourth is $`d_1,d_2,d_3`$) gives eight each and four broadcast bits.
The first two active triples, the pair $`d_1,d_2`$ and the third idle path
instead give eight and nine free bits and two broadcast bits. Thus $r$
half-switches, $`0\le r\le2(v-k)t`$, give lengths
$`Lt-\lceil r/2\rceil,Lt-\lfloor r/2\rfloor`$ and budget $4kt+2r$.
Indeed the old positions and fixed triples supply $4vt+8kt$ bits each,
the idle groups $`9(v-k)t`$ more, and each full switch costs one per
source. Use $`\lfloor r/2\rfloor`$ full switches and one intermediate
switch if $r$ is odd; **retain** the $Y$ input of $`d_2`$.
Use $`r=2[\ell_t-kt]_+`$ and four perfect broadcasts. This proves (20).
The converse adds for shared-terminal parallel copies by applying (13)
once to the disjoint union, not by assuming separate coding is optimal.

At equal lengths $u$, put $`g_0=D_t-kt\ge0`$ and $`Z=2[u-Lt+g_0]_+`$.
Then $`2^{-Z-1}\le P^{\ast}\le2^{-Z}`$. The upper bound follows from
$`26vt-2D_t=2Lt-2g_0`$. Apply (1) jointly to the four copies
with $`z=2^{2r-4g_0}`$. For $`u\le Lt-g_0`$ take $`r=\lceil2g_0\rceil`$;
otherwise take the nearest integer to $`2g_0`$, guessing $`Z+r-2g_0`$ bits.
In the first case $`\lceil r/2\rceil=\lceil g_0\rceil\le Lt-u`$.
In the second $`r\ge2(Lt-u)`$ so neither allocated length exceeds $u$.
In the latter case $`z\in[1/2,2]`$ and $`1-e^{-z}\ge\sqrt z/2`$:
use $`e^z\ge1+z+z^2/2`$ and
$`(2z-1)+2z^2-z^4/4\ge0`$. Hence the diagonal exponent is
$`2[R-(13v-\beta)]_+`$, with a one-bit finite allowance, not an exact
finite success probability. Equations (19) and (20) also hold with
$`\beta_F`$ in field symbols by the dimension converse and linear broadcasts.

### 3.5. Finite refinements and smaller padding

* At $`u_A=u_B=N`$ in (15) with $`g>0`$ let $`x=2^g`$ and $`d_0=\lfloor x\rfloor`$.
  Summing $`(d-d_0)(d-d_0-1)/d\ge0`$ in (13) gives
  $`P^{\ast}\le(1+d_0(d_0+1)/x^2)/(2d_0+1)<1/x`$ if $x$ is not integral.
  At $g=0$ just use $`P^{\ast}\le1`$. Conversely if $`\ell_t=D_t`$ and $g$
  is integral, $r=g$ and optimal suffix guesses attain $2^{-Z}$ at all
  lengths. The volume upper bound is not automatically a finite identity.
* Replacing the $`q`$ disjoint copies in (17) by $`q`$ independent coordinates
  **per vertex**, with all neighboring bundles known and no sibling
  knowledge, gives the same region but uses $`(D_{qt}-qkt)/2`$, not
  $`q(D_t-kt)/2`$, in the finite estimate. Grouping words proves this directly.

**Private tails instead of a mixer.** Let $`r\ge v`$, $`0\le k\le\beta(G)`$
integral, $d=v-k$. Add $r-v$ isolated index positions. Give each source
one side-information splitter as in (10) and $d$ private words reaching
only the encoder. The panel has $h=k+r-v+rd$ lanes. Set $n=1+d$,
$N=nt$, $`\delta_t=D_t-kt`$, $`K=\sum_i[u_i-N]_+`$ and
$`a=\sum_i[N-u_i]_+`$. Then

```math
2^{-Z-1}\le P^*\le2^{-Z},\qquad Z=K+[\delta_t-a]_+,\qquad
 \mathcal R_0=\mathcal R_{\rm av}
  =\{\mathbf R\in[0,n]^r:\sum R_i\le rn-(\beta-k)\}.            \tag{21}
```

First-edge labels identify winners. At fixed panel, their splitter labels
form storage and identify the full winners: each terminal can simulate
its decision. Thus there are at most $`2^{ht}A_t(G)`$ successes. Conversely
cap lengths by guessing $K$ bits. If some capped length is at most $t$,
all payloads fit raw since $`a\ge dt`$. Otherwise send the tails raw; the
remaining $`(k+r-v)t+a`$ panel bits suffice for the lower bound by (1),
and for perfection if $`a\ge\ell_t-kt`$. Pass to closure as in (14).

**Guard-free two-user path.** With $`k,d,\delta_t`$ as in (21), for
integral $`s\ge1`$ take $2s$ disjoint copies of
$G$, prepend a path of $2j=2sd$ positions each knowing just its predecessor
(the first knows nothing), and let every old receiver know the last path
word when present. Use (11) with $2sv$ lanes and $`n=2s(v+d)`$ tracks.
The path is constant in storage, so the same count gives (15) with
$`g=s\delta_t`$ and the box clipped at sum $`2n-s(\beta-k)`$. The first cut
uses the path sides, its last splitter to one old mixer, and the panel
to every remaining mixer. To send $2skt+2r$ old broadcast bits, activate
$r$ pair-bit slots, putting the $B$ charges last in each plane. Treat
idle and $A$ slots as before. In each nonempty $B$ suffix $`f,\ldots,z`$,
set all left $Y$ bits zero and replace one distinct existing broadcast bit
$V$ by $`H=V+X_z`$ on the panel. Here $f,z$ index individual positions,
from the first charged left to the **last path position** in that
plane. There are at most $r$ such suffixes and $2skt+2r$ broadcast
bits, even if $k=0$; the prescribed mask locations may cross planes.
Use $`W_f=H`$, $`W_i=Y_i+X_{i-1}`$ thereafter, $P=W-Y$ and
$`(Q_L,Q_R)=(X_L,W_R)`$. Old mixers undo the mask using the last path word.
On old success the first sink recomputes $V$ by running the deterministic
old broadcast on all the old $X$ read from its $P$'s. Its suffix $P$'s
are exactly $`(H,X_f,\ldots,X_{z-1})`$, so it recovers $`X_z=H-V`$.
The second obtains each $`Y_R=Q_R-Q_L`$. This gives the same two-for-one
saving and rounding proof as (15). For perfection take $`r=s(\ell_t-kt)`$.

For just the common and sum optima take four copies of $G$ and $d$
disjoint four-track components with sides $`\varnothing,\{1\},\{1,2\},\{3\}`$.
Use $4v$ lanes and $`n=4(v+d)`$. In each active plane of a component use

```math
X=(a,b,c,a+b-c),\quad Y=(i,j,0,l),\quad W=(i,j+a,a+b,l+c),
 \quad P=W-Y,\quad Q=(W_1,W_2+X_2,W_3,W_4+X_4).
```

The first sink gets $a,a+b,c$; the second subtracts $`Q_3`$ at positions
two and four. Activate $`\ell_t-kt`$ component planes, sending raw $X$
on the others. This frees four bits per activation for four broadcasts,
giving $`C_2=C_{\Sigma,2}/2=n-(\beta-k)`$ by (13). It does **not**
give the path's whole region: for edgeless $G$, $4v+d$ mixers have
no first side; given $B$, the panel and the other $3d$ outputs suffice
for $A$, so $`R_A\le n-d`$ even at $`R_B=0`$.

**Exact integer endpoints given a calibrated index pair.** Suppose a graph
$H$ of order $w$ is supplied with a partition into $C=K+g$ mutually
informed cliques, $K,g>0$ integral, and the **promise** that its
cost is either $K$ or $C$; denote the branch by $`\nu=0,1`$. For
$`r\ge2`$ use $r$ early and $r$ late copies. Pair $p=rg$ cliques across
the banks; insert one middle position per pair, knowing the early clique
and known by the late clique. Use $n=2rw+p$, $h=2rK+p=2rC-p$ in (11),
then pool as in (17). The region is the box cut by
$`\sum R_i\le r(n-\nu g)`$. Moreover, with $N=nt$,

```math
P^*=2^{-\max\{\sum_i[u_i-N]_+,\ \sum_i u_i-rN+\nu pt\}}         \tag{22}
```

at **every** width on the expensive branch, and at each width admitting
a perfect $Kt$-bit broadcast on the cheap branch. One attaining width
guarantees its multiples, not all large widths. The latter conclusion
requires a further hypothesis, e.g. a cost $K$ floor obtained by joining
$K$ isolates to a graph of cost strictly below $K$: eventually the
other broadcast fits, and the two padded broadcasts can be XORed.
Early entries determine the middle; fixing them
leaves late storage, so the storage size is $`A_t(H)^{2r}`$. Apply (13)
at fixed bypass and use source counts. On the cheap branch send all
broadcasts and the middle $X$'s, dilating the edge width by $`o(t)`$
if only an asymptotic cost is available. Otherwise, with early and late clique
sums $S,T$, put $`D=X_{\rm mid}-T`$. Set either $`X_{\rm mid}=T`$ or
$`Y_{\rm mid}=0`$. Send only $S+D$ for this pair, and ordinary sums for
unpaired cliques. The middle forms $D$ and sends $`W=Y_{\rm mid}+D`$,
$P=D,Q=W$. Early and late mixers respectively see $S+D,T+D$ and can
form $`W_i=X_i+D+Y_i`$. Use ordinary subtractions. The first sink gets
$D$ and recovers $T+D$; the second either sees $D$ or knows it is zero.
This pays one bit per middle slot assigned to either source. Cap, remove
exactly the remaining sum excess, bypass, and guess the removed bits.
This proves (22). The cut box follows by matching along each clique,
joining paired chains through their middle, and using the $h$ lanes to
close all remaining paths. This transfer does not prove hardness of the
index promise.

The count $p=rg$ is worst-case necessary **within this architecture**.
Keep $2r$ disjoint old copies as the induced subgraph, permit arbitrary
links incident to $p'$ new positions, use $h'=2rK+p'$ lanes and the
same pooling. Take $H$ to be $K+g$ disjoint cliques each of size
$a>rg$. One vertex from each clique in each copy gives a column of
$`2r(K+g)`$ isolates. Use the $a$ disjoint columns in the proof of
(16a), within each bypass class: the product of their weights is at
most $d$ since omitted local factors are positive integers. The sum
loss, even after the bypass, is at least $`a(2rg-p')/(a+1)`$ when
$p'<rg$. This exceeds $rg$, ruling out the expensive endpoint.
This is not a size lower bound on other network reductions.

### 3.6. Placing the butterflies after a separate inner network

This wiring is closer to the exact reduction of [KATW, Theorem 6]. For
$`v\ge2`$, write $r=v-1$ and let $d=0$ or $1$. Give $A$ the inputs $`X_{1:r}`$
and $d$ direct words, and $B$ the inputs $`Y_{1:r},X_v`$. Feed $X$ into
$`N(G,h)`$; each former terminal produces one word $`Z_i`$. Use (11) on
$`i\le r`$ with $`W_i=f_i(Z_i,Y_i)`$, and send $`Z_v`$ to the second sink.
Put $K=2v-1+d$. Then

```math
\frac e{2v}\le K-C_{\Sigma,2}\le\frac{ve}{\beta},\qquad
 \frac e{4v}\le v-C_2\le\frac{(v-1)e}{\beta}\quad(d=1).
```

Indeed the inner code at $`z=\min(1,h/\beta)`$ gives $`(rz+d,r+z)`$ in
closure by zero padding and XOR. It does **not** give $`(rz+d,r+1)`$.
For example with no sides the panel, $Y$ and direct word determine both
successful messages, giving sum at most $h+r+d$.

For the converse take uniform successes and set $`a=(r+d)t-H(A)`$,
$`b=vt-H(B\mid A)`$, $L=a+b$. The cuts give $`a,b\ge0`$. Since $`(A,Y,X_v)`$
gives $B$, $`H(Y_i\mid A,X_v)\ge t-b`$. Each $`P_i`$ has
$`I(A;P_i)\ge t-a`$, $`H(P_i\mid A)\le a`$ by the first decoder. Hence

```math
H(P_i\mid Z_i)\le I(Y_i;Z_i,P_i)
 \le I(Y_i;A,X_v)+H(P_i\mid A)\le L.
```

Here $`P_i`$ is a function of $`(Z_i,Y_i)`$ and $`Z_i`$ of $`(A,X_v)`$.
Also $`t\ge H(W_i\mid X_i)\ge I(B;Q_i\mid X_i)+H(P_i\mid B,X_i)`$.
Since the other $r$ second-sink words complete $B$,

```math
H(P_i\mid X_i)\le vt-H(B\mid X_i,P_i)\le b+H(P_i\mid A).
```

Thus $`H(X_i\mid P_i)\le t+b-I(A;P_i)\le L`$ and
$`H(X_i\mid Z_i)\le2L`$. For the last input,
$`I(B;Z_v\mid X_v)\le I(B;A\mid X_v)\le I(B;A)`$, giving
$`H(X_v\mid Z_v)\le t-I(B;Z_v)+I(B;A)\le b`$.
The source words identify winners, so $`H(X)\ge vt-L`$. Apply (2) given
the panel: $`(\beta-h)t\le L+2rL+b\le2vL`$. This proves the assertions.
For arbitrary inner DAGs the same estimates up to (2) put the full
inner tuple in the **outer** region if the wrapped corner is reliable.
For linear maps one can actually impose recovery by intersecting the
$X$-image with inverse images of complements of the local projection
kernels $`(X_i,Z_i)\mapsto Z_i`$. The total ambient codimension is at most
$2vL$; intersect with the coordinate axes as in (7).

If instead the last input is an **extra isolated** position added to $v$
old positions, with one extra lane and no direct link, the sum loss from
$2v+1$ lies in $[e/2,e]$. Send the extra word raw and use the restricted
first-source code of Section 3.1. For the converse $`Z_{\ast}`$ depends only on
$U$; thus $`(U,Q)`$ supplies $B$ and $`(W,Q,Z_{\ast})`$ gives both inputs.
With $`L=(2v+1)t-H(A,B)`$, the old $X$ has $`H(X\mid U,Q)\ge(v-h)t-L`$
and total conditional recovery cost at most $`2vt-H(W,Q)\le L`$ as after
(16). Apply (2). The lower loss is attained on
$`(\{2\},\{3\},\varnothing)`$, $h=1$: $`X=(a,b,b)`$, send $a$ and the extra
word, $`Z=(a,b,0)`$, $W=Z+Y$, $P=Z$, $`Q=(W_1-X_1,W_2-X_2,W_3)`$.
This gives $`(2,4)`$. No sides gives the other extreme.

## 4. Shallow tests and their limits

### 4.1. Polynomial tests

**Depth at most two.** On a simple unit DAG, count the paths $`c_i`$ from
each source to its terminal. They are edge-disjoint, even across users:
the first edges have source tails and the last have terminal heads, and
no terminal or source can be internal. Simplicity handles paths of one
pair. The first edges of useful paths give individual cuts. Hence the
region is the box $`0\le R_i\le c_i`$, by routing. This gives the common
value $`\min c_i`$; compare it with one to test equality, not just feasibility.
With rational capacities use the direct capacity plus the sum over relays
of the smaller of the two capacities on the path for each pair.

**Depth at most three, one unit exit per source.** Set aside direct pairs;
a disconnected pair can have rate zero only. Group the remaining users
by the head $p$ of their private first edge. For user $i$ list the exits
$`L_i`$ of $p$ from which its terminal can be reached, including direct
exits into that terminal. For every subset $J$ in a group the necessary
conditions are

```math
0\le R_i\le1,\qquad \sum_{i\in J}R_i\le\left|\bigcup_{i\in J}L_i\right| .
                                                                    \tag{23}
```

Fix the other messages. Every path from a source in $J$ to a terminal in
$J$ uses one of these listed exits, so on successes the tuple has at most
$`2^{t|\cup L_i|}`$ possibilities. This proves necessity. At unit rates use
Hall matching [Hall]. More generally the fractional version of (23) is
exact: send $`R_i`$ units from each user to its listed exits with capacity
one per exit, by bipartite max-flow [FF]. Extend each used exit by at most
one edge. A final edge into terminal $i$ cannot carry another user's route,
even if its tail is another group's entry. If several routes of user $i$
use that edge their total is at most one. First edges are private; assigned
exits in different groups have different tails. Thus no uncharged edge is
overloaded. Clear denominators and take limits. This fractional extension
of the unit test gives the whole region, with a polynomial rational flow
test [EK], not a conjecture that all shallow DAGs route optimally.
In particular one need not enumerate the subsets in (23): use arcs
of capacities $`R_i,1,1`$ from the supersource to users, users to eligible
exits, and exits to the supersink. Require flow $`\sum_i R_i`$.
With nonempty demand list, achieving common rate one also proves
equality to one by the source caps. This and the depth-two result are
elementary routing consequences; the point is the **matching boundary**
with the deeper constructions of Section 6, not a new flow theorem.

**Finite caution at depth two.** A cross link can convey a source to the
wrong sink even when $`c_i=0`$. Two disconnected own pairs with just the two
cross links can both guess correctly whenever their two $u$-bit messages
agree ($`u\le t`$), with probability $`2^{-u}`$ rather than $`2^{-2u}`$.
The formula $`P^{\ast}=2^{-\sum_i[u_i-c_it]_+}`$ does hold if all decisions
factor through the respective useful first words, e.g. with no cross paths:
count their ranges and guess the excess bits.
The region statement uses individual cuts and requires no such hypothesis.

**Sharp depth distinction for unit saturation.** Contract the first edges
of the depth-four panel in (10). The resulting depth-three graph lets each
source supply its own side links and one edge to the encoder. Given the other
messages, at most $2^t$ values of its message can win at its own terminal
because there is no self-side link. Raw-panel simulation and copying still
give the common capacity in (10) and the finite reduction at $`u\le t`$.
They need not give its overlength penalty: on a directed four-cycle with
$h=4,t=1,u=2$, send low bits centrally, high bits on sides and guess a high
bit by its neighbor. All four highs must agree: $32/256$ win, versus
$16/256$ with private first edges. Section 6 below explains the imported
nondecidability at depth three without the exit condition and depth four
with it. These thresholds concern growing numbers of sessions.

**Fixed panel width.** For $N$ at unit rate and $`T,T_5`$ at the full pair,
the test is $`\beta\le h`$ by (10),(12). At $`h=1`$ every receiver must know
all others (a missing arc gives a two-letter acyclic set); one sum suffices.
At $h=2$ put $`J_i=[v]\setminus(N_i\cup\{i\})`$ and connect every pair of
vertices in each $`J_i`$ in an undirected graph. Accept iff no $i$ shares
a component with any member of $`J_i`$. This is the classical rate-half
criterion [BKL, MCJ], now applied to the panel.

Indeed for an optimal storage profile $u$ the complementary polymatroid
$`p(S)=|S|+u(S^c)-u([v])`$ has singleton values one, total $`\beta`$ and
$`p(i\mid J_i)=1`$ by recovery. If $`\beta\le2`$, $`p(J_i)\le1`$; unit-rank
pairs are transitive by submodularity. Conversely assign a different
projective direction in two dimensions to each component over a sufficiently
large extension field. Transmit the sum of the columns times their letters.
All interference at a receiver lies on one line distinct from the desired
one, or is empty. Restrict scalars for a binary vector code. This is a
polynomial test, not computation of the value below saturation.

For any $h$, at most $h-1$ missing **other** positions per receiver suffice
by distinct height $h$ Vandermonde columns. If the directed missing arcs
$`i\to j`$ ($`j\in J_i`$) form a DAG of height at most $`h-1`$ edges, one sum
per level also works. The converse boundary for fixed $`h\ge3`$ uses a
separate index recognition theorem, not a failure of these codes: the
companion index result [IX, Theorem 29] rules out a computably enumerable
separator of fieldwise cost $h$ from unrestricted cost $>h$, even at missing
outdegree $h$ and height $h$ with a code arbitrarily close to $h$ supplied.
By (10),(12) this supplies the negative side for saturation. This is a
stated dependency; it is neither a constant-gap result nor a theorem
about fixed session count and fixed unit target simultaneously.

**Which depth-four contractions are easy?** In $`T_5`$ let $`\nu`$ be the
matching size between $X$ splitters and mixers along side links.
The individual cuts are $`\min(v,h+\nu),v`$: first paths not using the
panel must give a matching, and the panel fills unmatched mixers.
If every mixer has separate outputs to the two arms, route the matched and
panel symbols and the $`Y_i`$'s. If instead both sinks see $`(W,Y)`$ and
$`(W,X)`$ respectively, assign each panel symbol also to a distinct
unused $X$ slot and XOR the assigned symbol with $`Y_i`$ at each mixer.
Both contractions achieve the entire individual rectangle. If the $`W_i`$
splitter and $`Q_i`$ processor merge into a node seeing $`W_i,X_i`$ with
separate outputs to both sinks, let the mixer send **only $`Y_i`$**;
the merged node forwards $`X_i,Y_i`$. This gives $`(v,v)`$ even without
a panel. The mixer itself did not have access to $`X_i`$.

In the opposite direction the upper bound (13) survives replacing
panel and $X$ forks by binary copying trees and combining the inputs to
each mixer by a binary tree ending in a single word. This only restricts
the maps. The matching and cut paths still exist, and every linear
implementation survives by adding input contributions as in Section 2.
Depth is $`O(\log(v+h+1))`$ and internal total degree is at most three
with separate ports. The endpoints are exempt. This is a guarantee
for linear implementations, not a nonlinear tree factorization.

### 4.2. A depth-three two-unicast boundary

Let $`d_{ij}`$ be the minimum number of edges hitting every demanded path
and every cross path $`s_i\to t_j`$. The GNS bounds are the individual
cuts and $`R_1+R_2\le\min(d_{12},d_{21})`$ [KTA, KATW]. After deletion for
$`d_{21}`$ the removed words give the first decision, then the first
message on success, then the second decision. The reverse ordering works
for $`d_{12}`$.

The unit pair $`(1,1)`$ is classical [WS, ShD]. At depth at most three
it is feasible iff both individual cuts are positive and both
$`d_{ij}\ge2`$. For sufficiency, if the demanded paths exist and no pair
is edge-disjoint, every such path meets every opposite path. Each has at
most one internal edge, the only possible shared edge, so all use the same
$`u\to v`$. The GNS test supplies both cross paths avoiding it. They cannot
meet each other or run through $u,v$: splicing would give a demand path
avoiding that edge. Send the cross messages and their XOR through the
bottleneck. Otherwise route the two disjoint paths. Enumerating paths of
length at most three and testing single-edge deletions is polynomial.

**A specific exact region at the next integer target.** Use the following
complete adjacency list (ten vertices, sixteen unit edges); a private
three-edge path may replace the skip
$`s_1\to t_2`$ for a strictly layered version:

```math
\begin{array}{c|l@{\qquad}c|l}
 s_1&u_0,u_1,t_2&s_2&u_0,u_2\\
 u_0&v_1,v_2&v_0&t_1\\
 u_1&v_0,v_1,v_2&v_1&t_2\\
 u_2&v_0,v_1&v_2&t_1,t_2 .
 \end{array}
```

Here the GNS square is $[0,2]^2$ and the routing sum is $3$, but

```math
\boxed{\mathcal R_0=\mathcal R_{\rm av}
 =\{0\le R_i\le2:\ 2R_1+R_2\le5,\ R_1+2R_2\le5\}.}              \tag{24}
```

In particular $`(2,2)`$ is impossible while $`(5/3,5/3)`$ is attained
at width three. The point is the graph, rate, depth, and both matching
facets; **not** the first non-tight GNS bound [KATW, Section III-C].

Denote an internal path by its subscripts $ij$. Each individual cut is
two. For $`d_{21}`$ put weight $1/2$ on $02,10,12$ of demand one, $01,02,21$
of demand two, and $20$ of cross demand $21$. No edge has load above one;
the integer cut is at least $`\lceil7/2\rceil=4`$, attained by cutting the
two inputs of $`t_1`$ and two exits of $`s_2`$. The fractional cover is $7/2$
as well: weight $1/2$ on $`s_2u_0,s_1u_1,s_2u_2,u_0v_2,v_0t_1,v_1t_2,v_2t_1`$.
For $`d_{12}`$ use disjoint $10$ for demand one, $02,21$ for demand two and
the skip. The three edges $`s_1u_1,u_0v_2,v_1t_2`$ meet every demanded
path, and adding the skip suffices for $`d_{12}`$. These three bound the
routing sum. Route $`(1,2)`$ as above and $`(2,1)`$ by $02,10$ and $21$.

**Converse.** Use normalized entropies in a reliable limit; Fano terms
vanish by the finite cuts. The same proof applies in the full edge
Shannon relaxation with independent sources and exact functional
constraints. Write $X,Y$ for the independent messages,
$U,V,W,Z$ for $`s_1u_1,s_2u_2,s_2u_0,u_0v_2`$, and $P,Q$ for the two words
into $`t_1`$ from $`v_0,v_2`$. Then $`P=P(U,V)`$, $`Q=Q(U,Z)`$ and $`Z=Z(X,W)`$.
Given $X$ the other sink needs just $Z$ and the $`v_1`$ output. Consequently

```math
R_2\le1+H(Z\mid X),\quad R_2\le H(V,W),\quad
 R_1\le2-H(P\mid U),\quad R_1+H(Z\mid X)\le2+H(P\mid U).
```

Indeed $`H(P\mid X)=H(P\mid U)`$ by independence, and given $Z$ one
can supply $U,P$ at cost at most $`1+H(P\mid U)`$ to decode $X$.
Adding the last two bounds gives the first facet with the first bound.
Give $V$ to terminal one:

```math
R_1\le H(U)+I(X;Z\mid U,V)\le2-H(Z\mid X,V),\qquad
 I(Z;V\mid X)\le I(W;V\mid X)=I(W;V)\le2-R_2 .
```

Thus $`H(Z\mid X,V)\ge2R_2-3`$, giving the other facet. Only Shannon
inequalities were used.

**Code.** Send $`(a_0,a_4),(b_0,b_1,b_2)`$ into $`u_0`$, $`(a_1,a_2,a_3)`$
into $`u_1`$, $`(b_0,b_3,b_4)`$ into $`u_2`$, and $`a_0`$ on the skip.
With $`z=a_0\oplus b_0`$, the nonzero middle transmissions are

```math
01:b_2,\quad 02:(z,a_4,b_1),\quad10:(a_1,a_2),\quad
 12:a_3,\quad20:b_0,\quad21:(b_3,b_4).
```

The first sink gets $`(b_0,a_1,a_2),(z,a_3,a_4)`$; the second gets
$`(b_2,b_3,b_4),(z,b_1)`$ and $`a_0`$. Both undo the XOR. Time sharing
with the routed corners and restriction prove (24). For $m$ copies with
private skips and only the endpoints identified, bundle corresponding
edges to simulate any joint code at $m$ times the width. Separate copies
attain equality. The GNS, operational and routing sums scale as
$4m,10m/3,3m$. This is not a decision procedure for unrestricted
depth-three two-unicast capacity.

### 4.3. A different shallow model: selectable fan-out pipes

Here **one** sender selects an arbitrary tuple of pipe words; receiver
$j$ sees the subtuple on $`V_j`$. There are no input constraints. Besides
independent private rates $`R_j`$, allow **one** independent rate $`R_0`$
requested by an arbitrary nonempty subset $`J_0`$. For capacities $`c_e`$
the two closed regions are given by

```math
\begin{gathered}
 x_{ej}\ge0\quad(e\in V_j),\qquad \sum_{e\in V_j}x_{ej}=R_j,\qquad
 z_e=\sum_{j:e\in V_j}x_{ej}\le c_e,\\
 R_0\le\sum_{e\in V_j}(c_e-z_e)\quad (j\in J_0).
 \end{gathered}                                                \tag{24a}
```

This is a polynomial-size rational LP for rational bit capacities.
For capacities $`\log|\mathcal X_e|`$ and rational rates one may instead
eliminate the $x$'s over the rationals, clear denominators and compare
integer products; no polynomial bound is claimed for this procedure.
With no multicast the ordinary private flow cuts suffice. Compare the
classical three-receiver general-traffic result [GT] and the distinct
two-groupcast cases in [BPD, SV]. A second message wanted by a group
is not a separate private message for each member.

Route the private pieces. On all residual slots together use one
erasure code [RS] of dimension the common demand. Each designated
terminal sees enough slots, regardless of overlap. Clear denominators
before enlarging the field; packing and closure handle nonbinary pipes.
On three unit pipes visible respectively to $12,13,23$, two common bits
are possible by using the bits and their XOR.

For necessity let $`h(S)`$ be a subsequential limit of the normalized
entropy of the pipe tuple on $S$ given the multicast message. Write
$`V_A=\bigcup_{j\in A}V_j`$. Joint decoding and individual decoding give
$`R(A)\le h(V_A)`$ and $`R_0+h(V_j)\le c(V_j)`$ for $`j\in J_0`$ by Fano.
The private vector can be assigned so that $`z(S)\le h(S)`$ for **all**
pipe sets. Indeed order the users by any decreasing nonnegative prices,
list the pipes when first seen, and give each new pipe's successive
increment of $h$ to that first user. Diminishing returns gives every load
inequality; every prefix reaches its private bound. Summation by parts
therefore attains the upper support function in every nonnegative
direction. The feasible projections are compact convex downsets, proving
the assertion by separation (the greedy polymatroid argument [Ed]).
Apply the singleton and $`V_j`$ inequalities to get (24a). Treating the
actual pipe words as independent in the converse would not suffice.

For **arbitrary** recipient sets and at most three receivers the
classical result [GT, Theorem 4.1, (1) and Section 5.2] gives a
different exact test. Aggregate the capacities by their seven nonempty
visibility sets into $c$, and the rates by recipient sets in the same
order into $R$ (pad absent receivers by zeros). Check nonnegativity
and the 15 column inequalities $`G_{\rm BC,3}^{\mathsf T}(R-c)\le0`$
of the matrix captioned "Results for $L=3$". The universal achievability result applies because
the pipe channel realizes $c$; their converse uses precisely the
selectable pipe channel. Splitting and grouping long blocks sandwiches
real log capacities between rounded bit budgets; the inequalities
pass to the limit. A reliable code can be made perfect in closure:
the single sender covers by translates of its winners and communicates
the $`O(\log n)`$-bit shift label to every active receiver using an
additional $`o(n)`$ duration on their visible positive pipes. This
is not a result for arbitrary deterministic
images, or for unrestricted multicast at four receivers.
It also decides **all** demands on at most two selectable pipes,
regardless of receiver count. Reject positive demands at empty views,
then merge receivers with identical views, taking the union of their
demands. They can run all their decoders on the same data, and a
merged decoder can be copied back. There are at most three remaining
views. This counts independently selectable coordinates, not the
number of letters in an arbitrary deterministic channel's input.

## 5. Three sessions in four layers

### 5.1. A second local check

This is not the variable-width construction of (18). In $`T_4(G,h)`$ source
$A$ sends $`X_i`$ to mixer $i$, $`T_i`$ to a private splitter and $h$ words
$U$ to panel relays. Sources $B,C$ give the mixer $`Y_i,Z_i`$. From the
single mixer output $`W_i`$ a splitter serves terminal $A$ and two processors:

```math
W_i=w_i(X_i,Y_i,Z_i),\quad Q_i=q_i(W_i,T_{N_i},U),\quad
 L_i=l_i(W_i,T_i).
```

Their outputs go to $B,C$ terminals respectively. Each of $B,C$ also has
$v$ separate splitters feeding the other two terminals. They need not copy
the mixer inputs. All paths have at most four edges. The cut box is $[0,v]^3$:
own paths go through the mixers, bounded respectively by $W,Q,L$.
For a cut separating two pairs involving $A$ cross from $A$ via mixers
to the other terminal and return via that source's splitters. For $B,C$
use their cross banks; for all three use $`T\to L`$ and the separate banks
$`B\to A,C\to B`$.

For total input length $u$ and success $p$,

```math
p^4\le 2^{(5v+h)t-2u} A_t(G),\quad
 R_A+R_B+R_C\le3v-e/2,\qquad (v-e,v,v)\in\mathcal R_0.         \tag{25}
```

For the first bound condition uniformly on success and put $`V=(U,Q,L,B,C)`$.
The decoders recover $A$ from $`(W,B,C)`$, $B$ from $`(Q,C)`$ and $C$ from
$`(L,B)`$. The two local costs satisfy

```math
\begin{aligned}
 d_Q&=\sum_i H(W_i\mid Q_i,T_{N_i},U,C)\le vt-H(B\mid A,C),\\
 d_T&=\sum_i H(T_i\mid W_i,L_i,B)\le2vt-H(A,C\mid B).
 \end{aligned}
```

For the first subtract $`H(Q_i\mid T_{N_i},U,C)\ge H(Q_i\mid A,C)`$
from $`H(W_i\mid T_{N_i},U,C)\le t`$. For the second use
$`H(T_i,W_i,L_i\mid B)\le2t`$ and the decoder from $`(W,L,B)`$.
Expanding the same pairs in both orders gives

```math
H(W\mid T,V)+\sum_i H(T_i\mid T_{N_i},V)
 \le\sum_i H(T_i,W_i\mid T_{N_i},V)\le d_Q+d_T.
```

Thus (2) gives $`\log A_t\ge H(W\mid V)-d_Q-d_T`$; the possible ambiguity
in $W$ given $T,V$ has already been paid for. Given $B,C$, revealing
$U,Q,L$ costs at most $`(h+2v)t-H(B\mid C)-H(C\mid B)`$. Consequently

```math
\log A_t+(5v+h)t
 \ge H(A,B\mid C)+H(C\mid B)+H(B\mid A,C)+H(A,C\mid B)
 \ge2u+4\log p .
```

Each term loses at most $`-\log p`$ from its nominal length, since the total
is $`u+\log p`$. At every point of (6) optimal successes have
$`-\log p=o(t)`$, so taking limits and intersecting with the cuts proves
the sum bound even on $`\mathcal R_{\rm out}`$. The code fixes excess
broadcast bits as in Section 3.1, takes $T=X$, copies $Y,Z$ to the cross
banks, and sends $W=X+Y+Z$. Both processors subtract $`X_i`$, the first by
index decoding. The terminals subtract the other known terms. With no
sides $`(W,U,C)`$ determines $A,B$, so the larger sum loss $e$ can be exact.

### 5.2. Entire padded region, but not an exact success law

Add a disjoint ordered component as in (14), now with **two** initial
guards $`0_B,0_C`$ and $j$ pairs. Write $s=2+2j$, $n=v+s$, $h=b+s$,
$`0\le b\le v`$, $`2j\ge v-b`$. Then

```math
\boxed{\mathcal R_0=\mathcal R_{\rm av}=\mathcal R_{\rm out}
    =\{\mathbf R\in[0,n]^3:\ \sum_iR_i\le3n-e_b/2\}.}          \tag{26}
```

Thus $`C_3=n-e_b/6`$ and $`C_{\Sigma,3}=3n-e_b/2`$. Equation (25) gives
the converse. The following code proves simultaneous achievability.
Work per plane with $W=X+Y+Z$ and cross copies as above. Idle pairs
and pairs charged to $B,C$ use two first-source data symbols $`a_i,d_i`$;
$A$ pairs use just $`a_i`$. The only fixed other inputs are $`Y_l=0`$ on
$B$ pairs and $`Z_l=0`$ on $C$ pairs. Put $`F_i=\sum_{k\ge i:B}(a_k+d_k)`$,
$`G_i=\sum_{k\ge i:C}(a_k+d_k)`$, ending in zero. In the table $l,r$
denote left and right slots; a dash costs no lane.

| Slot | $X$ | $T$ | Panel $U$ | $Q$ | $L$ |
|---|---|---|---|---|---|
| $`0_B`$ | $`x_B`$ | $`x_B`$ | $`x_B+F_1`$ | $W-U$ | $W-T$ |
| $`0_C`$ | $`x_C+G_1`$ | $`x_C`$ | $`x_C+G_1`$ | $W-U$ | $W-T$ |
| Idle | $`(a,d)`$ | $`(a,d)`$ | $`(a,d)`$ | $W-U$ | $W-T$ |
| $A$ | $`(0,a)`$ | $`(a,a)`$ | -- | $`(W_l,W_r-T_l)`$ | $`(W_l,W_r-T_r)`$ |
| $B$ | $`(a,d)`$ | $`(a,d)`$ | -- | $`(F_i,W_r+T_l)`$ | $W-T$ |
| $C$ | $`(G_i,d)`$ | $`(d,a)`$ | -- | $`(W_l-G_i,W_r-T_l)`$ | $`(W_l,W_r+T_r)`$ |

A first processor forms its suffix from the guard panel minus guard $T$
and earlier $`T_l+T_r`$ of that kind. The first sink knows $X$, reads
$`G_i`$ on the $C$ pairs and recovers $`a_i=G_i-G_{i+1}-d_i`$ and
$`x_C=X_{0_C}-G_1`$. The second reads $`F_i`$ directly at $B$ left slots;
elsewhere remove $Z$, restore $`F_1`$ at the guard and subtract
$`F_i-F_{i+1}`$ at $B$ right slots. The third removes $Y$, reads $`G_i`$
at $C$ left slots and subtracts $`G_1,G_i-G_{i+1}`$ at its guard and
corresponding right slots. Each nonidle pair frees two panel symbols.
Charge $`\lceil[\ell_t-bt]_+/2\rceil`$ slots arbitrarily and run the old
broadcast. As in (14) this attains (26). The fieldwise version substitutes
$`\beta_F`$, using dimensions in (25) with (3) in place of (2).

Write $N=nt$, $`g=[D_t-bt]_+/2`$, $`a=\sum_i[N-u_i]_+`$,
$`K=\sum_i[u_i-N]_+`$. The correct finite statement is

```math
\frac7{12}2^{-K-[g-a]_+}\le P^*
 \le 2^{-\max\{[u_A-N]_++\max(0,u_B-N,u_C-N),\ (u-3N+g)/2\}} . \tag{27}
```

Use the same rounding as (15). For the first term of the converse fix $C$,
count at most $2^N$ successful $B$'s, then at most $2^N$ successful $A$'s
per $B$, also respecting alphabet sizes. Interchange $B,C$ and combine
with (25); when $g=0$ the first term suffices. The two normalized bounds
have the same zero set, **not** necessarily the same value.

### 5.3. No panel: exact projections and a nontrivial face

For $`T_4(F,0)`$ on $n$ positions let $`\nu`$ be the side matching size of
Section 4.1. Projection onto $A,B$ gives exactly

```math
[0,n]^2\cap\{R_A+R_B\le n+\nu\},\qquad
 p\le2^{(n+\nu)t-u_A-u_B}.                                     \tag{28}
```

By the deficiency form of Hall's theorem [Hall] choose $S$ with
$`|S|-|\cup_{i\in S}N_i|=n-\nu`$ (adjoin $`n-\nu`$ universal right
vertices, the least number permitting a full matching). Given $C$,
record $`W,Q_{S^c}`$ and $T$ on those neighbors. This supplies $Q$, then
$B,A$. Conversely take $C$ constant and $W=X+Y$. A matched side $j$
carries $`T_j=X_i`$ to cancel $`X_i`$ at $`Q_i`$. Unmatched positions forward
$`W_i`$ and fix either all their $`X_i`$ or all their $`Y_i`$ to zero. This
gives both corners, using $Y$ cross copies. In a nonempty ordered prefix
$`D_m\to G`$ the deficiency is the maximum of one and the deficiency of
$G$: a set touching $G$ may include the entire prefix at no extra cost
in neighbors.

On $`D_v\to G`$, $n=2v$, one has

```math
\max\{R_A:(R_A,2v,2v)\in\mathcal R\}=(3v-\beta)/2,\qquad
 C_{\Sigma,3}=(11v-\beta)/2 .                                  \tag{29}
```

Use (25) and the pairing in (19) on $T$ slots. Put $X=T$ on old positions
and on the later slot of an unused pair; put $X=0$ elsewhere in the
prefix. The processors recover $X$ from their respective local data as
needed. This achieves the sum bound without a priority constraint.

For a **single** initial empty position $0$ followed by an undirected
$G$ of order $v$, $n=v+1$, write $`\chi=\chi_f(G)`$ for the fractional
cover by independent sets, and $`\theta(w)`$ for the minimum fractional
clique cover meeting vertex demands $w$. Both are finite LPs, not
asserted polynomial-time algorithms. With $`R_A=R_C=n`$ the maximum $B$
rate satisfies

```math
v-\min_{x\ge0,\ \sum x_i=1}\theta(\mathbf1-x)
 \le R_B^*\le v-(v-1)/\chi .                                   \tag{30}
```

In fact with $`a=n-R_A,c=n-R_C`$, add $`(2-1/\chi)(a+c)`$ to the right
side for a global Shannon outer bound. To see this, $`B,W_S,T_S,L_{S^c}`$
decode $C$ for every $S$. Since $`T_S`$ is independent of $B,C$,
$`H(W_S\mid B,C,T_S)\le c`$. Also $`H(W\mid B,C)\ge n-a`$. Thus for an
independent set $J$ of old positions, $`H(W_J,T_{J^c}\mid B,C)\ge n-a-c`$
and $`I(B;Q_J\mid C,T_0)\le a+c`$: these $n$ capped words supply $`Q_J,T_0`$.
Let $`e'=H(Q_{1:v}\mid B,C,T_0)`$. The first output uses only $`W_0`$, so
$`I(B;Q_0\mid C)\le a`$ and $`H(Q_0\mid B,C,T_0)\le c`$. The decoder gives
$`R_B\le v+a+c-e'`$. Further $`H(Q_J\mid C,T_0)\le e'+a+c`$.
Sum with the fractional coloring weights (the fractional form of
Shearer's inequality [CGFS]): expand in vertex order and
condition on omitted predecessors to obtain
$`H(Q_{1:v}\mid C,T_0)\le\chi(e'+a+c)`$. Thus
$`R_B\le1+(\chi-1)e'+\chi(a+c)`$. Eliminate $e'$.

For achievability clear denominators in an optimal rational cover; trim
excess by moving mass to subcliques. Use full $X,Z$, $T=X$, $W=X+Y+Z$,
$L=W-T$, $`Q_0=W_0`$, full $`Y_0`$ and the cross copies. Reserve fraction
$`x_i`$ of processor $i$ to forward disjoint pieces of $`T_0`$ with $`Y_i=0`$
there, recovering $`Y_0`$. On each clique occurrence select a remaining
slot per member, **not necessarily on the same plane**. Each adds the
other members' selected $T$ symbols to $W$. After removing $Z$ the
common offset is the clique sum of $X$; one zero $Y$ reveals it.
The rate is $`1+\sum_K w_K(|K|-1)=v-\sum_K w_K`$ for clique weights $`w_K`$.
Uniform $x$ gives equality if $`\chi\theta(\mathbf1)=v`$, including balanced
complete multipartite graphs and unions of equal cliques. With one isolate
beside a clique use the isolate to forward $`T_0`$.

For $`G=K_2`$ the global bound is $`3R_A+2R_B+3R_C\le21`$.
It implies $`3R_A+2R_B+8R_C\le36`$ by $`R_C\le3`$, and is strictly
stronger as an inequality off that face. The key saving above is
to bound the uncertainty of an **entire** selected block $`W_S`$ by $c$,
not to pay for its coordinates one at a time: $`T_S`$ is independent of
$B,C$, and $`(W_S,L_{S^c})`$ costs at most $n$ and recovers $C$ given
$`B,T_S`$. The terms in the independent-set argument only require
this bound on $S=J^c$.
At $`R_C=3`$ the **entire** face is $[0,3]^2$ clipped at $`3R_A+2R_B\le12`$:
(30) gives $`(3,3/2,3)`$, while for $`(2,3,3)`$ take $`X=(0,x_1,x_2)`$,
$`T=(x_1+x_2,x_1,x_2)`$, full $Y,Z$ and subtract $`X_i`$ at both processors
(at $`0`$ forward $`W_0`$). For $`Q_i`$ use $`T_0-T_{3-i}`$ at $`i=1,2`$.
Time sharing and restriction fill the claimed polygon. Both this face
and equality cases of (30) are simultaneous for zero and vanishing
error, every fixed-field vector-linear closure, the closure-first
outer region and even the full Shannon LP: the converses use just
normalized polymatroid inequalities and the codes work over each field.
This does not specify the whole three-dimensional
region. In particular $`(3,2,2)`$ works with full $X$, $`T=(X_0,X_2,X_2)`$,
$`Y_1=Z_1=0`$, $`Q=(W_0,T_0,W_2-T_1)`$ and $`L=(W_0-T_0,0,W_2-T_2)`$.

### 5.4. An exact ordinary optimum without a panel

On $`T_4(D_m\to G,0)`$ with $`m\ge5v+6`$ and $n=m+v$,

```math
C_3=C_{\Sigma,3}/3=n-(m+\beta)/6,\qquad
 w=nt-\left\lceil(mt+\ell)/6\right\rceil                       \tag{31}
```

where $w$ is a **perfectly achievable** common length given a perfect old
broadcast of $`t\le\ell\le vt`$ bits. In (25) storage of the prefix is
constant, giving the converse. Use carriers with $T$ a broadcast bit,
$X=0,Q=L=W$. The old positions use $T=X$ and the code of (25).
In the remaining prefix use ordered pairs. A $B$ pair has $`X=T=(a,d)`$,
$`Y=(y,0)`$, $`Q=(W_l,T_l), L=W-T`$. An $A$ pair can guard any number
of later $C$ pairs: use the $C$ row of Section 5.2 and replace the
guards by one pair with

```math
X=(0,a_0+G_1),\quad T=(a_0+G_1,a_0),\quad
 Q=(W_l,W_r-T_l),\quad L=(W_l,W_r-T_r).
```

The difference of the guard $T$'s supplies the suffix seed. The same
subtractions recover $`a_0`$, the data in later pairs and the guard
$`Z_r`$. A lone $A$ pair has empty suffix.

Pad $`\ell`$ to $`c=\ell`$ or $`\ell+1`$ with the parity of $mt$. Assign
$0$ to $v+1$ carriers per plane of parity $m$, totaling $c$: start
at $`m\bmod2`$ and increase by twos. There are $`(mt-c)/2`$ pairs.
With $`d=\lceil(mt+\ell)/6\rceil=\lceil(mt+c)/6\rceil`$ the respective
pair budgets $d-c,d,d$ have sufficient total and
$`d-c=\lceil(mt-5c)/6\rceil\ge t`$. Put one guard first per plane,
distribute the rest within these budgets, and restrict. This proves (31).
The converse and the codes add on parallel copies sharing just corresponding
endpoints by disjoint-union storage. Both (29) and (31) also hold with
$`\beta_F`$ in field symbols.

**Trimming to the actual cuts.** Take $s=v+1$, $`0\le k\le v`$ integral,
$m=6s-k$, $L=n-s$. Preassign $s-k$ pairs to $A$, then $s$ each to $C,B$,
then $k$ carriers per plane. Remove just the fixed-zero mixer feeds
($`X_l,Z_l,Y_r`$ on the three respective pair types and $X$ on carriers).
Keep all $T$ and cross banks. The cut box is $[0,L]^3$: use the $L$
surviving own paths each and the crossings of Section 5.1. With
$`e_k=[\beta-k]_+`$, restoring the feeds gives sum $`\le3L-e_k/2`$ by
(31) and the individual cuts. Fixing excess old broadcast bits gives
$`(L-e_k,L,L)`$ in zero-error closure. Thus saturation is exact iff
$`\beta\le k`$; the off-saturation estimates here are not equalities.

**A merger is not a two-demand reduction.** In $`T_4(G,h)`$ merge
any two sources and their two terminals, deleting duplicate edges. The
merged and remaining rates $`(2v,v)`$ always work. If $A,B$ merge, send
one bank via the $B$ cross feed, use $T=X,W=X+Z,L=W-T$ and copy $Z$
to the merged terminal. If $A,C$ merge, send one bank via the $C$
cross feed, one via $L=T$, and $Q=W=Y$. If $B,C$ merge, both cross
banks now serve the merged terminal; send $W=X$. In the second merger
even deleting the $C$ cross bank gives, at full $B$ rate, the exact
other maximum $`v+\min(v,h)`$. Given $B$ only $W,T$ are needed;
$`(W,T,U)`$ gives $Q$, then $B$ and the merged data. These are the
individual and sum converses. Route $v$ letters via $L=T$, repeat
the other $`\min(v,h)`$ letters padded as $D$ on the panel and mixer
inputs, and take $W=D+Y,Q=W-D$ with the $Y$ cross copies.

## 6. Circuit panels: achievable rates with missing links

### 6.1. Calibration and the depth boundary

Matroidal networks and index reductions are classical [DFZ07, ESG, BKLX].
The particular share lift, calibration and fault models here should
be distinguished from those constructions. Let $M$ be a nonempty
finite matroid after deletion of loops and coloops,
of rank $r$ on $m$ elements, rank table $`r(S)`$. Each element belongs to
at least one circuit (minimal dependent set). The **main** requests on
$`Z_e`$ are recovery from $`Z_{C-e}`$ for every circuit through $e$.
Write $`\Gamma_M`$ for their weighted storage function (4) and
$`\Delta=r-\Gamma_M(\mathbf1)`$. To make a single-unicast index graph
$`G_M`$, give $e$ a share $`T_{e,C}`$ for each incident circuit. The main
knows its entire bundle $`T_e`$; each share knows its siblings and
$`Z_{C-e}`$. Set $`d_e=|T_e|`$, $`a=\sum_e d_e`$, $v=m+a$, $k=2m-r$,
$D=v-k$. Then

```math
\gamma(G_M)=a-m+\Gamma_M(\mathbf1),\quad
 \beta(G_M)=k+\Delta,\quad
 C(N(G_M,k))=\frac{k}{k+\Delta},\quad
 P^*(t\mathbf1,t)=\frac{A_t(G_M)}{2^{Dt}}.                     \tag{32}
```

For the first identity split each main by XOR in all possible ways.
Conversely on uniform storage, at $e$ take the largest
$`b_e=H(Z_e\mid Z_{C-e})`$. For each incidence the siblings and context
determine the share and the main. Thus
$`H(T_e\mid Z)\le(d_e-1)t-b_e`$. Add (3) for the main law with $`s=t`$.
For the finite identity choose basis mains and all but one share at each
element, omitting the fundamental-circuit share off the basis. Recover
the missing nonbasis shares from their circuits, then the nonbasis mains,
then all other shares. This is a determining list of length $D$; use
the disjoint packing after (1). In particular the matched exponent is
exactly $`\Delta`$. Disjoint components with their specified lane counts
have multiplicative matched success even with a shared encoder.

The full Shannon bound of Section 2 is one. Indeed if a subset contains
mains $J$ and shares $U$, and $F$ indexes the complete bundles in $U$,
put $`p(J,U)=|U|-|F|+r(J\cup F)`$. A main adds its matroid increment;
a share adds one until it completes a bundle, then adds the matroid
increment. These increments decrease, all recoveries hold, and $p$ has
total $D$, maximal by the determining list. Thus the Shannon calculation
uses **all** edge variables but cannot by itself decide saturation.

The ordinary common cut is one. In each bundle order the shares first
and the main **last**. Shares know their siblings and the main knows
all the shares; the reverse main-to-share link is unnecessary. Use side
paths to successors and one panel path from the last position to the first
in each nonempty chain ($`k\ge m`$). For a cut separating only a subset,
restrict the ordered chains to those positions. These are edge-disjoint
crossings. This also certifies the cuts in the depth-three contraction;
there each individual demand has just one useful feed into the encoder.
For $`T,T_5`$ the same chains and panel paths give the first cut; use
$Y$ paths for the second and the two cross families for the joint cut.

Basis projection bounds every normalized main profile by the rank table.
At total $r$, extending each independent set to a basis forces equality
on every subset. By (4), $`\Delta=0`$ iff $`r(\cdot)`$ belongs to the closed
entropy cone, i.e. $M$ is almost entropic. More quantitatively, for
$`d=\operatorname{dist}_\infty(r(\cdot),K)`$,

```math
\frac{\Delta}{k+\Delta+1}\le d\le\Delta/2 .        \tag{33}
```

An optimal main profile lies between $`r(S)-\Delta`$ and $`r(S)`$ on all
sets. Add a common independent bit scaled by $`\Delta/2`$. Conversely a
profile within $`\xi<1`$ of the rank table has singletons at most $`1+\xi`$
and circuit increments at most $`2\xi$`. Apply (3) with `$b_e=2\xi`$,
$`s=1-\xi`$: $`r-\xi\le2m\xi+(1-\xi)(r-\Delta)`$. Let $`\xi\downarrow d`$;
for $`d\ge1`$ the claim is automatic. Neither constant is asserted best.

There is a strict improvement away from saturation. For $`r\ge2`$ put
$`L=\binom m{\min(r-1,\lfloor m/2\rfloor)}`$. Then
$`(2L-1)d\le(L-1)\Delta`$. In fact for a maximizing main profile $h$
the loss $`r(S)-h(S)`$ is nondecreasing and constant under matroid
closure: dependent additions cost zero and other additions at most one.
If $`\Delta>0`$, let $`t=\Delta/(2L-1)`$. The inclusion-maximal sets of
loss at most $t$ are proper flats. Their bases are incomparable, so
there are $`1\le l\le L`$ of them: each specified basis is an initial
set of a uniform random ordering with probability at least $1/L$,
and the events are disjoint. For each flat add a common bit supported
on its complement with weight $Lt/l$. Every set above threshold
receives $Lt$; the others receive at most $`(L-1)t`$. The sup error
is at most $`(L-1)t`$. At rank one take identical letters. This is a
size-dependent certificate, not an effective separation from zero.

One can replace $L$ by the smaller of $L$ and
$`2\binom{m-1}{\min(r-2,\lfloor(m-1)/2\rfloor)}`$, say $L'$.
Indeed among any antichain of proper flats at most $L'$ contain
at least one of two given elements: for each element repeat the prefix
argument on bases chosen through it, after deleting it. Set
$`t=\Delta/(2L'-1)`$ and now take the maximal flats of loss at most $t$.
Give each a distinct Vandermonde column of height $L'$ over a large
field. Let $`U_i`$ span the columns of flats through $i$. The intersection
for any nonempty $S$ of the $`U_i`$, $`i\in S`$, spans exactly the common
columns: the union of any two lists is independent, and after one
intersection the common list is a subset of the first. Give $i$ the
coset of one uniform vector in $L'$ dimensions modulo $`U_i`$. Joint rank
on $S$ is $L'$ minus the intersection dimension, equal to $L'$ above
the threshold and at most $L'-1$ otherwise. Adding $t$ times this
profile to $h$ proves the refinement.

**Imported negative boundary.** The matroid case of [Y, Theorem 1, Section 7]
supplies undecidability. More precisely [KY, Theorems 2.11, 9.16] with
[Y, Lemma 40 and Section 7.2] supply a finite list whose disjunction of
almost-entropic tests recognizes nontriviality in a fixed finitely presented
group with undecidable word problem. Triviality is enumerable by proofs.
Thus even enumerating all saturated instances in these reductions is
impossible. Deleting loops and coloops preserves membership by restriction
and adjoining constants and independent bits; replace empty remainders by
two parallel points. With (10),(12),(25),(32) this explains the two sharp
depth boundaries of Section 4 for growing session counts, and the growing
integer cut targets at two or three sessions. This is **not** an input
to the positive formulas. It yields no effective lower bound on a nonzero
$`\Delta`$, nor impossibility of approximating ordinary noiseless capacity.

**Finite solvability is different** [Li, DZ, KATW, DFZ06]. At a fixed
alphabet and blocklength tables can be enumerated. Existence of some
finite perfect alphabet is computably enumerable (c.e.). On the circuit
panel at matched alphabet $q$ this is exactly the existence at $q$ of
an array of main rows with projection sizes $`q^{r(S)}`$ on all $S$.
Indeed a perfect fiber saturates every size $D$ determining list, so the
entries on each are independent uniform. For $`e\in C`$ choose $`f\in C-e`$,
extend $C-f$ to a basis and omit the $C$-shares of $e,f$. The siblings
at $e$ are independent of $`Z_C`$ because the remaining list recovers
$`Z_f`$ without them. The relation with those siblings therefore gives
$`H(Z_e\mid Z_{C-e})=0`$. Basis projections now give the array. Conversely
the array gives circuit recoveries by equal projection sizes and splits
into shares by addition modulo $q$; the determining-list packing tiles
the cube. Any such alphabet yields binary saturation by repeating,
injecting $`\lfloor n\log q\rfloor`$ input bits and packing edges into
$`\lceil n\log q\rceil`$ bits. The converse would contradict the
non-enumerability just described. In particular a limit formula must
not be used to issue a finite code certificate.

**A finite repair test and an exact binary case.** For a common alphabet
$`q\ge2`$ let $`\pi=A(G_M;q)/q^D`$ be matched success, $`\mu`$ the largest
main storage size divided by $q^r$, and
$`\rho=\max_{S\ne\varnothing}|S|/r(S)`$. Then

```math
1-\pi\le1-\mu\le(1+\rho)(1-\pi),\qquad \pi(2)=\mu(2).          \tag{32a}
```

The first inequality is the sum lift. In a largest lifted set let $`w_e(z)`$
count the distinct bundles at $e$ over main tuple $z$; projection onto
any $`d_e-1`$ siblings is injective there, so $`w_e(z)\le M_e=q^{d_e-1}`$.
Keep $z$ if every $`w_e(z)>M_e/2`$. Two such tuples agreeing on a circuit
context must agree on its requested letter: their sibling strings overlap.
Charge each discarded row to one failing element. For any basis $B$ fix
the basis mains and the listed nonbasis shares. They determine every
main. If an element of $B$ fails, at most half the $`\prod_{e\in B}M_e`$
remaining slots in this part can be occupied. The unused slots pay for
all charges on $B$, at most $`q^D(1-\pi)`$ in total. Take a greedy basis
in decreasing charge order; at each integer level $j$ it captures
$`r(S_j)`$ elements of the set $`S_j`$ charged at least $j$ times. Summing
$`|S_j|\le\rho r(S_j)`$ bounds discarded rows by $`\rho q^D(1-\pi)`$.
Each retained tuple has at most $`\prod M_e`$ lifts, proving (32a).

For two letters assign the bundles above each $z$ injectively to the
first $`w_e(z)`$ slots if $`z_e=0`$, the last $`w_e(z)`$ if $`z_e=1`$. At
a common context two different requested letters have disjoint sibling
projections, so these assignments cannot overlap. At any fixed vector
of slots the main projection is therefore injective on lifted rows and
is storage. Summing proves equality. This uses two letters, **not**
arbitrary binary blocklength. Since $`\rho\le m-r+1`$, failure $p$ with
$`(m-r+2)p<q^{-r}`$ forces more than $q^r-1$ main rows, hence a perfect
code at the same alphabet and budget, possibly with different tables.
This tolerance goes to zero. For the uniform rank-two matroid on $`m\ge4`$
points one has $`\pi(2)=1/2`$: two distinct rows differ in at least
$m-1$ places, and, translating one to zero, no two others can do so.
At $q=2^t$ perfection is equivalent to $`m\le q+1`$ [Bush]. In a complete
array the $q-1$ other rows agreeing with a fixed row in any column are
disjoint across columns. Conversely take any $m$ of $`y,x+\alpha y`$ on
all field pairs. The least attaining width can grow at capacity one.

**Minor chains.** At each minor remove loops and coloops, taking
$`(\pi,\Delta)=(1,0)`$ on the empty instance. For
$`\varnothing=S_0\subsetneq\cdots\subsetneq S_l=E`$ and
$`M_j=(M|S_j)/S_{j-1}`$,

```math
\pi_M(q)\le\prod_j\pi_{M_j}(q),\qquad
  \Delta_M\ge\sum_j\Delta_{M_j}.                               \tag{32b}
```

Reveal all words at successive layers. Given the earlier $`S_{j-1}`$,
lift each minor circuit through that set by adjoining the circuit to a
basis of the earlier set and taking a minimal dependence. Its new part
must be the entire minor circuit. Reserve its share at each new incidence;
different circuits use different shares. Freeze the unreserved shares
on the reduced minor and count them as free choices. The remaining
bundles obey its storage rules. A loop costs at most $`q^{d_e-1}`$ choices
using its singleton lift; a coloop costs at most $`q^{d_e}`$. Thus the
layer has at most
$`q^{\sum_{e\in S_j\setminus S_{j-1}}(d_e-1)+r(S_j)-r(S_{j-1})}\pi_{M_j}`$
possibilities. Multiply, then take binary log limits. For a direct sum
the storage sets multiply optimally and these are equalities. Thus the
matched success exponents add; the common capacity is
$`(\sum k_i)/(\sum(k_i+\Delta_i))`$, not a product or sum of capacities.
For instance use the seven nonzero binary triples as columns over
$`\mathbb F_2`$ and separately the same $0,1$ matrix over $`\mathbb F_3`$
(Fano and non-Fano). Each component has a full main array by evaluating
its columns on a free triple, so the direct-sum panel has capacity one
by separate block packing. The characteristic obstruction to a common
scalar representation is classical [DFZ06]. In fact normalize the
three coordinate points; rescale on the lines through the first to
make the two corresponding pair points $`e_1+e_2,e_1+e_3`$. Incidences
of the seventh point force it to be $`e_1+e_2+e_3`$ and the remaining
pair point to be $`e_2+e_3`$. The three pair points have determinant
$`\pm2`$, required zero in the first component and nonzero in the second.

**Failure, not success, has exponent one.** Denote those two matroids
by $`M_2,M_3`$, with $56,69$ positions and eleven lanes each. For $q=2^t$,
$`t\ge1`$, let $p$ be optimal joint **failure** on the second panel at
matched widths. This is also the failure on their direct sum with 22
lanes by (32), since bitwise addition solves the first panel. Then

```math
\frac{3}{1000q}\le p\le 1-(1-1/q)^3<3/q .          \tag{32c}
```

In particular $`-\log p/t\to1`$ while $`-\log(1-p)/t\to0`$. The constants
do not purport to be optimal. Write the columns in evaluation notation
$`(x,y,z,P,R,S,T)=(x,y,z,x+y,x+z,y+z,x+y+z)`$. Every nonzero ternary
basis determinant is $`\pm1`$ or $`\pm2`$ as an integer. Thus over any odd
cyclic alphabet all basis projections are bijections and the six
dependent triples still recover. Embed the array on $q-1$ letters,
using just one row if $q=2$. Split the mains over the **full** binary
$q$-letter alphabet. This proves the upper bound by (32).

For the reverse inequality suppose the seven mains store more than
$q^3-q^2/100$ rows. Projection on $x,y,z$ is injective. Fewer than
$q^2/100$ cells $`(y,z)`$ miss any $x$. Remove rows and columns of the
cell grid with at least $q/10$ incomplete cells each; fewer than $q/10$
of each are removed. Choose a complete remaining crossing $`(y_0,z_0)`$.
Take $`Y_{\ast}`$ to be the good rows complete at $`z_0`$, $`Z_{\ast}`$ **all** columns
complete at $`y_0`$. Their sizes exceed $4q/5,9q/10$ respectively.

The six common lines imply $`P=P_y(x), R=R_z(x), S=S(y,z)`$ and
$`T=L_z P_y(x)=M_y R_z(x)=W_{S(y,z)}(x)`$. All the displayed unary maps
at a complete cell are permutations by reverse recovery. Write
$`u=s(x)`$ with $`s=L_{z_0}P_{y_0}=M_{y_0}R_{z_0}`$. Relabel $P,R$ by
$`L_{z_0},M_{y_0}`$. On the two axes put

```math
A_y=L_{z_0}P_y s^{-1}=M_yM_{y_0}^{-1},\qquad
 B_z=M_{y_0}R_z s^{-1}=L_zL_{z_0}^{-1}.
```

At complete crossings $`A_y B_z=B_z A_y=W_{S(y,z)}s^{-1}`$.
The collections $`\mathcal A,\mathcal B`$ on the two axes have sizes
$`|Y_{\ast}|,|Z_{\ast}|`$, contain the identity, and lie in one collection of at
most $q$ pairwise everywhere-disagreeing permutations: distinct $S$
cannot give the same $T$ at any $x$, and $S$ determines either of
$y,z$ given the other.

Put $`D'=\mathcal A\cup\mathcal A^{-1}`$, $`K=(D')^2`$.
Every product of at most four members of $D'$ commutes with more than
$q/2$ members of $`\mathcal B`$, since each factor misses fewer than
$q/10$. Those members generate a transitive group (every orbit has
more than half the points). Hence such a product fixing a point is the
identity. Taking quotients shows $`|K|\le q`$. For $`a,b\in D'`$,

```math
|D'\cap abD'|=|a^{-1}D'\cap bD'|\ge2|D'|-|K|>|D'|/2 .
```

For $`g,h\in K`$ take a point in $`D'\cap g^{-1}D'\cap hD'`$. Writing
it as $g^{-1}c=hd$ shows $`gh=cd^{-1}\in K`$. Thus $K$ acts freely,
its order divides $q$, and it has order $q$. Over $7q/10$ members of
$`\mathcal B`$ belong to $`\mathcal A`$; each $`A_y`$ therefore commutes
with over half of $K$, hence all of it by the subgroup index. So $K$
is abelian.

There are more than $`((4/5)(7/10)-1/100)q^2>q^2/2`$ complete cells with
$`(a,b)=(A_y,B_z)\in K^2`$. There $`(P,R,S)`$ is equivalent to $`(au,bu,ab)`$
and must identify $`(a,b,u)`$, since $P,R,S$ form a ternary basis.
But a nonidentity involution $w$ exists by even order (pair each element
with its inverse), and $`(aw,bw,wu)`$ has the same image on the full
domain. This bounds the image size by $q^3/2$, a contradiction.
The 28 binary bases are ternary bases and cover each point 12 times;
intersecting with any subset $J$ gives $`12|J|\le28r_{M_3}(J)`$.
Thus $`\rho=7/3$` in (32a) and `$1/(100q)\le1-\mu\le(10/3)p`$, as claimed.

In fact **no common alphabet** works perfectly on the direct sum.
The argument above excludes every even order for the second array.
For the first array on any alphabet normalize a reference triple to
zero, labeling singletons by the value of $T$ with only that input
varied, and pair entries by $T$ with the remaining singleton zero.
All relabelings are bijective by the lines. Thus
$`T=R(P(x,y),z)=P(R(x,z),y)=P(x,S(y,z))`$. Setting $y=0$ and then
$x=0$ shows $P=R=S$ is commutative; the identities give associativity,
and the Latin property gives an abelian group. The map to the three
pair sums has image size $q^2$ by binary rank, so its kernel
$`(g,-g,-g)`$ with $2g=0$ has size $q$. Every element is killed by two,
excluding odd order $q>1$. For $2^t$ source letters the least common
edge alphabet on the sum is therefore $2^t+1$: use the two arrays at
$2^t,2^t+1$ separately and restrict the second message alphabets.
With $t$ edge bits the greatest perfect common bit length is $t-1$:
$`2^{t-1}+1\le2^t`$ for $`t\ge2`$, and length zero is trivial.

**A protected tuple, not ordinary capacity.** Compare security of
index codes [DSC] and leakage to a guessing adversary [LOY]. Here
there is no adversary side information, the measure is Shannon mutual
information, and the observer sees **only** the raw panel $W$.
Use deterministic codes on $`N(G,k)`$ with any determining list $J$
of size $D=v-k$, $k>0$. The protected data are the **joint** tuple
$`X_J`$ of independent source messages. Define

```math
p_u=2^{-Du}A_u(G),\quad g_u=-\log p_u,\quad
 \Delta=\beta(G)-k=\inf_{u\ge1}g_u/u\ge0 .
```

For $`\limsup I(X_J;W)/t\le\lambda`$, $`\lambda\ge0`$, the common capacity
for either error convention is

```math
C_{\rm det}(\lambda)=
 \begin{cases}
 1,&\Delta=0,\\
 \min\{k/(k+\Delta),\lambda/\Delta\},&\Delta>0 .
 \end{cases}                                                   \tag{32d}
```

Indeed at fixed $W$ the successful inputs form storage by the raw
simulation. The event that $`(X_J,W)`$ extends to a successful input has
probability at least the joint success $s$, but at most $`p_u`$ under
the product of marginals. For $`s>p_u`$, binary data processing gives
$`I(X_J;W)\ge D_2(s\Vert p_u)\ge s g_u-h_2(s)`$; the latter inequality
with mutual information on the left is trivial also for $`s\le p_u`$.
Use $`g_u\ge u\Delta`$ and (10).

For the code write a maximum storage set as $`(j,F(j))`$ on a subset
$P$ of the $J$ cube; extend $F$ arbitrarily elsewhere. First send
just $`X_{J^c}\oplus F(X_J)`$. It is uniform independently of $`X_J`$,
and on $`X_J\in P`$ specifies a shift supported off $J$ to undo as in
(1). Thus with exact independence and $`t\ge u`$, the best success
is precisely $`p_u`$. For perfection greedily cover the $J$ cube by
translates of $P$, covering at least fraction $`p_u`$ of the remainder
each time by averaging. Send the first covering index $L$ and the
same word evaluated at $`X_J\oplus a_L`$ for shift $`a_L`$. This time
both shifts are known and leakage equals $`H(L)`$. The number of
indices is at most $`\lceil(1+Du\ln2)/p_u\rceil`$. For $`p_u<1`$,
$`\Pr(L>j)\le(1-p_u)^j`$; comparison with a geometric distribution
by nonnegative divergence gives

```math
H(L)\le g_u+\frac{1-p_u}{p_u}\log\frac1{1-p_u}\le g_u+\log_2 e .
```

For $`p_u=1`$ take one index. The $`ku+g_u+O(\log(u+1))`$ bits fit at
the desired limiting positive rate by increasing $t$ as necessary.
This proves (32d), including sublinear leakage when $`\Delta=0`$.
With **absolute** leakage $`o(1)`$ bits, the capacity is one iff
$`\limsup_u p_u=1`$, zero otherwise: use the divergence converse and
the sharper displayed entropy bound along that subsequence. For exact
independence the same test applies at vanishing error; at zero error
it is $`p_u=1`$ for some $u$ by repetition. Fixing random tapes need
not preserve leakage, so no private-randomness extension is inferred.

**An explicit nonlinear improvement on a circuit panel.** Use the
rank-four Vamos matroid on four pairs $A,B,C,D$: rank is cardinality
capped at four except for the five pair unions other than $AB$, of
rank three. The exceptions intersect in at most two points, so at most
one replacement for a deleted basis point is forbidden. Here $m=8,k=12$
and the 41 circuits (five four-sets, 36 five-sets) give 208 positions.
Write $`\ell=\log 3`$. On this panel,

```math
C_F=\frac{36}{37}
 <\frac{12}{11+2/\ell}\le C_0=C_{\rm av}\le\frac{72}{73}
 <1=C_{\rm Shannon},\qquad E(\mathbf1)\ge1/6 .                \tag{33a}
```

The first equality holds over **every** finite field. The unrestricted
value between the bounds is not evaluated. This is not the different
classical Vamos network [DFZV, DFZ07], nor a new discovery of nonlinear
advantages or of non-Shannon bounds. Compare nonlinear network
separations [DFZ, BKLX], scalar index coding [LuSt] and direct
unicast broadcast-rate examples [SSA, SSA3].

For the main profile write $t$ for its total. All three-pair sets and
$AB$ have rank $t$ in the profile by spanning. Use Zhang-Yeung
[ZY; DFZ4, Theorem 1]:

```math
0\le I(A;B)+I(A;CD)+3I(C;D\mid A)+I(C;D\mid B)-2I(C;D).
```

Its positive coefficients are three on $AC,AD,CD$ and one on $BC,BD$.
Charge the negative $A,C,C$ to $AC$ and $D,D$ to $AD$. Each difference
is at most one by basis extension. The remaining expression is at most
$`5+6\cdot3-6t`$, giving $`t\le23/6`$. For linear ranks use Ingleton
[Ing], $`I(C;D)\le I(C;D\mid A)+I(C;D\mid B)+I(A;B)`$: the intersection
of the two row spaces maps into the intersections modulo $A,B$, with
joint kernel in $`A\cap B`$. Charging $C,D$ to $AC,AD$ gives
$`0\le2+3\cdot3-3t`$, hence $`t\le11/3`$. The share lift and its converse
in (32) apply verbatim in dimensions.

For the codes let $`f_t`$ on the four pair labels be two on singletons,
three on the five exceptional pairs, $t$ on $AB$ and larger sets and
zero at the empty set. For $`3\le t\le4`$, $`f_t\in K`$ suffices: create
two unit children per label, then forget the parents. Each child $c$
of $i$ is adjoined by $`h(Sc)=\min(h(S)+1,h(Si))`$. Indeed, on a uniform
joint type at length $n$ hash the parent words independently to $n$ bits.
Given a context $S$ the conditional parent list is uniform of size
$`L=2^{nh(i\mid S)+O(\log n)}`$. Expected collision is at most $1/L+2^{-n}$.
Markov and a union bound give a constant times this bound on the
context-averaged collision simultaneously for every $S$. Jensen bounds
conditional entropy below by minus its log; restriction and length bound
above. Pass to the limit as in (4). In the linear version use generic
linear forms: each required maximum rank has a nonzero minor polynomial;
their product can be made nonzero over a large finite extension. Restrict
scalars, scaling all dimensions equally. Expanding the minima leaves
$`\min_J(f_t(J)+|S\setminus\bigcup_{i\in J} i|)=\min(r(S),t)`$ on
the eight children, so all circuits recover. In this expression each
label $i$ denotes its pair. Use (4), or the dimension repair of (3),
then split into shares and use (10).

To produce $`f_{11/3}`$, add weight $1/3$ of **each** of the following
profiles: a common symbol on all four; a common symbol on each of
$AC,AD,BC,BD$ separately; one on each of $ACD,BCD$ separately; and
parity (two free symbols and their sum) on each of $ABC,ABD$ separately.
Unlisted coordinates are constant. For a better entropic witness take
bits $A,B$ with masses $`(2,1,1,2)/6`$ in lexicographic order,
$`C=A\wedge B,D=A\vee B`$. This is the four-atom family in
[DFZ4, Section XI, Conjecture 1] after swapping the two pairs, with
parameter $1/3$; **no conjecture** about its optimality is used.
The five entries for $C,A,CD,AC,AB$ are
$`(\ell-2/3,1,\ell,2/3+\ell/2,\ell+1/3)`$, with the corresponding
symmetries and all triples determining the atom. Add weight
$`\ell/2-2/3`$ of the all-common and of **each** parity profile, and
$`1-\ell/2`$ of each of the two three-way common profiles. Scaling by
$`2/\ell`$ gives $`f_{5-2/\ell}`$. Both weights are positive, and
$3^2>2^3$ gives the strict gain. This is a closed-cone construction,
not an irrational number of finite blocks.

**Eliminating the mains instead.** Compare the prior groupcast
conversions [MCJ, WLE, Wong]. For a groupcast system $H$ of order
$m$ with $`d_i\ge1`$ requests at $i$, form $`X(H)`$ with one position
per request. A clone knows its siblings and every bundle on its
particular side list. In each of the three cost models

```math
\beta(X(H))=\beta(H).                         \tag{33b}
```

Use a broadcast on bundle sums; in reverse, a whole bundle conditioned
on its neighboring bundles costs at most $`d_i-1`$ since its siblings
recover the indicated clone. Apply (3) with $`s=1,b_i=d_i-1`$.
In the LP direction a storage rank $`r_0`$ on the old positions lifts
to $`|S|-|J(S)|+r_0(J(S))`$, where $`J(S)`$ are the completely present
bundles. A nonfinal clone adds one, a final clone the old increment.
Equivalently in the code direction split each storage letter into
an arbitrary sum of $`d_i`$ letters. This also preserves finite perfect
broadcast achievability in that direction.

For the main circuit system alone take $`k_0=m-r`$ lanes, rather than
$k=2m-r$. Then $`C_{\rm cut}=C_{\rm Shannon}=1`$ and
$`C=k_0/(k_0+\Delta)`$ by (10),(33b): a basis spans in the LP, and
the matroid rank attains $r$. On the eight points this gives
200 positions and four lanes with

```math
C_F=12/13 < 4/(3+2/\ell)\le C\le24/25 .
```

Taking the $j$-fold lexicographic **index** power before the panel
with $4^j$ lanes gives $`C_{\rm Shannon}=1`$, $`C\le(24/25)^j`$ by
(10a). The bound first falls below $1/4$ at $j=34$ since
$`4\cdot24^{34}<25^{34}`$ but $`4\cdot24^{33}>25^{33}`$. These are
separations on specified instances, not an undecidable gap promise.

The same four-lane estimates even hold on **nine** positions.
Write $C=12,D=34,A=56,B=78$ and keep just

```math
1:256,\ 2:5678,\ 3:5678,\ 4:123,\ 5:1378,\ 6:345,\
 7:2356,\ 8:127,\ 8:347 ,
```

where $i:J$ requests $i$ from $J$. Only 8 splits in (33b). Before
splitting, $AB$ recovers $2,3,1,4$ in order, $ACD$ recovers $7,8$,
and $BCD$ recovers $5,6$. All five exceptional pairs cost at most
three. The directions give $`H(AC)\le H(A)+1`$,
$`H(CD)\le H(C)+1`$, $`H(AD)\le H(D)+1`$. In the Zhang-Yeung expansion
charge one $AC$ to $A$, two $CD$ to $C$ and two $AD$ to $D$; in
Ingleton charge one $CD$ to $C$ and one $AD$ to $D$. These give the
same two converses. Every retained request is a circuit recovery,
so the same witnesses suffice. Call this nine-position graph $`V_9`$.

An **exact** nonlinear versus linear comparison follows without
evaluating the unrestricted optimum on $`V_9`$. Join fifteen disjoint
copies of $`V_9`$ to 64 isolated positions by adding all side arcs in
both directions across the join. The cost of a join is the maximum:
freeze the other part for the converse, add padded broadcasts for
the code. Since $`15(3+2/\ell)<64`$ by $3^{19}>2^{30}$, the costs
are exactly $64$ and $65$ over every field, respectively. Thus this
199-session panel with 64 lanes has $`C_0=C_{\rm av}=1`$ and
$`C_F=64/65`$. These small index witnesses are shared with the
companion index analysis; the operational conversion is (10).

### 6.2. Individual links and thin fan-out

In the full circuit panel a side link $`j\to i`$ with at most $B$ possible
outputs forces $`p\le B\,2^{ht-(k+1)u}`$ at common length $u$. Indeed take
a determining list containing $`N_i`$, not $i$, such that exchanging $j$
for $i$ still determines. For a main, take a basis through its element
and replace the main by its omitted share. For a share of $e$ in $C$,
extend $C-e$ to a basis and omit all $C$-shares in $C$. In a sibling
exchange first recover the other nonbasis mains, then the sibling and
the main; in a main exchange first complete the bundle at $e$, then the
removed main via its $C$-share. The raw panel, the other $D-1$ letters
and the side word give $i$ and hence everything. This proves the bound.
At $h=k$ a perfect matched solution must permute every side alphabet.

If the intact $k$-lane panel has capacity one, limiting any nonempty
collection of side links incident to **one** position to $`\lfloor ct\rfloor`$
bits each, $`0\le c\le1`$, gives exactly $`(k+c)/(k+1)`$. For deletion,
pin that position in the old code and transmit its true word alongside
the old panel by increasing width by $`\lceil u/k\rceil`$. Its old side
outputs are constants, and its sink now needs no side inputs. Share
**duration** in proportions $1-c,c$ with the intact operation.

For a different saving keep all panel inputs but send one word to each
main and $`|C|`$ to each $C$-share. This preserves $`k/\beta(G_M)`$. Use a
translate cover on the mains alone, plus
$`D_e=Z_e-\sum_jT_{ej}`$ for each element. A main needs $`D_e`$. For shift
$z$ a share needs $`D_e-z_e`$ and $`z_{C-e}`$: it recovers the shifted main
and uses its siblings. The asymptotic cost is $`2m-\Gamma_M(\mathbf1)`$
per input bit. In contrast a **linear** index code always allows just
one word per terminal: send the broadcast contribution to its linear
decision and add the side contribution locally.

Here is a constructive guarantee even for the latter thin network $`P_M`$
without assuming linear optimality. Suppose $M$ is simple of rank three,
and $b+1$ is the maximum number of lines (rank-two flats) through a point.
With a privately subdivided $k$-lane panel and one final link each,

```math
\max_{z\ {\rm edge}} C(P_M-z)=k/(k+1)
 <kb/((k+1)b-1)\le C(P_M)\le k/\beta(G_M).                   \tag{34}
```

Over a sufficiently large binary extension field give every line a
distinct field element; pad each point's incident tokens to $b+1$ with
private tokens. In polynomials of degree at most $2b$ let the point
space vanish on those tokens. Its dimension is $b$. Two such spaces
intersect trivially by counting roots and span the hyperplane vanishing
at their common token. A third point is in this span on the line;
off it the product of its linear factors does not vanish at that token.
These spaces, used as linear forms on $2b+1$ free symbols, give all
triple and four-circuit recoveries. Split into shares. The quotient
length is $`vb-(a-m)b-(2b+1)=(k+1)b-1`$ field symbols. Use $k$ copies.

A deleted first edge, encoder feed or final link disconnects its demand;
a panel loss leaves at most $`(k-1)/\beta`$ and a side loss has the bound
above. To attain the side ceiling, pin a main $`Z_e`$ to zero in storage.
Assign the other points on each line through $e$ the common form
$`A+\alpha_L B'`$ in two free symbols with distinct slopes across lines.
Any triple circuit through $e$ uses equal forms elsewhere; one avoiding
$e$ uses identical forms or distinct directions. A noncollinear triple
spans both free symbols. This gives the needed recoveries even without
sides incident to that main, and quotient cost $k+1$ after splitting.
This proves the **maximum** over deletions, not equal damage on every edge.
The ordinary cut still equals one after any side or panel deletion:
one lost side splits at most one of the chains above in two and a
panel loss leaves $`k-1\ge m`$ lanes. Distinct chain ends use distinct
terminal edges.

**Why redesign matters.** On the four-cycle for two parallel points
write the four letters as $x,y,t,u$ knowing respectively $t,u,y,x$.
At eight letters, use binary triples and 64 distinct invertible matrices
$`A_{a,d}`$ of size three. Send $`a=x+y,\ d=t+u,\ b=t+A_{a,d}x`$. At
fixed transcript the side at each terminal sweeps the whole alphabet.
The four responses to side letter $z$ are
$`A^{-1}(z+b),A^{-1}(z+b+d)+a,A(z+a)+b,Az+b+d`$. At each port they
are all distinct maps: their linear parts give $a,d$, then the offset
gives $b$. Thus this fixed encoder needs all nine bits at each port,
even with redesigned downstream maps. Changing to $A=I$ needs just one
triple per port. There is no contradiction with (34) or with the optimized
nonlinear fan-out construction.

More generally suppose a fixed transcript is uniform on $N$ possibilities,
independent of each individual side tuple. If at each terminal the
answers for **any two different transcripts** agree on a random side
tuple with probability at most $`\eta`$, and the smallest final port has
$`B\le N`$ letters, with all sides supplied intact, then

```math
\frac BN\le P_{\rm fixed}^*
 \le\min\{\sqrt{\eta+(1-\eta)B/N},\,B/N+\sqrt{\eta}\}.          \tag{34a}
```

Distinguish the same $B$ transcripts at all ports. For the converse
group transcripts by the smallest port's output. In a group of size $j$,
let $`n_y`$ count answers equal to $y$ at the random side. The optimal
conditional success is $`\mathbb E\max_y n_y/j`$ and
$`\mathbb E\sum n_y(n_y-1)\le j(j-1)\eta`$. Bound $`\max n_y`$ by
$`\sqrt{\sum n_y^2}`$ or $`1+\sqrt{\sum n_y(n_y-1)}`$. Use concavity,
averaging groups with weights $j/N$. For the four-cycle $`\eta=1/2`$
since distinct affine responses coincide on at most half the letters.
Deleting one of three final lanes gives $B/N=1/8$, hence success
at most $3/4$, with the encoder held fixed.
Sending just $`(a,d)`$ has optimum $1/8$ on that compression: given these
and one side letter, $b$ remains uniform and the demand is bijective in
$b$. Guess $b=0$ jointly. At two or four letters a perfect fiber on
this cycle has bijective one-letter projections, so every response is
a permutation and $q!<q^3$. Eight is the first binary alphabet size
that can force the full transcript in this example.

**Forcing large ports on any finitely solvable circuit panel.** Suppose
the main array exists at $`q_0`$ letters and choose a prime $`p\mid q_0`$.
Put $Q=p^n$, $j=m+1$, $`q=q_0^{(m+2)n}`$, $b=q/Q^{j+1}$,
$`K=\mathbb F_{Q^j}`$ and $`d=\lceil\log_{Q^j}(q^k)\rceil`$. The integer
$d$ is independent of $n$. There is a perfect $q$-letter broadcast
with $`N=q^k`$ and $`\eta=d/Q`$ in (34a) for large $`n`$.

Use the product array at $q$ and the additive alphabet
$`\mathbb F_Q\times K\times\mathbb Z_b`$. Let $H$ record the $m-r$
nonbasis offsets from the unique array row matching the basis. Its
fibers are translated arrays. If $`d_e=1`$ the circuit through $e$ is
a component: another circuit intersecting it would give, by strong
circuit elimination, a second circuit through $e$. On any such component
use the zero-sum array and the sum as label instead. Keep the restriction
of the original array on the other components.

Choose one distinguished share per bundle. The proposed transcript
$`W=(V_1,\dots,V_m,H)`$ labels a polynomial $`g_W`$ over $K$ of degree
at most $d$ with zero constant term. Use its $k$ high ($K$-valued)
coordinates as the first $k$ positive-degree coefficients and pack
the remaining coordinates injectively into the rest. For $`\lambda`$
of degree $j$ over $`\mathbb F_Q`$ set

```math
J_W(s,y,z)=(s,y+\lambda g_W(s),z),\qquad
 V_e=Z_e-\sum_{T\in T_e\setminus\{T_e^*\}}T-J_W(T_e^*).
```

The apparent recursion is harmless. All low coordinates are known
by subtraction and the high coordinates of $H$ are known. The matrix
on the remaining unknowns is $`I+\lambda(s_e^i)_{e,i=1}^m`$ with
$`s_e`$ the selector of $`T_e^{\ast}`$. Its determinant polynomial has constant
one and degree at most $m<j$, so the solution is unique.

Given $W$ each main reads its equation, and each share first recovers
its main from the circuit context and $H$, then solves for the share.
Each fiber has $q^D$ rows: above every main row all but one share per
bundle are arbitrary. All sibling strings are thus uniform independently
of the mains; full bundles are uniform since each main is uniform. The
circuit contexts themselves are independent-coordinate projections.
This gives the required transcript and side laws. At a main or an
ordinary share, fix the other sides except the distinguished share.
Agreement for $`W\ne W'`$ requires $`g_W-g_{W'}`$ to take a prescribed
value at its uniform selector. At the distinguished share the responses
are $`J_W^{-1}(a_W-U)`$ with $U$ the sum of siblings and $`a_W`$ fixed by
context and transcript. For a one-share component take $U$ the sum of
the other circuit mains and $`a_W`$ the component label minus $`V_e`$.
In either case $U$ is uniform. Equal outputs require equal selectors,
then the same polynomial test. There are at most $d$ roots. Consequently
optimal joint success is within $`\sqrt{d/Q}`$ of $B/N$ **holding the
encoder fixed**; losing one final word can make it tend to zero.

**One final word and redesign at fixed alphabet.** For any reduced
matroid, perfection on $`P_M`$ with alphabet size $q$ is equivalent to the
following finite test related to multilinear representation [KYc].
For each prime $`p\mid q`$, writing $`b=\nu_p(q)`$, there must exist
$`K_p\subseteq(\mathbb F_p^b)^E`$ a subspace with

```math
\dim\pi_S K_p=b\,r(S)\quad(S\subseteq E).   \tag{34b}
```

The dimension multiplier is prescribed. In the easy direction take the
product of the subspaces as an additive alphabet array. Each circuit
recovery $`g_{e,C}`$ is a homomorphism. Split mains into shares and
broadcast the coset of the resulting subgroup. The fan-out can read
$`Z_e-\sum T_e`$ and $`\sum T_e-g_{e,C}(Z_{C-e})`$ from the coset,
one letter per corresponding main or share terminal.

For necessity write $W$ for the transcript. At fixed side tuple the
$q$ possible demands need disjoint nonempty sets of final symbols,
hence singleton sets. The main and share ports are thus functions of
$W$ of the forms $`A_e(Z_e,T_e),B_{e,C}(T_e,Z_{C-e})`$, bijective in
the demanded coordinate. By Section 6.1 each transcript fiber has a
complete main array; above each row any $`d_e-1`$ prescribed siblings
can occur, by taking a determining list through a basis containing $e$.
At fixed $`Z_e`$ and siblings, $`A_e`$ is bijective also in the remaining
share: each port output occurs in a fiber containing those data.
So for any row of a fiber **all** bundles solving its equation $`A_e=a`$
occur there.

Define $`F_{e,C}^a(z_C)=B_{e,C}(t_e,z_{C-e})`$ using any bundle solving
$`A_e(z_e,t_e)=a`$. Extend one choice to a full input; in its fiber all
other choices give the same response. Fixing the siblings shows bijectivity
in $`z_e`$. Now prescribe $`z_C`$ and all the $`a_e`$ independently. The
resulting fiber projects onto $`q^{|C|-1}`$ circuit tuples contained
in the indicated level set of **each** $`F_{e,C}^{a_e}`$. Every such
level set has exactly this size. Vary $`a_e`$ while holding another
fixed: the partitions coincide independently of all choices. Their
common label $`L_C`$ is therefore bijective in every argument.

At each $e$ choose the **same** distinguished share for every incident
circuit. Fix the others at reference values; write $`\mu_a(z_e)`$ for
the solution in that share and $`g_a=\mu_0^{-1}\mu_a`$ for a reference
output $0$. These $q$ permutations are pointwise disjoint, and
$`F_{e,C}^a(z_C)=F_{e,C}^0(g_a z_e,z_{C-e})`$, so each induces a
permutation on $`L_C`$. For an incidence all input permutations inducing
output permutations form a group. An input fixed point forces the
output permutation to fix every label by varying another argument, then
forces the input permutation to be identity. Thus there are at most
$q$ permutations, exactly the displayed ones; the input group is the
same at all incidences of $e$. The output action is regular as well
since a fixed label gives an input fixed point.

Output groups of different arguments commute. At a circuit of size at
least three they coincide and are abelian: two other groups exhaust the
centralizer of the first, since commuting with a transitive action leaves
at most $q$ choices. Use origins to label letters by their group elements.
Every such $`L_C`$ is then a sum of letter images under isomorphisms.
Keep one point per parallel class and remove resulting coloops. All
remaining circuits are original circuits of size at least three. Subtract
one row of a projected fiber array on this restriction of rank $r'$.
The simultaneous homogeneous kernel contains $q^{r'}$ rows and has no
more by fundamental circuits. Each basis projection is a group isomorphism.
For each finite abelian group replace its $p$-primary part $D$ by
$`\bigoplus_{j\ge0}p^jD/p^{j+1}D`$. Dimension is $`\nu_p(|D|)`$, and
this construction preserves products, compositions, sums of maps and
isomorphisms. The basis maps thus remain invertible and the circuit
equations still recover the missing entry. This gives (34b) without
assuming that arbitrary kernels are preserved. Restore free blocks
for coloops and duplicate parallel elements.

For example the four-point rank-two uniform matroid at $q=10$ passes
the full-array test but fails (34b) at $p=2$ (only three binary
directions). Existence of two orthogonal Latin squares of order ten
is classical [Parker, BSP]; the point is the port constraint.
For the array use seven constant rows on $`\mathbb Z/7`$;
in each of the following patterns put $7+j$ at the star and
$`x+2^j d\bmod7`$ at each displayed $d$, for $j=0,1,2$ and $`x\in\mathbb Z/7`$:

```math
(*,0,1,3),\quad(0,*,2,1),\quad(0,1,*,5),\quad(0,6,5,*).
```

Add seven to each entry of $`(x,y,x+y,x-y)`$ over $`\mathbb F_3`$ for
the last nine rows. In any two columns the two patterns with stars
elsewhere give differences from opposite cosets of $`\{1,2,4\}`$, and
the mixed and constant pairs are covered exactly once. This finite
failure persists under redesign, but both binary capacities are one
by the four-letter solution.

### 6.3. Several limited links

Restrict only the share-to-own-main links to $`\lfloor c_{e,C}t\rfloor`$
bits; let $`c_e`$ be their minimum rate at $e$, with full rate one.
At common demand $R$ put $`y=\min(1,R)`$. For the full panel the exponent is

```math
v[R-1]_++[\,2my-\Gamma_M(\min(y,\mathbf c))-h\,]_+ .          \tag{35}
```

The zero set gives both closed common-rate intervals. To prove the
nontrivial direction, use the capped labels of (10), fix the raw panel,
put $`l=\min(u,t)`$, $q=2^l$, $`Q_e=2^{\min(l,\lfloor c_e t\rfloor)}`$,
$`M_e=q^{d_e-1}`$. For each main tuple $z$ let $`w_e(z)`$ count the
different bundles at $e$ above it. Its fiber size is at most $`\prod w_e(z)`$.
At request $j$ for $e$ and fixed circuit context $x$, count the sibling
strings giving each main letter $b$ by $`n_j(x,b)`$. Their sum is at most
$`M_e`$: siblings and context determine the missing share and main. For the
cheapest incident share count sibling strings with letter $b$ over **all**
contexts by $`m_e(b)`$. Their sum is at most $`Q_e M_e`$, by the restricted
main input. All relevant counts for $`z_e`$ are at least $`w_e(z)`$.

Partition tokens $`(b,i)`$, $`1\le i\le m_e(b)`$ into at most $`Q_e`$ bins of
size at most $`M_e`$. Order the tokens uniformly at random, independently
per element. Retain the first letter per bin; for each request predict
the letter of the first token with $`i\le n_j(x,b)`$, arbitrarily if empty.
For $z$, each of its first $`w_e(z)`$ tokens is eligible in every request
and suffices if first among those lists and its own bin. The events for
these tokens are disjoint and each union has size at most $`(d_e+1)M_e`$.
The surviving tuples obey main storage on at most $`Q_e`$ letters per
element. Averaging bounds the original fiber by
$`q^{a-m}A_{\rm main}((\log Q_e)_e)\prod_e(d_e+1)`$.
For the reverse bound without this constant, pad an optimal short
main set and use all XOR splits. Each main only needs the first
$`\log Q_e`$ bits of each share. Those same projections work on every
translate. Apply (1) and the perfect cover with $`o(t)`$ dilation. For
$h=0$ no positive common demand is possible. This proves (35).

Pinning a subset $S$ of mains gives main storage of the contraction $M/S$:
the closure of $A$ there is $`\operatorname{cl}_M(A\cup S)-S`$ and circuit
recovery generates closure. Thus deleting at least one such side into each
main in $S$ gives cost $`2m-\Gamma_{M/S}(\mathbf1)`$. For almost-entropic
$M$, $`\Gamma_M(\mathbf x)=\min_{B\ {\rm basis}}\sum_{e\in B}x_e`$.
Basis projection bounds above. Freezing $S$ on a largest class costs
at most $`r(S)`$ per unit, so contractions attain full rank. Layer the
widths, pinning elements below each level; greedy selection in increasing
weight order fills a basis of every pinned set and realizes the layer sum.

For instance, adjoin a disjoint parallel class of three to a reduced simple
rank-three $M$ on $m$ points, writing $`\Delta=3-\Gamma_M(\mathbf1)`$
for the **original** deficit. Take $`h=2(m+3)-3`$. At intact width one over an extension
field use distinct slopes $`A+\alpha_e B`$ for original mains and a common
independent letter for the three added mains. Splitting and quotienting give
a binary vector solution. Limiting one new incoming share link to $c$
gives $`C=\min(1,(h+c)/(h+\Delta))`$: the two main contributions at rate
$`R\le1`$ are $`(3-\Delta)R`$ and $`\min(R,c)`$. This is a marked deletion
experiment, not the thin network of (34).

### 6.4. One code before the erasure mask is known

Robust multicast codes for multiple failure patterns have a classical
algebraic theory [KM]. Here the demands are separate and the exponent
concerns a simultaneous success set. Fix $`f\ge1`$. A missing input is
flagged; use one extra bit if flags
must be sent in-band. Success here means the **same input** works for
all masks of at most $f$ erasures. On each fixed graph there are finitely
many masks, so vanishing maximal-over-masks average error is equivalent
to this simultaneous success tending to one.

**Side erasures only.** Put $`S=\{e:d_e\le f\}`$, $`g_e=[d_e-f-1]_+`$,
$`D_f=r-r(S)+\sum_e g_e`$, $`h_f=v-D_f`$. With the convention that
contraction loops are constants and coloops free, put
$`\Delta'=r-r(S)-\Gamma_{M/S}(\mathbf1)`$. Then

```math
\beta_f=h_f+\Delta',\quad C_{\rm side}=\min(1,h/\beta_f),\quad
 P_\cap^*(t\mathbf1,t;h_f)=A_f(2^t)/2^{D_ft}.                 \tag{36}
```

Here $`A_f`$ imposes every per-terminal side deletion as a request; masks
of this kind cannot affect the panel. Mains on $S$ are constant, and
their shares are determined given the mains. Elsewhere retain any $`g_e`$
siblings $U$ of a requested share. Together with its circuit context
these give the share and then the main. Given all mains, $U$ determines
the bundle. Hence
$`H(T_e\mid Z)\le g_et-H(Z_e\mid Z_{C-e})`$.
Use the largest such cost per element in (3), with empty contexts for
$S$. For equality take main storage with $S$ pinned. Over a sufficiently
large binary extension field let the $`d_e`$ shares be evaluations of a
degree-at-most $`g_e`$ polynomial with leading coefficient $`Z_e`$ and free
lower coefficients [RS]. A main interpolates. A share can interpolate
unless all $f$ erasures are siblings; then its full circuit gives the
leading coefficient and $`g_e`$ evaluations suffice. Pinned bundles can
be constant. This proves the asymptotic cost. For the finite packing take
basis mains in $M/S$ and $`g_e`$ siblings at each active element, excluding
a fundamental-circuit share for each nonbasis element (use a lift through
$S$). This determines all mains and then all shares; apply (1)'s packing.

**Any physical edges.** Assume every $`d_e>f`$, set $h=k+fm$, and use
$f+1$ private two-edge paths per source to the encoder, with sides only
from the first of their intermediate vertices. Use separate panel relays
at depth four. Then

```math
\frac{h-f}{h-f+\Delta}\le C_{0,\rm all}=C_{{\rm av},\rm all}
 \le\frac h{h+\Delta},\qquad
 \lim_t-t^{-1}\log P_{\cap,\rm all}^*(t\mathbf1,t)=\Delta .   \tag{37}
```

This is **not** an exact off-saturation capacity formula. Erase $f$
first edges of one source for the unit ceiling. Restricting to side
erasures gives $`P_\cap\le2^{ht-(h+\Delta)u}`$, since the encoder still
produces a fixed function of the inputs.

For the matching exponent copy the messages on all feeds. At any one
terminal the side and panel paths are disjoint, so at most $s$ sides
and $l$ panel words disappear with $`s+l\le f`$. The polynomial lift
$`\mathcal A`$ of a largest main set at $q=2^t$ has size
$`q^{\sum g_e} A_{\rm main}`$ and side projections of size at most
$`q^{n_i-f}`$ for $`n_i=|N_i|`$. At a main count coefficients; at a share
the circuit context already fixes the leading one. Independently activate
each of $q^h$ panel labels with probability $`1/(2K)`$, where

```math
K=1+\sum_i\sum_{s=0}^f{n_i\choose s}\sum_{l=1}^{f-s}{h\choose l}.
```

Give each an independent uniform translate. Conditional on one active
label covering an input, the chance of another covering it is at most
$`1/(2K)`$ by $`|\mathcal A|\le q^{v-h}`$. For each pattern with $`l\ge1`$,
at most $q^l$ rival labels agree on the surviving panel; agreement also
with the visible side projection costs at most $q^{s-f}$ per active
rival. Reject on any such conflict. With probability at least $1/2$ no
rejection occurs; accepted events are disjoint across labels. The
terminal identifies the surviving consistent label and then decodes.
Thus a fixed simultaneous code attains $`P_\cap\ge A_{\rm main}/(4Kq^r)`$.
In-band flags use $t-1$ data bits and guess a bit per source, an
exponent-neutral change.

Cover the input cube with translates of that successful set; send the
shift index in $`\Delta t+o(t)`$ extra bits protected by an $[h,h-f]$
erasure code [RS]. The collector knows all messages, terminals adjust
the surviving sides, and the extra duration is $`\Delta t/(h-f)+o(t)`$.
For equality of the two error conventions, start instead with a reliable
common code. Eventually $`u\le t`$ by the one-surviving-exit bound. Copy
the sources on feeds and sides and compute the original **fault-free**
panel centrally. Each terminal can simulate the old code with its own
missing paths erased just on their last edges. Those masks can differ
by terminal; every simultaneous winner still works. Now the same covering
argument needs only $`O(\log t)`$ extra bits. This is why reliability
can be upgraded here.

If redesign is allowed **after** seeing a mask, discard any affected
panel lanes and mark sources with any missing side path. These counts
sum to at most $f$. Pretend marked inputs are zero, send every main
and every bundle XOR, then the true marked messages. One bit per edge
suffices since $`h-f-2m=f(m-1)-r\ge0`$. This is a different quantifier
from (37).

## 7. Measuring an improvement over routing

Coding gains and the use of index reductions to study networks are not
new [ACLY, HKL, ESG, EEL]. The point here is to determine the gain
over **fractional multicommodity routing** on the specified graphs,
including which side of a price comparison is achievable.

### 7.1. Separate demands

In a second family, indexed by $G$ and an integer $`p\ge1`$, give each
$`X_i`$ and each $`D_{ij}`$, $`j\in[p]`$, a separate source and sink. Each
source can send two units to a central encoder broadcasting $v$ units
$U$ to all terminals. A chain of unit words runs down each row:
$`T_{i0}=X_i`$ denotes the initial two-unit supply, and $`T_{ij}`$ for
$`j\ge1`$ is formed from $`T_{i,j-1},D_{ij}`$. Its splitter
serves the next gate and the $`D_{ij}`$ sink, which also receives
$`D_{-i,j}`$. Final words $`T_{ip}`$ are supplied as side information in
the pattern of $G$ to the $X$ sinks. Direct source feeds have two units;
the gates do not feed the encoder. Then

```math
C_{\rm rout}=1,\qquad C_0=C_{\rm av}
       =1+\frac{[\gamma(G)-p]_+}{v+p}.                          \tag{38}
```

Route $X$ centrally and $D$ through their gates. Only the central panel
can route $X$ to its own terminals. To improve, pass the first $t$ bits
of $X$ down the rows and broadcast a perfect index code on these parts,
the extra $`v(u-t)`$ bits and $p$ column sums of $D$ of length $u$.
The cost $`\ell_t+v(u-t)+pu\le vt`$ approaches the active branch;
$u/t<2$ suffices.

Conversely take uniform successes and let $`s=\max_i H(T_{ip}\mid U,D)`$.
Given $U,D$, the final words recover $X$ and vice versa; they obey the
$`G`$ recoveries. Hence $`H(X\mid U,D)\le s\gamma`$ by (3). Reveal $`D`$
outside a maximizing row $i$, then its entries in order. With $J$ the
previously revealed entries, the next costs

```math
H(D_{ij}\mid U,J)=I(D_{ij};T_{ij}\mid U,J)
 \le t-H(T_{ij}\mid U,D)\le t-s
```

by the terminal and the later gates. Thus
$`(v+p)u+\log P\le(v+p)t+(\gamma-p)s`$ and (38) follows. The comparison
for routing optimality is $`\beta\ge v-p`$, the **opposite direction**
from a panel saturation comparison.

The same bound gives $`E(R\mathbf1)=(v+p)[R-C]_+`$ for $`0\le R\le2`$.
For $`t\le u\le2t`$ on the active branch use the preceding load. Otherwise
send the own prefixes through the gates and the raw principals plus
one tail sum per column on the panel. Omit surplus panel bits and guess
their most frequent joint value. The surplus divided by $t$ approaches
the converse, and routing works below one.

**Several requests, separate auxiliary sinks.** For a groupcast system
$H$ on $m$ positions with $`d_i\ge1`$ requests in row $i$, use one
unicast each for $`X_i`$, $`D_{ij}`$ ($`j\le d_i$`) and `$R_{ia}`$ ($`a\le p`$).
Feed an $m$-unit broadcast panel from everyone, with two units per
source and two units also on each direct source supply. Use exactly
the row recursion below for (38a), but with **one** letter per group,
unit gates and these sink inputs besides the panel:

* $`X_i`$: its row's $`D_i,R_i`$, and $T$ on the union of its side sets;
* $`D_{ij}`$: $`Z_{ij}`$, the other $`D_i`$ and $`T_{N_{ij}}`$;
* $`R_{ia}`$: $`V_{ia}`$ and the other entries of price column $a$.

Writing $`\gamma=\gamma(H)`$, the routing common rate is one and

```math
C=C_0=C_{\rm av}=1+\frac{[\gamma-p]_+}{2m+p},\qquad
 E(R\mathbf1)=(2m+p)[R-C]_+\quad(0\le R\le2).                \tag{38b}
```

This is **not** (38a) at $L=1$: in particular the source cuts differ.
Only the panel routes principals. For the converse use uniform successes,
$B$ for the panel, $`U=(B,R_{\rm prices})`$, $`d=\sum d_i`$ and
$`s=\max_i H(T_i\mid U)\le t`$. The price argument in (38) gives
$`H(R_{\rm prices}\mid B)\le(m-1)pu+p(t-s)`$. Given $`U,T_{N_{ij}}`$,
the siblings and $`Z_{ij}`$ recover $`D_{ij}`$ and then determine the
row end. Thus

```math
H(D_i\mid U,T)\le(d_i-1)u+t-\max_j H(T_i\mid U,T_{N_{ij}}).
```

Apply (3) to $T$ given $U$ and add: $`H(T,D\mid U)\le(d-m)u+mt+\gamma s`$.
The principals then decode. Subtracting from the nominal entropy gives
$`-\log P\ge(2m+p)(u-t)+(p-\gamma)s`$, implying the converse even at
finite width. For $`t\le u\le2t`$ and $`\gamma>p`$, pass each principal
prefix down its row, masked by the local dummy prefix and then unmasked
using that dummy at the next gate. Pass clean prefixes through the price
gates. Send the groupcast prefix broadcast, principal tails, one sum
of dummy tails per row and one sum of full price messages per column.
The total is $`\ell_t+2m(u-t)+pu`$. Each dummy sink uses its particular
request to remove the mask. On the other branch pass own prefixes at
the gates and send raw principals and the row and column tail sums,
cost $`mu+(m+p)(u-t)`$. Omit the excess as above. Strict slack and
closure give perfect achievability; dimensions give the common formula
with $`\gamma_F`$. At the endpoint two, excesses $`o(t)`$ in message
length can be guessed.

**Grouped auxiliaries: a different exact rate and exponent.** Let $H$
be a groupcast system on $`m\ge L`$ positions, $`d_i\ge1`$ requests at each,
$`\gamma=m-\beta(H)`$, and take integers $`L,p\ge1`$. Besides the $m$
principal sources $`X_i`$, use groups $`D_{ij}`$ per request and $`R_{ia}`$
per row and price column $`a\in[p]`$. Each group has $L$ separate unicast
pairs, each with the same demand length as a principal. All sources
have a private width $L$ exit, feed a common encoder and can provide
the direct supplies below. The encoder broadcasts $m$ words to everyone.
Row gates have width $L$ before branching, with inputs

```math
Z_{i1}\leftarrow(X_i,D_{i1}),\quad
 Z_{ij}\leftarrow(Z_{i,j-1},D_{i,j-1},D_{ij}),\quad
 V_{i1}\leftarrow(Z_{i,d_i},D_{i,d_i},R_{i1}),\quad
 V_{ia}\leftarrow(V_{i,a-1},R_{ia}),\qquad T_i=V_{ip}.
```

A principal sink sees its row's auxiliary messages and $T$ on the
union of its side sets. Each $`D_{ij}`$ sink sees $`Z_{ij}`$, other
dummy groups of its row and $`(T_l,D_l)`$ for $`l\in N_{ij}`$. Each
$`R_{ia}`$ sink sees $`V_{ia}`$ and $`R_{la}`$ for $`l\ne i`$. Supply each
source separately at full exit width; no group obtains its own inputs
directly. Then

```math
\begin{split}
 C_{\rm rout}&=1,\qquad C_0=C_{\rm av}
  =\min\{L,\max\{1,(L+m/(\beta+p))/(L+1)\}\},\\
 E(R\mathbf1)&=[(m+L(\beta+p))(R-1)-[\gamma-p]_+R]_+
                       \qquad (0\le R\le L).
 \end{split}                                                   \tag{38a}
```

Only the panel can route principals to their sinks; it can carry them
at rate one while each gate routes its own group.

For the converse let $`u\ge t`$ be the length and use uniform successful
inputs. With $B$ the panel, $`U=(B,(R_{ia})_{ia})`$ and $`F_i=(D_i,T_i)`$,
put $`s=\max_i H(T_i\mid U,D_i)\le u`$ since only $`X_i`$ is missing from
the generation of that row. Given $B$, the price messages cost at most
$`(m-1)pLu+p(Lt-s)`$: leave a maximizing row last, decode through its
gates in order as in (38), and use that each gate and later prices
determine the end. For request $ij$, supply the other groups of $`D_i`$
and $`Z_{ij}`$ besides $`U,F_{N_{ij}}`$. Recover $`D_{ij}`$ and finish the
row. Thus the conditional cost of $`F_i`$ is at most
$`b_i=(d_i-1)Lu+Lt`$ and its width given $U$ at most $`b_i+L(u-t)+s`$.
Apply (3) to these **whole** tuples. They and $U$ give all inputs,
so subtracting the entropy bound from nominal length yields

```math
-\log P\ge(m+L(\beta+p))(u-t)+(p-\gamma)s .
```

Minimize the right side over $`0\le s\le u`$.

For $`t\le u\le Lt`$ concatenate the $t$-bit prefixes in each dummy
group, mask with the padded principal and send through its gate.
The next gate strips the mask using the supplied group. Each price
gate carries $`X_i`$ and $Lt-u$ bits of its own group. Sum the remaining
$`(L+1)u-Lt`$ bits across rows per price column on the panel. In each row
also sum the dummy tails over requests. Use **two** groupcast broadcasts,
for the principals and for these row sums. Dummy sinks decode the
principal to remove the mask and the tail sum to remove the other
tails. Principal sinks need only the first broadcast. Limiting total
load is $`(\beta+p)((L+1)u-Lt)+o(t)`$. Alternatively send only own
prefixes at the gates, raw principals on the panel, the same coded
dummy tails and the shorter price sums. This costs
$`mu+L(\beta+p)(u-t)+o(t)`$. Choose the better load and hardwire a most
frequent joint value of the excess panel bits. This is a success
argument, not an assumption of a large winning rectangle. With strict
slack the perfect broadcasts fit; take closure. Dimensions give the
capacity formula with $`\beta_F`$ for linear codes. As a finite example
use a $3$ by $3$ array with row and column recoveries. Four entries
determine the others, and zero line sums suffice, so $`\beta=5`$. At
$L=2,p=1,t=6,u=7$ the two broadcasts and the price sum use exactly
$`5(7+2)+9=54`$ bits, attaining $C=7/6$.

### 7.2. Two demands only

Here is a separate exact transfer for **both** objectives, including its
finite converse. Allow $G$ to be groupcast, take even $`b\ge2`$, $`v\ge2b`$,
and repeat each old position's requests until there are $`d_i\ge2b`$.
Put

```math
m=v+2b,\quad p=v+b/2,\quad a=\sum_i d_i+2b,\quad
 f=v(1+2b)+b,\qquad n=a+f .
```

The following graph has

```math
\begin{gathered}
 C_{\rm rout}=n,\quad C_{\Sigma,\rm rout}=2n,\quad C_{\rm cut}=n+m/2,\\
 C_0=C_{\rm av}=C_{\rm out}=C_{\Sigma,0}/2=C_{\Sigma,\rm av}/2
       = n+\tfrac14[b-\beta(G)]_+.                            \tag{39}
 \end{gathered}
```

The fieldwise result uses $`\beta_F`$; the full edge Shannon program
uses $`\beta_{\rm PM}`$. All words below have one unit
bottleneck before any branching. A dependency arrow lists allowed inputs,
not an enforced gate. There are $v$ old rows, rows $`L_j,T_j`$ for
$`1\le j\le b`$, and $p$ columns. Ordinary column $i$ visits old row
$i$, then all $L$ rows, then all $T$ rows. Column $v+j$ visits
$`L_{2j-1},L_{2j}`$. Thus there are $f$ visits.

1. For each request in a row create $`W_{ij},D_{ij}`$ in series. Each
   auxiliary row has one request. The first $W$ is computed with feeds
   of widths $m,n$ from $A,B$. Each later $W$ uses the previous $D$
   and one fresh word from $B$. Each $D$ uses its $W$ and a word from $B$.
2. Start at the row's last $D$. At each visit in column order form
   $`Y_{ih}\leftarrow B`$, $`F_{ih}\leftarrow(P_{\rm prev},Y_{ih})`$,
   $`P_{ih}\leftarrow(F_{ih},Y_{ih})`$. Give the row end $`E_i`$ to terminal $A$.
3. In column order down each column start $`S_{0h}\leftarrow A`$ and
   update $`S_{ih}\leftarrow(S_{\rm prev},E_i)`$,
   $`Q_{ih}\leftarrow(F_{ih},S_{ih})`$. Give the last $S$, called $`V_h`$,
   to terminal $A$, all $Q$ to terminal $B$.
4. The visible pair of an old row is its own $`(F_{ii},Q_{ii})`$;
   for an $L$ row use its nonordinary visit. An answer $`R_{ij}`$ sees
   its $`W_{ij}`$. Additionally $L$ answers see all old visible pairs;
   $`T_j`$ answers see those and the $`L_j`$ visible pair; old answers see
   the visible pairs of their request neighbors and all auxiliary answers.
   All answers go to terminal $B$. They come **after** the visits.
5. A separate common panel $U$ of width $n-p$ has feeds of this width
   from both sources and supplies both terminals.

Route $A$ on the panel and column chains, $B$ on the $W,R$ and $Y,F,Q$
paths. For a routing sum certificate put $c=2b+1$. Assign cost one
to each $W,F$ and noninitial $S$ bottleneck, $`c-\ell_h`$ to the initial
word of a column of length $`\ell_h`$, $c-1$ on the last branch from
each $Q,R$ into the second sink, and $c$ on each panel lane. Total
cost is $2nc$. An own path from $A$ uses a panel lane, a full column
or an entire row of at least $c$ stages; an own path from $B$ outside
the panel visits a charged unit before the final branch. The two
individual and joint cuts are $n+m,2n-p,2n+m$ by the terminal banks
and panel. To attain these cut counts use panel paths, complete chains
and rows for $A$, the direct paths for $B$. For the joint test start
each row at $A$, exit at each $W$ via its answer, restart from $B$ into
$D$, exit at each $F$ via $Q$, restart from $B$ via $Y$ into $P$, and
finish at $E$; retain the column chains. This proves the cut claims.

**Converse.** On uniform successes let $`Z_0=(U,Q)`$, $`Z=(Z_0,R)`$,
$`e=H(E\mid Z)`$, $`l=at-H(R\mid Z_0)`$, $`b_{ih}=t-H(Q_{ih}\mid U)`$.
Only $Z$ is known to decode $B$. In the fixed column order set

```math
s_h=t-H(V_h\mid E,Z,V_{<h}),\quad
 x_{ih}=I(F_{ih};V_h\mid E,Z,V_{<h}),\quad y_{ih}=s_h+x_{ih}\le t .
```

Since the rest of a column uses only $`S_{ih},E`$,

```math
H(F_{ih}\mid Z_0)+t-y_{ih}
 \le H(F_{ih},S_{ih}\mid Z_0)\le 2t-H(Q_{ih}\mid U).
```

Select the visible $F$ on each old and $L$ row. Choose the $b$ smallest
old $`y_i`$, with index set $J$ and maximum $s$ in $J$. Match the $T$ rows
bijectively to these columns, selecting their $F$ there. Write $D'$ for
all selected words and subscript $i$ alone for selected quantities.
Given $Z$ one can finish each row, so

```math
H(D'\mid Z)=e+d,\qquad
 d=H(D'\mid E,Z)\ge I(D';V\mid E,Z)
 \ge \sum_h\max_{i\ {\rm selected\ in}\ h}x_{ih}.
```

This uses the chain rule in the **same** column order, counting a maximum,
not a sum within a column.

Let $`J_{ij}`$ consist of the selected words for the side rows used by
answer $ij$ and, on old rows, all auxiliary answers. Set
$`c_{ij}=t-H(R_{ij}\mid Z_0,J_{ij})`$. The other visible halves are in
$`Z_0`$. Given $`B,W_{ij}`$ one can simulate through the selected visit,
so the conditional recovery costs on the selected words given $Z$ are at
most $`H(W_{ij}\mid Z_0,J_{ij},R_{ij})\le c_{ij}`$. Expanding auxiliary
answers before old answers gives

```math
\sum c_{ij}\le at-H(R\mid Z_0,D')
             =l+H(D'\mid Z_0)-H(D'\mid Z).
```

Apply (3) just to old rows given $Z$ with common width $s$ and costs
$`b_i+\max_j c_{ij}+[y_i-s]_+`$. Append the $L,T$ rows in order at their
conditional costs and use $`H(D'\mid Z_0)\le\sum_i(y_i+b_i)`$. Hence

```math
2(e+d)\le\gamma s+\sum_{\rm old}[y_i-s]_+
             +\sum_{\rm all}y_i+2\sum_{ih} b_{ih}+l .
```

The first two terms are $`\sum_{i\ {\rm old},i\notin J} y_i+(b-\beta)s`$.
Each column now has multiplicity two: a doubled old visit, an old and
a $T$ visit, or two $L$ visits. Thus $2d$ covers all $x$ corrections.
Expanding $U,Q,R,E,V$ in this order proves

```math
u_A+u_B+\log P\le2nt+(b-\beta)s/2-l/2
                  \le2nt+t[b-\beta]_+/2 .                    \tag{40}
```

The calculation also works on the closure-first outer program using (3)
and on linear ranks. This is not a product assumption on successes.

**Construction.** On the active branch choose $2^K$ disjoint old storage
cells of $2^r$ rows each, $`K\le bt`$ even. Such cells have
$`K/t\to\beta`$, $`r/t\to\gamma`$: set $`k_0=\lfloor\log A_t\rfloor`$,
$`K=vt-k_0`$, $`r=k_0-1`$ before repetition. Until finished at least half
the cube is unused, so a translate contains at least $`A_t/2`$ unused
tuples. Repeat to clear parity. Use $K$ bits of $B$ to select the
cell and $r$ of $A$ to select the tuple. These are the old ends $`E_i`$.
At each old request put $`W=E_i+\mathrm{pad}`$ with a fresh $B$ pad,
$`D=W-\mathrm{pad}`$. At every visit in every row use fresh $B$ symbols
$Y$, $`F=P_{\rm prev}+Y`$, $P=F-Y$, $`S=E_i`$, $Q=F-S$. A visible pair
therefore supplies its row end.

Of the $bt$ paired $`L_j,T_j`$ slots reserve $K/2$ pairs: both $W$'s
and row ends there are fresh $A$ bits, both answers return label bits
read from the old tuple. Else put $`W=(u,w)`$, ends $`(z,w)`$ and answers
$`(u,z)`$ with fresh $B$ bits $u,z$ and $A$ bit $w$. The second answer
knows the first end. The label now lets each old answer recover $`E_i`$
inside its cell and return the pad. Terminal $A$ reads the tuple and
its auxiliary bits. Before the common panel the lengths are
$r+bt+K/2,nt$. The first exceeds $pt$ by $g$ with $`g/t\to(b-\beta)/2`$.
Send $`(n-p)t-g/2`$ further $A$ bits and $g/2$ further $B$ bits on the
panel after repetition. This proves (39). Cosets of storage subspaces
give the linear construction. A perfect broadcast attaining $`\beta`$
has equal maximum-size fibers by the volume bound, giving finite
attainment after clearing parity. For the inactive branch routing suffices.

For the Shannon lower bound use the independent label and completion
of Section 2 for an optimal old storage rank, replacing the cell number
and within-cell index. Split those elements into the required slots.
Join each mask operation to a linear sum model along just the letter
being masked: the fresh pad contributes its full rank even given the
prior model, and the masked sum together with either operand determines
the other. Independent auxiliary and panel parts complete one rank
assignment. The corresponding upper bound uses (3) for polymatroids
in (40), not an unproved entropy extension.

**Clipping and adding.** A width $`w\ge n`$ integral feed before **all**
branching at each source takes the minimum with $w$ in the common
value, half-sum and common cut. Restrict messages, or scale the LP
witness. For cuts charge the feed if the old source site is on the
far side, then apply the old crossing argument to the rest. The
resulting common and half-sum values add when identifying **only**
corresponding sources and sinks across any finite number of these
components. Reveal the two feeds of each component where the cap binds,
paying their total width. Condition on those and concatenate the
remaining banks. Use one total column order in the definition of
$`x_{ih}`$, separate order statistics in each component, and subadditivity
before applying (3) to each old block. Expand all auxiliary answers
before all old answers, paying the difference of the two conditional
entropies of $D'$ just once. The same doubled-column cancellation gives
(40) with the sum of the individual right sides. Separate codes attain
it in closure; fieldwise keep the same field throughout.

Thus for **any** input $H$ of order $`v_0`$ and rational $`0\le q\le v_0`$,
take $d>0$ integral with $dq$ even integral, $b=dq+2$, and use $d$
disjoint copies of $H$ plus two disjoint bidirected cliques of size
$b$. Each clique costs one. With $n$ recalculated, the gain in common
rate or half-sum is

```math
\min\{w-n,\ d[q-\beta(H)]_+/4\}.                 \tag{40b}
```

Here $`w=\infty`$ means no cap. This tests improvement in the opposite
direction from a saturation test. A supplied perfect broadcast of
cost below the price produces a code, whereas a lower bound on that
cost alone supplies no code.

**Bounded depth version.** For a single-unicast index graph take
$v=2h$, $`12\mid v`$, $`2\le b\le h/2`$ even. In (39) one can use
$m=4h,p=3h-b/2,n=131h$ at depth at most $240$. Here are the changes,
since replacing a long row by an unrestricted short computation would
not justify a depth claim.

Use $h$ rows of each auxiliary kind. On the left take $2h$ ordinary
columns and $h-b$ compulsory columns, on the right $h$ rows $T$. Give
each half of the ordinary columns $h$ slots, one per column, and give
the compulsory columns $h$ slots, one each with $b$ doubled. For each
of the three groups take 14 independent random permutations of its
slots onto the right. There is a choice matching **any** $b$ ordinary
columns plus all compulsory columns to the right. Indeed for $`s\le2h/3`$
the probability that some $s$ left vertices have fewer than $s$
neighbors is at most $`\binom{3h}s\binom hs(s/h)^{14s}`$; for $`s\le h/3`$
the reverse test using only compulsory neighbors costs at most
$`\binom hs^2(2s/h)^{14s}`$. Sampling without replacement gives the
powers. The bounds are at most $`[27(2/3)^{12}]^s,[36(2/3)^{12}]^s`$,
respectively. The two geometric series have sum less than one.
A larger deficient selected set of size $s$ would miss $h-s+1$ right
vertices with fewer than that many compulsory neighbors. Apply Hall.
This is effective by finite search, **not** a polynomial-time assertion.

Repeat old requests 28 times. Column $i$ visits its old row, then one
$`L`$ row (cyclically assigned) 14 times and then its 14 $`T`$ incidences.
Each compulsory column visits a distinct $L$ and then its $T$ incidences.
Pair the remaining $b$ rows $L$ into columns of length two. Every visit
has its own words and edges; the visible $L$ visit is the unique
nonordinary one. Old, $L,T$ rows have $1,29,42$ visits respectively,
$a=29v,f=29v+15h$. Use $c=29$ in the path dual. Select the $T$ visits
by the matching just proved, so compulsory columns also have multiplicity
two. The code has $ht$ pairs and first length $r+ht+K/2$, giving the
same gain. A path meets at most $`2\cdot43`$ row words, then 29 chain
updates, one $Q$, one auxiliary and one old answer. Counting bottlenecks
and branches separately, with two initial and two optional source-cap
edges, gives $`4+2(86+29+3)=240`$. This encodes a gain in a bounded-depth
family, not a decidability threshold at depth 240.
For (40b) in this version first clone the requests by (33b), then use
cliques of sizes $2b,2b+j$ with $`0\le j<12`$ chosen to make the final
order a multiple of twelve. The order is at least $4b$ and the costs
are unchanged.

### 7.3. What numerical access suffices?

At rational demands (5) evaluates the unassisted exponent using one
index-cost query. Conversely $`E_{N(G,0)}(\mathbf1)=\beta(G)`$ by (10).
For a fixed field, or a fixed nonempty class of finite fields with
infimum costs and supremum capacities, (5) in field symbols and (7)
give a numerical **reduction** for capacity on all DAGs. In $[0,m]$
take a mesh of step at most $`\epsilon`$, evaluate the infimum exponent
to $`\epsilon`$ and keep the last point with estimate at most $`\epsilon`$.
It lies between $`C_{\ast}-\epsilon`$ and $`C_{\ast}+2\epsilon`$ by (7). In reverse,
invert the common capacity of a one-lane panel. These statements do
not silently grant a numerical index oracle.

For ordinary codes with the link of (9), even one fixed additive
accuracy on two sessions would suffice for index evaluation. In the
five-position padding of Section 3.1 put $b=0,j=v$, so
$`c=6v-\beta/4`$. Its diagonal exponent is exactly $`2[R-c]_+`$:
use (13) and guess excess bits above the perfect achievable rates.
Thus its coordinated capacity at $`\rho=1`$ is $c+1/2$. Taking $a$
disjoint index copies **before** building the mixer gives $ac+1/2$;
error $A$ in this number costs $4A/a$ in $`\beta`$. For an estimate
within a two-sided factor $f>1$ with growing session count, use
$`N(H,1)`$ where $H$ is two disjoint copies of the lexicographic power
$`G^{\circ j}`$. By the product identity [AKP] and (10), the coordinated
capacity is $`\beta^{-j}`$. An estimate $z$ gives an interval
$`[(fz)^{-1/j},(f/z)^{1/j}]`$ of ratio $`f^{2/j}\to1`$; intersect with
$[1,v]$. None of these amplifications proves that $`\beta`$ is or is not
numerically computable. In particular the semidecision equivalence of
[KT, Theorem 10.3] is not an affirmative answer to its conjectures.

In fact the **ordinary unassisted** padded families already transmit
numerical precision. Apply (14) and (26) at $b=0$ to $j$ disjoint
copies of $G$ before choosing the padding. With the appropriate $n$
on each graph,

```math
\beta(G)=4(n-C_2)/j=2(2n-C_{\Sigma,2})/j
         =6(n-C_3)/j=2(3n-C_{\Sigma,3})/j .
```

Likewise use (20) or (31) without a panel. Hence any **one** fixed
absolute accuracy on the marked common or sum values suffices for
arbitrary index precision, and conversely. This does not give a
fixed relative separation. On the unscaled panels the constant
estimate $1/2$ is always within $1/2$; any uniform smaller error
distinguishes one from a sufficiently small constant.

Here is the exact conditional boundary. If non-almost-entropic
matroids are c.e., [KT, Theorem 10.3] gives numerical growth
exponents for finite closure systems. Use the sets closed under
$`N_i\subseteq S\Rightarrow i\in S`$: a tuple family is storage iff
all its pairwise agreement sets are closed, so this exponent is
$`\gamma`$ on the powers-of-two subsequence. Conversely even a promise
test distinguishing $C=1$ from $`C\le1/q`$ for one fixed rational
$q>1$ on marked panels would enumerate the non-almost-entropic
matroids. Dovetail the test on the powers of (32) with $k^j$
lanes: their values are $`(k/(k+\Delta))^j$` by (10a). If `$\Delta=0`$
every answer is high, otherwise some call is promised low. A low
answer suffices even if other calls are off promise. This proves
the claimed implications, not termination of any unassisted
two-sided approximation procedure.

**A fixed-relative-accuracy estimate without an oracle.** Consider
**marked expressions** whose leaves are full reduced matroid circuit
systems or systems with supplied exact rational costs. Allow disjoint
unions, nonconstant monotone ordered products (10a), pruning duplicate
and nonminimal sides at a position, and either (33b) or the
main-and-shares conversion (32). Use a single-unicast index graph at
the end and apply **(14)**, optionally scaling all edges. For each
fixed rational $f>1$ an algorithm exists returning

```math
C_2\le\widehat C_2\le f C_2 .                \tag{40f}
```

The same holds for the sum. The proof uses finite tables depending on
$f$; it gives neither their uniform generation nor a code of rate
$`\widehat C_2`$. It does not apply to an unmarked network, to the
ratio $`k/\beta`$ in (32), or to arbitrary priced rows.

At an axis of order $v$ write $a$ for the number of retained requests,
$A=a/v$, $q$ for the fraction of positions with an empty side, and
$x,y$ for a rational lower estimate and the true cost divided by $v$.
Propagate the invariant

```math
q\le x\le y\le1,\qquad y-x\le\epsilon(A-x),\quad 0<\epsilon\le1 .
```

The first bound on true costs follows by successive recovery. Disjoint
unions average the inequalities. Cloning keeps total cost, order $a$;
the share lift increases both totals by $v$ relative to cloning, by
the sum and sibling proof of (32) for arbitrary requests. Both have
one request per position and no new empty sides except sole shares
or sole clones of empty-side positions. Thus the invariant persists.

For a product let $F$ be its acceptance probability in (10a).
At a random product position, independently force the axes with an
empty local request to one, obtaining a restricted rule and minimal
accepting sets $`\mathcal A`$. On each unforced axis use
$`(A'_i,x'_i,y'_i)=(A_i-q_i,x_i-q_i,y_i-q_i)/(1-q_i)`$.
Different axes have disjoint supports by the first differing
coordinate. Hence the mean number of minimal requests conditional
on the forced set is $`\sum_{S\in\mathcal A}\prod_{i\in S} A'_i`$:
choose one local side on each axis of the minimal set. This includes
the empty set when the restricted rule is constant one. Couple the
Bernoulli variables for $x',y'$ by common uniforms. A new acceptance
completes at least one previously incomplete minimal set, so the
conditional probability increase is at most

```math
\sum_{S\in\mathcal A}\left(\prod_{i\in S}y'_i-\prod_{i\in S}x'_i\right)
 \le\epsilon\sum_{S\in\mathcal A}
             \left(\prod_{i\in S}A'_i-\prod_{i\in S}x'_i\right).
```

Indeed the invariant survives conditioning and the product on the
segment from $x'$ to $A'$ has nonnegative polynomial coefficients,
hence is convex. The last subtracted sum dominates the old acceptance
probability. Average over forced sets; the empty fraction is $`F(q)`$.
This proves the invariant even after pruning.

For the leaves split the matroid into connected components. On a
component of size $`m\ge2`$, rank $r$, let $s$ count distinct circuit
incidence lists and $`a=\sum_C|C|`$. Then

```math
a\ge m\log(s+1),\qquad m-r\le\beta\le s,\qquad
 \frac{\beta-(m-r)}{a-(m-r)}\le\frac1{\log(m+1)} .
```

A basis determines storage; one parity per incidence class suffices
since every circuit through a point contains its entire class. For
the count, fix $p$. Each point has a nonempty list of circuits through
$p$ containing it. These lists already distinguish the $s$ classes.
Otherwise let $x,y$ agree locally and let a circuit $C$ contain $x$
but not $y$. It avoids $p$. Take a circuit $D$ through $p,x$, hence
$y$, and eliminate $x$ retaining $p$: substitute $x$ from $C-x$
in the span of $D-p$. The new circuit lacks $y$ by the local lists
and meets $C$ since $D-x$ is independent. So in the deletion of $y$
there is a circuit through $p,x$, a contradiction.

Here the relation of lying on a common circuit is transitive: take
intersecting circuits containing the respective endpoints with least
union size. If neither contains both, eliminate a shared point retaining
the first endpoint. The new circuit contains the entire first difference
by minimality and meets the second difference. Do the reverse elimination;
the two new circuits still intersect and omit the shared point, impossible.
Thus at least $`\log(s+1)`$ circuits pass through each $p$. For the ratio
use $`(s-m+r)/(a-m+r)\le s/a`$ and monotonicity of $`s/\log(s+1)`$.
Take $`x=(m-r)/m`$ for $`\log(m+1)\ge1/\epsilon`$. There are only finitely
many smaller connected tables. Each admits a rational lower estimate
satisfying the invariant since $`\beta<a`$ (a common bit can be stored).
Fix these rationals as finite advice.

At the final graph put $c=vx,e=vy$ and $`C(u)=n-[u-b]_+/4`$. Then

```math
\frac{C(c)-C(e)}{C(c)}
 \le\frac{e-c}{4(2v+1-c)}\le\epsilon/8 .
```

For $`b\le c`$ use $`n\ge2v+1-b`$; for $`c\le b\le e`$ the ratio
$`(e-b)/(2v+1-b)`$ decreases in $b$; above $e$ the loss vanishes.
Use $A=1$ for the second inequality. Choose rational $`\epsilon`$
with $`(1-\epsilon/8)^{-1}\le f`$ and return $`C(c)`$. This proves (40f).

### 7.4. A capacity certificate on independent inputs

Start with a finite groupcast request system. Some letters are independent
uniform $u$-bit bases, at least one. Each nonbase is any finite deterministic
table on a specified subset of bases. Require for every nonbase $i$ an
**anchor**: some request for a base $a$ from $i$ and other letters whose
input sets all omit $a$. Define

```math
\pi=\inf_{u\ge1,\ {\rm tables}}\frac1u
   \max\{0,\ \max_i(H(X_i)-u),\ \max_{i\leftarrow N}H(X_i\mid X_N)\}.
```

There is a simple unit DAG with

```math
(1+\pi)^{-1}\le C_{\rm av}\le(1+\pi/3)^{-1}. \tag{40a}
```

The lower certificate uses any **supplied** tables on the full independent
product. There is no asserted algorithm for the infimum.

Give each base one exit and each nonbase a gate with only its prescribed
inputs and one output. Run a row from each raw letter; for every request
use a fresh independent pad source $`D_{ij}`$ and two unit bottlenecks
$`W_{ij}\leftarrow(P_{\rm prev},D_{ij})`$ and
$`P_{ij}\leftarrow(W_{ij},D_{ij})`$, initially using the raw letter.
Deliver the final state $`E_i`$ of each base row to its sink. Each pad
sink gets a single answer formed from $`W_{ij}`$ and the request sides
$S$ (raw base feeds and **ends** of nonbase rows). Use splitters, not
new source exits. An empty row just passes its input.

For the lower bound repeat the given law. Compress nonbase raw words
and states losslessly at rates just above their entropies. For each
stage independently bin its letter sequence twice, with first rate
above $`H(X_i\mid X_N)`$, second at least $u$ and sum above $`H(X_i)`$.
The first bin and the side data, or both bins without sides, determine
the sequence with vanishing error by conditional and unconditional
typical-list collision bounds [SW, CK]. Send the first bin and the second
masked by the padded fresh message. The state gate removes that pad;
the answer gate reconstructs the sequence and so obtains the pad.
Union-bound the errors on ideal inputs, then fix the bins. The width
per repetition approaches $`\max_i\{H(X_i),u+H(X_i\mid X_N)\}`$ over
requests, including the single-letter caps. This gives (40a)'s lower
rate. With exact recoveries and at most $2^u$ letters per table, raw
masking gives a perfect matched code.

Conversely on a reliable code use the independent source law, raw
nonbase bottleneck words as the tables, $`\delta=t-u\ge0`$ eventually,
and a common Fano allowance $`\eta=o(t)`$. The row pads $`D_i`$ are independent
of $S$ jointly with the raw letters. Pad recovery implies
$`H(W_{ij}\mid S,D_i)\le t-I(D_{ij};W_{ij}\mid S)\le\delta+\eta`$.
Finish the row. Data processing gives

```math
H(X_i\mid X_N)\le H(X_i\mid S,D_i)
       \le\delta+\eta+H(X_i\mid E_i,D_i).
```

On a base row the last term is at most $`\eta`$ and the same total bound
holds given just $S$ by independence. Apply it at the anchor of $i$:
the other sides and $`D_i`$ jointly exclude $`X_a`$, whence
$`H(E_i\mid D_i)\ge u-\delta-2\eta`$. Since $`E_i`$ is determined by
$`X_i,D_i`$, the last term on a nonbase row is at most $`2\delta+2\eta`$.
Thus $`\pi u\le3(\delta+\eta)`$, proving (40a). Nothing forces a gate
to implement an intended algebraic operation.

### 7.5. A different three-unicast law, with an all-width estimate

Let $G$ be groupcast on $`v\ge2`$ positions. Append $v$ rows, each
requested once from all earlier rows. The old rows keep their requests;
the tail neither increases nor decreases storage size at any width.
Write $m=2v$, $`d_i`$ for request counts after appending, $`a=\sum d_i`$,
$`p\ge v`$ integral, $n=mp+a$, $`\lambda=(m+\gamma(G))/2`$. Then an
explicit three-session family satisfies

```math
C_{\rm rout}=n,\quad C_{\Sigma,\rm rout}=3n,\quad
 C_{\rm cut}=n+m/3,\quad
 C_0=C_{\rm av}=C_{\rm out}=C_{\Sigma,3}/3
                 =n+[\lambda-p]_+/3 .                         \tag{40c}
```

The sum identity holds for either error convention. At common length
$u$, writing $`D'_t=\max_{0\le j\le t}((v-p)j+\tfrac12\log A_j(G))`$,

```math
2^{-[3u-3nt-D'_t+2]_+}\le P^*\le
      \min\{1,(17/4)^m\,2^{3nt+D'_t-3u}\}.                    \tag{40d}
```

Thus the diagonal exponent is $`3[R-C_0]_+`$. Neither constant is
claimed sharp. The $`D'_t`$ here is not the cost $`D_t`$ of Section 1.

**Wiring and cuts.** Use the row recursion of Section 7.2, but the
first request processor of each row has feeds of widths $m,a$ from
$A,C$ and all the later request-stage feeds are from $C$, not $B$.
Use the price recursion and column chains there with **every** row
visiting columns $`1,\ldots,p`$ and each column visiting rows in order.
Thus $B$ supplies the $Y$'s. As before $A$ gets $E,V$, $B$ gets $Q$.
Compute $`R_{ij}`$ from $`W_{ij}`$ and $`E_{N_{ij}}`$, with **all** tail
answers $`R_{\ast}`$ also supplied to every old answer. The $R$ bank goes
to terminal $C$. A common panel $U$ of width $2n-p$ has feeds of that
width from all sources and serves all terminals.

Route $p,mp,a$ on the chains, $Y,F,Q$ paths and direct $W,R$ paths;
add $n-p,a,mp$ panel lanes respectively. Charge $p$ per $W$ and
per final $R$ branch, one per $F$ and noninitial chain word,
$2p-m$ per initial chain word, $2p-1$ per final $Q$ branch and
$2p$ per panel lane. Total $6pn$ bounds the sum since every own path
costs at least $2p$: $A$ needs a chain or a request and all prices,
$B$ needs a price or update before its final branch, and $C$ avoiding
$W$ needs all prices before it can reach any end. For a nonempty set
of separated sessions the cut is $2n-p$ plus the sum of their bank
sizes $p+m,mp,a$. Cut the panel and banks. Without $A$ use direct
paths; with $A$ keep the chains and start a path in each row. At a
request exit through $R$ and restart from $C$ into $D$ if $C$ is
separated; at a price exit through $Q$ and restart from $B$ via $Y$
into $P$ if $B$ is separated. Finish at $E$. These give all the
crossings; the joint cut minimizes the ratio.

**Converse.** Use uniform successes. Write
$`Z=(U,Q)`$, $`Z'=(Z,R)`$, $`s_h=t-H(V_h\mid E,Z')`$,
$`b_{ih}=t-H(Q_{ih}\mid U)`$, $`b_h=\sum_i b_{ih}`$ and
$`l=at-H(R\mid Z)`$. Given $Z$ the full $B$ is known; given $Z'$ so
is $C$. Thus $`F_{ih}`$ finishes its row given $Z$, and $`S_{ih}`$ finishes
its chain given $E$. Expanding first at $`E_i`$ gives

```math
H(E_i\mid Z)+t-s_h\le H(F_{ih},S_{ih}\mid Z)
                     \le 2t-H(Q_{ih}\mid U).
```

Let $`L_{ij}`$ denote the other answer inputs besides $`W_{ij}`$ and
$`c_{ij}=t-H(R_{ij}\mid Z,L_{ij})`$. Given $B,C$ one can finish the
row from $`W_{ij}`$. Hence $`H(E_i\mid Z',E_{N_{ij}})\le c_{ij}`$.
Expanding the tail first gives $`\sum c_{ij}\le l+H(E\mid Z)-H(E\mid Z')`$.
Apply (3) to $E$ given $Z'$ with residual $`s_h`$ and costs
$`b_{ih}+\max_j c_{ij}`$. The bound on $E$ **before** revealing $R$
then gives $`2H(E\mid Z')\le(m+\gamma)s_h+2b_h+l`$. Average over
$h$ and expand $U,Q,R,E,V$ in that order. This determining tuple has
entropy at most

```math
3nt+(\lambda/p-1)\sum_hs_h-(1-1/p)\sum_h b_h-l/2
                    \le3nt+t[\lambda-p]_+ .
```

This also applies to the closure-first outer bound.

**Code.** Use $j>0$ active planes. Write $`k=\lfloor\log A_j\rfloor`$,
$`s=\max(0,k-1)`$, $K=vj-1-s$. Choose $2^K$ disjoint storage cells of
size $2^s$ by the half-unused-cube argument of Section 7.2 (if $k=0$,
one unused row suffices per cell). Let $C$ choose the cell, $A$ the
row. Its old letters are the desired old $`E_i`$'s. Use fresh $C$ pads
at old $W$'s, removing them at $D$. Reserve $K$ tail slots with
$W=D=$ a fresh $A$ bit and answer a label bit read from the old ends.
Pair the remaining tail slots across distinct rows by taking consecutive
slots in cyclic row order, leaving at most one over. In the earlier
row of each pair take two fresh $C$ bits $c,c'$ as $W,D$ and return
$c$. In the later use a fresh $A$ bit for both words, returning $c'$
from the earlier end. For a leftover slot return its fresh $C$ bit
and set $D=0$. At all prices use the intact-state mask and subtraction
of Section 7.2, so all $Q$'s are fresh $B$ symbols. The tail answers
give the label; the old answers recover their own end inside that
cell and hence their pads.

The core lengths are $`a_j=s+K+\lfloor(vj-K)/2\rfloor,mpj,aj`$.
In particular $`vj+\tfrac12\log A_j-2<a_j\le vj+\tfrac12\log A_j`$.
Route on the remaining planes. If $`g=a_j-pj>0`$ the panel completes
the lengths to $nt$ plus a balanced integer split of $g$; otherwise
route throughout. Use a maximizing $j$ (routing at zero) and guess
missing suffixes for the lower bound in (40d). Directly taking $j=t$
gives (40c). Cosets or the rank completion of Section 2 give (40c)
with field or full Shannon costs: use the full set of cells, repeat
to avoid an unpaired slot and join each sum on its masked element.

**Finite upper bound.** Put $N=2^t$. Fix $U,Q$, hence $B$ on success.
In each nonempty $`(R,E)`$ fiber let $`v_h`$ count distinct last words
of column $h$. The input is identified by $V$, so the fiber has size
at most $`\prod_h v_h\le p^{-1}\sum_h v_h^p`$. Fix $h$ and group
fibers by $`N/2^{j+1}<v_h\le N/2^j`$. At row $i$ let $`D_i(q)`$ count the
pairs $`(F_{ih},S_{ih})`$ producing $q$. For the prescribed $`Q_{ih}`$,
group the pairs by the end obtained by completing that row with $B$.
Every used group contains at least $`v_h`$ pairs because the pair and
$E$ finish the chain. Write $`l_i(j)`$ for the number of groups larger
than $N/2^{j+1}$, $`w_i(j)=l_i(j)/2^j`$. Then
$`W_i^{\ast}=\sum_jw_i(j)\le4D_i(Q_{ih})/N`$ by geometric summation.

For each occurring $`(r,e)`$ let $`D(r,e)`$ be the product of local
preimage counts for its answers, using the sides determined by $r,e$.
Summing over old answers first, then tail answers, bounds the sum of
$D$ at this level by $`N^a\prod_i l_i(j)`$. For the reciprocal fix $r$,
hence $C$, and predict each end independently per request and context
by choosing a uniform answer preimage and finishing its row. Each $e$
passes with probability at least $`1/D(r,e)`$. Restrict each candidate
alphabet to a uniform subset of size $`\min(l_i(j),2^j)`$. The survivors
give width $j$ storage, so summing over $r$ bounds the reciprocal sum
by $`N^a A_j\prod_i\max(1,w_i(j))`$. Cauchy-Schwarz and the level
bound on $`v_h^p`$ give

```math
N^{a+p}2^{D'_t}\prod_i\sqrt{w_i(j)\max(1,w_i(j))}.
```

Summing over $j$ by Holder with $`m\ge2`$ and bounding each sequence
norm by its Euclidean norm replaces the product by at most

```math
\prod_i\sqrt{W_i^*\max(1,W_i^*)}\le\prod_i(4D_i(Q_{ih})/N+1/4).
```

This no longer depends on the decoded
$B$. Since $`\sum_qD_i(q)=N^2`$, summing over $Q$ costs at most
$`N^{mp}(17/4)^m`$. Average over columns, multiply by $N^{2n-p}$ choices
of $U$ and divide by $2^{3u}$ to obtain (40d).

### 7.6. Four separate sources, with the tests after the prices

Use $`v\ge2`$ **preceding** donors instead: each knows the earlier
donors and every old request also knows all donors. Again $m=2v$,
$`a=\sum d_i`$, $n=mp+a$, $`\lambda=(3v-\beta(G))/2`$, now $`p\ge2`$.
For this different graph,

```math
C_{\rm rout}=n,\quad C_{\Sigma,\rm rout}=4n,\quad
 C_{\rm cut}=n+m/4,\quad C_0=C_{\rm av}=C_{\rm out}
               =C_{\Sigma,4}/4=n+[\lambda-p]_+/4.              \tag{40e}
```

Start rows at $`X_i`$ from $A$ and chains at $`S_{0h}`$ from $D$.
As before take $`Y_{ih}`$ from $B$ and
$`(F_{ih},P_{ih})`$ from $`(P_{\rm prev},Y_{ih}),(F_{ih},Y_{ih})`$
respectively. Update $`S_{ih}`$ from $`(S_{i-1,h},X_i)`$, form $`Q_{ih}`$
from $`(F_{ih},S_{ih})`$ and let $`V_h=S_{mh}`$. Call the price ends
$`T_i`$. Continue each row from $`T_i`$ through its requests in order:
the same two-gate recursion now uses $`Y'_{ij}`$ from $C$, with
$`Q'_{ij}`$ from $`(F'_{ij},T_{N_{ij}})`$, and final ends $`E_i`$.
The four terminals receive $E,Q,Q',V$ respectively. Add separate
panels $U,L,J$ of widths $n,n-p,n$ for $AD,BD,CD$ respectively,
each with full-width input and output bundles for its two participants.

Route $A$ on $U$, $B$ on price paths and $a$ lanes of $L$, $C$ on
request paths and $mp$ lanes of $J$, $D$ on chains and the remaining
lanes. Off-panel all own $A,B$ paths use a price $F$, and $C,D$
have only $a+p$ final words, bounding the routing sum by $4n$.
For cuts the core pays $m,mp,a,p$ additively over separated sessions:
use the restart argument of Section 7.5 with prices first, leaving the
chains disjoint. Each panel pays if either participant is separated.
These charges give at least $n+m/4$ per separated demand, attained
on the joint cut.

For a code put a perfect old broadcast in donor $X$ slots; pair unused
slots as in (19). Let $`Z_i^{\ast}`$ be $`X_i`$ on the old positions and the
later copy of each repeated donor bit, zero elsewhere. Each $`Z_i^{\ast}`$
is recoverable both from its own $`X_i`$ and separately from **each**
side list of $X$'s. Together these letters carry rate
$`u=v+(v-\ell_t/t)/2`$. Take $`S_{ih}=X_i`$, mask $`X_i`$ with independent
$`Y_{ih}`$ at prices, undo the mask, and subtract $`S_{ih}`$ at $Q$.
Thus $T=X$. Likewise at the request stages mask $`Z_i^{\ast}`$ by fresh
$`Y'_{ij}`$, undo at the next state and subtract $`Z_i^{\ast}`$ at $Q'$ by
side recovery. This gives $`(u,mp,a,0)`$. If $`x=(u-p)/4>0`$, give
$A,B,C$ respectively $n+x-u,a+x,mp+x$ on their panels, leaving
$n+x$ for $D$. The budgets fit since $`u\le m`$, $`a\ge m`$ and
$`mp-p\ge m/4`$. Clear denominators; otherwise route.

Here is a converse that also controls rare successes. At width $t$
use uniform successful inputs, $`Z=(Q,L)`$ and $`G_0=(B,U,Z)`$,
$`s_h=t-H(V_h\mid A,G_0)`$, $`b_{ih}=t-H(Q_{ih})`$, $`b_h=\sum_i b_{ih}`$.
Since $`B,F_{ih}`$ finish a price row and $`A,S_{ih}`$ finish a chain,
$`H(T_i\mid G_0)\le H(F_{ih}\mid G_0)\le s_h+b_{ih}`$ by expanding
the pair $`(F_{ih},S_{ih})`$ given $`G_0`$. Put

```math
\begin{aligned}
 j&=H(J\mid A,B,D),\qquad i_0=I(A;C\mid G_0),\\
 L_1&=at-H(C\mid A,B,D)+j
       \ge\sum_{ij'}(t-H(Q'_{ij'}\mid T_{N_{ij'}})),\\
 L_2&=at-H(C)+H(J\mid D)+I(C;D\mid Q')\ge H(Q'\mid C).
 \end{aligned}
```

For $`L_1`$, $A,B$ give the sides and $Q',J$ recover $C$; for $`L_2`$
expand $`H(Q'\mid C)`$ and give $D$ in $`H(C\mid Q')`$.
At a fixed column put $`e_i=H(T_i\mid G_0,C,E_i)`$.
Since $`E_i`$ is determined by $`T_i,C`$ and $E,U$ decode $A$,
$`H(A\mid G_0,C)\le ms_h+b_h-\sum e_i`$.
In the other direction, given $`G_0,C,Q'`$ the conditional recovery
cost of $`T_i`$ from its neighbors is at most
$`e_i+t-H(Q'_{ij}\mid T_{N_{ij}})`$: supply $`F'_{ij}`$ and finish
the row to get $`E_i$`. Apply (3) with costs `$b_{ih}+e_i`$ plus the
maximum such answer deficit at $i$. Revealing $Q'$ costs at most
$`L_2`$, so

```math
H(A\mid G_0,C)\le \gamma(G)s_h+b_h+\sum_i e_i+L_1+L_2 .
```

Average both bounds and all columns, then add $`i_0`$. This gives
$`H(A\mid G_0)\le i_0+(L_1+L_2)/2+\sum_h(\lambda s_h+b_h)/p`$.
The $D$ decoder gives
$`H(D\mid A,G_0)\le\sum_h(t-s_h)+H(J)-j`$ since all additional
conditioning given $A,B,D$ is redundant. Also $B$ is decoded from
$Z$, so $`H(B,Z\mid U)\le H(L)+mpt-\sum_h b_h`$.
Expand in order $U,B,Z,A,D,C$. Above $`4nt+t[\lambda-p]_+`$ the
excess is at most

```math
i_0+\tfrac12\{I(C;D\mid Q')+I(J;A,B\mid D)-I(C;A,B,D)\}
 \le i_0+\tfrac12 I(C,Q';D)\le\tfrac32 z ,
```

where $`z=\sum_XH(X)-H(A,B,C,D)`$ over the four messages. Indeed $J$
is a function of $C,D$, $Q'$ of $A,B,C$, and $`G_0`$ of $A,B,D$.
In particular $`I(J;A,B\mid D)\le I(C;A,B\mid D)`$ and
$`i_0\le I(C;A,B,D)`$, so each remaining information before weighting
is at most $z$. Since $`z\le-\log P`$, this proves
$`-\log P\ge(2/5)[\sum u_X-4nt-t[\lambda-p]_+]_+`$.
In the outer region $z=0$. The same common formula holds in each
field by the rank converse and linear donor broadcasts. It holds for
the full Shannon program with $`\beta_{\rm PM}`$: split the broadcast
rank of Section 2 among the donors and join each fresh sum along its
masked input as in Section 7.2. Every $`Z_i^{\ast}`$ is determined both
locally and by the prescribed sides in this joint rank assignment.

In (40c),(40e) use $d$ copies **before** the append or prepend step
and set $`p=d(3v-q)/2`$ integral for $`0\le q\le v`$. The resulting
common gains are $`d[q-\beta(G)]_+/6`$ and $`d[q-\beta(G)]_+/8`$,
respectively. As in (40b), an integral source cap clips these values.
Thus the two-, three- and four-source constructions implement the
same kind of comparison without being interchangeable networks.

**Parallel versions.** As in Section 7.2 these clipped common and
normalized sum values add on identifying only corresponding endpoints,
separately at three and at four sessions. For three, condition on all
feeds of cap-limited components, concatenate the remaining banks and
choose one column per component. Bound $`H(E\mid Z)`$ by the summed price
estimates and $`H(E\mid Z')`$ by separate applications of (3). Expand
all tail answers first, so the difference $`I(E;R\mid Z)`$ is paid once,
then average columns separately. For four, if $K$ is the tuple of
revealed feeds, the conditional total correlation is still at most
$`-\log P`$: $`H(X\mid K)\le u_X-H(K_X)`$ for the feeds of each source
and $`H(K)\le\sum_X H(K_X)`$. Condition throughout on $K$. Use global
$`G_0,L_1,L_2`$ and concatenate $T,E,Q'$; apply (3) separately to the
components at their chosen columns, charging $`H(Q'\mid C)`$ only once.
The cancellations above are unchanged, with separate column averages.
Restore $`H(K)`$ at the feed budget; the finite converse keeps its $2/5$.
Separate codes give the reverse capacity bounds. In particular any
rational continuous nonincreasing piecewise-linear function of $`\beta`$
vanishing at $v$ can be realized as a common gain up to a positive
integer multiplier. On each descending interval $[x,y]$ take the
price $q=y$ and clip at the scaled drop over that interval. Choose
the copy count equal to the scaled absolute slope times $4,6,8$
for two, three, four sessions respectively. A common multiplier
clears the integer and parity requirements. The resulting sum has
the desired slopes and endpoint. These are prescribed families, not
an additivity theorem for arbitrary networks.

## 8. Independently controlled noisy edges

Use a finite acyclic network of forward memoryless experiments, in
blocks of $n$ uses. The independent uniform unicast messages have
$`\lceil2^{nR_i}\rceil`$ possible values
and rate $c$ pipes $`\lfloor2^{nc}\rfloor`$ labels. Physical randomness
cannot be fixed as coding randomness. Concatenating two independent
blocks and restricting the product message alphabets by averaging gives

```math
E(\mathbf R;\mathbf c)=\lim_n -n^{-1}\log P_n^*
                      =\inf_n -n^{-1}\log P_n^* .             \tag{41}
```

Guessing extra messages or retaining a uniformly chosen subset of each
shrinking pipe's labels shows that $E$ is 1-Lipschitz in the sum norm
of rates and pipe budgets. Indeed a successful trajectory survives
with at least the product of retained fractions, even along a chain.
The rounding cost in the log is bounded per coordinate. Thus convergent
sequences of rates work, including rounding to whole bits. For strictly
causal acyclic stages, pipeline independent copies of a fixed block at
delays given by topological levels; a bounded number of startup and flush
epochs suffices. The product of block successes gives the same limiting
exponent. This is not a feedback simulation.

Mark any collection of edges $`W_e(z\mid x)`$ with **separate inputs,
separate outputs and independent noises**, independent also of the other
experiments. Controls need not be statistically independent. The reliable
average-error region is preserved by replacing fully independent
point-to-point networks by pipes of their capacities [KEM, Part I].
That is classical; it says neither that success exponents are preserved
nor that a common controlled input can be split into independent edges.
For example if every edge is a full-support channel, separated terminals
have zero zero-error rate because the output support is common to all inputs.

For finite rational tables, recognize zero capacity by identical rows.
Compute the other capacities by simplex meshes to relative error
$`\epsilon`$ (entropy continuity and a search for a positive lower bound
suffice). Network values are monotone in the pipe vector and scale
linearly on scaling **all** budgets, by rescaling duration. Thus the
relative perturbation is at most $`\epsilon`$ for the common and sum
values; the sum of log output alphabet sizes bounds their absolute
scale. Clear denominators and subdivide bundles. Conversely replacing
each unit edge by the additive octal channel in Section 9.2 preserves
its vanishing-error value. This gives numerical equivalence to unit
DAGs on this model, not a general evaluation algorithm.

For the exponent keep the unmarked experiments unchanged. Let $`E_P`$
use pipes in place of just the marked edges and $`E_W`$ use the original
channels. For an arbitrary supported joint law $`Q_e`$ put
$`i_e=I_{Q_e}(X;Z)`$, $`d_e=D_2(Q_{e,Z\mid X}\Vert W_e\mid Q_{e,X})`$,
where divergence is in bits. Then

```math
\boxed{E_W(\mathbf R)=\min_{(Q_e)}
       \{\sum_e d_e+E_P(\mathbf R;(i_e)_e)\}.}                 \tag{42}
```

The minimum uses the **product** of the support simplexes; no joint
realizability condition on edge inputs is imposed. For a single edge
compare the classical correct-decoding exponent [Arimoto, DK].

**Finite comparison.** In a supported joint type let $N$ be the number of
words of output type and $K$ the number adjacent to each input of its
type, adjacency denoting the prescribed joint type. Coordinate permutations
give a biregular graph. Let

```math
p=K/N,\quad L=\lceil1/p\rceil,\quad h=1-(1-p)^L,\quad
 \mu=K\prod_{x,z:Q(x,z)>0}W(z\mid x)^{nQ(x,z)} .
```

For the same message counts, write $`P_P^{\ast}(\mathbf L)`$ for a pipe optimum
with precisely those alphabet budgets. Over profiles $`\tau`$ of joint types,

```math
\max_\tau P_P^*(\mathbf L)\prod_e\frac{\mu_e h_e}{L_ep_e}
 \ \le P_W^*\le\
 \sum_\tau P_P^*(\mathbf L)\prod_e\frac{\mu_e}{h_e}.           \tag{43}
```

To simulate a channel on this type list $L$ independent uniform output
words of the type; send the index of the first adjacent one. The averaged
mass on each adjacent output is at least $h/K$, versus $`\mu/K`$ originally.
Partition successful trajectories of the noisy code by profile. For one
profile multiply conditional kernels in topological order, then fix the
lists by averaging. The next input never depends on its own list.
Bound each profile separately and sum; this proves the right inequality.

Conversely give a pipe label an independent uniform input word of the
type. Decode the first adjacent label in an independent uniform priority
ordering. Conditional on an intended adjacent pair there are
$`\operatorname{Bin}(L-1,p)`$ competitors, even with repetitions. Integrating
the binomial expansion gives mean probability of being first $`h/(Lp)`$.
The type occurs with probability $`\mu`$. While earlier labels have been
recovered the intended trajectory is unchanged, so the per-label
guarantees multiply. Average to fix the books and orders. This proves
the other direction without treating the empirical types as independent.

Both $h$ and $`h/(Lp)`$ are at least $1/2$ by the exponential bound and
Jensen with $`(L-1)p<1`$. Type counts [CK] give
$`-\log\mu=nd+O(\log(n+1))`$ and $`\log L=ni+O(\log(n+1))`$
uniformly on fixed alphabets. There are polynomially many profiles.
Take a convergent subsequence of minimizing types for one inequality
and approximate any optimizer by supported types for the other; use
(41) and continuity. This proves (42).

**Consequences.** Put $`c_e=C(W_e)`$, $`s=\sum c_e`$, $`v=E_P(\mathbf R;\mathbf c)`$
and $`\Psi(r)=\min_Q\{\sum d_e+[r-\sum i_e]_+\}`$. This last quantity
is the exponent of the marked edges in parallel under a joint encoder
and decoder. Then

```math
\Psi(s+v)\le E_W(\mathbf R)\le v,\qquad
 0\le v-E_W\le\sum_e\left(\log\sum_z\max_x W_e(z\mid x)-c_e\right). \tag{44}
```

Capacity-achieving inputs give the upper bound on $`E_W`$. Any $`i_e<c_e`$
can be replaced by $`c_e`$ at zero charge. Apply pipe Lipschitz continuity
and nonnegativity. Now $`\Psi(s+v)>0`$ for $v>0$, since $`d_e=0`$ forces an
actual row law. This proves equality of **zero sets**, separately from
any reliable coding theorem; compare the edge-removal framework [KK].
For the last bound use the classical row-envelope quantity [Leak],
$`\max_Q(i_e-d_e)=\log\sum_z\max_x W_e(z\mid x)`$: maximize at each output,
then allocate output masses proportional to the maxima. Parallel edges
at rate at least $`\sum_e\log|\mathcal Z_e|`$ attain the combined loss.
Thus equality for every acyclic environment and rate requires and suffices
that every summand vanish.

With one unicast and no unmarked channels,
$`E_P(R;\mathbf i)=[R-\operatorname{maxflow}(\mathbf i)]_+`$ by cut
counting and routing a subset. Hence (42) is computable for rational
tables by simplex meshes, finite min-cuts, and finite-alphabet entropy
continuity on each support face. For example two independent binary
symmetric edges with crossover $1/4$ in series at rate one have exponent
$`\log(8/5)`$, **not** $`h_2(1/4)`$. Use the smaller divergence law to
lower bound by $2d+1-i$. With mismatch frequency $q$ this is at least

```math
-h_2(q)-2[(1-q)\log(3/4)+q\log(1/4)]
 =\log(8/5)+D_2(\operatorname{Bern}(q)\Vert\operatorname{Bern}(1/10)).
```

Here $`H(Z)\le1`$ and $`H(Z\mid X)\le h_2(q)`$. Uniform input and crossover
$1/10$ on both test laws attain equality. With multiple demands and
only independent edges, (42) is a reduction **given** index evaluation:
approximate budgets by rationals, clear denominators, subdivide into
unit paths and use (5), dividing the exponent by the scaling factor.

## 9. A common input and separate relays

### 9.1. Saturation and a finite success bound

In a primitive diamond (compare the special classes in [KU, GLL])
a single sender controls a finite memoryless
law $`V(Y_1,\ldots,Y_l\mid X)`$; relay $i$ sends $`J_i=f_i(Y_i^n)`$ on a
pipe of rate $`c_i`$ to one sink with no other observation. Let $`D_V(c)`$
be its vanishing-average-error capacity. Let $`\mathcal B`$ be the closed
**private-message** broadcast region of the first-hop marginals. Only
that region, not arbitrary finite successes, is independent of the
coupling, by the union bound [Sato]. Put

```math
s=\sum_i c_i,\quad \sigma=s-D_V(c),\quad \delta=E(s;c),\quad
 \lambda=\operatorname{dist}_1(c,\mathcal B)
       =s-\max_{r\in\mathcal B,\ r\le c}\sum_i r_i .
```

The equality uses downward closure. A noiseless four-letter arm and a
constant arm with two unit pipes show why $`[s-\max_{\mathcal B}\sum r_i]_+`$
would be incorrect. For $`q_i=|\mathcal Y_i|`$ define

```math
z(x)=\min(1,\sqrt{x\ln(2)/2}),\quad
 f_q(x)=h_2(\min(z(x),1/2))+z(x)\log\max(1,q-1),\qquad
 K=1+\sum_i(4+\lceil\log q_i\rceil).
```

Then

```math
\boxed{\min(1,(\lambda/K)^4)\le\delta\le\sigma\le\lambda,\quad
 D_V(c)=s\ \Longleftrightarrow\ E(s;c)=0\
             \Longleftrightarrow\ c\in\mathcal B.}            \tag{45}
```

In fact at every length, actual rate $`R=(\log|\mathcal M|)/n`$ and
success $p>0$,

```math
u=s-R+n^{-1}\log(1/p)\ge0,\qquad
 \lambda\le u+\sum_i f_{q_i}(u).
```

The qualitative equivalence alone also follows from the full-grid
identity below and the broadcast strong converse [KK, Theorem 10,
Section VII-C]. The quantitative transfer and finite estimates,
not priority for a qualitative broadcast strong converse, are at issue.
For the easy inequalities note that
$`D_V(c)=\sup_{n,P_{X^n},(f_i)} I(X^n;J)/n`$ by data processing and
coding over repeated superletters [Shannon]. This is a regularized
identity and lower enumeration, not in general a numerical algorithm.
Split the message into private parts in the clipped region and forward
decisions; use (41) for $`\delta\le\sigma`$.

**Private coding step.** For a finite upstream tuple $`(U_1,\ldots,U_l,X)`$
followed by the channel, in any order one can send

```math
r_i=[H(U_i\mid U_{<i})-H(U_i\mid Y_i)]_+.                     \tag{46}
```

This is binning, not a new one-letter characterization [Marton, GA, OSRB].
Omit nonpositive layers. On many independent trials bin each word into
a message and auxiliary bin of combined rate below the first entropy
and auxiliary rate above the second. Given predecessor words discard atoms
larger than $`2^{-m(H(U_i\mid U_{<i})-\epsilon)}`$; the discarded mean mass
vanishes. Independent bin assignments give total variance at most this
atom bound, so the expected sum of deviations from uniform vanishes by
Cauchy-Schwarz and strict rate slack. Telescope over layers. Conditional
typical lists at receiver $i$ have size at most
$`2^{m(H(U_i\mid Y_i)+\epsilon)}`$ and the auxiliary bin resolves them
with high probability. Fix a good binning. Replacing the bin indices with
independent uniforms and sampling the input conditionally costs only the
total variation just bounded. Fix auxiliary indices and encoder randomness
by averaging. Apply also on $n$-letter superchannels.

**Selection and fresh channel.** Let $P$ be the original law and $Q$ the
law conditioned on success. Write $`d=D_2(Q_M\Vert P_M)`$ and $b$ for the
conditional divergence of all observations given the message. Then
$`d+b=\log(1/p)`$, $`H_Q(M)=nR-d`$, and $J$ determines $M$ under $Q$. Hence

```math
0\le ns-H_Q(J)=nu-b-H_Q(J\mid M).
```

Conditioning an observed arm also on its deterministic index adds
$`H_Q(J_i\mid M)`$ to its marginal divergence from the original product
row given $M$. Thus its total charge is at most $nu$. Keep the
selected $`(J,X^n)`$ but generate **fresh** outputs through the original
channel. In the spirit of blowing up a decoding set [Blow], for each
arm couple the old conditional word, given $`M,J_i`$,
to a fresh product row sequentially by maximal coupling at each prefix.
Pinsker's bound [CK], the chain rule and Jensen give mean mismatch
fraction at most $`z(u)`$. Describing mismatch locations and letters gives
$`H(J_i\mid\widetilde Y_i^n)\le nf_{q_i}(u)`$. This is a marginal entropy
estimate; fresh blockwise recovery of the old labels is not required.
Use (46) with auxiliaries $`J_i`$ upstream of the fresh experiment. The
rates fit the pipes and the sum is at least
$`(H_Q(J)-\sum_i H(J_i\mid\widetilde Y_i^n))/n`$, proving the claim.
For $`u\le1`$, $`h_2(x)\le4\sqrt x`$ gives $`\lambda\le Ku^{1/4}`$.
For $u>1$ the claimed lower bound on $u$ is automatic. Apply it at
$`M_n=\lceil2^{ns}\rceil`$ with optimal success: $`\log M_n/n\to s`$
and $`u_n\to\delta`$ by (41), proving the exponent bound in (45), not
 the bound on $`\sigma`$.

**Exact slope.** For fixed relay maps put
$`w_j=\max_{x^n}P(J=j\mid x^n)`$. On $M$ messages the number $Mp$ is
at most $`\sum_j w_j`$. As soon as there are at least as many messages
as tuples, assign a distinct message to each tuple and a maximizing
word to that message. Reusing words is allowed. At exactly the full
grid this is also the optimum simultaneous private broadcast success
for these maps and the **physical** coupling. Maximizing over the maps
and using (41) gives

```math
[R-s+\delta]_+\le E(R;c)\le[R-s+\sigma]_+,\qquad
 E(R;c)=R-s+\delta\quad(R\ge s).                              \tag{47}
```

This proves an exponential converse at the exit rate when it is not
saturated, not at every rate above an unknown capacity.

**A stronger size dependence.** The smoothing method and the use of
row envelopes in relay converses have precedents [Smooth, LO].
Within arm $i$ allow deterministic
fields plus conditionally independent random components $`W_{ij}`$ (one
whole random component suffices). Set
$`b_{ij}=1+\lceil\log\sum_y\max_x W_{ij}(y\mid x)\rceil`$,
$`B_2=\sum b_{ij}^2`$, $`b_{\ast}=\max b_{ij}`$, including a singleton if needed.
Let $a=1$ for conditionally independent arms and $a=l$ otherwise. Then

```math
\lambda\le au/\theta+14\theta B_2
 \quad (0<\theta\le1/(2b_*)),                                 \tag{48}
```

also with $`\delta`$ or $`\sigma`$ in place of $u$. In particular choosing
$`\theta=\min\{\lambda/(28B_2),1/(2b_{\ast})\}`$ for $`\lambda>0`$ gives a
quadratic small-distance lower bound, not a claimed optimal modulus.

For a component let $R$ be its sum of row maxima over outputs,
$`\mu(y)=\max_x W(y\mid x)/R`$, $`b=1+\lceil\log R\rceil`$ and $`\nu`$ any
row. Let $`Lf=(1-\theta)f+\theta\mathbb E_\mu f`$. Then

```math
\mathbb E_\nu\ln Lf\ge \theta^{-1}\ln\mathbb E_\nu f^\theta-7\theta b^2 .
```

Normalize positive $f$ to $`\mu`$-mean one. For $`x=f(y)\le1`$,
$`(x^\theta-1)/\theta\le\ln(\theta+(1-\theta)x)`$ by differentiation.
For $`x\ge1`$ the excess is bounded by
$`2\theta+(\theta/2)x^\theta(\ln x)^2`$ by Taylor's formula.
The last power-log factor is at most $2b^2$ up to $R$, and at most
$8b^2 x/R$ beyond $R$ by putting $`z=\ln(x/R)`$ and using
$`(1+z)^2 e^{-z/2}\le4`$. Use $`\nu\le R\mu`$, then $`\ln y\le y-1`$.
Tensorize by induction: after applying the first-coordinate bound move
the remaining expectation inside log-sum-exp by convexity. Costs add.
Apply this stochastic operator to cell indicators by positive approximation,
leaving deterministic fields alone. This gives a predictor from the fresh
word with conditional entropy bounded by
$`e_i/\theta+14n\theta\sum_j b_{ij}^2`$, where
$`e_i=\mathbb E_Q[-\log P(J_i\mid M)]`$. Each $`e_i\le b_{\rm sel}+H_Q(J\mid M)`$
with $`b_{\rm sel}`$ the earlier observation divergence. For product arms
their **sum** equals this quantity: selection uses only $`(M,J)`$.
Substitute in the preceding broadcast argument, using
$`ns-H_Q(J)=nu-b_{\rm sel}-H_Q(J\mid M)`$, to obtain (48).

For product arms there is a second useful bound. Let $`A_{ij}`$ be the
row-envelope sum of the component minus one, $`A=\sum_{ij}A_{ij}`$.
For $`0<\theta\le1`$,

```math
\lambda\le u/\theta+\sum_{ij}\log(1+\theta A_{ij})
          \le u/\theta+2\theta A .                            \tag{48a}
```

In particular $`\delta\ge\min\{\lambda/2,\lambda^2/(8A)\}`$ for
$A>0$; if $A=0$ take $`\theta=1`$. An independent uniform seed
accompanied by one random bit conditional on the seed contributes
at most one, irrespective of the seed size.

Indeed for resampling with probability $`\theta`$ from the row itself,
write $`K_\theta`$ for the product operator. Then
$`\theta\mathbb E_\nu\ln K_\theta f\ge\ln\mathbb E_\nu f^\theta`$.
For one coordinate normalize the positive function to mean one and use
$`x^\theta-1\le\theta\ln(\theta+(1-\theta)x)+\theta^2(x-1)`$.
The derivative of the right minus left, divided by $`\theta`$, is
$`\theta+(1-\theta)/(\theta+(1-\theta)x)-x^{\theta-1}`$, nonpositive
below one and nonnegative above by weighted arithmetic-geometric mean.
Average, use $`\ln y\le y-1`$ and tensorize as in (48). For a predictor
independent of the row replace the resampling measures by the **unnormalized**
row envelopes. On cell indicators this only increases the predictions;
to normalize divide by $`\prod_j(1+\theta A_{ij})^n`$. Thus the equivocation
is at most $`e_i/\theta+n\sum_j\log(1+\theta A_{ij})`$. Sum as in (48).

### 9.2. Computable slices, not general precision algorithms

* For **two deterministic** observations the capacity is
  $`\max_{P_X}\min\{c_1+c_2,c_1+H(Y_2),c_2+H(Y_1),H(Y_1,Y_2)\}`$.
  This is classical [RK]. For an immediate proof, upper bound the
  superletter information by the four cuts and use concavity at the
  time-averaged input. Take $`U_i=Y_i`$ in (46) in both orders, time
  share and clip by the pipe box. Simplex nets compute this maximum.
* With **one deterministic** arm $Z$ and the other $Y$, use the classical
  broadcast formula [GP] over $`P_{U,X}`$, $`|\mathcal U|\le|\mathcal X|+2`$:
  $`r_Z\le H(Z)`$, $`r_Y\le I(U;Y)`$,
  $`r_Z+r_Y\le H(Z\mid U)+I(U;Y)`$. Finite nets compute $`\lambda`$:
  preserve the input distribution and two average conditional entropies;
  a small error in all ceilings is absorbed by retreating both coordinates.
  By (45), strict exit shortfall is c.e. and a promise of zero versus at
  least any supplied $g>0$ is decidable for **either** deficit.
  This need not decide equality without a promise.
* If marginal $i$ has capacity $`C_i\ge c_i>0`$, removing it gives
  $`\sigma_{-i}\le\sigma\le\sigma_{-i}+c_i D_{-i}/C_i`$.
  Its extra information costs at most $`c_i`$ per use; for the other
  direction schedule that arm alone for fraction $`c_i/C_i`$, using its
  full block pipe allowance. For two unit pipes, $`0<g\le2`$ and
  $`C_i>2/g`$, zero
  versus $`\ge g`$ implies $`1-\min(1,C_j)=0`$ versus $>g/2$, also for
  $`\delta`$ by (45). The scheduling loss is sharp: use a mode sending
  $m$ selectable copies of the unit-capacity additive channel on
  $`\mathbb Z/8`$ with noise $`(32,16,8,4,1,1,1,1)/64`$ to arm one,
  or one copy to arm two. Use independent uniform fillers on the inactive
  arm; the mode is not revealed. Noise entropy is two. Divergence to
  uniform bounds marginal information at mean first-mode fraction $x$
  by $mx,1-x$ even with information in the mode. Product arms give sum
  at most $`\min(1,mx)+1-x\le2-1/m`$, attained by scheduling.

**Disclosure of an exit label.** Let each pipe have integral rate $a>0$.
Relay two also learns $`F=f(U)`$ of rate $`0\le h\le a`$ integral, where
$U$ is the first pipe label, **not** the full observation. Write $r=a-h$.
Any such map can be simulated by disclosing a prescribed prefix with
one extra use. Split its fibers into pieces of size at most $2^{nr}$
using at most $2^{nh+1}$ pieces. For $h>0$ the next block's prefix
can identify the piece, its suffix the offset; $h=0$ is trivial.
Hence capacities and fixed-rate exponents agree by (41).

Let $`\lambda_h`$ be the distance in sum norm from $`(h,r,a)`$ to the
broadcast region in which receiver one wants the first two messages and
receiver two knows the first and wants the third. Then (45) holds with
these new deficits and $`\lambda_h`$. To see this use the selected law
of the two labels $U,V'$: conditioning on **both** labels costs at most
$nu$ in marginal observation divergence as above. On the fresh arms
$Y,Z$ this bounds $`H(U\mid Y)`$ and $`H(V'\mid Z,F)`$. Use $F$ as a cloud
known at receiver two. On superletters send at rates
$`I(F;Y), I(U;Y\mid F),[H(V'\mid U,F)-H(V'\mid Z,F)]_+`$.
Use an ordinary cloud code for receiver one and conditional (46) for
the satellites on the typical subblocks of each cloud symbol. The first
rate fits $nh$ and the first two together fit $na$, so promote any
second-rate excess to the first. The same sum argument proves (45).
Conversely split and forward the three messages. At the complete grid
the prefix version has exactly the simultaneous physical broadcast success:
when receiver one is correct the disclosed prefix is correct; otherwise
joint success has already failed. Use the cell-peak argument of (47).

At $h=a$ the known-one-message region [KS, AOJ] is the union over
$`L-X-(Y,Z)`$, $`|\mathcal L|\le|\mathcal X|+2`$, of
$`x\le I(L;Y), y\le I(X;Z), x+y\le I(L;Y)+I(X;Z\mid L)`$.
Put $`[y-I(X;Z\mid L)]_+`$ second-message bits in the cloud with the first;
receiver two need only decode the unknown part and the satellite.
Conversely take $`L_j=(M_1,Y^{j-1},Z_{j+1}^n)`$ and telescope the cross
terms in the forward and backward information expansions. Time sharing
and preservation of the input and the two conditional entropies give
the displayed bound. Thus $`\lambda_a`$ is computable. Combining the
first two messages, or restricting the disclosed one to $h$, gives
$`\lambda_a\le\lambda_h\le\lambda_a+r`$. A promise of zero versus at
least $g>r$ for either deficit therefore reduces to $`\lambda_a=0`$
versus $`\lambda_a\ge g-r`$. This is not a result for a dialogue or
unrestricted observation sharing.

### 9.3. Which downstream networks really are private exits?

Let the first hop deliver observations to marks $`v_i`$ of a rational
bit-pipe DAG with a separate destination $d$, no further observations
and no other messages. A mark may also process incoming pipes. Delete
zero pipes and vertices unable to reach $d$; deleted marks have rate
zero. If none remain the capacity is zero. For a vertex set $S$ not
containing $d$ let $`c(S)`$ be its outgoing capacity. Put

```math
F=\min_{S\supseteq\{v_i\}_i}c(S),\quad F_i=\min_{S\ni v_i}c(S),
 \qquad
 P_i=\operatorname{Reach}(v_i)\setminus\!\bigcup_{j\ne i}
                         \operatorname{Reach}(v_j),\qquad
 \alpha_i=\min_{v_i\in S\subseteq P_i}c(S).
```

Reachability includes the starting vertex; an empty minimum is infinite.
These are polynomial cut computations [FF, EK]: force vertices outside
the admissible set to the destination side, e.g. with capacity exceeding
the sum of all original capacities. Let $`\mathcal F`$ be the simultaneous
flow region from the marks to $d$. The following are equivalent:

1. $`F=\sum_i\alpha_i`$.
2. For **every** first hop the capacity equals $`D_V((F_i)_i)`$.
3. For every strictly positive dyadic product first hop, saturation at
   $F$ is equivalent to $`\mathcal B\cap\mathcal F`$ containing a point of sum $F$.

Indeed $`F\le\sum_i F_i\le\sum_i\alpha_i`$, by taking cut unions.
Equality forces a maximum flow to route the entire vector $`(F_i)`$,
so any primitive code can be transported. Conversely the disjoint
minimizers in $`P_i`$ have outgoing transcripts depending only on their
own observations. These suffice to simulate the sink in topological
order. This proves the second assertion under the first, and (45)
gives the third. If $`F<\sum_iF_i`$, independent noiseless private
components of sufficient size already contradict the second. If
$`F=\sum_iF_i`$, the second would imply the third. We prove necessity
by constructing counterexamples to the third in both failure modes.

**Resources.** Take integral flows in lanes of common rational width
$`b=1/D\le1`$. Write $`r_i`$ for the flow from mark $i$ in a maximum
flow. Color one origin's paths blue and all others red. To fill any
private rate $z>0$ use an independent packet channel with $m$ bits,
dyadic survival probability $p$ and independent positive dyadic flips
of probability $e$ on survival; the only other output is erasure.
Its capacity $`mp(1-h_2(e))`$ can exceed $z$ by arbitrarily little.
Omit zero targets. In a broadcast converse these fillers increase
the sum by at most their total capacities: expand each message
information with its special observation first, then bound conditional
information on the private component by its capacity using independence
of the noises given the input. For the special components fix
$e=1/256$ so $`h_2(e)<1/16`$, and choose $`p=2^{-j}\le1/16`$ so small
that $`h_2(p)+p<b/16`$. All actual components have independent noise.

**Shared bottleneck.** When $`F<\sum F_i`$ choose blue $B$ with
$`r_B<F_B`$. A residual augmenting path for blue alone must meet a
red lane in the forward direction, else total flow could increase.
Augment just to its tail $v$ at the first such contact. Decomposing
the new blue flow gives an extra blue path to $v$, retaining all
through-flow and all red paths. Use the red path from $A$ through $v$.
Either prefix can be empty. Give $A,B$ independent observations
of the **same** special packet, $`m=\lceil5b/(8p)\rceil`$. Each raw
observation has entropy at most $`h_2(p)+pm<b`$, so compress into a
prefix lane. At $v$ use the first surviving copy: its uniform-input
information is $`(2-p)pm(1-h_2(e))>b`$. Decode there and send $b$ on
the red suffix. Fill the remaining $F-b$ privately with total excess
below $b/64$. This saturates $F$. In the broadcast converse only,
recouple the special observations identically. Their pooled sum is
at most $pm<11b/16$, so the private broadcast sum is less than $F$.

**Contact before a full individual cut.** Suppose $`F=\sum F_i`$ but
$`\alpha_B>F_B`$ and color $B$ blue. Here $`r_i=F_i>0`$. In the residual
graph of blue alone, the set reachable from $B$ has cut $`F_B`$; all
outgoing lanes are blue and no blue flow enters. Red paths cannot
visit the set as they would have to leave it. Every vertex of the set
is reachable from $B$ in the original graph as well (a reversed step
lands on a blue path). By $`\alpha_B>F_B`$ some vertex there is reachable
also from a red mark; following a path to the cut finds such a vertex
on a blue path. On a residual path to it stop at the first blue-path
vertex $v$ reachable from red. Unless already there, the last step
is forward and unused: the predecessor of a reversed step would
already qualify. Augmenting to $v$ leaves a blue through-path at $v$
and supplies a spare path $E$ from $B$ to $v$, possibly empty.

The following details matter because red and blue are both saturated.
On a directed red-origin-to $v$ path let $u$ be the last red path
vertex. Send a state packet $Z$ along that red through-path from its
origin $A$ to $d$, copying it at $u$. Continue toward $v$, stopping
at first contact with $E$ and using its suffix. On meeting a blue
through-lane, follow that through-path until its last vertex on the
remaining walk, or until meeting $E$, whichever comes first. Thus
no through-path needs two segments; the rest uses free lanes.
On each encountered blue path reserve a slice of size $`|Z|`$ for
ordinary data $`P_i`$ from $B$. At entry XOR the running state packet
with $`P_i`$, send the result to $d$ on that path and copy it at
departure. At contact with $E$ cancel all these masks using their
XOR sent from $B$ along $E$ (locally available for empty $E$).
The destination receives $Z$ and the successive prefix sums, hence
recovers all ordinary data. The state reaches $v$ without displacing it.

For special input bits $`(S,U)`$ let $A$ see $S$ and $B$ see $U$
when $S=0$, an independent fair bit otherwise, before the erasures
and flips. Use independent fair state and payload codebooks at
$z=15p/16$ and $y=7p/16$. At $A$ decode the state since
$`p(1-h_2(e))>z`$. Carry its index as $Z$, and the raw $B$ observation
on $E$ since $`h_2(p)+p+z<b`$. Given the state word at $v$, payload
information is $`p(1-h_2(e))/2>y`$; averaging over the two random
books gives both vanishing errors together. Use a different slice
of a blue suffix for the decoded payload ($`y+z<b`$). Fill $`r_A-z`$,
$`r_B-y`$ and the other rates privately with total excess below $p/64$.

For broadcast, remove the flips and recouple erasures identically.
Given the exogenous survival set of size $a$, write $S^a,T^a$ for
the retained special observations. Since messages are independent,
with $`V_i=(M_B,S^{i-1},T_{i+1}^a)`$,

```math
I(M_A;S^a)+I(M_B;T^a)
 \le H(S^a\mid M_B)+I(M_B;T^a)
 \le a+\sum_i[H(S_i\mid V_i)-H(T_i\mid V_i)] .
```

The difference telescopes by replacing one letter at a time. At each
conditioning value, if $x$ is the probability of $`S_i=1`$ then the
probability of $`T_i=1`$ lies in $[x/2,1-x/2]$. Maximizing
$`h_2(x)-h_2(x/2)`$ gives $`\log((1+\sqrt2)/2)<1/3`$ at $`1-1/\sqrt2`$.
Averaging, the special sum is at most $4p/3$, so the total is below
$F-z-y+p/64+4p/3<F$. This proves necessity even with positive
dyadic product inputs to the graph. The polynomial test concerns
**universal equivalence**, not saturation for an arbitrary given law.

### 9.4. A shared multiple-access exit

Replace the pipes by one memoryless MAC $`K(z\mid t_I)`$, $I=[l]$,
with independent exit noise and no feedback. The sink sees only $Z^n$;
relay $i$ supplies the word $`T_i`$ from its own observation. Define

```math
g(S)=\max_{t_{S^c},P_{T_S}} I(T_S;Z\mid T_{S^c}=t_{S^c}),\quad
 s=g(I),\qquad P(g)=\{r\ge0:r(S)\le g(S)\ \forall S\subseteq I\}.
```

Here $`r(S)=\sum_{i\in S}r_i`$ and the maximum allows **joint** one-use
inputs on $S$. In contrast the independent-message MAC region is the
closed convex hull of the subset bounds $`I(T_S;Z\mid T_{S^c})`$ for
product inputs [EGK]. Identify letters of a relay inducing identical
rows for all other inputs. Let $`\ell(t)`$ label the distinct exit rows.
Assume:

1. For each first-hop input the support across $`Y_i,Y_{-i}`$ is a
   connected bipartite graph for every $i$, ignoring unused vertices.
2. Given $`t_{-i}`$ the row label determines $`t_i`$ after the identifications.
3. $g$ is submodular and the independent-message MAC region is $`P(g)`$.
   A single product law attaining every subset maximum suffices, by
   submodularity of $`H(Z,T_{S^c})`$ and modularity of $`H(T_{S^c})`$.

If the row identifies the entire reduced tuple omit condition 1.
Write $D$ for the end-to-end capacity and
$`d=s-\max_{r\in\mathcal B\cap P(g)}r(I)`$. Then

```math
0\le E(s)\le s-D\le d,\qquad
 D=s\ \Longleftrightarrow\ E(s)=0\ \Longleftrightarrow\ d=0 .
                                                               \tag{49}
```

This is an **exit-face** result, not a separation theorem below the
cut. For the easy bounds use the cooperative exit cut, (41), and
forward the private decisions using the MAC code. Compare with
transmission of the true independent message parts before adding
the two errors. The case $s=0$ is immediate.

**Controlling dependence after selection.** For a connected support
law $`P_{AB}`$ on $m$ positive atoms of minimum mass $a$ and any $`Q\ll P`$,

```math
D_2(Q_A\Vert P_A)+D_2(Q_B\Vert P_B)
 \le(2-\kappa)D_2(Q\Vert P),\qquad \kappa=a^3/(2m).
```

In natural units the joint divergence is at most $`\operatorname{Var}_P f`$
for $f=Q/P$, by $`\ln x\le x-1`$. The gap to either marginal divergence
is at least $a/2$ times the expected conditional variance of $f$,
by curvature of $`x\ln x`$ on $[0,1/a]$. In the sum of the two variances
each pair of atoms sharing an endpoint contributes its squared
difference with weight at least $a^2$. A simple path between minimum
and maximum values therefore gives at least
$`a^2\operatorname{Var}_P f/m`$ by Cauchy-Schwarz. For product laws use
$`\kappa=1`$ by mutual information. The estimate tensorizes with the
least coefficient: condition both marginal chain rules on both pasts,
which only increases their divergence from product references.

Select a code of rate $R$ on joint success of probability $`2^{-n\tau}`$,
calling its selected law $Q$. Against the original first-hop product
over time given $M$, condition the selected pair of observation words
also on $`T_i`$. Its joint divergence costs at most $`n\tau+H_Q(T_i\mid M)`$.
The two marginal divergences sum to at least
$`H_Q(T_i\mid M)+I_Q(T_i;T_{-i}\mid M)`$ by local processing. Using
the minimum coefficient over inputs and splits gives

```math
\kappa H_Q(T_i\mid M)\le H_Q(T_i\mid M,T_{-i})+(2-\kappa)n\tau .
                                                               \tag{50}
```

**Refreshing first the exit, then the arms.** Keep the selected
upstream variables but draw $`\widehat Z^n`$ freshly from the exit.
The old sink word determines $M$ and its conditional divergence costs
at most $`n\tau`$, so Section 9.1's coupling gives
$`H(M\mid\widehat Z^n)\le nf_{|\mathcal Z|}(\tau)`$. With
$`u=s-R+\tau+f_{|\mathcal Z|}(\tau)`$ and $`A^n=\ell^n(T)`$, this yields

```math
I(M;\widehat Z^n)\ge n(s-u),\qquad
 I(A^n;\widehat Z^n\mid M)\le nu
```

since the fresh experiment factors through $A^n$ and has information
at most $ns$. Let $`\rho`$ be the minimum total variation distance
between distinct exit rows. For independent row labels $A,A'$ of law
$`\pi`$ and mean row $`\bar K`$, the triangle inequality and Pinsker give

```math
\rho^2(1-\max\pi)\le\mathbb E\|K_A-K_{A'}\|_{\rm TV}^2
 \le4\mathbb E\|K_A-\bar K\|_{\rm TV}^2\le2I(A;Z).
```

Apply this at time $j$ given $M,A^{j-1}$. The sum of the resulting
informations is at most $`I(A^n;\widehat Z^n\mid M)`$: in each positive
output entropy condition further on past labels, which screen off
past fresh outputs. The negative entropies already add. Mean prediction
error for the next label is thus at most $`p=\min(1,2u/\rho^2)`$.
Writing $`w=h_2(\min(p,1/2))+p\log|\operatorname{im}\ell|`$ gives
$`H_Q(A^n\mid M)\le nw`$ by describing the errors. By local identification
and (50), $`H_Q(T_i\mid M)/n\le v=(w+(2-\kappa)\tau)/\kappa`$; for
global identification use $v=w$ directly. Draw fresh first-hop
observations with $`(T,X^n)`$ upstream. Conditioning on $`M,T_i`$ now
costs at most $`n(\tau+v)`$, so
$`H(T_i\mid\widetilde Y_i^n)/n\le b_i=f_{q_i}(\tau+v)`$.

**Intersecting the two regions.** Let $`f(S)=H_Q(T_S)/n`$.
Giving $`T_S`$ to the sink and bounding the remaining fresh exit
information one use at a time gives $`f(S)+g(S^c)\ge s-u`$. As in
Section 4.3, $`P(f)`$ is the downward closure of the convex hull of
the successive increment vectors. By (46), time sharing and convexity
of the positive part, every $`x\in P(f)`$ gives
$`([x_i-b_i]_+)_i\in\mathcal B`$. Polymatroid intersection [Ed] gives

```math
\max_{x\in P(f)\cap P(g)} x(I)=\min_S(f(S)+g(S^c)).
```

Indeed dual weights $`a_S,c_S\ge0`$ have loads
$`A_i=\sum_{S\ni i}a_S,\ C_i=\sum_{S\ni i}c_S`$ with $`A_i+C_i\ge1`$.
Greedy increments for $A$ imply
$`\sum a_Sf(S)\ge\int_0^\infty f(\{i:A_i\ge t\})\,dt`$, and similarly
for $g,C$. Restrict to $0<t<1$ and evaluate the second integrand
at $1-t$: its set contains the complement of the first. This proves
the lower bound by LP duality; the upper bound is immediate. Hence
$`d\le u+\sum b_i`$, tending to zero as $`(R,\tau)\to(s,0)`$. Optimal
codes at the cut now prove (49).

For $`Z=\sum_i T_i+N`$ on a finite abelian group with independent noise,
independent uniform inputs attain $`g(S)=s=\log|G|-H(N)`$ for every
nonempty $S$. Quotient by the shifts preserving the noise distribution.
The row then identifies each input given the others. For connected
first hops, saturation is equivalent to **private broadcast sum**
at least $s$. For independent such lanes with separate inputs and
participant sets $`A_e`$, $`g(S)=\sum_{e:A_e\cap S\ne\varnothing}s_e`$,
by subadditivity and the same simultaneous maximizer. Thus private
pipes test one point, a single sum tests a whole face. The support
condition matters: for a fair independent $J$, the first-hop outputs
$`J,X\oplus J`$ have useless marginals but forwarding them to a binary
sum exit attains its cut, even with independent exit flips.

## References and scope of imports

Numbered pins refer to the linked versions. The last item is a companion
manuscript, not an external publication. Names below identify prior work,
not authorship of this draft.

**Foundations, algorithms and coding.**

* [Fekete] M. Fekete, [Ueber die Verteilung der Wurzeln bei gewissen
  algebraischen Gleichungen mit ganzzahligen Koeffizienten](https://doi.org/10.1007/BF01504345),
  Mathematische Zeitschrift 17 (1923), 228-249.
* [Shannon] C. E. Shannon, "A mathematical theory of communication,"
  Bell System Technical Journal 27 (1948), 379-423 and 623-656.
* [CGFS] F. R. K. Chung, R. L. Graham, P. Frankl and J. B. Shearer,
  [Some intersection theorems for ordered sets and graphs](https://doi.org/10.1016/0097-3165(86)90019-1),
  Journal of Combinatorial Theory, Series A 43 (1986), 23-37.
* [CK] I. Csiszar and J. Korner, *Information Theory: Coding Theorems
  for Discrete Memoryless Systems*, 2nd ed., Cambridge University Press,
  2011. Types, divergence, coding and entropy continuity.
* [SW] D. Slepian and J. K. Wolf, [Noiseless coding of correlated
  information sources](https://doi.org/10.1109/TIT.1973.1055037),
  IEEE Transactions on Information Theory 19 (1973), 471-480.
* [EGK] A. El Gamal and Y.-H. Kim, [Network Information Theory](https://doi.org/10.1017/CBO9781139030687),
  Cambridge University Press, 2011. In particular, multiple-access
  coding with independent messages and time sharing.
* [Hall] P. Hall, [On representatives of subsets](https://doi.org/10.1112/jlms/s1-10.37.26),
  Journal of the London Mathematical Society 10 (1935), 26-30.
* [FF] L. R. Ford Jr. and D. R. Fulkerson, [Maximal flow through a
  network](https://doi.org/10.4153/CJM-1956-045-5), Canadian Journal of
  Mathematics 8 (1956), 399-404.
* [EK] J. Edmonds and R. M. Karp, [Theoretical improvements in algorithmic
  efficiency for network flow problems](https://doi.org/10.1145/321694.321699),
  Journal of the ACM 19 (1972), 248-264.
* [Ed] J. Edmonds, "Submodular functions, matroids, and certain polyhedra,"
  *Combinatorial Structures and Their Applications* (1970), 69-87;
  [reprint](https://doi.org/10.1007/3-540-36478-1_2), 2003.
* [Gilbert] E. N. Gilbert, "A comparison of signalling alphabets,"
  Bell System Technical Journal 31 (1952), 504-522.
* [RS] I. S. Reed and G. Solomon, "Polynomial codes over certain finite
  fields," Journal of the Society for Industrial and Applied Mathematics
  8 (1960), 300-304.
* [Bush] K. A. Bush, [Orthogonal arrays of index unity](https://doi.org/10.1214/aoms/1177729387),
  Annals of Mathematical Statistics 23 (1952), 426-434.
* [Parker] E. T. Parker, [Orthogonal Latin squares](https://doi.org/10.1073/pnas.45.6.859),
  PNAS 45 (1959), 859-862.
* [BSP] R. C. Bose, S. S. Shrikhande and E. T. Parker, [Further results
  on the construction of mutually orthogonal Latin squares and the
  falsity of Euler's conjecture](https://doi.org/10.4153/CJM-1960-016-5),
  Canadian Journal of Mathematics 12 (1960), 189-203.
* [ACLY] R. Ahlswede, N. Cai, S.-Y. R. Li and R. W. Yeung,
  [Network information flow](https://doi.org/10.1109/18.850663),
  IEEE Transactions on Information Theory (TIT) 46 (2000), 1204-1216.
* [LYC] S.-Y. R. Li, R. W. Yeung and N. Cai,
  [Linear network coding](https://doi.org/10.1109/TIT.2002.807285),
  TIT 49 (2003), 371-381.
* [KM] R. Koetter and M. Medard, [An algebraic approach to network
  coding](https://doi.org/10.1109/TNET.2003.818197), IEEE/ACM
  Transactions on Networking 11 (2003), 782-795.
* [DFZ] R. Dougherty, C. Freiling and K. Zeger,
  [Insufficiency of linear coding in network information flow](https://doi.org/10.1109/TIT.2005.851744),
  TIT 51 (2005), 2745-2759.
* [DFZ06] R. Dougherty, C. Freiling and K. Zeger,
  [Unachievability of network coding capacity](https://doi.org/10.1109/TIT.2006.874405),
  TIT 52 (2006), 2365-2372. Incompatible alphabets.
* [HKL] N. J. A. Harvey, R. Kleinberg and A. R. Lehman, [On the capacity
  of information networks](https://doi.org/10.1109/TIT.2006.874531),
  TIT 52 (2006), 2345-2364.
* [DFZV] R. Dougherty, C. Freiling and K. Zeger, [The Vamos network](https://doi.org/10.1109/WIOPT.2006.1666528),
  WiOpt 2006, 1-6.
* [DFZ07] R. Dougherty, C. Freiling and K. Zeger, [Networks, matroids,
  and non-Shannon information inequalities](https://doi.org/10.1109/TIT.2007.896862),
  TIT 53 (2007), 1949-1969.
* [Ing] A. W. Ingleton, "Representation of matroids," in D. J. A. Welsh,
  ed., *Combinatorial Mathematics and its Applications*, Academic Press,
  1971, 149-167.
* [ZY] Z. Zhang and R. W. Yeung, [On characterization of entropy function
  via information inequalities](https://doi.org/10.1109/18.681320),
  TIT 44 (1998), 1440-1452.
* [DFZ4] R. Dougherty, C. Freiling and K. Zeger, [Non-Shannon information
  inequalities in four random variables](https://arxiv.org/abs/1104.3602v1),
    Theorem 1 (the form of Zhang-Yeung used here) and Section XI
  (the four-atom family, not an extremality theorem).
* [DZ] R. Dougherty and K. Zeger, [Nonreversibility and equivalent
  constructions of multiple-unicast networks](https://doi.org/10.1109/TIT.2006.883634),
  TIT 52 (2006), 5067-5077.
* [WLE] M. F. Wong, M. Langberg and M. Effros, [On a capacity equivalence
  between multiple multicast and multiple unicast](https://doi.org/10.1109/Allerton.2013.6736710),
  Allerton 2013, 1537-1544.
* [Wong] M. F. Wong, [A Study of Communication Networks through the Lens
  of Reduction](https://doi.org/10.7907/Z9348HFK), PhD thesis, California
  Institute of Technology, 2017, Chapter 4.
* [Yeung] R. W. Yeung, *A First Course in Information Theory*,
  Kluwer Academic/Plenum, 2002. Entropy outer bound.
* [YYZ] X. Yan, R. W. Yeung and Z. Zhang, [The capacity region for
  multi-source multi-sink network coding](https://doi.org/10.1109/ISIT.2007.4557213),
  IEEE ISIT 2007, 116-120.
* [CG08] T. Chan and A. Grant, [Dualities between entropy functions and
  network codes](https://doi.org/10.1109/NETCOD.2008.4476178), NetCod 2008.
* [CG] T. Chan and A. Grant, [Network coding capacity regions via entropy
  functions](https://arxiv.org/abs/1201.1062v1), Theorem II.1,
  Corollary II.1, Definition 9 and Theorem III.1; TIT 60 (2014), 5347-5374.
* [LE] M. Langberg and M. Effros, [Network coding: Is zero error always
  possible?](https://doi.org/10.1109/ALLERTON.2011.6120342), Allerton 2011.
* [KK] O. Kosut and J. Kliewer, [Strong converses are just edge removal
  properties](https://arxiv.org/abs/1706.08172v4), TIT 65 (2019), 3315-3339.
  Theorem 10 and VII-C for the broadcast application; no assertion
  of a strong converse for every DAG or every relay network.

**Two unicast demands.**

* [WS] C.-C. Wang and N. B. Shroff, [Beyond the butterfly: a graph-theoretic
  characterization of the feasibility of network coding with two simple
  unicast sessions](https://doi.org/10.1109/ISIT.2007.4557214), IEEE ISIT 2007;
  [Pairwise intersession network coding on directed networks](https://doi.org/10.1109/TIT.2010.2050932),
  TIT 56 (2010), 3879-3900.
* [ShD] S. Shenvi and B. K. Dey, [A simple necessary and sufficient condition
  for the double unicast problem](https://doi.org/10.1109/ICC.2010.5501820),
  IEEE ICC 2010.
* [KTA] S. Kamath, D. Tse and V. Anantharam, [Generalized network sharing
  outer bound and the two-unicast problem](https://doi.org/10.1109/ISNETCOD.2011.5978909),
  NetCod 2011.
* [KATW] S. Kamath, V. Anantharam, D. Tse and C.-C. Wang,
  [The two-unicast problem](https://arxiv.org/abs/1506.01105v1),
  Section III-C, Theorem 6 and Appendix C, Remark 5. The exact
  reduction is not the distributed asymptotic converse used here.

**Selectable fan-out and general message sets.**

* [GT] L. Grokop and D. N. C. Tse, [Fundamental constraints on multicast
  capacity regions](https://arxiv.org/abs/0809.2835v1), Theorem 4.1,
  (1), the matrix $`G_{\rm BC,3}`$ and Section 5.2.
* [BPD] S. Saeedi Bidokhti, V. M. Prabhakaran and S. N. Diggavi,
  [Capacity results for multicasting nested message sets over combination
  networks](https://doi.org/10.1109/TIT.2016.2586084), TIT 62 (2016), 4968-4992.
* [SV] M. Salman and M. K. Varanasi, [The K-user DM broadcast channel
  with two groupcast messages: achievable rate regions and the combination
  network as a case study](https://doi.org/10.1109/TIT.2022.3193087),
  TIT 69 (2023), 194-222.

**Index coding, storage and recognition.**

* [BK] Y. Birk and T. Kol, [Coding on demand by an informed source
  (ISCOD) for efficient broadcast of different supplemental data to
  caching clients](https://doi.org/10.1109/TIT.2006.874540), TIT 52 (2006).
* [BY] Z. Bar-Yossef, Y. Birk, T. S. Jayram and T. Kol,
  [Index coding with side information](https://doi.org/10.1109/TIT.2010.2103753),
  TIT 57 (2011), 1479-1494.
* [AHLSW] N. Alon, A. Hassidim, E. Lubetzky, U. Stav and A. Weinstein,
  [Broadcasting with side information](https://doi.org/10.1109/FOCS.2008.41),
  IEEE FOCS 2008.
* [ESG] S. El Rouayheb, A. Sprintson and C. Georghiades, [On the index
  coding problem and its relation to network coding and matroid theory](https://arxiv.org/abs/0810.0068),
  TIT 56 (2010), 3187-3195.
* [EEL] M. Effros, S. El Rouayheb and M. Langberg, [An equivalence between
  network coding and index coding](https://arxiv.org/abs/1211.6660),
  TIT 61 (2015), 2478-2487. Fixed-block reduction and separate
  colocated-source corollary.
* [Riis] S. Riis, [Graph entropy, network coding and guessing games](https://arxiv.org/abs/0711.4175),
  2007.
* [Gad] M. Gadouleau, [Entropy of closure operators](https://arxiv.org/abs/1307.6059),
  2013.
* [AK] F. Arbabjolfaei and Y.-H. Kim, [Three stories on a two-sided coin:
  index coding, locally recoverable distributed storage, and guessing
  games on graphs](https://arxiv.org/abs/1511.01050), Allerton 2015.
* [AKP] F. Arbabjolfaei and Y.-H. Kim, [Generalized lexicographic products
  and the index coding capacity](https://arxiv.org/abs/1608.03689v2),
  Section III-D, (7).
* [BKL] A. Blasiak, R. Kleinberg and E. Lubetzky, [Index coding via
  linear programming](https://arxiv.org/abs/1004.1379v2), Theorem 2
  (polynomial approximation and the test at two).
* [LuSt] E. Lubetzky and U. Stav, [Non-linear index coding outperforming
  the linear optimum](https://arxiv.org/abs/0806.1919), 2008 preprint.
* [BKLX] A. Blasiak, R. Kleinberg and E. Lubetzky, [Lexicographic
  products and the power of non-linear network coding](https://arxiv.org/abs/1108.2489),
  2011. Matroidal examples and amplification.
* [SSA] A. Sharififar, P. Sadeghi and N. Aboutorab, [Broadcast rate
  requires nonlinear coding in a unicast index coding instance of
  size 36](https://arxiv.org/abs/2102.01526v2).
* [SSA3] A. Sharififar, P. Sadeghi and N. Aboutorab, [On the optimality
  of linear index coding over the fields with characteristic three](https://arxiv.org/abs/2201.10057v2).
* [DSC] S. H. Dau, V. Skachek and Y. M. Chee, [On the security of index
  coding with side information](https://arxiv.org/abs/1102.2797).
* [LOY] Y. Liu, L. Ong, P. L. Yeoh, P. Sadeghi, J. Kliewer and
  S. Johnson, [Information leakage in index coding](https://arxiv.org/abs/2205.10821).
* [MCJ] H. Maleki, V. R. Cadambe and S. A. Jafar, [Index coding: an
  interference alignment perspective](https://arxiv.org/abs/1205.1483v1),
  Section 4.2 and Corollary 1.
* [KY] L. Kuhne and G. Yashfe, [On entropic and almost multilinear
  representability of matroids](https://arxiv.org/abs/2206.03465v3),
  Theorems 1.2, 2.11 and 9.16; [journal version](https://doi.org/10.1215/00127094-2025-0047),
  Duke Mathematical Journal 175 (2026), 1363-1451. The two representation notions are distinct.
* [KYc] L. Kuhne and G. Yashfe, [Representability of matroids by
  c-arrangements is undecidable](https://arxiv.org/abs/1912.06123v2),
  Problem 1.2 and Theorem 1.3. Existence at some order, not the
  prescribed-dimension test in (34b).
* [Y] G. Yashfe, [On the recognition problem for limits of entropy
  functions](https://arxiv.org/abs/2509.06302v1), Theorem 1, Lemma 40
  and Section 7.2. This is the closed-cone input.
* [KT] A. Kupavskii and N. Terekhov, [Almost entropic matroids and
  $`(k,L)`$-systems](https://arxiv.org/abs/2610.27892v1), Sections 3 and
  10, Theorem 10.3 (equivalence of conjectures about closure systems
  and enumerability of the non-almost-entropic matroids).
* [Li] C. T. Li, [Undecidability of network coding, conditional information
  inequalities, and conditional independence implication](https://arxiv.org/abs/2205.11461v3),
  TIT 69 (2023), 3493-3510, Section IV, Theorems 22-23. Existential
  finite solvability, not the closed-rate test.

**Noisy links, broadcast and relaying.**

* [Arimoto] S. Arimoto, "On the converse to the coding theorem for discrete
  memoryless channels," TIT 19 (1973), 357-359.
* [DK] G. Dueck and J. Korner, [Reliability function of a discrete
  memoryless channel at rates above capacity](https://doi.org/10.1109/TIT.1979.1056003),
  TIT 25 (1979), 82-85.
* [KEM] R. Koetter, M. Effros and M. Medard, [A theory of network
  equivalence, Parts I and II](https://arxiv.org/abs/1007.1033v2),
  Part I (point-to-point edges, vanishing average error).
* [Sato] H. Sato, [An outer bound to the capacity region of broadcast
  channels](https://doi.org/10.1109/TIT.1978.1055883), TIT 24 (1978), 374-377.
* [Leak] R. Sibson, [Information radius](https://doi.org/10.1007/BF00537520),
  1969; I. Issa, A. B. Wagner and S. Kamath, [An operational approach
  to information leakage](https://arxiv.org/abs/1807.07878v1), Theorem 1.
* [Blow] R. Ahlswede, P. Gacs and J. Korner, [Bounds on conditional
  probabilities with applications in multi-user communication](https://doi.org/10.1007/BF00535682),
  1976; K. Marton, [A simple proof of the blowing-up lemma](https://doi.org/10.1109/TIT.1986.1057176),
  TIT 32 (1986), 445-446.
* [Smooth] E. Mossel, K. Oleszkiewicz and A. Sen, [On reverse
  hypercontractivity](https://arxiv.org/abs/1108.1210); J. Liu, R. van
  Handel and S. Verdu, [Second-order converses via reverse
  hypercontractivity](https://arxiv.org/abs/1812.10129v2).
* [LO] J. Liu and A. Ozgur, [Capacity upper bounds for the relay channel
  via reverse hypercontractivity](https://doi.org/10.1109/TIT.2020.3008599),
  TIT 66 (2020), 5448-5455.
* [KU] W. Kang and S. Ulukus, [Capacity of a class of diamond
  channels](https://doi.org/10.1109/TIT.2011.2158877), TIT 57 (2011),
  4955-4960. Special diamond channels, not the general test (45).
* [GLL] D. Gunduz, Y. Liu and Y. Liu, [An improved upper bound on the
  capacity of the primitive diamond relay channel](https://arxiv.org/abs/2610.12034v1).
  Model and comparison only.
* [RK] N. Ratnakar and G. Kramer, [The multicast capacity of deterministic
  relay networks with no interference](https://doi.org/10.1109/TIT.2006.874431),
  TIT 52 (2006). See also M. R. Aref, *Information Flow in Relay
  Networks*, PhD thesis, Stanford University, 1980.
* [Marton] K. Marton, "A coding theorem for the discrete memoryless
  broadcast channel," TIT 25 (1979), 306-311.
* [GA] A. A. Gohari and V. Anantharam, [Evaluation of Marton's inner bound
  for the general broadcast channel](https://arxiv.org/abs/0904.4541v3),
  (1)-(4). Two receivers.
* [OSRB] M. H. Yassaee, M. R. Aref and A. Gohari, [Achievability proof
  via output statistics of random binning](https://arxiv.org/abs/1203.0730v3).
* [GP] S. I. Gel'fand and M. S. Pinsker, [Capacity of a broadcast channel
  with one deterministic component](https://www.mathnet.ru/eng/ppi1427),
  Problems of Information Transmission 16 (1980), 17-25.
* [KS] G. Kramer and S. Shamai, "Capacity for classes of broadcast channels
  with receiver side information," IEEE ITW 2007, 313-318.
* [AOJ] B. Asadi, L. Ong and S. J. Johnson, [A unified scheme for
  two-receiver broadcast channels with receiver message side
  information](https://arxiv.org/abs/1504.00082v2). Degraded message
  sets with side information; the ordered case is proved in Section 9.2.

**Companion dependency.**

* [IX] *Undecidable asymptotic thresholds and the approximation problem
  in index coding*, companion manuscript, Theorem 29. Only the stated
  negative boundary for sparsely missing side information relies on that
  theorem; the positive algorithms in Section 4 are proved independently.
