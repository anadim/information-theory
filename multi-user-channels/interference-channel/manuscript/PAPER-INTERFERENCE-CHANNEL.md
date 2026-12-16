# Two-user interference capacity and finite permutation actions

**Abstract.** A deterministic two-user interference channel can test a system of permutations without being told the permutations or the size of their domain. A perfect finite action gives a zero-error product code at an explicit rate pair. If every finite action fails on a prescribed fraction of its vertices, every independent block input law loses a computable positive sum rate. The converse compares two readings of the same tables and recovers a matching independent of the tables. A variant uses tables of bit length polynomial in the logarithm of the label count and the inverse soundness parameter.

Under the finite-action gap premise stated below, no uniform algorithm approximates sum capacity to any fixed finite additive error. Deciding whether the single-letter Han–Kobayashi (HK) region attains capacity is $\Pi^0_1$-complete, as is equality of the sums. These conclusions hold separately for deterministic channels and for channels with the same fixed informative positive rational noise law on every physical output bit. Without any hardness premise, a two-use zero-error code attains 13 bits per use on a channel with HK sum at most $13-7/20480$, and a family of examples gives unbounded additive gains. We also characterize the regions of three-user and compound projection channels, including the transition in computability with the allowed error. Their hardness hypotheses and a separate exact-threshold switch argument are not used for the ordinary two-user result.

## 1. Results and conventions

All alphabets are finite and nonempty. They may grow with the input. A discrete memoryless interference channel (IC) is a table of conditional laws of the outputs given the inputs, applied independently at each use. Sender $i$ knows only its own independent uniform message; receiver $i$ wants only that message. Codes have deterministic encoders and decoders, no feedback, no shared resource and a Cartesian product of message sets. The error event is that some intended decision is wrong. Average error averages over the messages; maximal error maximizes over the message tuple. In each case the specified error must tend to zero. Zero error means no error at any used tuple. A code of length $n$ with $M_i$ messages has rate $(\log M_i)/n$ for user $i$. We take the closed downward regions of limiting rates $\mathcal C_{\rm av},\mathcal C_{\max},\mathcal C_0$ and write $C_\Sigma^e$ for their maximum sums. Repetition permits finite zero-error codes in this definition. The default criterion is average error. All logarithms are binary unless marked $\ln$.

A numerical algorithm is a single total procedure on the indicated finite rational tables returning a rational within the stated absolute error, in bits per use. A prescribed gap means that **one** instance and separating threshold can be computed before any numerical query. A strict cut with unknown margin can instead require repeated refinement. An undecidable equality test alone implies neither numerical obstruction. **FA**, **SC** and **MX** are different external premises, in Sections 2, 7 and 8. The additional game hypotheses in Section 7 are stated at their points of use. The channel transformations and bounds are proved here; the machine-to-test and machine-to-game reductions are not.

| Channel family | Quantity | Error criterion | Proved channel statement | Computational consequence and premise |
|---|---|---|---|---|
| Ordinary deterministic two-user | Sum, rate pair, region | Zero, maximal, average | Finite attainment versus a rational gap at every length | FA: prescribed additive gaps, undecidable membership and finite zero-error feasibility |
| Strictly positive rational two-user | Sum and region | Maximal, average | A positive fraction of the gap survives independent output replacement | FA: no uniform finite additive error; zero-error region is trivial |
| Deterministic preprocessing and fixed positive, informative binary-input noise | Sum, region and computable inner bounds | Maximal and average for capacity; average for recognition | Private coding attains an exact polygon on the low branch | FA: no guaranteed sublinear error in the smallest alphabet bit width; no computable block horizon |
| Deterministic complementary reads | Gain over single-letter HK | Average; zero-error witnesses | Arbitrarily large gains in two uses | Unconditional; no hardness inference from examples alone |
| Deterministic or strictly positive rational two-user | HK optimality and additive tolerances | Average | Any supplied sum gap reduces to region equality versus prescribed sum improvement | FA: the sum and region tests are each $\Pi^0_1$-complete |
| Deterministic three-user projections | Sum and full region | Zero, maximal, average | Sum $\log(m_1m_2)+\Gamma$; common region in (22) | SC: no uniform finite additive error |
| Two-user, two fixed states, projections | Support $(1,2)$ and full region | Zero, maximal, average | Support $2\log m+\Gamma$; ordinary sum computable | SC: weighted support and region hard, **not** ordinary sum |
| Two-user projections, $k$ fixed states | Full region | Worst-state average error at most $\zeta<1$ in the limit | Exact fractional covering formula | Computable for $\zeta\ge1-1/k$; SC excludes fixed Hausdorff accuracy below this threshold |
| Literal two-state projections | Support $(1,\lambda)$ | Zero, maximal, average | One-sided bound for $1\le\lambda\le2$ | A separate answer-width hypothesis gives prescribed gaps for certain fixed $\lambda<2$ |
| Projections with a coarsened clean output | Full region, including ordinary compound sum | Zero, maximal, average | Full box versus a box with one corner cut off | W and P: prescribed gaps; a relative gap requires the extra width bounds and modified masks of Section 7.9 |
| Ordinary two-user rare switch | Sum versus an integer | Average | Equality versus strict excess, with no effective lower margin supplied | MX: exact threshold only |
| Private broadcast and primitive diamond (Appendix A) | Broadcast sum; diamond capacity | Average | Controlled approximation; exact saturation criterion | SC suffices; diamond transfer needs only broadcast numerical hardness |

The main difficulty is that neither encoder need copy anything. In the attaining code one encoder copies tables along a matching of the uses, while the other independently copies selectors along the same matching. To prove a converse we compare two hypothetical readings of one table word. A stability lemma recovers the matching from the selector law **before** using the first encoder's labels to test it. This order, rather than a union bound over possible actions or a bound on the size of a perfect action, gives a loss uniform in blocklength.

Sections 2–4 prove the separation, including a bound on a fixed combination of HK inequalities. Section 5 converts the separation to numerical and decision results; Section 6 treats recognition of inner bounds. Sections 7 and 8 are independent applications of a counting lemma, the latter illustrating the limitation of an exact threshold. Appendix A gives the broadcast and relay comparisons. Appendix B records the scopes of Lean 4 verification and the independent finite checks.

### 1.1 Block laws and effective approximation

For a two-user channel $W$ and blocklength $n$, let $\Xi_i$ be the entire input word of sender $i$ and $Y_i$ its output word. Then
$$
\mathcal C_{\rm av}(W)=
\overline{\bigcup_{n\ge1}\ \bigcup_{P_{\Xi_1}P_{\Xi_2}}
\prod_{i=1}^2[0,I(\Xi_i;Y_i)/n]} .                                      \tag{1}
$$
Here $H(X)=-\sum_xP(x)\log P(x)$, conditional entropy averages the entropies of the conditional laws, and $I(X;Y\mid Z)=H(Y\mid Z)-H(Y\mid X,Z)$. Within each word all correlations are allowed. Indeed, for $M_i$ messages and error at most $p$, the error indicator and the decision give
$(1-p)\log M_i\le 1+I(\Xi_i;Y_i)$ by the entropy chain rule and data processing. Conversely, use the $n$-word as one letter. Independently draw each user's codewords i.i.d. across $k$ such letters. In the ensemble, the transmitted input and output of user $i$ have the product of the indicated joint law, and each wrong codeword is independent of its output. Test the log likelihood ratio of the joint law to the product of its marginals against $k(I(\Xi_i;Y_i)-\delta)$. The true pair passes with probability tending to one by the law of large numbers; the likelihood ratio has mean at most one for a wrong pair, so its crossing probability is at most $2^{-k(I-\delta)}$. A union bound at both receivers and averaging fix one pair of codebooks. Zero rates require no test. For fixed $n$ this works for all sufficiently large $k$; padding fewer than $n$ uses fills intermediate lengths. This proves (1).

For rational tables the rectangles for rational input laws are dense, and their corners are computable reals. One can enumerate lower bounds on any nonnegative rational support, but (1) supplies no stopping rule for an upper bound. Finite-dimensional optimizations here are effective: for distributions at total variation $t\le1/2$ on $d$ points, a coupling disagreeing with probability $t$ gives an entropy change at most
$$
f_d(t)=h_2(t)+t\log d,\qquad h_2(t)=-t\log t-(1-t)\log(1-t).             \tag{2}
$$
Describe a mismatch indicator and, on a mismatch, the symbol, in either direction. Write mutual informations as differences of entropies and use rational simplex grids. Logs of positive rationals admit certified enclosures, for example by range reduction and the power series for $\ln((1+x)/(1-x))$; $0\log0=0$.

On a deterministic channel maximal error of a deterministic code is either zero or one, hence $\mathcal C_{\max}=\mathcal C_0$. We do **not** assume average and zero-error regions agree in general. For each criterion, grouping $t$ uses of the **same** channel as one use multiplies its closed region by $t$. Flatten a grouped code for one inclusion. For the other, pad by fewer than $t$ fixed uses before grouping, repeating a finite zero-error code if necessary. In a compound model the state stays fixed over all subuses. This is not an additivity hypothesis about unrelated channels.

## 2. The finite input and the separation theorem

A test consists of $g\ge1$ generator names, a finite list $\mathcal W$ of words in the names and their inverses, a Boolean predicate of the fixation bits of those words, and a rational $0<\eta\le1$. An action on a nonempty finite set assigns one permutation to each generator. Words are traversed left to right. At vertex $v$ the bit for $w$ is $1$ exactly when $w(v)=v$. Consider these alternatives:

* **Perfect:** some finite action passes at every vertex.
* **Defective:** every finite action fails at a fraction at least $\eta$ of its vertices.

**External input FA.** There is a total effective map from machines to these tests with the perfect alternative on halting and the defective alternative on nonhalting. The loss $\eta$ is part of the output; there is no bound required on the size of a perfect model.

**Precise source interface.** We use [tailored games II, Definitions 2.24 and 2.27, Theorems 1.1 and 2.31, Section 2.5](https://arxiv.org/html/2501.00173v1#S2.Thmtheorem31) and [subgroup tests I, Sections 1.1, 1.3, Definitions 6.5, 6.22, 6.24, 7.1, Theorem 7.3 and the proof of Corollary 7.5](https://arxiv.org/html/2408.00110v1#S7.Thmthm3). Part II supplies an effectively encoded game. Halting gives a perfect $Z$-aligned permutation strategy commuting along edges; otherwise the synchronous quantum value is at most $1/2$. A signed permutation acts on the doubled set of signed points, with sign flip the distinguished involution; a readable observable acts pointwise by identity or sign flip. On the span of differences of opposite signed basis vectors this action is the original signed permutation, so it preserves the strategy value and gives the alignment required in Part I.

Part I gives a perfect **finitely described** subgroup-test strategy in the first case. In the other direction a finite strategy with failure $d$ gives a synchronous quantum strategy of value at least $1-C\ell^4 2^{6\ell}d$, where $\ell\ge1$ is the maximum answer length and $C$ is universal. Thus one may fix a single integer $c_0\ge\max(1,C)$ and use $\eta=1/(2c_0\ell^4 2^{6\ell})$. This is an existence reduction with a fixed constant, not a numerical estimate of $C$. A game without answer bits can instead be classified by evaluating its predicates on the sole answer and mapped to a constant true or false test.

To see the conversion, a finitely described strategy samples the stabilizer of a uniform vertex of a finite permutation action. Each subgroup membership query is a fixation bit. Enumerate the positive-probability challenges by the finite sampler's random tapes, take the union of the queried word lists, and conjoin the predicates at the **same vertex**, reversing the word convention once if necessary. Finite adaptive queries can be expanded into a finite tree. An unused generator ensures $g\ge1$. Every supported challenge passes at every vertex under perfect finite success. At each vertex, failure of the conjunction dominates the average challenge failure. This proves precisely the indicated interface from those imports. Merely knowing that a supremum is one, or that exact finite satisfiability is undecidable, would not suffice.

**Theorem 1 (four choices; unconditional).** From a test alone one can effectively construct a deterministic two-user IC, integers $B_1,B_2$, $B=B_1+B_2$, and a rational $\epsilon>0$ such that:

1. Every independent block input law satisfies $I(\Xi_1;Y_1)+I(\Xi_2;Y_2)\le nB$. In the perfect case a finite zero-error code attains $(B_1,B_2)$.
2. If every action on **exactly $n$ vertices** has failure at least $\eta$, the same sum is strictly below $n(B-\epsilon)$. In fact the minimum of the two auxiliary-variable bounds in (9) is strictly below $n(B-\epsilon)$, and their fixed convex combination (12) is strictly below $n(B-\theta)$ with $\theta>0$ independent of $n$.
3. Consequently, in the defective case $C_\Sigma^0\le C_\Sigma^{\max}\le C_\Sigma^{\rm av}\le B-\epsilon$; in the perfect case all three sums equal $B$.

The fixed-length assertion has a useful consequence. For a prescribed integer $T\ge1$, adjoin a new generator $a$ and require all $a,a^2,\ldots,a^T$ to move the root. Every action of size at most $T$ then fails everywhere. A perfect action lifts to its product with a cycle of length $T+1$, with the old generators acting on the first factor only. The defective alternative is preserved by forgetting the extra generator. Apply the construction **after** this modification. Thus both branches can have the same upper bound $B-\epsilon$ through any prescribed horizon, including for the corresponding block HK bounds. No assertion that their exact finite-block optima agree is needed.

### 2.1 A coupling used in the proof

If $P$ is a law on $l$ coordinates and $Q=\prod_i Q_i$, there is a coupling with expected Hamming distance at most $\sqrt{l(\ln 2)D(P\Vert Q)/2}$, where $D(P\Vert Q)=\sum_xP(x)\log(P(x)/Q(x))$ in bits. It suffices to consider finite divergence. At step $i$ pair the conditional law under $P$ given its past with $Q_i$ by matching their common mass, then pairing the remainders. The second marginal is $Q_i$ given both pasts. The mismatch probability is total variation. For completeness, grouping the positive part of $P-Q$ and its complement and applying the log-sum inequality reduces the divergence lower bound to binary divergence. Its second derivative in the first argument is $1/((\ln 2)x(1-x))\ge4/\ln 2$, and its minimum is zero at the reference parameter. Thus the mismatch probability is at most $\sqrt{(\ln2)D/2}$ at each step. Sum by Cauchy–Schwarz and the divergence chain rule. In particular, an entropy deficit $d$ from a uniform product word costs at most $\sqrt{ld}$ changed symbols on average. The conditional version follows by applying this construction in each fiber and averaging by concavity.

### 2.2 From actions to local labels

Put
$$
s=1+|\mathcal W|+\sum_{v\in\mathcal W}|v|,\qquad
\alpha=\frac{\eta}{32gs}.
$$
Choose $b\ge1$ with $s2^{-b}\le\eta/8$; the least choice is $\lceil\log(8s/\eta)\rceil$. Each use represents a vertex with a $b$-bit challenge $z$ and one positive and one negative port for each generator. A same-generator matching of positive tails to negative heads on $n$ vertices is an action. There are $N=gn$ ports of each sign.

At a vertex supply a registry $\mathcal R$ indexed by all suffixes of the tested words, including the empty word. Each entry contains a challenge and one of $2|\mathcal W|+1$ colors. Also supply proposed fixation bits. The empty entry must have challenge $z$; the bits must pass the predicate. A word declared fixed must have the root challenge in its entry, and one declared moving must have a different color from the root. For a valid vertex, a port label contains its generator and the following entries in a fixed order. The two columns describe the labels to be compared along a proposed edge $i\to j$ of generator $a$.

| Suffix | Positive at $i$ | Negative at $j$ |
|---|---|---|
| $av$ | $\mathcal R_i(av)$ | $\mathcal R_j(v)$ |
| $a^{-1}v$ | $\mathcal R_i(v)$ | $\mathcal R_j(a^{-1}v)$ |

A locally invalid vertex instead has special labels recording generator and sign, never equal to a valid label or a failure label of opposite sign. Enumerate this finite catalogue by $1,\ldots,L$, padding if needed to $L\ge2$.

In a perfect action join each vertex to each distinct nontrivial tested endpoint by an undirected edge. Maximum degree is at most $2|\mathcal W|$ because each word is a permutation. Greedy coloring therefore suffices. Recording the actual endpoints' challenges and colors and the true bits makes all matched labels equal **for every challenge word**.

**Lemma 2 (fixed matching).** Suppose every action of size $n$ has at least $\eta n$ failing roots. Let $Q$ be side information, and let the matching be any fixed bijection given $Q$, not necessarily preserving generators. Write $Z$ for the challenge word and $D$ for the number of unequal matched labels. Even if registries and claims depend arbitrarily on the data, if $H(Z\mid Q)\ge nb-n\epsilon$ and $2s\sqrt\epsilon\le\eta/8$, then
$$
\mathbb E D\ \ge\ \frac{\eta n}{2s}=16\alpha N.                         \tag{3}
$$

**Proof.** In each fiber keep all same-generator edges and complete within each generator by a predetermined rule. Removed edges were all mismatches, so this cannot increase their number. In the resulting action at most $sD$ roots are locally invalid or traverse a mismatched edge in any test. An invalid vertex has a mismatched outgoing edge; for each word step its prefix is a permutation, also for a backwards traversal. For any other root the label equalities along each path identify its proposed entry with the endpoint's empty entry. A fixed endpoint cannot be reported moving. A moved endpoint reported fixed requires a challenge collision.

Couple $Z$ conditionally to uniform independent challenges at mean cost at most $n\sqrt\epsilon$ by Section 2.1. For each fixed word, moved collisions have uniform expectation at most $n2^{-b}$. One changed challenge affects at most two comparisons for that word. The expected sum of moved collisions is at most $sn(2^{-b}+2\sqrt\epsilon)\le\eta n/4$. Since these collisions and the $sD$ exceptional roots cover all actual failures, $\mathbb E D\ge3\eta n/(4s)=24\alpha N$, which implies (3). A matching selected after seeing the challenges would invalidate the uniform comparison. $\square$

For example, require $a$ to fix the root and $a^{-1}$ to move it. Every action fails, so $\eta=1$, $s=5$ and $b=6$ are permitted. After seeing uniform challenges one could cycle each equal-challenge class of size at least two and properly color those cycles. Record the true endpoints but make the contradictory claims: the forward challenge agrees and the backward color differs. Leave singletons fixed and locally invalid. There are at most $64$ such vertices, violating the proposed adaptive analogue of (3) already at $n=1024$.

## 3. The channel and its information bounds

Use the following explicit parameters:
$$
\begin{aligned}
w&=4L,& \tau&=\alpha/(64w),& \rho&=2^{-68}\tau^2,\\
m&=\lceil(w+2)/\rho\rceil,& J&=\left\lceil(2\lceil\log L\rceil+3)/\alpha\right\rceil,
&\epsilon&=\left(\frac{\alpha}{4(m+w)}\right)^2,\\
F&=J(4m+2w),& h&=J(m+w).
\end{aligned}                                                           \tag{4}
$$
In particular $0<\epsilon<1$, $2s\sqrt\epsilon\le\eta/8$, and $m\ge192w$ since $\alpha\le1/32$, $w\ge8$ and $\rho\le2^{-96}$. All ceilings can be computed with integers. Increasing $J$ and recomputing $F,h$ and the rates is also allowed: $J$ will divide a nonnegative cost in (13).

### 3.1 Three pairings of four symbols

Use symbols $0,1,2,3$ and pairings $01:23,\ 02:13,\ 03:12$. A label $\ell$ gives the pairings weights $(w_{\ell,1},w_{\ell,2},w_{\ell,3})=(0,\ell,w-\ell)$. Partition an $F$-bit table into four private pieces of $Jm$ bits and, for each pairing $r$, two pieces of $Jw_{\ell,r}$ bits, one for each pair. A choice $a$ reads its private piece and the three pieces of the pairs containing $a$, in order. Denote this $h$-bit string by $P_\ell(X,a)$.

Two reads at $a,a'$ cover exactly $h+Jd_\ell(a,a')$ distinct positions, where
$$
d_\ell(a,a')=m\,{\bf1}_{a\ne a'}+t_\ell(a,a'),\qquad
t_\ell(a,a')=
\begin{cases}0,&a=a',\\ w-w_{\ell,r},&\{a,a'\}\text{ belongs to pairing }r.\end{cases} \tag{5}
$$
Indeed two different reads share exactly the piece of their common pair. The three off-diagonal $t$ values are $w,w-\ell,\ell$; their sum is $2w$ and their minimum identifies $\ell$. A permutation of the four symbols permutes the three pairings. After **any** such permutation on the second side, the largest componentwise difference of the first triple minus the second is at least $|\ell-\ell'|$. In fact if every difference is at most $d$, the same holds for the sorted triples, by counting entries below each threshold. Their first two differences are $\ell-\ell'$ and $\ell'-\ell$. Also each bit is read by at most two of the four choices.

### 3.2 Inputs, outputs and the perfect code

Sender 1 supplies the challenge, registry and claims, positive tables $X$, negative tables $X'$, and $2g$ free bits $T$. Sender 2 supplies two lists $S,R$ of $g$ choices each and $gh$ free bits $U$. Write $A_S$ for all positive probes and $D_R$ for all negative probes, using their respective labels. In the first XOR below each choice is a two-bit symbol. The channel is
$$
Y_1=(z,X,S,T\oplus R),\qquad Y_2=(S,R,D_R,U\oplus A_S).                 \tag{6}
$$
No matching, random state or cross-use memory occurs in (6). Both lists are ordinary inputs of sender 2. Set
$$
B_1=b+g(F+2),\qquad B_2=g(h+2),\qquad B=b+g(F+h+4).                   \tag{7}
$$

Use a perfect action as a block, with its matching known to the code designers and receivers. Sender 1 varies $Z,X,T$ freely, fills the honest registries and copies each positive table to its matched negative port. Independently sender 2 varies $S,U$ freely and copies the choices using the same matching. Receiver 1 reconstructs $R$ from $S$. Receiver 2 undoes the matching on $D_R$ to obtain $A_S$. Both XORs can now be inverted without error. The message sets have sizes $2^{nB_1},2^{nB_2}$. If only a sequence of actions with failure fraction tending to zero were given, truthful registries still work away from edges incident to failing vertices: sacrifice the $U$ pieces for at most $2g$ such positive tails per failure. This gives the same point in closure but would not by itself prove finite attainment.

### 3.3 The information budget, with and without auxiliaries

From now on letters in (6) denote whole words, with $Z$ replacing $z$. For independent inputs, subtracting $H(S,R)$ from the output entropy at receiver 1 gives $I_1\le H(Z,X)+2N-H(R\mid S)$. At receiver 2, conditioning on its input undoes the pad and leaves entropy $H(D_R,A_S\mid S,R)$; the unconditional output entropy is at most $H(S,R)+H(D_R\mid S,R)+Nh$. Thus
$$
nB-I_1-I_2\ge
[nb+NF-H(Z,X)]+[2N-H(S)]+H(A_S\mid D_R,S,R).                           \tag{8}
$$
Here $I_i=I(\Xi_i;Y_i)$. In fact the difference between the two sides of (8) is exactly
$$
2N-H(T\oplus R\mid Z,X,S)+Nh-H(U\oplus A_S\mid D_R,S,R).
$$
This follows by retaining the two pad entropies in the output chain rules. All the charges are nonnegative. In particular $U$ need not be independent of its own selectors. This proves the universal upper bound.

We prove the fixed-length converse also for arbitrary finite $Q,K_1,K_2$ with law
$P_Q P_{K_1,\Xi_1\mid Q}P_{K_2,\Xi_2\mid Q}$. Define
$$
\begin{aligned}
\mathcal J&=I(\Xi_1,K_2;Y_1\mid Q)+I(\Xi_2;Y_2\mid K_1,K_2,Q),\\
\mathcal K&=I(\Xi_1,K_2;Y_1\mid K_1,Q)+I(\Xi_2,K_1;Y_2\mid K_2,Q).
\end{aligned}                                                           \tag{9}
$$
Both are HK sum bounds; with all auxiliaries constant both equal $I_1+I_2$. The distinction between a bound for each input law and one for a mixture of laws will matter in Section 6.

Put
$$
d_0=nb+NF-H(Z,X\mid Q),\quad d_s=2N-H(S\mid Q),\quad
d_{\rm pub}=nb+NF-H(Z,X\mid K_1,Q).
$$
The two expansions give
$$
\begin{aligned}
\mathcal J&\le nB-d_0-d_s-H(A_S\mid D_R,S,R,K_1,Q),\\
\mathcal K&\le nB-d_{\rm pub}-d_s+Nh-H(D_R,A_S\mid S,R,K_1,Q).
\end{aligned}                                                           \tag{10}
$$
In both, the first receiver subtracts $H(S,R\mid K_2,Q)$, canceled by the second receiver's selector term. For $\mathcal J$ the negative-probe entropy conditioned on $S,R,K_1,Q$ cancels as in (8). For $\mathcal K$ bound the two probe-sized output fields by $2Nh$ but retain the **joint** entropy in the subtraction. Conditional independence across senders justifies deleting $K_2,U$ from the first sender's probe law.

Let $\Lambda$ denote all $2N$ labels, $C=(Q,K_1,\Lambda)$, and for a positive-probability value $c=(q,k,\lambda)$ write
$$
a_c=NF-H(X\mid C=c),\qquad \beta_c(s,r)=H(A_s\mid D_r,C=c).
$$
Use the combined charge
$$
\begin{aligned}
\pi_c(s,r)&=a_c+H(D_r,A_s\mid C=c)-Nh\\
&=N(F-h)-H(X\mid A_s,C=c)+H(D_r\mid A_s,C=c)\ge0 .
\end{aligned}
$$
The read specifies $Nh$ distinct bits of $X$ in this fiber. Conditional on $Q$, the selectors are independent of $K_1,\Lambda$ and of the first input. In particular
$$
\mathbb E a_C=NF-H(X\mid K_1,Q)+I(X;\Lambda\mid K_1,Q)
\le d_{\rm pub}+2N\log L.
$$
Conditioning on labels only lowers the other conditional entropies **on average**. For example $\mathbb E\beta_C(S,R)=H(A_S\mid D_R,S,R,K_1,Q,\Lambda)$. Hence (10) implies
$$
d_0+d_s+\mathbb E\beta_C(S,R)\le nB-\mathcal J,\qquad
d_s+\mathbb E\pi_C(S,R)\le nB-\mathcal K+2N\log L .                     \tag{11}
$$

Set
$$
\theta=\frac{\epsilon}{4(1+2g\lceil\log L\rceil)},\qquad
\Phi=(1-\theta)\mathcal J+\theta\mathcal K.                             \tag{12}
$$
Suppose either $\min(\mathcal J,\mathcal K)\ge n(B-\epsilon)$ or $\Phi\ge n(B-\theta)$. In either case
$nB-\mathcal J\le n\epsilon$ and $nB-\mathcal K\le n$. For the second case use $\mathcal J\le nB$ and $\mathcal K\le nB+2N\log L$ from (11): the first deficit is at most $\theta(n+2N\log L)/(1-\theta)\le n\epsilon$, and the second at most $n$. The use of a fixed weight, rather than a pointwise minimum, will permit a sum of bounds over different modes.

### 3.4 Two readings of the same word

Fix $c$, writing $\ell_i,\ell'_j$ for its positive and negative labels. Read two selector pairs $(s,r),(s',r')$ from the **same** first-sender word. Joint positive entropy is at least the number of distinct bits read minus $a_c$: the remaining bits contribute at most their number. Joint negative entropy is at most $H(D_r\mid C=c)+J\sum_jd_{\ell'_j}(r_j,r'_j)$, since the second read adds only the new positions. The two positive probes conditioned on both negative probes have joint entropy at most $\beta_c(s,r)+\beta_c(s',r')$. Inserting (5) and combining the first negative entropy with the first recovery cost gives
$$
\sum_i d_{\ell_i}(s_i,s'_i)\le
\sum_j d_{\ell'_j}(r_j,r'_j)+
\frac{\pi_c(s,r)+\beta_c(s',r')}{J}.                                     \tag{13}
$$
No independence among bits is used. Replacing the first negative entropy by $Nh$ prematurely would lose the cancellation that pays for the common auxiliary.

Couple $S$ given $Q$ to a uniform product word $V$ of length $N$ as in Section 2.1, then attach $R$ by its law given $S,Q$. The mean distance is at most $\sqrt{Nd_s}$. Freeze the kernel of $(S,R)$ given $V,Q$. For each $c$ we may choose **any** joint law of $V,V'$ with both marginals uniform product. Use independent draws from the frozen kernel given $V,q$ and $V',q$. Each selector marginal is still the correct one for that $c$. Replacing the two positive words by their ideal versions in (13) costs at most $m+w$ per changed symbol. With expectation in this experiment denoted by $\mathbb E_c$,
$$
\mathbb E_c\sum_i d_{\ell_i}(V_i,V'_i)
\le \mathbb E_c\sum_j d_{\ell'_j}(R_j,R'_j)+Ne_c,\qquad
\mathbb E e_C\le3\alpha/2,                                               \tag{14}
$$
where $e_c$ is $2(m+w)\mathbb E[d_H(S,V)\mid Q=q]/N$ plus
$\mathbb E[\pi_c(S,R)+\beta_c(S,R)\mid Q=q]/(JN)$, the latter expectation using the fixed selector law. Indeed (11)–(12) and $n\le N$ bound its mean by
$$
2(m+w)\sqrt\epsilon+(1+\epsilon+2\log L)/J\le\alpha/2+\alpha .
$$
The coupling changes the **test** only; no decoder is given a second observation.

**Why the deficit in (13) is local.** Take one use and one generator, requiring the word $a$ to fix the root. Use $\eta=1,b=5$, three colors, and label each normal entry $(z,r)$ by $1+3z+r$ with $0\le r\le2$. With the two failure tags $L=98$. Let $Z,X,T$ be independent uniform, and independently take $S,U$ uniform and $R=S$. Use constant auxiliaries. Measure pieces in units of $J$ bits. Let $P$ be the first unit of private piece 0 and let $q$ indicate that $P$ is all zero. Give the root and the reported endpoint entries $(Z,0),(Z,q)$ respectively. The check passes; the negative label is $k=1+3Z$ and the positive one $k+q$.

When $q=0$ copy $X$ to $X'$. When $q=1$ remove the last units of pieces $02,13$ and append them to private piece 0 and piece $03$, respectively, moving $P$ from the start of private piece 0 to the end of $12$. This is a permutation of positions with precisely the widths for label $k$. In the flagged fiber all units but $P$ are independent uniform. At selector 0 the negative read contains the entire positive read except the known $P$, with a fresh uniform unit instead; at selector 3 the reads are reorderings. Thus $\beta_c(0,0)=\beta_c(3,3)=0$, $H(D_0\mid C=c)=h$, and $\pi_c(0,0)=a_c=J$. The distance difference in (13) is exactly one. Replacing $a_c$ by its mean $h_2(2^{-J})$ would violate the inequality. This persists arbitrarily near the sum bound: the two pad deficits vanish, and describing $q$ and, only when flagged, the positive read bounds the loss in (8) by $h_2(2^{-J})+2^{-J}h$. This is below $\epsilon$ for sufficiently large $J$ since $h$ grows linearly and $\epsilon$ is unchanged.

## 4. Recovering the matching

First let $V'$ change each symbol of $V$ independently to a uniform different symbol. Every positive distance is at least $m$, whereas the negative one is at most $m{\bf1}_{R_j\ne R'_j}+w$. Average (14) to obtain
$$
\mathbb E_Q\frac1N\sum_j p_j(Q)\le (w+2\alpha)/m\le\rho,\qquad
p_j(q)=\Pr(R_j=R'_j\mid Q=q).                                           \tag{15}
$$

**Lemma 3 (four colors, stochastic kernels).** Let $N\ge1$. Under this different-symbol coupling, let a kernel on $V$ output a single symbol $A$. Draw $A'$ independently conditional on $V,V'$ using the same kernel on $V'$. If $p=\Pr(A=A')$, some coordinate $i$ and permutation $\sigma$ of the four symbols satisfy
$$
\Pr\{A\ne\sigma(V_i)\}\le 2^{32}\sqrt p .                                \tag{16}
$$

**Proof.** Only $p<2^{-64}$ needs proof. For each color $a$ put $F_a={\bf1}_{A=a}$, $f_a=\mathbb E(F_a\mid V)$, $\mu_a=\mathbb E F_a$. Expand $f_a$ in a product orthonormal basis with one constant and three centered functions per coordinate. Degree counts nonconstant coordinates. The different-symbol transition averages over the other three symbols, hence acts as $-1/3$ on centered functions. The degree-$l$ multiplier is $(-1/3)^l$. Independence of the two kernel draws gives $p=\sum_{a,l}(-1/3)^l\|f_a^{=l}\|_2^2$. Eliminate degree one using $\sum_a\mathbb E F_a^2=1$ and conditional variance:
$$
p=\tfrac43\sum_a(\mu_a-1/4)^2+
\tfrac13\sum_a\mathbb E\operatorname{Var}(F_a\mid V)
+\sum_a\sum_{l\ge2}\big(\tfrac13+(-1/3)^l\big)\|f_a^{=l}\|_2^2,
$$
where the last sum ranges over all colors and degrees $l\ge2$. The last coefficients are at least $1/3-1/27>1/4$.

Fix a color, suppress $a$, and write $G=\mu+\sum_i G_i$ with $G_i=\mathbb E(F\mid V_i)-\mu$, $v_i=\mathbb E G_i^2$, $v=\sum_i v_i$. Orthogonality gives
$$
\mathbb E(F-G)^2\le4p,\quad |\mu-1/4|\le\sqrt p,\quad
1/8\le v=\mu(1-\mu)-\mathbb E(F-G)^2\le1 .
$$
The $G_i$ are independent, centered and bounded by one in absolute value. In the sixth moment of their sum, partition the six factors by equality of indices. Singletons vanish. For a partition into $r$ blocks of size at least two the sum of absolute expectations is at most $(\sum_i v_i)^r\le1$. There are at most $6^6$ partitions. Thus $\mathbb E(1+|G|)^6\le2^5(2^6+6^6)<2^{24}$. Since $F^2=F$, both $|G-F|$ and $|G+F-1|$ are at most $1+|G|$, so
$$
\mathbb E(G^2-G)^2\le
\sqrt{\mathbb E(G-F)^2\,\mathbb E(1+|G|)^6}\le2^{13}\sqrt p .
$$
The degree-two part is $2\sum_{i<j}G_iG_j$, of squared norm $4\sum_{i<j}v_iv_j\ge2v(v-\max_i v_i)$. At a maximizing $i$ the squared projection error on that coordinate is therefore at most $4p+2^{15}\sqrt p\le2^{16}\sqrt p$. Thresholding $\mathbb E(F\mid V_i)$ at $1/2$ errs with probability at most twice this, since $\min(t,1-t)\le2t(1-t)$.

The rounded event has probability a multiple of $1/4$ within $(2^{17}+1)\sqrt p<1/4$ of $1/4$; it is a singleton in that coordinate. Two such events on different coordinates intersect with probability $1/16$, greater than the sum of their error bounds $2^{18}\sqrt p$. The true colors are disjoint. Thus all use the same coordinate and the four singletons there are distinct. Adding the four errors gives $2^{19}\sqrt p$ in the small-$p$ case and proves (16). $\square$

### 4.1 The matching precedes the labels

For each $q,j$ apply Lemma 3 to the marginal kernel of $R_j$. Select predictions $\widehat R_j=\sigma_j(V_{i(j)})$, suppressing their dependence on $q$. By (15) and concavity the expected number of errors, averaged also over $Q$, is at most $2^{32}\sqrt\rho\,N\le\tau N$. Each prediction uses only the selector law given $q$ and has the same one-copy error in all subsequent experiments.

Let $I(q)$ be the positive positions unused by these predictions. Change exactly these coordinates by fixed derangements, leaving all others unchanged. Both ideal marginals are uniform; all predictions agree across copies. Thus $\mathbb E d_H(R,R')\le2\tau N$. Equation (14) gives
$$
m\,\mathbb E|I(Q)|\le[2\tau(m+w)+2\alpha]N\le5m\tau N .
$$
Here $m\ge w$ and $2\alpha/m\le\tau$. Retain a representative of each used coordinate and bijectively assign the duplicates to the missing ones. This costs at most one additional error per reassignment. We now have a bijection $j\mapsto i(j)$ with at most $6\tau N$ mean errors. Its inverse is a matching fixed given $Q$, **not** given the registry, $K_1$ or the labels.

### 4.2 The test may now use the labels

For a fixed $c$, and for each paired $i=i(j),j$, choose the pairing maximizing
$$
t_{\ell_i}(a,a')-t_{\ell'_j}(\sigma_j(a),\sigma_j(a')) .
$$
This difference is constant over the two pairs of a pairing, and the maximum is at least ${\bf1}_{\ell_i\ne\ell'_j}$ by (5). Send $V_i$ to its partner in the chosen pairing to obtain $V'_i$. These are fixed derangements in the fiber, so both ideal marginals remain uniform. Every positive distance pays $m$; **no** actual negative distance can pay more than $m$ in its private part. Thus, with $E_j$ the event of an incorrect prediction in either copy,
$$
d_{\ell_i}(V_i,V'_i)-d_{\ell'_j}(R_j,R'_j)
\ge {\bf1}_{\ell_i\ne\ell'_j}-w{\bf1}_{E_j}.
$$
By (14) and the two one-copy error bounds the expected mismatch count for this same bijection is at most
$$
(2\alpha+12w\tau)N=\tfrac{35}{16}\alpha N<3\alpha N.                    \tag{17}
$$
But $d_0\le n\epsilon$ implies $H(Z\mid Q)\ge nb-n\epsilon$, and Lemma 2 gives at least $16\alpha N$. This contradiction proves Theorem 1. The order of choices is essential: freeze the kernel, extract and repair the matching, and only then choose a label-dependent coupling.

### 4.3 A one-letter alternative without stability

There is a shorter obstruction at one use. Adjoin a generator required to move the root, as in Section 2 with horizon one. No realized positive and negative label lists at a single vertex admit a perfect matching. Indeed generator names would force the new generator to match itself, equating the root and endpoint colors despite the required move; invalid labels cannot match either.

Put $K=4^g$, $A_0=2g\lceil\log L\rceil$, $\lambda=1/[16K^2(A_0+1)]$ and increase $J$ if necessary to exceed $4K^2(A_0+2)$. Then
$$
(1-\lambda)\mathcal J+\lambda\mathcal K\le B-\lambda
$$
on **both** branches. To prove this fix a time-sharing value. If the left side were at least $B-\lambda$, (11) would give
$$
d_s+(1-\lambda)\mathbb E\beta_C+\lambda\mathbb E\pi_C
\le\lambda(A_0+1),
$$
where both charges are evaluated at $(S,R)$. Hence $d_s+\mathbb E\beta_C<1/(8K^2)$ and $\mathbb E\pi_C\le A_0+1$. The variation estimate of Section 2.1 gives each $s$ mass greater than $1/(2K)$. Choose $r(s)$ with joint mass at least $1/(2K^2)$ and one fiber $c$ with mean $\pi_c+\beta_c$ at most $A_0+2$. All selected pairs keep their probabilities in this fiber. Nonnegativity bounds the numerator in (13) for any two of them by $4K^2(A_0+2)<J$.

By integrality, the map $s\mapsto r(s)$ never decreases the sum of the probe distances. It is injective and hence bijective. Summing over all ordered pairs gives equality, since the three off-diagonal values have constant sum at every coordinate. Thus every distance is preserved. As $2m>m+w$, words differing in exactly one coordinate map to such words. Each four-point coordinate line through a fixed word maps to a coordinate line: two changes in different coordinates would be nonadjacent. Distinct lines map to distinct lines, and the distance triples on them identify equal labels by (5). This is the impossible matching. Averaging the same linear bound proves the assertion with time sharing.

### 4.4 Linear stability and smaller tables

**Proposition 3.1 (unconditional).** In Lemma 3 the minimum prediction error $r$ satisfies $r\le96p$, and $r\le24p$ if $p<1/128$. Theorem 1 holds for **every integer $m\ge4w$**, recomputing $F,h,\epsilon,B_i,\theta$ and omitting $\rho,\tau$. One may also take $w=\max(8,2L+1)$ instead of $4L$. Neither change follows by substitution into (15).

**Proof of stability.** Write $Y$ for the coordinate unit vector of the output color, $\mu=\mathbb EY$, $u$ for the uniform probability vector, $D_0=\|\mu-u\|^2$ and $V_0=\mathbb E\|Y-\mu\|^2=3/4-D_0$. Let $\Delta$ be the sum of the kernel noise and the masses on levels at least two in the proof of Lemma 3, without their coefficients. That identity gives $D_0\le3p/4$ and $D_0+\Delta\le27p/8$.

Split the coordinates into $I,I^c$ and put $A=\mathbb E(Y\mid V_I)$, $B_*=\mathbb E(Y\mid V_{I^c})$. Write $x=x(I)=\mathbb E\|A-\mu\|^2$ and $y=x(I^c)$. The two probability vectors are independent. The difference $d=V_0-x-y$ consists of the kernel noise and the levels with support meeting both sides. Thus $0\le d\le\Delta$. Expanding the inner product gives
$$
d=\mathbb E\langle Y-A,Y-B_*\rangle,\qquad
x(V_0-x)\le(V_0-y)(V_0-x)\le4d\le4\Delta .                         \tag{17a}
$$
Indeed, when $Y$ has color $a$ the inner product is at least $(1-A_a)(1-B_{*,a})$. For a probability vector $z$, $1-\max z\ge(1-\|z\|^2)/2$. Use independence and $\mathbb E(1-\|A\|^2)=V_0-x$, then $V_0-y=x+d$.

Suppose $p<1/128$. No $x(I)$ lies in $[3/16,9/16]$: there $x(V_0-x)\ge27/256-(9/16)D_0$, while $4\Delta<27/256-4D_0$. Take the first prefix with $x>9/16$, which exists since $x([N])\ge V_0-\Delta$. Its last coordinate alone must have $x>9/16$. Otherwise the preceding prefix and the singleton both have $x<3/16$, and their union has $x\le6/16+\Delta$ because every additional component meets both parts.

On this coordinate the most likely color given the input letter errs with probability
$$
r_0=1-\mathbb E\max A\le1-\mathbb E\|A\|^2=V_0-x\le4\Delta/x\le24p .
$$
If that rule is not a permutation its law $\gamma$ has coordinates in multiples of $1/4$ and $\|\gamma-u\|\ge\sqrt2/4$. But $\|\gamma-\mu\|\le\sqrt2\,r_0$ by coupling unit vectors, which would give $1/4\le24p+\sqrt{3p/8}<1/4$. For $p\ge1/128$, a uniformly random permutation on any one coordinate has mean error $3/4\le96p$, so some fixed one suffices.

**Cancellation of the small pieces.** Give the two pairs of pairing $r$ opposite signs, denoted by $\chi_r$. Then $t_\ell(a,b)=\sum_r w_{\ell,r}{\bf1}_{\chi_r(a)\ne\chi_r(b)}$. The different-symbol experiment separates each positive cut with probability $2/3$. For any negative letter let $u(V)$ be the conditional mean of its cut sign. The product transition operator of Lemma 3 has least eigenvalue $-1/3$, so the correlation of the two output signs is at least $-\|u\|_2^2/3\ge-1/3$. Each negative cut separates with probability at most $2/3$. The positive residual mean is therefore $2w/3$ per port and the negative one at most this, for every label choice.

Write $\bar e=\mathbb E e_C$. Equation (14) now gives $m\bar p\le\bar e$ for the mean in (15). Predict only those $j$ with $p_j(q)<1/128$. Let $p_g,p_b$ be the contributions of the predicted and remaining positions to $\bar p$, each divided by **all** $N$ positions and averaged over $Q$. The mean prediction error count divided by $N$ is $z\le24p_g$, the remaining fraction at most $128p_b$. Derange only the inputs unused by these predictors. As in Section 4.1, the mean fraction $H_*$ of unused inputs satisfies
$$
H_*\le(1+w/m)(2z+128p_b)+\bar e/m .
$$
Keep one representative for each used input and complete the matching arbitrarily given $Q$. In Section 4.2 use the maximizing pairing at representatives. On each reassigned input use $01:23$: its positive distance is $m+w$ for **every** label and dominates every negative distance. Thus each reassigned slot costs at most one possible mismatch, without any prediction. This gives
$$
\mathbb E D/N\le\bar e+2wz+H_*
\le(1+1/m)\bar e+(48w+60)p_g+160p_b
\le\left(13+\frac{61}{4w}\right)\bar e<24\alpha .
$$
Here $w\ge8$, $m\ge4w$ and $\bar e\le3\alpha/2$. This contradicts the **stronger** bound proved in Lemma 2. All the choices preceding the final comparison remain functions of $Q$ alone. For the smaller $w$ the sorted triples still have distinct minima and the same largest entry. $\square$

**Sharp behavior at small collision probability.** In fact $r\le(3/2+o(1))p$ as $p\downarrow0$, uniformly in dimension, and the coefficient is best possible. To prove it let $T_0$ be the one-letter different-symbol operator. For $f=a+g$ with $a=\mathbb Ef$, $\mathbb Eg=0$, $\mathbb Eg^2=v$, we have $T_0f=a-g/3$, $|g|\le2\sqrt v$, and hence
$$
\mathbb E(T_0f)^4
\le a^4+\tfrac23a^2v+\tfrac8{27}|a|v^{3/2}+\tfrac4{81}v^2
\le(a^2+v)^2 .
$$
Thus $T=T_0^{\otimes N}$ contracts $L^2$ to $L^4$. For the induction apply the one-letter bound in the first variable, interchange the norms by $\|h\|_{L^4_yL^2_x}\le\|h\|_{L^2_xL^4_y}$ (the triangle inequality for $|h|^2$ in $L^2_y$), then apply the induction hypothesis in the remaining variables.

Let $f(V)$ now be the conditional probability of error for a best predictor $\sigma(V_i)$. The probability of errors in both copies is $\langle f,Tf\rangle\le\|f\|_{4/3}\|f\|_2\le r^{5/4}$. On an error in the first copy its color equals $\sigma(V'_i)$ with conditional probability $1/3$ given the first trial. Subtract the double errors and repeat in reverse; the two single-error events are disjoint. Hence $p\ge2r/3-2r^{5/4}$. Proposition 3.1 makes $r$ tend uniformly to zero, giving the assertion. For one coordinate, copy it except for changing 0 to 1 with probability $0<\beta\le1/2$. The identity is a conditional mode at every letter, $r=\beta/4$ and $p=\beta/6$.

### 4.5 Encoding many labels by regular graphs

**Proposition 3.2 (unconditional).** There is also a version of Theorem 1 with $q$ choices per port, $q$ a power of two of order $O(\sqrt{\log L})$, and
$$
F=O\big(\alpha^{-1}(\log L)^{7/2}\big),\qquad
\epsilon^{-1}=O\big(\alpha^{-2}(\log L)^4\big).
$$
These are bit widths and inverse gaps, not bounds on the number of channel rows. The code still has integer rates.

**Probe design.** For even $q\ge4$ start with $L$ pairwise nonisomorphic nonnegative integer edge weightings of the complete graph on $q$ letters, all with the same positive weighted degree at every vertex. For the channel take $q$ a power of two and multiply all weights by $q/4$; denote the scaled weights by $u_\ell$ and the scaled degree by $w$. Use one private piece of $Jm$ bits per letter and a piece of $Ju_\ell(e)$ bits per edge, read at both endpoints. Order the incident pieces canonically for each letter. Thus
$$
F=J(qm+qw/2),\qquad h=J(m+w),\qquad
t_\ell(a,b)=w-u_\ell(\{a,b\})\quad(a\ne b),\qquad t_\ell(a,a)=0 .
$$
Use $m=128q^2w$ and the formulas for $J,\epsilon,\theta$ in (4), (12). Replace the two bits per selector and per port of $T$ by $\log q$ bits. Thus $B_1=b+g(F+\log q)$ and $B_2=g(h+\log q)$. Equations (8)–(14) use only these widths, the projection counts and $0\le t_\ell\le w$; the selector deficit becomes $N\log q-H(S\mid Q)$. The perfect code is unchanged.

**Distinguishing two graphs.** Fix any relabeling $\sigma$ of the second graph. Subtract the first **unscaled** weights from the relabeled second weights, obtaining a signed edge function $\delta$ of degree zero. For unequal labels it is nonzero, so some edge $e$ has $\delta(e)\ge1$. The mean of $\sum_{f\in M}\delta(f)$ over perfect matchings $M$ containing $e$ is
$$
\delta(e)+\frac1{q-3}\sum_{f\cap e=\varnothing}\delta(f)
=\frac{q-2}{q-3}\delta(e)>1 .
$$
The total edge sum and both endpoint sums are zero, and a disjoint edge occurs with probability $1/(q-3)$. By integrality some matching has sum at least two. Send each letter to its partner. The mean **first minus second** residual distance under a uniform letter is then at least $(2/q)(q/4)\cdot2=1$. For equal labels the mean can be made nonnegative by averaging over all matchings. Unlike (5), the guarantee is on the mean over letters, which is enough in (14).

**Recovery.** The one-letter eigenvalue on centered functions is $-1/(q-1)$. For one output letter, the spectral identity of Lemma 3 now has coefficients $q/(q-1)$ on $D_0$, $1/(q-1)$ on kernel noise and $1/(q-1)+(-1/(q-1))^l$ on levels $l\ge2$. All are at least $1/q$, so $D_0\le p$ and $D_0+\Delta\le qp$, with $V_0=1-1/q-D_0$. Equation (17a) is dimension free. If $p<1/(64q^2)$, then $\Delta+D_0<1/256$. No split has $1/8\le x\le1/2$, since there $x(V_0-x)\ge(1/8)(1/4-1/256)>4\Delta$. The first prefix above $1/2$ again produces a singleton above $1/2$, since $2/8+\Delta<1/2$. Its modal rule errs with probability at most $8qp$, and is a permutation: otherwise $1/q\le8qp+\sqrt{p/2}$, impossible. Using the trivial bound in the remaining case gives error at most $64q^2p$ globally.

To cancel the residuals, write $t_\ell(a,b)$ as the sum over edges $e$ of $u_\ell(e)/2$ times the indicator that exactly one of $a,b$ belongs to $e$. For an output letter falling in $e$ with probability $\mu_e$, its separation probability in the different-symbol experiment is at most
$2q\mu_e(1-\mu_e)/(q-1)$. Indeed the centered conditional probability has squared norm at most $\mu_e(1-\mu_e)$ and the least transition eigenvalue is $-1/(q-1)$. The weighted mean of the $\mu_e$ with weights $u_\ell(e)$ is $2/q$ by regularity. Concavity therefore bounds the expected residual by its value for a positive letter, where $\mu_e=2/q$ and equality holds on each edge. This proves $m\bar p\le\bar e$.

Predict all slots with mean error fraction $z\le64q^2\bar e/m$. The missing fraction is at most $2(1+w/m)z+\bar e/m$, so after repair the mean error fraction is at most $5z+\bar e/m$. Use the graph comparisons above, independently choosing a matching of letters at each matched pair of ports in the label fiber. The ideal letters are uniform, and every positive private piece pays $m$. Thus
$$
\mathbb E D/N\le\bar e+2w(5z+\bar e/m)
\le \big[1+2w(320q^2+1)/m\big]\bar e<16\alpha .
$$
This contradicts (3), including for the HK bounds.

**Catalogue size.** Let $q=4d$ be the least power of two at least four with $d^2\ge\lceil\log L\rceil+q\log q$. Such $q$ is $O(\sqrt{\log L})$ since $q\log q=o(q^2)$. On two shores of $2d$ vertices each, partition each shore into $d$ pairs. Between each left and right pair independently choose either of the two perfect matchings. This gives $2^{d^2}$ labeled $d$-regular graphs, hence at least $2^{d^2}/q!\ge L$ isomorphism classes. Exhaustive search suffices to print representatives. Now $w=d^2$, $m=8q^4$ and $J=O(\alpha^{-1}\log L)$, proving the claimed bounds. $\square$

For comparison, on six letters alone the graph lemma permits unscaled degree $O(L^{1/9})$. The unsigned edge-to-vertex incidence matrix has rank six: a dependence would assign numbers summing to zero on every edge and hence vanishing on every triangle. Choose nine independent integer null vectors by clearing denominators. Add their linear combinations with coefficients $0,\ldots,t-1$ to a constant edge weight $ct$, where $c$ exceeds the largest sum of absolute entries in any edge row of this basis. This gives $t^9$ distinct nonnegative weightings of one degree $5ct$, and at least $t^9/6!$ classes. This is a combinatorial observation; the binary selector construction in Proposition 3.2 uses powers of two.

## 5. Numerical and exact consequences

**Theorem 4 (under FA).** No algorithm returns the sum capacity of every finite deterministic two-user IC to any fixed finite additive error in bits per use, for any of the three criteria. This remains true for maximal and average error on strictly positive rational tables, even with conditionally independent outputs. The corresponding closed regions admit no uniform fixed-error Hausdorff approximation in either the sup or the Euclidean norm by effectively support-evaluable compact sets.

### 5.1 Deterministic tables

Let $E$ be an integer majorant of the alleged error. Choose $t$ with $t\epsilon>2E$ and apply the algorithm to the $t$-fold grouping of (6). Its answer lies strictly above $t(B-\epsilon/2)$ in the perfect case and strictly below it in the defective case. This contradicts FA. Any prescribed absolute separation can likewise be printed, without knowing the size of a perfect action.

This gives separate exact decisions. Strict sum excess over a supplied rational threshold is $\Sigma^0_1$-complete (recursively enumerable complete under computable many-one reductions), and the non-strict upper test is $\Pi^0_1$-complete. For average error enumerate (1); for zero error enumerate finite product codes, and recall the deterministic maximal-error identity. Use threshold $B-\epsilon/2$ for hardness. The same map proves undecidability of equality to the integer $B$, of membership of $(B_1,B_2)$ in each closed region, and of finite zero-error feasibility at this pair. Finite feasibility at integer rates is itself $\Sigma^0_1$-complete by direct enumeration; the reduction uses actual finite attainment, not just closure. We do not deduce semidecidability of general closed membership.

For compact nonempty regions $K,K'$ write $h_K(v)=\max_{x\in K}v\cdot x$. Let $d_{H,p}$ be the Hausdorff distance, the larger of the two directed maximum distances from a point of one set to the other set in the $\ell_p$ norm. If $p=2$ or $\infty$ and $1/p+1/p^*=1$, then
$$
|h_K(v)-h_{K'}(v)|\le\|v\|_{p^*}\,d_{H,p}(K,K').                         \tag{18}
$$
Approximate a maximizer by a nearest point of the other set, apply the dual norm inequality and reverse roles. Thus for $v=(1,1)$ the constants for the sup and Euclidean metrics are $2,\sqrt2$. The printed pair is itself at distance at least $\epsilon/2$ or $\epsilon/\sqrt2$ in the defective case, respectively. Grouping gives undecidability even of membership versus any prescribed positive distance. A finite rational net or polytope in particular allows support evaluation.

If the source only supplied a strictly positive infimum of failure in the nonhalting case, without its value, one could still try $\eta=2^{-j}$ for successive $j$ in parallel with simulating the machine. A low answer to a sufficiently amplified trial certifies nonhalting, since on halting every trial is high. On nonhalting some trial must be low. This weaker argument is a decision procedure given the hypothetical solver, not a single-instance gap map. The latter uses FA as stated.

### 5.2 Removing all zero transition probabilities

Independently for each receiver and use, replace its deterministic output with a uniform output symbol with probability $\nu>0$. This is a degradation and has a strictly positive rational, conditionally product table for rational $\nu$. In particular the defective upper bound persists. For average error, the information lost in (1) is at most $H(Y_i\mid Y_i^+)\le n f_{|\mathcal Y_i|}(\nu)$ by describing replacement flags and the old symbols. This estimate is uniform in the unknown witness length.

For maximal error use the special structure of the perfect code. Choose $j\ge1$ such that, for $x=2^{-j}$,
$$
x[B+2(j+2)]\le\epsilon/4,\qquad \nu=x/[4(g+1)] .
$$
Repeat the action to give arbitrarily long blocks of length $n$. Regard each user's free data at one vertex as one letter of size $2^{B_i}$. A corrupted first output affects its own tentative letter and at most $g$ others through the copied selectors. A corrupted second output can likewise affect at most $g$ other letters through the permuted negative probes. This bound does not require that the receiver know the corruption pattern.

For each user greedily pack words of minimum distance $\lfloor nx\rfloor+1$. Deleting a ball after each choice removes at most $2^{n[h_2(x)+xB_i]}$ words: bound the choices of changed positions by the binary ball bound, obtained by summing their Bernoulli-$x$ probabilities, and then choose replacement letters. Each resulting code corrects at most $\lfloor nx/2\rfloor$ tentative errors. With probability tending to one each receiver has at most $2\nu n$ replacements, which suffices simultaneously and uniformly over all messages. The independent outer codebooks are legitimate restrictions of the perfect product code. The sum loss is at most $2h_2(x)+xB\le\epsilon/4$, using $-(1-x)\log(1-x)\le2x$.

Thus on these positive tables the sums are at least $B-\epsilon/4$ versus at most $B-\epsilon$. Group with $3t\epsilon>8E$ and compare to $t(B-5\epsilon/8)$. Positivity and conditional independence persist. Apply (18) for the region conclusion. This proves Theorem 4. In sharp contrast, every finite output word of a full-support channel is possible for every input word, so its zero-error region is just the origin.

### 5.3 Alphabet quantifiers

A computable generator of correct fixed-tolerance solvers indexed by the four alphabet sizes would give a uniform solver by evaluation. Even a recursively enumerable supply of correct (shape, program) pairs cofinal in the componentwise order would suffice. Wait for a dominating shape and duplicate inputs by surjections. For deterministic tables leave extra output symbols unused. For positive tables partition each enlarged output alphabet into nonempty fibers and split each old symbol uniformly within its fiber, independently at the two receivers. Projection recovers the old output and refinement adds no information. Thus (1) is preserved exactly. For maximal error one can simulate refinement locally and replace each randomized decision by its most probable decision: if that decision is wrong, the randomized error at that observation is at least $1/2$. This costs at most a factor two in error. Input duplication has a section, so there is no rate loss either way. The same argument applies to region solvers. A computable truncation bound for (1) at fixed additive accuracy would also give a solver, by finite-dimensional optimization.

None of this rules out a **nonuniform** program for one shape at one fixed positive tolerance. For deterministic tables this follows from finiteness alone. For general fixed shapes let $t\le1/2$ bound the rowwise total variation of each receiver marginal of two channels. Couple their outputs coordinatewise given the inputs. In either direction the change in each information in (1) is at most $n f_{|\mathcal Y_i|}(t)$, by the chain rule and describing one word from the other. Hence
$$
d_{H,\infty}(\mathcal C_{\rm av}(W),\mathcal C_{\rm av}(\widetilde W))
\le\max_i f_{|\mathcal Y_i|}(t),\qquad
|C_\Sigma^{\rm av}(W)-C_\Sigma^{\rm av}(\widetilde W)|
\le2h_2(t)+t\log(|\mathcal Y_1||\mathcal Y_2|).
$$
Use a finite rational table net with these moduli below half the tolerance. Hardwire rational approximations at its centers and select a nearest center by exact comparison. For zero error on that shape, only the finitely many support patterns matter: the same words can occur for each input pair at every blocklength. Again finite lookup works **at fixed tolerance**. Neither argument computes the values to hardwire, nor a program for arbitrary precision on that shape.

In particular a computable sequence on one fixed shape promising $C_\Sigma\ge b_j$ versus $C_\Sigma\le b_j-\delta_j$ for supplied rational $b_j,\delta_j>0$ cannot encode an undecidable set with $\liminf_j\delta_j>0$, for average or zero error. Otherwise hardwire a positive rational lower bound on the gaps after a finite prefix, use the fixed-tolerance program, and hardwire the finitely many exceptions. This conclusion is about a **uniform margin**, not about equality to a threshold.

### 5.4 Enumerating maximal-error rates

**Lemma 4.1 (unconditional).** For rational finite ICs the maximal-error region, like the average-error and zero-error regions, has a uniformly enumerable dense set of computable achievable points. In particular strict sum excess over a rational threshold is semidecidable for each criterion.

**Proof.** Enumerate finite codes and calculate their maximal joint error $p$ exactly. For each rational $2p<x<1/2$, a length-$n$ code of sizes $M_i$ certifies the downward rectangle with ceilings
$$
\frac{[(1-x)\log M_i-h_2(x)]^+}{n},\qquad [z]^+=\max(z,0).
$$
Use the code as an inner block $N$ times. Give each user a separate outer code on its $M_i$ symbols of minimum distance $\lfloor Nx\rfloor+1$, obtained by the greedy packing of Section 5.2. A singleton suffices at zero rate. Conditional on any outer tuple, the inner error indicators are independent and have means at most $p$. Their sum exceeds $Nx/2$ with probability tending uniformly to zero, by the variance bound. Otherwise both outer decoders correct. The rectangles and rational fractions of their ceilings are therefore achievable. Along any reliable sequence take $x\downarrow0$ with $2p<x$; the lost rates tend to zero since the inner rates are bounded by the decision inequality. This proves density. For average error use (1); for zero error enumerate finite codes of error zero. $\square$

Under FA this proves $\Sigma^0_1$-completeness of strict sum excess also for maximal and average error on strictly positive rational tables, using the rational midpoint of Section 5.2. It does not assert that HK is an inner bound for maximal error.

## 6. Recognizing single-letter optimality

Let $\mathcal H$ denote the single-letter Han–Kobayashi (HK) region, including time sharing, and $H_1=h_{\mathcal H}(1,1)$. This is not the $n=1$ restriction of (1).

**Theorem 5 (recognition).** On rational two-user ICs, for every fixed rational $a\ge0$, each test
$$
C_\Sigma^{\rm av}-H_1\le a,\qquad
d_{H,p}(\mathcal C_{\rm av},\mathcal H)\le a\quad(p=2,\infty)
$$
is in $\Pi^0_1$. Under FA each is $\Pi^0_1$-complete, separately on deterministic tables and on strictly positive rational tables with conditionally independent outputs. At $a=0$ these are equality of sums and equality of regions, respectively. The reduction gives equality of regions on nonhalting and a sum excess greater than $2a$ on halting.

### 6.1 The finite inner region

We use the superposition form of the [compact HK characterization](https://ieeexplore.ieee.org/document/4544957). With the product law of (9) for a single letter, for $i\ne j$ put
$$
\begin{array}{ll}
a_i=I(\Xi_i;Y_i\mid K_i,K_j,Q), & d_i=I(\Xi_i;Y_i\mid K_j,Q),\\
e_i=I(\Xi_i,K_j;Y_i\mid K_i,Q), & g_i=I(\Xi_i,K_j;Y_i\mid Q).
\end{array}
$$
Take the union over the laws and nonnegative private and public rates $u_i,v_i$ with
$$
R_i=u_i+v_i,\qquad
u_i\le a_i,\quad R_i\le d_i,\quad u_i+v_j\le e_i,\quad R_i+v_j\le g_i .   \tag{19}
$$
These give both $R_1+R_2\le g_1+a_2=\mathcal J$ and $R_1+R_2\le e_1+e_2=\mathcal K$. All information quantities are averaged over $Q$ **before** imposing the inequalities.

For achievability draw a time-sharing sequence i.i.d. from $P_Q$, independent public codewords given it, and conditionally independent satellites for each public word. Each decoder seeks a unique own pair jointly typical with some other public word. With the other public word correct, the wrong-private-only and wrong-own-public cases have packing exponents $a_i,d_i$. With the other public word wrong they have exponents $e_i,g_i$. Indeed the wrong words have their generation law independently of the output conditional on the retained cloud centers and $Q$; the likelihood-ratio test of Section 1.1 gives each exponent. Use all four tests simultaneously, with an arbitrarily small slack. The true tuple passes by the law of large numbers; the four numbers of competitors are bounded by the exponentials of the four left sides in (19) times blocklength. A union bound and averaging fix the code and time-sharing sequence in advance. A zero-rate index has no wrong competitors, and closure gives the weak inequalities. In particular private coding and time sharing are included.

One can also recover the usual seven inequalities directly. For fixed totals, the admissible public coordinates must satisfy
$$
\max(0,R_i-a_i)\le v_i\le\min(R_i,g_j-R_j),\qquad
v_i-v_j\ge R_i-e_i .
$$
For intervals $[l_i,u_i']$ the last two difference inequalities are feasible exactly when the intervals are nonempty, the two lower differences sum to at most zero, and $l_j+R_i-e_i\le u_i'$ for both $i$. This follows by intersecting the possible interval for $v_1-v_2$ with its required interval. Expanding and retaining the individual bounds gives $R_i\le d_i$, $R_1+R_2\le\min(g_1+a_2,g_2+a_1,e_1+e_2)$, $2R_i+R_j\le g_i+a_i+e_j$, and the two extra restrictions $R_i\le a_i+e_j$. The latter do not change the union: if $R_i>a_i+e_j$, then $R_i+R_j<g_i$ and $R_j<g_j-e_j=I(K_j;Y_j\mid Q)$. Make $K_i$ constant, preserve its input marginal and take $v_i=0,v_j=R_j$. Receiver $i$ has $R_i\le d_i$ and $R_i+R_j<g_i$; receiver $j$ can send $R_j<I(\Xi_j;Y_j\mid Q)$. These meet (19) with the new law.

**Equivalence to independent private layers.** First impose the additional unique-public-decoding bounds $v_j\le c_i=I(K_j;Y_i\mid\Xi_i,Q)$. If one fails, make $K_j$ constant, preserve the input marginal given $Q$ and turn $v_j$ private. At receiver $i$ the new private and total bounds are $e_i-c_i,g_i-c_i$, sufficient by (19). At receiver $j$ the new private and mixed bounds are the old $d_j,g_j$; $c_j$ is unchanged. Repeat if necessary. Thus the union does not shrink.

Realize $\Xi_i$ as a function of $K_i,Q$ and an independent private layer $U_i$ by sampling, given $Q$, a table with one entry of the prescribed law for each $K_i$. The two tables and the public layers are independent given $Q$. At fixed totals minimize $v_1+v_2$ among feasible splits including the $c_i$ bounds. Then $v_i=\max(0,R_i-a_i,R_i+v_j-e_i)$, since decreasing $v_i$ relaxes the other receiver's constraints. Of the seven subset bounds for decoding $U_i,K_i,K_j$, five are precisely (19) and $v_j\le c_i$. The other two hold because
$$
\begin{aligned}
I(K_i;Y_i\mid U_i,K_j,Q)&\ge\max(d_i-a_i,g_i-e_i),\\
I(K_i,K_j;Y_i\mid U_i,Q)&\ge\max(g_i-a_i,g_i-e_i+c_i).
\end{aligned}
$$
For the first use conditional independence to add conditioning on $U_i$ or $(U_i,K_j)$ to the respective public informations. For the second, adding $U_i$ to the conditioning gives the first bound; expanding first in $K_i$ and using $I(K_j;Y_i\mid U_i,K_i,Q)=c_i$ gives the second. The displayed bounds dominate $v_i$ and $v_i+v_j$ in all three cases of the maximum, by $R_i\le d_i$, $R_i+v_j\le g_i$ and $v_j\le c_i$. Conversely the independent-layer subset constraints imply (19) by data processing. Thus the subsequent comparisons are to the full single-letter HK union.

For fixed $q$ reduce each $K_i$ in turn, preserving its input marginal and the eight information quantities. Upon expanding into entropies, terms not conditioned on $K_i$ depend only on that marginal, and the other terms are averages over $K_i$. One averaged scalar per information quantity suffices. Convex hull reduction in dimension $|\mathcal X_i|-1+8$ gives $|K_i|\le|\mathcal X_i|+8$; preserving the eight averages then gives $|Q|\le9$. Here $\mathcal X_i$ denotes the input alphabet. The convex hull bound follows by eliminating a point by affine dependence whenever there are more than dimension plus one.

The law space is now effectively compact. If all right sides of (19) change by at most $\xi$, reduce each split rate by $\xi$, floored at zero. Every affected positive subset sum drops by at least its minimum with $\xi$. Thus rational grids, (2) and rational polytope approximation give a Hausdorff algorithm for $\mathcal H$. Enumerating computable corners and their rational contractions from (1) detects strict sum excess or a point at strictly positive distance from $\mathcal H$. Since $\mathcal H\subseteq\mathcal C_{\rm av}$, the same searches with threshold $a$ prove the stated upper classifications. Equality of a single support alone would not imply equality of regions.

### 6.2 Complementary reads: an unconditional two-use gain

**Proposition 5.1.** A deterministic channel with input alphabet sizes $2^{15},2^7$ and output sizes $2^{10},2^{10}$ has
$$
C_\Sigma^0=C_\Sigma^{\max}=C_\Sigma^{\rm av}=13,\qquad
H_1\le13-7/20480.
$$
More generally, for each integer $s_0\ge1$ there is an effective deterministic example with $C_\Sigma^0=C_\Sigma^{\rm av}\ge H_1+s_0$. In both cases two uses attain the sum with zero error.

**Construction.** Let $S,R,T$ be $2k$-bit strings, $U$ an $h$-bit string, $0<c<h$, and
$$
f=\max\{2^k h,\ c+2^{2k}(h-c)\}.
$$
A type-0 read of an $f$-bit table takes one of $2^k$ disjoint $h$-bit pieces indexed by the first $k$ selector bits. A type-1 read takes a common $c$-bit piece and one of $2^{2k}$ disjoint $(h-c)$-bit pieces outside it, indexed by the full selector. Unused bits are ignored. The two layouts need not agree. Sender 1 inputs a bit $L$, two $f$-bit tables $X,X'$ and $T$. Sender 2 inputs $S,R,U$. With positive read $A_S$ of type $L$ from $X$ and negative read $D_R$ of type $1-L$ from $X'$, output
$$
(X,S,T\oplus R),\qquad (S,R,D_R,U\oplus A_S).
$$
The budget (8), without a challenge and with selector width $2k$, gives sum at most $B_s=f+h+4k$. Set $L=0,1$ on successive uses. Each sender separately swaps its two positive fields into the two negative slots: in slot $i$ take $(X')^{(i)}=X^{(3-i)}$ and $R^{(i)}=S^{(3-i)}$. All $X,T,S,U$ bits vary freely. Receiver 1 reconstructs the pad $R$ and receiver 2 obtains the positive reads in reverse order. This attains $B_s$.

**One-letter converse.** Fix a time-sharing value and put $\delta=2k-H(S)$. Write $H^{[l]}$ for entropy given $L=l$ and define
$$
\begin{aligned}
b_l(s,r)&=H^{[l]}(A_s\mid D_r,K_1),\\
p_l(s,r)&=f-H^{[l]}(X\mid K_1)+H^{[l]}(D_r,A_s\mid K_1)-h .
\end{aligned}
$$
These are the nonnegative charges of Section 3.3 averaged over $K_1$ within the label. There is only one label bit to disclose, at cost at most $H(L)$. Keeping $\delta$ in both inequalities of (11) gives, for $0<\mu\le1/2$,
$$
B_s-(1-\mu)\mathcal J-\mu\mathcal K
\ge \delta+\mu\big[\mathbb E(p_L(S,R)+b_L(S,R))-H(L)\big].
$$
Indeed the coefficient of $\mathbb E b_L$ before weakening is $1-\mu$. Measuring new positions in bits, let $d_0(s,t)$ equal $h$ for different prefixes and zero otherwise, and $d_1(s,t)$ equal $h-c$ for different strings and zero otherwise. As in (13), for any pairs,
$$
d_l(s,t)-d_{1-l}(r,u)\le p_l(s,r)+b_l(t,u).
$$
This comparison uses only that each read is a projection of fixed length, not the four-symbol geometry.

For the small example take $k=1,h=3,c=2,f=6$. For each $l$ of positive mass choose $r(s)$ minimizing $p_l(s,r)+b_l(s,r)$ separately for each $s$. For $l=0$ pair each $s$ with the selector obtained by flipping its prefix bit. Summing the comparisons gives at least $4(3-1)=8$ for the sum of the four minima. For $l=1$ group the four selectors by the prefix of $r(s)$. Within each group of size at least two cyclically permute the selectors. At least three selectors participate, each contributing a distance difference of one. Nonnegativity gives a sum of minima at least three. Thus for $x=\Pr(L=0)$, sender independence and Section 2.1 give
$$
\mathbb E(p_L+b_L)\ge(3+5x)\min_s P_S(s)
\ge(3+5x)(1/4-\sqrt\delta).
$$
Binary divergence to $(1/3,2/3)$ gives $h_2(x)\le x+\log(3/2)<x+3/5$. The weighted deficit is at least
$$
\delta+\mu(3/20-8\sqrt\delta)\ge3\mu/20-16\mu^2=7/20480
\qquad(\mu=1/256).
$$
The weight does not vary with the time-sharing value.

For arbitrary gain take $k=8s_0,h=256s_0,c=h/2,\mu=1/2$. If the weighted sum were at least $B_s-s_0$, the deficit inequality and $H(L)\le1$ would imply both $\delta\le3s_0$ and $\mathbb E(p_L+b_L)\le3s_0$. Fix a label with conditional mean at most $3s_0$. Under the unchanged selector law, pairs with $p_l+b_l\le h/8$ have probability at least $7/8$, by the mean bound. For two such pairs the distance difference is at most $h/4$, hence nonpositive since it is a multiple of $h/2$. For $l=0$ all their positive selectors share a prefix. For $l=1$ distinct positive selectors must have negative selectors of distinct prefixes. In either case the good pairs project onto at most $2^k$ positive selectors. Describing the good-pair indicator first gives $H(S)\le1+k+k/8$ and $\delta\ge7k/8-1>3s_0$, a contradiction. The same linear bound survives averaging. Finally the two output log sizes are $B_s-h$ and $B_s-(f-h)$, both at most $B_s-s_0$ for this family. $\square$

### 6.3 From a supplied capacity gap to an HK gap

**Theorem 5.2 (unconditional transformation).** Given any rational two-user IC $W$, rationals $0\le b_-<b_+$ and $a\ge0$, one can compute a strictly positive rational IC $\widehat W$ with conditionally independent outputs such that
$$
\begin{aligned}
C_\Sigma^{\rm av}(W)\le b_- &\quad\Longrightarrow\quad
 \mathcal C_{\rm av}(\widehat W)=\mathcal H(\widehat W),\\
C_\Sigma^{\rm av}(W)\ge b_+ &\quad\Longrightarrow\quad
 C_\Sigma^{\rm av}(\widehat W)-H_1(\widehat W)>2a .
\end{aligned}
$$
For deterministic $W$ there is also a deterministic choice of $\widehat W$. No conclusion is required inside the promise interval. The procedure does not query a capacity oracle.

The difficulty is that grouping letters may improve HK. A bound on the minimum of several expressions for each law separately need not bound their minimum **after averaging**. We first extract one common linear inequality.

**Fixed-law sum.** For a law without time sharing put
$$
z=(g_1+a_2,\ a_1+g_2,\ e_1+e_2,\ d_1+d_2).
$$
For an averaged information tuple the largest sum in (19) is precisely the minimum of the four averaged entries of $z$. To prove this, write the four bounds at receiver $i$ as $u_i+\sum_{j\in S}v_j\le f_i(S)$, with values $a_i,d_i,e_i,g_i$ at $\varnothing,\{i\},\{j\},\{1,2\}$ respectively ($j\ne i$). They are increasing under inclusion by the chain rule and the input factorization, and
$$
d_i+e_i-g_i-a_i=I(K_i;K_j\mid Y_i,Q)\ge0.
$$
In the finite linear programming dual, place nonnegative weights on the eight inequalities so each of the four split variables is covered to weight at least one, minimizing total weighted cost. Each entry of the averaged $z$ is a feasible cost. Conversely, remove excess public coverage by deleting an index from appropriate fractions of subsets, preserving private coverage. At each receiver move equal weight from the two singletons to the empty and full sets until at most one singleton has weight. Neither operation increases cost. Now the nonempty mass is the larger of the two public coverages at that receiver, at most one. Discard excess empty mass so both receivers have total weight one.

These two laws on subsets have nested supports and complementary marginal coverages. If the first covers $j$ to weight $x_j$, realize its subset as $\{j:x_j\ge t\}$ for uniform $t\in[0,1]$, and the second as the complement. These give the prescribed laws since a nested law on two indices is determined by its marginals. Thus the final cost is a convex combination of the four entries.

For completeness, duality here follows by writing the split constraints as $Ms\le b$, $s\ge0$. For any $t$ above the optimum, $(b,t)$ lies outside the cone of $(Ms+y,{\bf1}^{\mathsf T}s-r)$ with $s,y,r\ge0$. This finitely generated cone is closed: eliminating dependent generators from each nonnegative combination expresses it as a finite union of cones on linearly independent subfamilies. The vector from $(b,t)$ to its nearest point of the cone has nonnegative inner product on the cone and negative inner product at $(b,t)$, by minimizing along line segments and rays. Its first coordinates are nonnegative; since $b\ge0$, its last coordinate is negative. Normalize the latter to $-1$. The first coordinates now give a dual cover of cost below $t$. Letting $t$ decrease to the optimum proves the formula.

**Linear certificate.** Let $\mathcal Z$ be the compact convex hull of the one-law tuples. Time sharing gives $H_1=\max_{z\in\mathcal Z}\min_j z_j$. If $H_1\le D-5$, the hull is disjoint from $[D-4,\infty)^4$. The vector from the hull to the orthant at a closest pair strictly separates them, again by minimizing along segments. It is nonnegative since the orthant is unbounded upwards. Normalize its entries to sum to one. By compactness a perturbation to positive rational weights $\omega$ of sum one gives
$$
\max_{z\in\mathcal Z}\Psi(z)<D-3,\qquad \Psi(z)=\omega\cdot z .
$$
One can find such weights by dovetailing strict upper-bound tests over rational vectors using the grids of Section 6.1. Linear maximization needs only one-law tuples.

**Preparing an active channel.** We will use an integer $D\ge32$, an integer $G>2a+1$, and a channel $A$ whose outputs each embed in $D$ bits. We require a fixed nonnegative rational combination $\Psi$ as above with $\omega_3>0$ bounding every one-letter law of $A$ by $D-2$. On the low branch require $C_\Sigma^{\rm av}(A)\le D-2$, and on the high branch $C_\Sigma^{\rm av}(A)\ge D+G$. Here and below the low capacity bound applies to the block informations at **every** length by (1).

Replace the two outputs of $W$ by the product of their marginals conditional on the inputs, harmless by (1) and (19). Set
$$
G=\lceil2a\rceil+4,\qquad
t=\left\lceil\frac{G+10}{b_+-b_-}\right\rceil,\qquad
r=t\max_i\lceil\log|\mathcal Y_i|\rceil+G+10.
$$
Group $t$ uses and append $r$ noiseless private bits per sender to its own output. Call the result $A$ and put $D=\lfloor tb_+\rfloor+2r-G$. The output sizes fit and $D\ge32$. The sum capacity is $tC_\Sigma^{\rm av}(W)+2r$: use (1), bounding the added fields by their widths after the old outputs, and attaining those increments with independent uniform bits. Thus on the low branch $C_\Sigma^{\rm av}(A)\le D-9$, and on the high branch it is at least $D+G$.

Compute a rational estimate of $H_1(A)$ within one bit. If the estimate is at most $D-6$, then $H_1(A)\le D-5$. Otherwise the low branch is impossible. In this latter case **replace** $A$ by the example of Proposition 5.1 with $s_0=G+9$ and reset $D=B_s-G$. This channel fits, has capacity $D+G$ and has $H_1(A)\le D-9$. In either case the linear certificate can now be found. This finite test, rather than an assumption about tensorization of HK, justifies grouping.

**Alternative for FA with finite high-branch attainment.** Theorem 1 gives a second way to prepare $A$, without optimizing HK. For an FA test compute (4), (7), (12) and
$$
t=\left\lceil(G+2)/\theta\right\rceil+32 .
$$
It is decidable by finite enumeration whether **some** action on exactly $t$ vertices fails on less than fraction $\eta$. A positive answer certifies halting. There must exist a halting machine with a negative answer to this finite check at its own computed length: otherwise the check decides halting. Find one by dovetailing all halting simulations and making the finite check on their outputs. This search terminates for each $G$. When the original check is positive substitute this found halting instance, recomputing all parameters; otherwise keep the original. The resulting computable map preserves the halting bit and guarantees the size-$t$ hypothesis of Theorem 1 on **both** branches.

Let $A$ be the $t$-fold grouping of (6) for the resulting instance and $D=tB-G$. Then $D\ge32$. Each output alphabet of $A$ embeds in a $D$-bit string: the original log sizes $b+g(F+4)$ and $g(4+2h)$ are at most $B-1$, and $t>G$. We have:

* For every single-letter auxiliary law of $A$, $\Psi=\Phi\le t(B-\theta)\le D-2$ on both branches, with weights $(1-\theta,0,\theta,0)$.
* On nonhalting the sum of the ordinary informations on **any** $n$ letters of $A$ is at most $nt(B-\epsilon)\le n(D-2)$.
* On halting $A$ has a finite zero-error product code of sum $D+G$, by repeating the perfect block to a multiple of $t$.

The first assertion uses (12) at length $t$, not a presumed tensorization of HK. The substitution argument uses decidability of one finite check, not a bound on the first perfect witness.

**Mode selection.** In each of the next two constructions a user independently supplies a mode in $\{\star,1,2\}$, an input for $A$, and a private $D$-bit letter. On joint mode $(\star,\star)$ use $A$. On joint mode $(i,i)$ only user $i$ has a private pipe. Modes are neither supplied to the receivers nor coordinated by a channel state. A user's mode may depend arbitrarily on its fields. Unused fields can be projected away in the active-channel informations: given the active inputs the active outputs do not depend on those fields, and the two users are independent given $Q$. Each entry of $z$ has exactly one information term per receiver.

### 6.4 Strictly positive tables

An inactive receiver gets a fresh uniform $D$-bit word; on a mismatch both are inactive. An active receiver gets its indicated output plus independent binary-vector noise $N_0$ of law $(1-2^{-j})\delta_0+2^{-j}\operatorname{Unif}$, for $j$ with $(D+j+2)2^{-j}\le1/8$. The noises and uniform outputs are conditionally independent. This is a strictly positive rational table with conditionally independent outputs. Describing the replacement flag and, if set, its uniform value gives $H(N_0)\le(D+j+2)2^{-j}$. Put $d=D-H(N_0)\ge D-1/8$. The two private modes attain the two axis intercepts of the triangle $R_1+R_2\le d$ by uniform inputs. We show HK equals this triangle on both branches, and the true region equals it on the low branch.

Let $p,q$ be the respective probabilities of mode $\star$ at a position, $w_i$ the probability of joint mode $(i,i)$, and $z_0=1-pq-w_1-w_2$ the mismatch probability. In the block converse partition positions deterministically by their marginal laws. In the single-letter $\Psi$ bound make this partition at each fixed time-sharing value.

**Positions with $\min(p,q)<1/2$.** Each receiver contributes at most $(w_i+pq)d$. Indeed its output entropy is at most $D$, and conditioning on both inputs leaves at least $H(N_0)$ on activation and $D$ otherwise. For a noisy $A$, condition further on its pre-noise output. This upper bound works for every term in $z$. In the block bound process the other positions first, then add these positions: condition the subtracted entropies on both whole input words, using independence of the channel noises over positions. The sum is at most $d$, since $w_1+w_2\le(1-p)(1-q)$ and $(1-p)(1-q)+2pq\le1$ in this range.

**Positions with $p,q\ge1/2$.** Reveal both modes to each receiver for the upper bound. This costs at most twice the sum of their entropies, summed over these positions by subadditivity. Given the two mode words on these positions, user inputs are still independent. First take all jointly active $(\star,\star)$ positions: degradation and Section 6.3 bound their total by $D-2$ per such position in the low-branch block converse. Each remaining private position adds at most $d$, by the same entropy subtraction as above. For $\Psi$ at one letter, apply the identical argument conditional on both modes: on $(\star,\star)$ use its fixed linear bound $D-2$ on either branch. The conditional auxiliary laws still factor.

To pay for the disclosure, a three-mode entropy with star probability $p$ is at most $h_2(1-p)+1-p$. Binary divergence to the law proportional to $(1,2^{-6})$ gives $h_2(x)\le6x+\log(1+2^{-6})\le6x+1/32$. Thus the disclosure cost is at most $14(2-p-q)+1/8$. But $z_0\ge p(1-q)+q(1-p)\ge(2-p-q)/2$, $d\ge28$, $pq\ge1/4$ and $d-(D-2)\ge1$. Hence the cost is at most $z_0d+pq[d-(D-2)]$. Adding it to $(w_1+w_2)d+pq(D-2)$ gives at most $d$.

This proves the asserted triangle bounds. On the high branch, always use $(\star,\star)$. Describing the two additive noise words costs at most $2H(N_0)$ per use in (1), so the sum in closure is at least $D+G-2H(N_0)>d+2a$. This does not require finite attainment by $A$. The zero-error region remains trivial.

One can also obtain a nondegenerate pentagon with full support. Append to each user an independent private binary channel with rational crossover $0<\beta<1/2$ and write $R=1-h_2(\beta)$. By the chain rule each receiver's contribution to every entry of $z$ increases by at most $R$, and the same holds per use in (1): the added output entropy is at most one and its conditional entropy given both inputs is $h_2(\beta)$. Independent uniform extra bits attain these increments for private coding. Thus HK, and on the low branch the true region, have constraints $R_i\le d+R$ and $R_1+R_2\le d+2R$ in the nonnegative quadrant. The high-branch gap is unchanged.

### 6.5 Deterministic tables

One cannot simply replace inactive uniform outputs by constants in the preceding entropy subtraction. Instead give each sender two more registers. Let $O_i$ be the main output as above but without noise and with zero for inactivity. Choose an integer $H_0\ge D$ bounding the log size of either main input, including the mode and both fields. Set
$$
q_0=\min(2^{-14},1/(64H_0)),\quad K=8+4D,\quad
p_0=\lceil(D+2)/q_0\rceil,\quad p_1=4+\lceil2K/\omega_3\rceil,\quad
R=p_0+p_1 .
$$
On mode agreement each sender's two registers, of lengths $p_0,p_1$, reach its own receiver. On disagreement both first registers output zeros and the second registers exchange receivers. Denote the register outputs by $C_i',S_i'$ and the second-register inputs by $P_i$. The two matched private modes and time sharing attain the polygon
$$
R_i\le D+R,\qquad R_1+R_2\le D+2R,\qquad R_i\ge0.                      \tag{20}
$$
The individual inequalities follow from the output sizes. We prove the sum bound for (1) on the low branch, and for $\Psi$ on both branches.

Let $q_t$ be the mismatch probability at coordinate $t$, $l_t$ a most likely mode of sender 1 and $r_{it}$ the probability sender $i$ differs from $l_t$. Agreement probability cannot exceed the largest first marginal, so $r_{1t}\le q_t$, $r_{2t}\le r_{1t}+q_t\le2q_t$. Also $q_t\le r_{1t}+r_{2t}$. The chance of not seeing $(l_t,l_t)$ is at most $q_t+r_{1t}\le2q_t$, and the chance of two deviations is $r_{1t}r_{2t}\le4q_t^2$. Use a partition fixed by the law: $\mathcal G$ has $q_t\le q_0,l_t=\star$, $\mathcal I$ has $q_t\le q_0,l_t\ne\star$, and $\mathcal B$ has $q_t>q_0$. We use $h_2(x)\le4\sqrt x$: the first summand is at most $2\sqrt x$ by maximizing $\sqrt x\log(1/x)$, and the second at most $2x$.

On $\mathcal G$ compare $O_i$ to the active outputs with modes ignored. Describing one from the other costs at most $4\sqrt{2q_0}+2q_0D$ per coordinate, by (2). The starting sum is at most $(D-2)|\mathcal G|$ by Section 6.3. On $\mathcal I$ the receiver other than $l_t$ sees zero unless both deviate, so the two main output entropies sum to at most $D+8q_t+4q_t^2D\le D+Kq_t$. On $\mathcal B$ use $2D$, but each first register has entropy at most $1+(1-q_t)p_0$ by revealing the agreement bit. The total saving over two full first registers is at least $2(q_0p_0-1)\ge D$. Elsewhere allow full first registers.

**The exchange estimate.** In a block let $\Xi_i$ now include all fields and registers. By retaining just $(O_{i,\mathcal G},S_i')$ in the subtracted entropy, receiver $i$ contributes at most
$$
I(\Xi_i;O_{i,\mathcal G})+\sum_{t\notin\mathcal G}H(O_{it})
+\sum_tH(C'_{it})+H(S'_i)-H(S'_i\mid\Xi_i,O_{i,\mathcal G}).
$$
In particular the idle main outputs are not conditioned upon in the last term. Write $\delta_i=np_1-H(S'_i)$. We claim
$$
\sum_i[\delta_i+H(S'_i\mid\Xi_i,O_{i,\mathcal G})]
\ge (p_1/2)\sum_{t\in\mathcal I}q_t-4q_0H_0|\mathcal G| .
$$
For $j\ne i$, let $L_i$ be sender $i$'s main inputs on $\mathcal G$. Given $\Xi_j,L_i$, the word $O_{j,\mathcal G}$ is determined. For fixed $\Xi_j=v$ retain just the coordinates $T(v)\subseteq\mathcal I$ on which $j$ deviates from $l_t$, and condition additionally on $L_i$. Compare the actual $S'_{j,T(v)}$ to $\widetilde S'_{i,T(v)}$ formed using the same sender $i$ and an independent fresh copy of sender $j$. At such a position the actual output equals $P_{it}$ unless sender $i$ agrees with the deviating mode, an event of probability at most $r_{it}$. The copy equals $P_{it}$ except possibly on a mismatch of probability $q_t$. Given $v$, **averaged over $L_i$**, the error probability is at most $3q_0$. Describing the copy from the actual output therefore costs at most $1+3q_0p_1$ per retained coordinate even with $L_i$ as side information.

The pair $(\widetilde S_i',L_i)$ has the original law of $(S_i',L_i)$ and is independent of $v$. The chain rule, adding missing past coordinates to the conditioning, gives
$$
\begin{aligned}
\mathbb E_v H(\widetilde S'_{i,T(v)}\mid L_i)
&\ge \sum_{t\in\mathcal I}r_{jt}H(S'_{it}\mid S'_{i,<t},L_i)\\
&\ge p_1\sum_{t\in\mathcal I}r_{jt}-2q_0(\delta_i+H_0|\mathcal G|).
\end{aligned}
$$
Indeed the nonnegative per-coordinate deficits from $p_1$ over the whole word sum to at most $\delta_i+H(L_i)$. Subtract the description costs, use $p_1-1-3q_0p_1\ge p_1/2$, sum over the two triggers and absorb $2q_0\delta_i$ into $\delta_i$. This proves the claim without assuming independence between registers and data.

The saving on $\mathcal I$ pays for $K\sum q_t$ there. On $\mathcal G$ the total surcharge per coordinate is at most
$8\sqrt{2q_0}+4q_0D+4q_0H_0\le1/4$, already covered by the two-bit slack. This proves the low-branch sum bound for every length.

**HK at one letter.** Fix $Q$ first. On $\mathcal G$ the same output comparison applies to each conditional information in $\Psi$; on $\mathcal B$ the entropy saving still applies. On $\mathcal I$ we need the exchange saving only for $\mathcal K=e_1+e_2$. Indeed
$$
e_i\le H(O_i)+p_0+H(S_i'\mid K_i)-H(S_i'\mid\Xi_i,K_i,K_j).
$$
In the one-position copy comparison condition on the triggering $(\Xi_j,K_j)$, take $K_i$ instead of $L_i$, and put $\delta_i=p_1-H(S_i'\mid K_i)$. The copy with $K_i$ is independent of the trigger, so its retained entropy averaged over triggers is exactly $r_j(p_1-\delta_i)$. The same description cost applies after averaging over $K_i$. The two losses are therefore at least $(p_1/2)q$ in total after absorbing $r_j\delta_i$; here $q$ is the mismatch probability. There is no charge for $H(K_i)$ because the positive entropy was already conditioned on it. Allow full registers for the other three entries of $z$. Since $\omega_3 p_1/2\ge K$, the weighted saving suffices. This proves $\Psi\le D+2R$ before averaging over $Q$, so HK equals (20) on both branches.

On the high branch use $(\star,\star)$ with two free registers per user. This gives sum at least $D+G+2R$ in closure, and for the alternative FA construction it attains that value with a finite zero-error code. This proves Theorem 5.2. $\square$

**Conclusion of Theorem 5.** Under FA use Theorem 1 with $b_-=B-\epsilon,b_+=B$ in Theorem 5.2. Equation (18) turns the high-branch sum excess into distance greater than $a$ in both metrics. Mapping nonhalting to equality proves the lower classifications. Taking $a$ larger than twice any alleged error bound also excludes a uniform fixed-additive-error estimate of the **size** of either improvement. The deterministic construction separates equality to an integer baseline from excess over it, in the opposite orientation to equality at the ceiling in Theorem 1. $\square$

### 6.6 A fixed physical noise law

Fix **in advance** a rational binary-input channel $V$ with distinct, strictly positive rows $P_0,P_1$ on a finite alphabet $\mathcal Z$. Consider only deterministic maps to two binary strings, followed at every physical position of both receivers by an independent copy of $V$. Require the strings to be balanced, with equal numbers of zeros and ones on every input pair. This includes, for example, a fixed binary symmetric channel with any rational crossover strictly between zero and $1/2$. The widths, including all redundancy, count toward the alphabet sizes.

**Proposition 5.3 (unconditional channel transfer).** Given a test in Section 2 and an integer $G\ge2$, one can print such a table and computable $d,R>0$ with the following properties. On either branch private one-letter coding and time sharing attain, in closure, the polygon
$$
\mathcal P=\{(r_1,r_2)\ge0:r_i\le d+R,\ r_1+r_2\le s\},\qquad s=d+2R .
$$
On the defective branch both the maximal- and average-error regions equal $\mathcal P$. On the perfect branch the maximal-error sum is at least $s+G-1/4$. The same statements hold for deterministic tables without the physical post-channel, with zero error and excess at least $G$ on the perfect branch.

**Logical bits.** Encode a bit $b'$ by $r$ repetitions of $(b',1-b')$. The two output laws are interchanged by swapping the positions of each pair. They have common entropy $\nu=r[H(P_0)+H(P_1)]$. By concavity and symmetry uniform input maximizes output entropy; denote this maximum by $\nu+c$. For any logical word of length $l$, output entropy is at most $l(\nu+c)$ and is exactly $l\nu$ given that word. A coupling of the outputs of two words can transform one observation into the other by the swaps specified by the **logical** XOR.

Let $\Delta=\max_z|P_0(z)-P_1(z)|>0$. Maximum likelihood errs under either input with probability at most
$$
\left(\sum_z\sqrt{P_0(z)P_1(z)}\right)^{2r}\le(1-\Delta^2)^r .
$$
On the error set the correct probability is at most the geometric mean of the two probabilities. Factoring $P_0-P_1$ into the sum and difference of square roots and applying Cauchy–Schwarz gives squared total variation at most one minus squared affinity. Total variation dominates $\Delta$. Thus $r=j\lceil1/\Delta^2\rceil$ gives error at most $e=2^{-j}$, by $(1-x)^l\le1/(1+lx)$ for $0<x<1$. The binary error indicator gives $1-c\le h_2(e)$ for $j\ge1$. For the deterministic version use noiseless logical bits, $c=1,\nu=0$.

**Construction and attainment.** Group $t=\lceil(G+16)/\epsilon\rceil+64$ copies of (6) and set $D=tB-G\ge64$. The two outputs embed in $D$ bits, and the defective block-information sum is at most $D-16$ per group. Choose integers $k,j\ge1$ so that
$$
x=2^{-k},\qquad tx[B+2(k+2)]\le1/4,\qquad
e\le\min\{(32D)^{-2},\,x/[4D(g+1)]\}.
$$
Then $1-c\le4\sqrt e\le1/(8D)$. Use the same three modes, private words, clearing and exchange operations as in Section 6.5, taking this grouping as the active channel. With $\Lambda\ge D$ an integer upper bound on the log size of either main input including the mode, set
$$
q_0=1/(16\Lambda),\quad K=8+4D,\quad
u=2(K+16\Lambda),\quad v=4K .
$$
Use $u$ logical bits for clearing and $v$ for exchange. Apply the logical channel to **all** bits, including inactive, cleared and exchanged bits. Put $d=Dc,\ R=(u+v)c$. Denote the three received words by $O_i,J_i,S_i$ in that order.

The private modes give $(d+R,R)$ and its reflection by independent uniform logical inputs. Expurgating the worse half in each point-to-point code gives maximal error tending to zero, and time sharing gives $\mathcal P$. Subadditivity and the conditional noise entropy give the individual caps. On a perfect action use active mode only and repeat the model to $tn$ vertices. Decode logical bits, replacing any invalid grouped word by a fixed valid one. Conditional on the messages, main group errors are independent across uses, each with probability at most $De\le x/[4(g+1)]$. By the variance bound, with probability tending to one uniformly in the messages each receiver has at most $nx/[2(g+1)]$ bad groups. Each affects at most $t(g+1)$ tentative vertex letters. Apply the packing argument of Section 5.2 at length $tn$: at most $\lfloor tnx/2\rfloor$ errors require correction and the sum loss per group is at most $tx[B+2(k+2)]$. Independently code the registers. This gives at least $tB-1/4+2R\ge s+G-1/4$; without noise no outer code is needed.

**Defective converse.** Use the marginal probabilities $q_t,r_{it}$ and modal letter $l_t$ of Section 6.5, now with $t$ indexing grouped uses. Let $\mathcal G$ consist of **all** positions with $l_t=\star$, and split the rest into $\mathcal I$ for $q_t\le q_0$ and $\mathcal F$ for $q_t>q_0$. Set
$$
\delta_i=nv(\nu+c)-H(S_i),\qquad \beta_i=H(S_i\mid\Xi_i,O_{i,\mathcal G})-nv\nu .
$$
Both are nonnegative, the latter by conditioning further on the other input. Retain $(O_{i,\mathcal G},S_i)$ first in the subtracted entropy and give both inputs for the remaining fields. Independence of all physical noises gives
$$
\begin{aligned}
 I(\Xi_i;O_i,J_i,S_i)\le{}& I(\Xi_i;O_{i,\mathcal G})
 +\sum_{t\notin\mathcal G}[H(O_{it})-D\nu]\\
 &+\sum_t[H(J_{it})-u\nu]+nvc-\delta_i-\beta_i .
\end{aligned}
$$
Reveal the two mode words on $\mathcal G$ in the first terms. Summed over users this costs at most $2\log 3<4$ per position since each input is independent of the other mode word. Given the modes, independence between users remains. Take jointly active positions first, costing at most $D-16$ each by degradation and the block bound. Private agreements add at most $d$ each and mismatches nothing, by the noise floors. If $q_t\le1/4$ the active probability is at least $1-2q_t\ge1/2$, saving at least $[d-(D-16)]/2\ge15/2$ relative to $d$. Otherwise mismatches save at least $d/4\ge8$. Thus the two first terms total at most $(d-3)|\mathcal G|$.

At a private-dominant position one main contribution is at most $d$; the other logical word is zero unless both users deviate, an event of probability $z\le4q_t^2$. Revealing its indicator bounds the excess by $h_2(z)+zd\le Kq_t$. The clearing contribution is at most $uc$ per user, but also at most $1+(1-q_t)uc$ by revealing agreement. On $\mathcal F$ a single clearing register therefore saves $q_tuc-1\ge Kq_t$.

For $\mathcal I$ the noisy exchange estimate is
$$
\sum_i(\delta_i+\beta_i)\ge
(v/4)\sum_{t\in\mathcal I}q_t-4q_0\Lambda|\mathcal G|.
$$
Indeed fix $\Xi_i=w'$, and keep the positions $T(w')$ of $\mathcal I$ where $i$ deviates from $l_t$. Give also the other user's main inputs $L_j$ on $\mathcal G$ in the subtraction defining $\beta_i$. The main observations there now contain only independent fresh noise; the discarded exchange coordinates have conditional entropy at least their noise floor. Compare $S_{i,T(w')}$ to $\widetilde S_{j,T(w')}$ formed using the same sender $j$ and a fresh copy of $i$. As in Section 6.5 the logical registers disagree with probability at most $3q_0$ per retained position, averaged over $L_j$. Couple their noises by the swaps above, so describing the copy costs at most $1+3q_0v$ per retained position, **not** a cost proportional to the physical repetition length.

The pair $(\widetilde S_j,L_j)$ is independent of the trigger and has the original law. Its chain entropy deficits from $v(\nu+c)$ given the past and $L_j$ sum to $\delta_j+I(S_j;L_j)\le\delta_j+\Lambda|\mathcal G|$. Each is charged with probability $r_{it}\le2q_0$. Subtracting the description cost and retained noise floor gives
$$
\beta_i\ge(vc-1-3q_0v)\sum_{t\in\mathcal I}r_{it}
              -2q_0(\delta_j+\Lambda|\mathcal G|).
$$
Use $vc-1-3q_0v\ge v/4$, sum and absorb the deficit terms. This proves the estimate. Since $v/4=K$ and $4q_0\Lambda=1/4$, the total is at most $ns$. Apply (1). $\square$

### 6.7 Recognizing arbitrary computable inner regions

**Corollary 5.4 (under FA).** Theorem 4 for maximal and average error holds even for each fixed physical law of Section 6.6. In this class and on deterministic tables, Theorem 5 holds with $\mathcal H$ replaced by **any** uniformly computable compact region $\mathcal F$ containing time-shared private one-letter coding and contained in $\mathcal C_{\rm av}$. For example one can take the convex hull of $\mathcal H(W^{\otimes j})/j$ over $1\le j\le T(W)$ for any total computable positive integer cutoff. Computability here means finite rational Hausdorff nets at requested precisions.

**Proof.** For a proposed additive error $E$ choose an integer $G>2E+1$. A rational cut within $1/8$ of $s+G/2$ in Proposition 5.3 distinguishes both branches. Equation (18) transfers the obstruction to regions. Strict average sum excess over a supplied rational threshold is again $\Sigma^0_1$-complete by (1). Full support still forbids positive zero-error rates.

For recognition, upper classification follows from the same dense search as in Section 6.1, requiring no convexity of $\mathcal F$. Take $G=\lceil2a\rceil+4$ and apply the construction to each machine $e$, writing $A_e,s_e$ for the finished table and its baseline. Compute a rational $z_e$ within $1/4$ of $h_{\mathcal F(A_e)}(1,1)-s_e$. The flag $z_e>1$ is decidable and implies halting, since on nonhalting the entire region is attained by private time sharing. Some halting machine must be unflagged, or this flag would decide halting. Find one by dovetailing; replace any flagged input by this machine. The resulting unflagged instance preserves the halting bit. On halting the sum improvement is at least $G-1/4-5/4>2a$, while on nonhalting the regions agree. This is a many-one reduction, and tests the finished table, not an assumed behavior of an inner bound under grouping. $\square$

### 6.8 Alphabet size and the length of a near-optimal code

Here are two refinements under FA for deterministic tables and the fixed physical class. Write $\sigma$ for the four alphabet sizes and $b(\sigma)=\lfloor\log\min\sigma\rfloor$. In the physical class use admissible output sizes $|\mathcal Z|^{2l_i}$ with coordinates in a specified order. There are finitely many preprocessing maps per shape, so membership of a rational table in this class is decidable. To pad, duplicate inputs and append outputs from fixed balanced pairs $(0,1)$ to the desired physical lengths. This adds only independent observations. Grouping preserves balance.

**Error scale.** Even an enumerable supply of correct shape-specific solvers with computable guarantees $E_\sigma$ and $\liminf_{b(\sigma)\to\infty} E_\sigma/b(\sigma)=0$ is impossible for the average- or maximal-error sum, also for deterministic zero error. Indeed take $G=4$ in Proposition 5.3 and let $L$ be the largest of one and the four ceiling log sizes of its table. Dovetail the search for a record with $h=\lfloor b(\sigma)/L\rfloor\ge1$ and $E_\sigma<h$. It terminates since $h\ge b(\sigma)/(2L)$ for $b(\sigma)\ge2L$. Group $h$ copies, pad and divide the answer by $h$. Error at most one distinguishes the branches. For region guarantees search instead for $2E_\sigma<h$. A cofinal supply with relative guarantees tending to zero along a cofinal subsequence also fails: search for accuracy below $1/(2L)$ on a dominating shape since the original sum is at most $2L$. This does not exclude a small **constant** relative error.

For all three criteria a halting oracle suffices for uniform approximation: bisect with strict lower-cut questions from Lemma 4.1. For a region, enumerate the dense sequence there and ask whether a finite initial segment misses a later point by more than a prescribed radius. This is an existential search and some segment suffices by compactness. Round with extra slack. Conversely, under FA, any oracle enumerating a cofinal supply of correct fixed-error solvers on one of the hard classes computes the halting set by grouping and padding.

**Proposition 5.5 (under FA).** Take shapes $\sigma_m$ with both inputs of size $2^m$ and both outputs of size $2^m$ in the deterministic case or $|\mathcal Z|^{2m}$ in the physical case. For fixed rational $a>0$ the least $N_a(m)\ge1$ such that every table $A$ of this shape in the class satisfies
$$
C_\Sigma^{\rm av}(A)-\max_{1\le j\le N_a(m)}H_1(A^{\otimes j})/j\le a
$$
exists and eventually exceeds **every** total computable function of $m$.

**Proof.** There are finitely many such tables and the maxima converge to the sum by (1) and inclusion of private coding. In fact a halting oracle can find the least horizon by testing for strict excess. More generally, for any unbounded nondecreasing computable integer $f(m)\ge1$ and any uniformly computable sound lower bound $L_-(A)$ on average sum, every sufficiently large $m$ admits a table with loss greater than $m/f(m)$.

To prove this, produce $A_e,s_e$ as in Section 6.7 with $G=4$ for each binary program. Compute a positive integer $l_e$ so $j$ copies fit in $\sigma_{jl_e}$ for every $j$, for instance the largest ceiling log size or one if larger. Let $L_k$ be the maximum of $1$ and these lengths for programs of at most $k$ bits. Let $k(m)$ be the largest $k\le m$ with $2L_k\le\min(m,f(m))$, using $-1$ for an empty set. This is computable, nondecreasing and unbounded. For each such program through length $k(m)$ group $j_e=\lfloor m/l_e\rfloor\ge m/(2l_e)\ge m/f(m)$ copies and pad to $\sigma_m$. Approximate the lower bound on this table divided by $j_e$, minus $s_e$, to $1/4$. Mark the program if the estimate exceeds one.

Only halting programs are marked, for every $m$. If the asserted loss example fails to exist at $m$, **all** halting programs through length $k(m)$ are marked, since their normalized gain is at least $4-1/4$ and their normalized loss at most one. Run just the marked programs to completion and let $T(m)$ be their maximum running time, or zero for none. This is total computable. So is $U(k)=\max(\{0\}\cup\{T(m):k(m)\le k\})$, since we can stop at the first $k(m)>k$. In a standard universal binary programming system the maximum halting time at lengths at most $k$ eventually exceeds $U(k)$: hardwire $k$ in $O(\log k)$ bits into a fixed program computing $U(k)$ and taking more than $U(k)$ further steps. Infinitely many exceptional $m$ contradict this at unbounded $k(m)$.

Take $f(m)=\max(1,\lfloor m/a\rfloor)$, so $m/f(m)\ge a$ once $m\ge a$. Use the maximum in the statement with any proposed computable cutoff, raised to at least one, as $L_-$. Its loss eventually exceeds $a$ somewhere on every shape, proving the assertion. $\square$

For a uniformly computable sound **upper** bound $L_+$, the loss $L_+-C_\Sigma^{\rm av}$ likewise exceeds $m/f(m)$ somewhere on every sufficiently large shape. Otherwise, for each program try all shapes with $2l_e\le\min(m,f(m))$ as above. A $1/4$-accurate estimate of $L_+/j_e-s_e$ below two certifies nonhalting, since on halting the true excess is at least $15/4$. On nonhalting each sufficiently large exceptional shape gives an estimate at most $5/4$. This would semidecide nonhalting.

## 7. Projection interference channels: exact regions

This section starts from a different finite object. Let
$E\subseteq\mathcal Q_1\times\mathcal A_1\times\mathcal Q_2\times\mathcal A_2$
be a nonempty relation of winning records $T=(D_1,D_2)$, $D_i=(Q_i,A_i)$. In the classical game, questions are independent and uniform. Let $L_n$ be the largest number of question-word pairs won at every position by two tables $A_i^n=f_i(Q_i^n)$, each allowed to see its entire local word. Put $q=|\mathcal Q_1||\mathcal Q_2|$ and
$$
\Gamma=\sup_{n\ge1} n^{-1}\log L_n=\log q+\log r,\qquad
r=\sup_{n\ge1}(L_n/q^n)^{1/n}.
$$
All $L_n$ are computable by finite enumeration. Concatenation gives $L_{n+k}\ge L_nL_k$, so the supremum defining $\Gamma$ is a limit: use multiples of any fixed length and $L_j\ge1$ on the remainder.

**Counting lemma.** Suppress word superscripts. For **any** law on $E^n$,
$$
H(T)-H(A_1\mid Q_1)-H(A_2\mid Q_2)\le\log L_n.                         \tag{21}
$$
Indeed assign $w(t)=P(a_1\mid q_1)P(a_2\mid q_2)$, completing the kernels off support. Independently sample local tables using these kernels, one answer per question word. The sum of $w$ over $E^n$ is the expected count of wins and is at most $L_n$. The left side is $\mathbb E\log(w(T)/P(T))\le\log\sum_{P(t)>0}w(t)$. Equality holds for the uniform law on records of maximizing tables on their won set. No independence of questions in the trial law is required. The proof also holds for any fixed product of different relations.

**Channels.** In both models sender 0 inputs $T\in E$ and its own receiver sees $T$ noiselessly. Embed answers injectively in the indicated cyclic groups, with group order at least the answer alphabet size.

* **P3:** two other independent senders input $U_i\in\mathbb Z/m_i$. Receiver $i$ sees $(Q_i,U_i+A_i)$.
* **PC:** a single other sender inputs $U\in\mathbb Z/m$, using the same codebook in two possible states. Its decoder sees $(Q_i,U+A_i)$ in state $i$. The state is fixed for the entire block, unknown at both encoders and known to that decoder. Error is required to vanish in both states. Equivalently, the same payload must be decoded by two separate receivers.

**Theorem 6 (unconditional).** For each channel the zero-error, maximal-error and average-error regions agree. They are the closures of the unions over $n\ge1$ and all laws of $T$ on $E^n$ of the following nonnegative rectangles, where $h_i=H(A_i\mid Q_i)$ is a word entropy:
$$
\begin{array}{lll}
{\rm P3}:&R_0\le H(T)/n,& R_i\le\log m_i-h_i/n\quad(i=1,2),\\
{\rm PC}:&R_0\le H(T)/n,& R\le\log m-\max(h_1,h_2)/n .
\end{array}                                                             \tag{22}
$$
In particular PC is the diagonal slice $(R_0,R,R)$ of P3 with $m_1=m_2=m$. Their respective supports are
$$
h_{\rm P3}(1,1,1)=\log(m_1m_2)+\Gamma,\qquad
h_{\rm PC}(1,2)=2\log m+\Gamma .                                         \tag{23}
$$
At length $n$ the maximum zero-error products of message sizes $M_0M_1M_2$ and $M_0M^2$ are exactly $(m_1m_2)^nL_n$ and $m^{2n}L_n$.

### 7.1 Converse and finite products

The clean message contributes at most $H(T)$. For a payload message $J_i$,
$$
I(J_i;Q_i,U_i+A_i)=H(U_i+A_i\mid Q_i)-h_i\le n\log m_i-h_i,
$$
by independence and deterministic encoding. In PC both inequalities apply to the **same** message and clean law. The decision bound of Section 1.1 proves the outer rectangles. Adding and applying (21) gives the upper bounds in (23). To attain them, the clean code indexes exactly the $L_n$ won records of maximizing tables and each payload uses every group word. Each payload decoder subtracts its own table entry. The selection of won pairs takes place within one encoder, not across the independent messages.

There is a direct finite converse. Let $k_i(q_i,a_i)$ count payload messages correctly decoded against the indicated words. At fixed $q_i$, $\sum_{a_i} k_i(q_i,a_i)\le m_i^n$: each possible masked output identifies at most one correct message, hence its encoded word and by subtraction a unique answer. The normalized counts are subprobability kernels. Complete them and apply the random-table count. At most one correctly decoded clean message uses each record. Thus
$$
M_0M_1M_2\,\Pr(\text{all correct})\le(m_1m_2)^n L_n .
$$
For PC make two independent virtual copies of the payload message with the same encoder and the same clean message, one per state. A union bound gives $M_0M^2(1-e_1-e_2)\le m^{2n}L_n$ for the original joint errors $e_i$. This proves the finite maxima. Above the indicated P3 support by a fixed positive rate, all-correct probability decays exponentially. The PC estimate alone forces only worst-state error at least $1/2-o(1)$. On the face of full payload rates the largest clean rate in closure is $\Gamma$ in both models.

**A nonmultiplicative example.** For bits with winning condition $a_1\oplus a_2=xy$, one has $L_1=3$ (XOR all four equations; constant zero attains three) but $L_2=10$. Indeed, the two tables $(x_1x_2,0)$ and $(0,y_1y_2)$ win if $x_2=y_1$ or $x_1=y_2=0$, giving ten pairs. Conversely let $Z_j$ be $+1$ for a win at position $j$ and $-1$ otherwise. Conditioning on the other question bits gives $\mathbb E Z_j\le1/2$. The product $Z_1 Z_2$ is $(-1)^{x\cdot y}$ times two local signs. The matrix with these parity entries has orthogonal rows of norm two, by cancellation for distinct rows. Its bilinear form on two sign vectors is at most eight by Cauchy–Schwarz, giving $\mathbb E Z_1 Z_2\le1/2$. Therefore $\mathbb E[(1+Z_1)(1+Z_2)]/4\le5/8$. With binary payloads the corresponding finite products are 12 and 160, not 12 and its square.

### 7.2 Zero error throughout the rectangles

Fix $n,P_T$ and $\delta>0$. Use $N$ independent copies of this trial to **select** clean codewords, and put $D=nN$. For each modulus choose a mixed radix representation $m_i=\prod_j p_j$ in primes, least significant first, with repetitions allowed. For PC use the same radix in both states. Modulus one has no digits. Let $A_{ij}$ be the vector of digit $j$ of the answer word, and put
$$
h_{ij}=H(A_{ij}\mid Q_i,A_{i,<j}),\qquad
d_{ij}=\min\left(D,\left\lceil N(h_{ij}+2\delta)/\log p_j\right\rceil\right).
$$
Then $\sum_j h_{ij}=h_i$. At each digit use the first $d_{ij}$ rows of a uniform invertible $D$-square matrix over $\mathbb F_{p_j}$ as a check map. Share the matrix between the two PC states at that digit.

Given the question and all earlier answer digits, list the words of this digit having conditional probability at least $2^{-N(h_{ij}+\delta)}$ under the repeated trial. With probability tending to one the true word is on its list, by the law of large numbers. There are at most $2^{N(h_{ij}+\delta)}$ listed words. A fixed nonzero difference maps uniformly to a nonzero vector, so the probability of a check collision is
$$
\frac{p_j^{D-d_{ij}}-1}{p_j^D-1}\le p_j^{-d_{ij}} .
$$
A full check never collides; otherwise the chance of any rival collision is at most $2^{-N\delta}$. Intersect the correct and unique list events for every digit and state with the event that the clean word has probability at most $2^{-N(H(T)-\delta)}$. Expected retained mass tends to one. Fix matrices retaining at least $(1-o(1))2^{N(H(T)-\delta)}$ distinct words, and index only these.

In P3 let each payload digit range freely over its check kernel. Subtract the already decoded carries from the received digit. Its check is now the check of the answer digit. Unique list recovery gives this digit, hence the payload digit and the next carries, by induction from the least significant digit. A known shift of the kernel works too, by subtraction. This is exact for every retained clean word and every payload. The log payload size is $\sum_j(D-d_{ij})\log p_j$, at least $N(n\log m_i-h_i)-O(N\delta)-O(1)$ for the fixed moduli.

For PC taking the smaller kernel in every digit could lose rate. Instead the two kernels at a digit are nested, being defined by prefixes of the same matrix. Extend a basis of the smaller one to a basis of the larger. Let $C$ count the choices of common coordinates over all digits, $B_i$ the additional choices usable in state $i$, and $B_*=\min(B_1,B_2)$. Then $CB_i=\prod_j p_j^{D-d_{ij}}$. Fix injections of a $B_*$-symbol packet into each corresponding additional-coordinate set.

In block $t=1,\ldots,k$ use fresh common coordinates, packet $W_t$ in state-1 additional coordinates, and $W_{t-1}$ in state-2 additional coordinates. Fix $W_0,W_k$ and vary the other packets. State 1 decodes forward: knowing $W_{t-1}$ it knows every shift outside its kernels and the digit decoder recovers $W_t$. State 2 decodes backward from $W_k$. The clean code can be used independently in each block. The same transmitted payload word works in both states and there are $C^kB_*^{k-1}$ choices. Letting $k,N$ grow and $\delta$ decrease gives (22) at zero error. Taking the minimum of two payload ceilings commutes with closure of these downward rectangles, which proves the diagonal assertion. $\square$

For example, take constant questions, modulus four and independent answer ranges $\{0,2\}$ and $\{0,1\}$. With the full clean alphabet every nonzero single-letter payload difference conflicts in at least one state. Yet $U_t=W_t+2W_{t-1}$ for bits with fixed endpoints approaches one bit per use. The first state reads the low bit; the second knows the low bit when decoding backward and removes it before reading the high bit.

### 7.3 Computable faces and comparable projections

**Proposition 7.** The ordinary PC sum is
$$
h_{\rm PC}(1,1)=\log m+\max_{P\text{ on }E}\min_i
       \{H(Q_i)+H(T\mid D_i)\}.                                         \tag{24}
$$
Indeed $H(T)-h_i=H(Q_i)+H(T\mid D_i)$ for words too. Each right side is subadditive under splitting into coordinates by the chain rule and concave in the one-letter law. Thus the same averaged coordinate law upper-bounds both normalized expressions. Length one in (22) proves the reverse. For weight $(1,\lambda)$, $0\le\lambda\le1$, replace the offset by $\lambda\log m$ and each braced expression by its convex combination with $H(T)$, with weight $\lambda$ on the braced expression. For $\lambda\ge2$ the answer is $\lambda\log m+\Gamma$ by (23), the payload ceiling and the full-payload corner.

If $D_1$ determines $T$, put $X=Q_1,Y=Q_2,Z=D_2$ and $\Delta_i=\log m_i-R_i$. Then the P3 region is the union over one-letter laws of nonnegative rates with $\Delta_i\ge0$ and
$$
R_0\le\min\{H(T),\, H(X)+\Delta_1,\, H(Y)+H(T\mid Z)+\Delta_2,\,
                   H(Y)+H(X\mid Z)+\Delta_1+\Delta_2\}.                  \tag{25}
$$
For PC take the diagonal. In (22) the losses are $H(T\mid X)$ and $H(Z\mid Y)$. Subtracting both from $H(T)$ gives $H(X)-H(Z\mid Y)\le H(Y)+H(X\mid Z)$. The same coordinate averaging proves necessity.

For sufficiency take a rational type $P$ at lengths divisible by its denominator. Within this type class each $x$ word has $D'$ neighboring $z$ words of the prescribed joint type, each pair has $M'$ completions $t$, and each $y$ has $B'$ possible $z$ words. Counts are constant by coordinate permutations. Independently for each $y$ sample $K_2=\min(B',\lfloor2^{n\Delta_2}\rfloor)$ such words without replacement. For each $x$ keep up to $K_1=\lfloor2^{n\Delta_1}\rfloor$ records among the completions of its sampled neighbors, filling this quota if possible. The number $V$ of those neighbors has mean $\mu=D'K_2/B'$ and second moment at most $\mu+\mu^2$: distinct members of a sample have nonpositive inclusion covariance, and different samples are independent. Consequently
$$
\mathbb E\min(K_1,M'V)
\ge K_1M'\mathbb E\frac{V}{K_1+M'V}
\ge\frac{K_1M'\mu}{K_1+M'+M'\mu}
\ge\tfrac13\min(K_1,M'\mu,K_1\mu).
$$
The middle inequality applies Cauchy–Schwarz to the factors with squares $V/(K_1+M'V)$ and $V(K_1+M'V)$. Fix a sample with at least the expected total. The uniform retained law has the required losses at most $\log K_i$. Multinomial counts (or $\log n!=n\log n-n\log e+O(\log(n+1))$) give normalized logs of the $x$ class, $D',M',B'$ tending to $H(X),H(Z\mid X),H(T\mid X,Z),H(Z\mid Y)$. The clean rate is therefore at least
$$
H(X)+\min\{\Delta_1,H(T\mid X,Z)+e,\Delta_1+e\}-o(1),\qquad
e=H(Z\mid X)-(H(Z\mid Y)-\Delta_2)^+ .
$$
Expanding the positive part gives precisely (25). Apply (22) and take rational types tending to any desired law. In particular $\Gamma=\max_P\min\{H(X),H(Y)+H(X\mid Z)\}$ in this case. Equations (24)–(25) are effective by (2) and simplex grids; in (25) reduce each rate by the grid error, clipped at zero, as in (19).

### 7.4 Which hardness input is needed?

**External hypothesis SC (strict cut).** Assume a total effective map from machines to the above classical games such that $r>1/64$ on halting and $r<1/64$ on nonhalting. We do not infer SC from FA or from a statement about exact equality. SC imposes no known distance from the cut.

**Corollary 8 (under SC).** Neither support in (23) nor its full closed region admits a uniform fixed-additive-error algorithm, for any of the three criteria. Strict excess over a supplied integer support threshold and finite zero-error feasibility at integer rates are $\Sigma^0_1$-complete; the complementary non-strict upper test is $\Pi^0_1$-complete. Closed-region membership is undecidable.

For numerical approximation, a fixed-error algorithm gives arbitrary precision by grouping, then comparison to the payload offset plus $\log q-6$ terminates on either side. To stay literally within cyclic alphabets when grouping $t$ uses, take record relation $E^t$ on word letters and fresh cyclic groups of orders $m_i^t$ or $m^t$ with injective answer embeddings. Its repeated counts are $L_{tn}$, so the supports multiply by $t$ even though a product of cyclic groups need not be cyclic. In fact (22) gives full region scaling: multiples of $t$ suffice by taking independent copies of any trial, and the injective embeddings preserve the answer entropies. By (18) the dual factors in the sup and Euclidean metrics are $3,\sqrt3$ for P3 and $3,\sqrt5$ for PC. This refinement argument is not a one-call constant-margin reduction from SC.

For exact integer rates put $\rho=2^\Gamma=qr$, choose $d$ least with $2^d>q$, and put $s=2^d-q$. Make a disjoint tagged union of 64 copies of the game and $s$ singleton winning records. Both questions carry their tag and only equal tags can win. With $L_0=1$,
$$
\widehat L_n=\sum_{j=0}^n {n\choose j}64^j s^{n-j}L_j,\qquad
2^{\widehat\Gamma}=64\rho+s .
$$
Fixing the common tag word leaves exactly the original game on its $j$ nonsingleton positions; local tables may optimize separately for every tag word. For the limit use $L_j\le\rho^j$ and, for each $0<b<\rho$, $L_j\ge c_b b^j$ for all $j$ for a positive constant $c_b$, by convergence. Apply the binomial theorem and let $b$ increase to $\rho$. Thus $\widehat\Gamma$ is strictly above or below $d$. Choose power-of-two payload moduli. The point with clean rate $d$ and full payload rates is outside in the low case, and attainable by a finite zero-error code in the high case by choosing $2^{nd}$ records at a witnessing length. Enumeration of the finite products or of finite codes proves recursive enumerability. No classification of arbitrary closed membership follows.

For **unrestricted** three-user or compound families, FA alone already gives sum gaps. Add an independent clean bit link to (6), or take two identical fixed states. To make the states distinct and incomparable, give each sender two extra bits, of which only the state-indexed bit reaches its receiver. Duplicating one bit attains the extra bit for each user; in either fixed state each information increases by at most one bit per use by the chain rule. The gap persists. These are not the structured channels of (22).

### 7.5 Why one cannot pool or resample

With bit questions $x,y$ require $a_1=y,a_2=x$. At most one $y^n$ works per $x^n$ and identity tables attain $L_n=2^n$. Binary payloads give P3 sum three. A single payload receiver given both questions and both masked payloads can subtract both masks, attaining four bits with two transmitters. Pooling removes the separate entropy charges.

Instead require $a_1=y,a_2=0$. Again $L_n=2^n$ and binary PC support is three. If a fresh fair state is revealed to the payload receiver each use, send independent $x_1,x_2$ and a repeated fair $y$ across two uses. If state 2 occurs at least once the mask is known; otherwise both payload bits are flipped by the same unknown fair bit. Independent uniform payloads give information $2-1/4=7/4$ per pair. Independent clean inputs across pairs induce a memoryless channel for payload coding. Thus average-error support is at least $3/2+2(7/8)=13/4$, strictly above three. Conversely, in PC itself explicit decoder knowledge of the fixed state is unnecessary in closure: a predetermined input pair distinguishing the deterministic maps is a one-use training prefix, unless the maps coincide.

### 7.6 Joint success and worst-state success

**Proposition 8.1 (unconditional).** Let $K$ be the region (22), and in PC let $K_i$ be the single-state region, given by retaining only $h_i$ in the payload constraint. At message sizes $\lceil2^{nR_j}\rceil$ let $p_n^*(R)$ be the maximum fraction of tuples decoded correctly by all intended receivers, requiring in PC that the **same tuple** succeed in both states. Then
$$
\lim_{n\to\infty}-n^{-1}\log p_n^*(R)=\operatorname{dist}_1(R,K).
$$
In PC, if instead one maximizes the smaller of the two state success probabilities, the exponent is $\max_i\operatorname{dist}_1(R,K_i)$. For a bound $\zeta<1$ on the limit superior of average joint error, taking the worse state after message averaging, the P3 region stays $K$ and the PC region is
$$
\begin{cases}
K,&0\le\zeta<1/2,\\
K_1\cap K_2,&1/2\le\zeta<1 .
\end{cases}
$$

**Proof.** Condition the uniform message tuple $J$ on simultaneous success of probability $p>0$. In this paragraph all entropies use this conditional law; the messages need no longer be independent. Then $H(J)=\sum_j\log M_j+\log p$ and $H(J_0)=H(T)$ since the clean encoder and decoder invert each other on the successful messages. A payload output now determines both its message and its answer, by decoding and subtraction. Consequently
$$
H(J_i\mid J_0)\le H(J_i\mid D_i)
=H(J_i,A_i\mid Q_i)-h_i\le n\log m_i-h_i .
$$
In PC both bounds apply to the same payload entropy. Thus the vector with entries $H(J_0)/n$ and $H(J_i\mid J_0)/n$ lies in (22), is coordinatewise at most the actual rate vector $r$, and has sum at least $\sum_jr_j+(\log p)/n$. This gives $p\le2^{-n\operatorname{dist}_1(r,K)}$. The single-state version follows by the same argument and the one-state construction of Section 7.2.

Conversely choose $x\in K$ with $x\le R$ minimizing the distance, possible by downward closure. Approximate $x$ by a finite zero-error code, repeat it and pad the last incomplete block. Restrict message sets as necessary and add dummy messages up to the prescribed sizes. The successful subproduct costs at most $\|R-x\|_1$ in the limiting exponent as the rate approximation error tends to zero. Rounding changes each rate by at most $1/n$. This proves the first formula.

For minimum state success apply the upper bound separately. If both rates are positive and the clean alphabet has at least two records, divide each message set into two comparable parts. On the two matching subproducts use the corresponding separate-state constructions. A fixed one-use prefix distinguishes the clean part, and the payload decoder assumes its own state's part. Constant fractions and a fixed prefix have no exponent cost. With a constant clean output one guesses one clean index and uses the full group link. If one rate is zero, fix that input and use the other link up to its single-user ceiling, with dummy messages above it. This proves the second formula.

For the fixed-error converse use simultaneous success at least $1-e_1-e_2$ below $1/2$, and the separate-state bounds below one. To attain the intersection at exactly $1/2$, split **only the clean messages**. Choose separate-state trials approaching the desired pair and equalize their lengths by independent repetition. In Section 7.2 use the two different clean laws for the two respective lists, but the same check matrices. The expected sum of the two discarded masses still tends to zero, so one choice works for both. The forward and backward packet construction gives one full payload book with the required rate; state $i$ need only handle its own retained clean book. Restrict the clean books to equal sizes and distinguish them by a fixed prefix. In each state its matching half works without error. If the clean alphabet is a singleton simply fix that input. $\square$

For sharpness take constant questions, the full clean alphabet of two free answer bits and $m=2$. The common region has $R_0+2R\le2$, $R\le1$, since $H(T)\le h_1+h_2$ and independent equal-entropy bits attain the boundary. Each state separately allows $(1,1)$. At this pair simultaneous success has exponent $1/2$, whereas optimal minimum state success is exactly $1/2$ at every length. Indeed put $q'=2^n$. The at most $q'$ correctly decoded clean records form cells of a row-column array. The largest row and column degrees sum to at most $q'+1$, so the smaller is at most $q'/2$. By the decoder count of Section 7.1 the corresponding state's success count is at most $q'$ times that degree. Take $q'/2$ records on each of a row and a column avoiding their intersection, and subtract the respective fixed mask. This attains the bound.

### 7.7 Coarsening the clean output

Replace the observation of receiver 0 by **any** function $C=\phi(T)$, leaving the payload links unchanged. Equations (22) and Proposition 8.1 still hold with $H(C)$ in place of $H(T)$ in the rectangles. Indeed the converse and the success proof now use $H(J_0)=H(C)$ on successful tuples, with $T$ still determined by $J_0$. In Section 7.2 test typicality of the **output** word: each retained output fiber has mass at most $2^{-N(H(C)-\delta)}$. Choose one successful input per retained output. This gives the requisite number of distinct clean messages, including for the two separate clean books at error $1/2$. The upper bounds in (23) persist, but neither equality there nor (24) follows for a coarsening.

**Proposition 8.2.** The region at worst-state average error $1/2\le\zeta<1$ is computable, even after coarsening. In a single state, write $D'=(Q,A)$ and $\Delta=\log m-R$. Its region is the union over one-letter laws on $E$ of
$$
0\le R\le\log m,\qquad
0\le R_0\le\min\{H(C),\,H(Q)+H(C\mid D')+\Delta\}.
$$
For necessity use $H(C)-H(A\mid Q)=H(Q)+H(C\mid D')-H(D'\mid C)$ on words, drop the last subtracted term and average coordinates as in (24).

For sufficiency fix a rational joint type of $(C,D')$ arising from an input law. At compatible lengths each clean word of this type has $N'$ neighbors of the joint type; each question word has $B'$ possible answers of the prescribed pair type. Sample $K'=\min(B',\lfloor2^{n\Delta}\rfloor)$ answers without replacement independently for each question word. As in (25), the surviving degree of a clean word has mean $\mu=N'K'/B'$ and second moment at most $\mu+\mu^2$. By Cauchy–Schwarz at least a fraction $\mu/(1+\mu)$ of the clean type class can be covered in one realization. Choose one compatible input per covered output. Its uniform law has conditional answer entropy at most $\log K'$. The clean class, $N'$ and $B'$ have normalized log sizes approaching $H(C),H(D'\mid C),H(A\mid Q)$. Thus the retained clean rate is at least
$$
H(C)+\min\{0,H(D'\mid C)-(H(A\mid Q)-\Delta)^+\}-o(1),
$$
which gives the claimed minimum. Use the coarsened rectangles and approximate arbitrary laws by types. Grids as in (25) compute each $K_i$. For two downward closed sets the intersection is precisely the set of coordinatewise minima of pairs of points, one from each. Taking all such minima of two finite sup-norm nets costs at most the larger error. Apply Proposition 8.1. $\square$

#### 7.7.1 A common payload code for any finite set of states

Write $\mathrm{PC}_k$ for a finite input alphabet $E$ with clean observation $C=\phi(T)$ and $k$ projections $D_i=(Q_i,A_i)$ of $T\in E$. The common payload link in state $i$ outputs $(Q_i,U+A_i)$ as before, with the same cyclic modulus $m$. Call the case $C=T$ literal. A nonempty subset $S\subseteq[k]$ specifies which states must decode. The clean receiver has no state.

**Theorem 8A (unconditional).** The common zero-, maximal- and average-error region $K_S$ for vanishing error is the closure of the union over $n$ and laws on $E^n$ of
$$
0\le R_0\le H(C^n)/n,\qquad
0\le R\le\log m-\max_{i\in S} H(A_i^n\mid Q_i^n)/n .                    \tag{25a}
$$
The simultaneous success exponent for these states is $\operatorname{dist}_1((R_0,R),K_S)$. Moreover finitely many modes, each with its own clean trial law and its own required set $S$, can use **one payload codebook** at any common payload rate in the corresponding rectangles, in closure, when the decoders know the mode.

**Proof.** The conditioning argument of Proposition 8.1 applies to every required state, with $H(J_0)=H(C^n)$ on success. It gives the same exponent bound and converse. The dummy-message construction there gives the reverse exponent once we prove zero-error achievability. We prove the multi-mode assertion, which includes the one-mode case.

First make the trial lengths equal by independent repetition. In the construction of Section 7.2 use the **same** invertible matrix $L_j$ at digit $j$ for all mode-state pairs. Each pair uses its own conditional list and its own prefix of $d_{ij}$ rows, calculated from its mode's law. There are finitely many pairs, so the expectation of the sum of the discarded masses tends to zero. Fix matrices for which every mode retains the desired mass, using the output typicality and one representative per output as in Section 7.7.

Order the transformed payload symbols $L_jU_j$ first by digit, then by row. For a given mode-state pair a row is *good* if its index exceeds $d_{ij}$. It can be decoded for every retained clean word and **every assignment of payload symbols**, given all preceding payload symbols but none of the later ones. Indeed, invert the previous digit transforms to recover the lower payload digits. Subtract these from the lower received digits modulo the product of their radices to recover the lower answer digits and the carries. The supplied prefix of the current transform now reveals the answer check, so list recovery yields the answer digit and hence the full payload digit. The sum of the good row widths in this mode and state is at least
$$
N(n\log m-h_i)-\sum_j(2N\delta+\log p_j).
$$
Convert the rows to bits by using $B'$ independent copies in parallel and injecting $\lfloor B'\log p_j\rfloor$ bits into the $B'$ symbols at each row. Good bits retain the ordered decoding property. The normalized loss per row is less than $1/B'$. Modulus one needs no rows.

**Ordered alignment.** On an ordered binary list of length $l>0$ index the mode-state requirements by $s$, with good sets $G_s$. Take $a$ minimizing $|G_a|$. For any other requirement $b$ take two copies. Match, in increasing order, all positions of $G_a\setminus G_b$ of the first copy to as many positions of $G_b\setminus G_a$ of the second. There are enough by minimality. Interleave the copies by processing both sets of unprocessed predecessors before each matched pair and preserving the two orders elsewhere.

At a pair of positions with sets of good requirements $P,Q$, replace the old inputs by $u\oplus v,v$ and order the new bits as $u,v$. Their good labels can be taken to be $P\cap Q,P\cup Q$. A decoder in the intersection recovers both old bits, hence $u$; given $u$, either old bit gives $v$. Once both new bits are supplied the two old bits are available for later prefixes. Thus the property is preserved before any bits are fixed.

Every good count doubles. The defect $|G_i\setminus G_j|$ for any two requirements at most doubles: the number good for $i$ on each compared pair is unchanged and the number good for both cannot decrease. For $a,b$ each comparison removes one defect from the two copies together, so the **normalized** defect halves. Cycle through all $b\ne a$. After $t$ cycles the common good fraction is at least
$$
\frac{|G_a|}{l}-2^{-t}\sum_{b\ne a}\frac{|G_a\setminus G_b|}{l}
$$
in terms of the original sets. Freeze the remaining positions to known zeros. Every required decoder now recovers all free bits by induction. The same payload encoder works for every mode, with independent clean selections in the copies. Let $t,B',N$ grow and $\delta$ decrease. This proves the theorem. $\square$

#### 7.7.2 Fixed error is a fractional covering problem

Let $K(\zeta)$ allow a limit superior of worst-state **average joint** error at most $0\le\zeta<1$. The maximum over states is taken after averaging over messages. For a rate pair $x$ put $\mathcal F(x)=\{\varnothing\ne S\subseteq[k]:x\in K_S\}$. Define
$$
c(x)=\max_{\pi}\min_{i\in[k]}\sum_{S\ni i}\pi_S ,
$$
where $\pi$ ranges over probability vectors on $\mathcal F(x)$, and put $c(x)=0$ for the empty family.

**Theorem 8B (unconditional).** $K(\zeta)=\{x:c(x)\ge1-\zeta\}$. In particular this is a finite union of closed intersections of regions $K_S$, not an instruction to take their convex hull. If $1-1/k\le\zeta<1$ it equals $\bigcap_iK_{\{i\}}$ and is uniformly computable, including for coarsened clean outputs.

**Proof.** Associate to each message tuple the subset of states in which it is jointly successful. Take a convergent subsequence of the resulting distributions on subsets. Every nonempty $S$ of positive limiting mass has simultaneous success bounded away from zero on this subsequence, so $x\in K_S$ by the exponent bound. This remains true for rate lower limits by downward closure. Move any empty-set mass to a used nonempty set. Every state then has coverage at least $1-\zeta$.

Conversely take one mode per set of positive weight. By Theorem 8A use separate clean books with one common payload book at rates approaching $x$. For positive clean rate restrict the clean books so the respective proportions of clean messages tend to $\pi_S$: a total size no larger than the smallest book suffices, with integer rounding. Send a fixed-length prefix identifying the mode to the clean receiver using two distinct clean outputs. For each nonconstant $D_i$ also reserve prefix positions with payload symbol zero and two clean letters distinguished by $D_i$. Receiver $i$ can then read the mode from its projection. A constant $D_i$ needs no mode: subtract the known mask and invert the common payload encoder, which is injective by the zero-error guarantee in any required state. The payload encoder never needs to know the mode. Repeat inner blocks **within one mode for the entire transmission**, then pad, so the prefix overhead vanishes and each state's success is at least its limiting coverage. On an axis fix the unused input; if the clean output is constant only the payload axis is possible. This proves the characterization, including equality at the cutoff.

There are finitely many candidate families of subsets. For each admitting a cover of the prescribed quality, all points in the intersection of its $K_S$ qualify. This gives the stated union. Positive marginal success requires all singleton constraints. Conversely equal mass $1/k$ on the singletons suffices in the stated upper-error regime. Apply Proposition 8.2 to each singleton and take coordinatewise minima of their nets. $\square$

The family itself matters. Any nonempty downward family of nonempty subsets not containing $[k]$ is realized at $(1,\log m)$ in a literal channel. Give the clean sender one bit $b_F$ for each inclusion-maximal allowed set $F$. Use constant questions; mask $i$ lists exactly the bits with $i\notin F$, using a sufficiently large common modulus. All masks together determine the clean word. An allowed set can vary one bit invisible throughout the set. For a forbidden set its masks together determine the input, so $H(T^n)\le\sum_{i\in S}h_i$ rules out the point even in closure. The full family is realized by a bit visible in all questions and constant masks. For maximal sets $\{1,2\},\{1,3\},\{2,3\},\{4\}$, probabilities $(1,1,1,2)/5$ give coverage $2/5$. Assigning the same weights to the four **states** bounds the coverage above by $2/5$, since every allowed set has at most this weight. The transition is at error $3/5$.

**A computable structural case.** Suppose $C=T$ and all $D_i$ define the same partition, with class index $D$. For each $S$, the single-state constraints of Proposition 8.2 for $i\in S$ hold with **one common one-letter law**, and this condition suffices. Necessity follows by averaging coordinate marginals. For sufficiency take a rational type and let $N_V$ denote the size of the induced type class for a variable $V$. Each $Q_i$ word has $d_i=N_D/N_{Q_i}$ preimages of type $D$, by coordinate permutations. Select a maximal set of $M$ such $D$ words subject to quota $b_i=\lfloor2^{n(\log m-R)}\rfloor$ above each question word in part $i$. Every unselected word meets a saturated question, and at most $M/b_i$ questions in part $i$ are saturated. Thus
$$
N_D\le M\left(1+\sum_{i\in S}d_i/b_i\right).
$$
Keep all $N_T/N_D$ completions of each selected word. Their uniform law has $h_i\le\log b_i$, and the clean rate approaches at least the minimum of $H(T)$ and the numbers $H(T\mid D)+H(Q_i)+\log m-R$. Apply (25a) and approximate laws by rational types. The same argument works with separate payload rates and moduli in P3. For rational $\zeta$, enumerate covering families by finite rational linear programming and take unions of intersections of the resulting computable regions.

#### 7.7.3 The lower-error regime

**Corollary 8C (under SC).** For each fixed $k\ge2$ and $0\le\zeta<1-1/k$, no uniform fixed-additive-error algorithm computes $h_{K(\zeta)}(1,2)$ or approximates the full region in either Hausdorff norm, even with literal outputs. For $1/2\le\zeta<1-1/k$ the support obstruction holds for every fixed rational $\lambda>1$ in direction $(1,\lambda)$.

**Proof.** Put $r_*=\lfloor1/(1-\zeta)\rfloor$. Then $1\le r_*\le k-1$ and $1/(r_*+1)<1-\zeta\le1/r_*$. Use $r_*+1$ essential states and duplicate states as necessary. When $r_*=1$, Proposition 8.1 and Corollary 8 suffice. Otherwise append $r_*-1$ free symbols $Z_j\in[B']$ to a two-state game record $T$, writing $T'=(T,Z)$ and $f=\log B'$. In states 1 and 2 leave the questions unchanged and encode $(A_i,Z)$ in the mask. In each additional state $j$ use a constant question and encode $(T,Z_{-j})$ in its mask. Take a large enough common power-of-two modulus. Receiver 0 sees all of $T'$.

Write $x=R_0$ and $y=\log m-R$. Every achievable point lies in all singleton regions and at least one pair region among essential states: the sum of their coverages exceeds one. Every additional singleton gives $x-y\le f$. For the core pair, on words,
$$
h'_i=h_i+H(Z\mid D_i)\ge h_i+H(Z\mid T),\qquad
H(T')-h'_1-h'_2\le\log L_n .
$$
For any pair involving an additional state $j$, its charge $H(T,Z_{-j})$ and the other state's charge, at least $H(Z_j\mid T,Z_{-j})$, together cover $H(T')$. Thus in all cases $x-2y\le\Gamma$. Conversely the core pair can fix $Z$ and use winning-set codes with full payload; each additional singleton may vary just its own $Z_j$ at full payload. Give these $r_*$ modes equal weights. Theorem 8B gives the point $(\min(\Gamma,f),\log m)$, and hence
$$
h_{K(\zeta)}(1,2)=2\log m+\min(\Gamma,f).
$$
Take $B'=q$ (the question-pair count of Section 7) for the untruncated value. Grouping and re-embedding cyclically as in Section 7.4 scales every $K_S$ by (25a), hence $K(\zeta)$ by Theorem 8B. This proves the first claims by refinement and (18).

For $\lambda>1$ the residual support after subtracting $\lambda\log m$ equals $f$ if $\Gamma\ge f$; if $\Gamma<f$ it is at most
$f-\min(1,\lambda-1)(f-\Gamma)$. Combine the two linear constraints above and $y\ge0$. Use the tagged game of Section 7.4 and take $f$ equal to its integer cut. **Equality is not detectable by numerical refinement.** Instead strict shortfall semidecides the low branch using a hypothetical solver and grouping, while the counts of the tagged game independently semidecide the high branch. The promise is strict, so one search terminates. This proves numerical hardness, not a prescribed margin. $\square$

#### 7.7.4 Which intermediate weights admit a prescribed gap?

For literal two-state PC and $1\le\lambda\le2$ there is an unconditional bound
$$
\Gamma\le h_{\rm PC}(1,\lambda)-\lambda\log m
\le\Gamma+(2-\lambda)\min_i\log|\mathcal A_i| .                         \tag{25b}
$$
Indeed full payload gives the lower bound, and $\lambda\max(h_1,h_2)\ge h_1+(\lambda-1)h_2$ in (22). Apply (21) and interchange the indices. The same argument for P3 in direction $(1,1,\lambda-1)$ has offset $\log m_1+(\lambda-1)\log m_2$ and uses only the second answer width. Under SC this already excludes a uniform fixed-error algorithm with $\lambda\in(1,2)$ **part of the input**: make the error in (25b) arbitrarily small using the visible width, and remove numerical error by grouping.

**Separate hypotheses G and GW.** G asks for an effective machine map to a nonempty bit-question game of total question width $w$ and integers $k_0,a>0$, $w\ge2k_0+a$, with $L_n>2^{(w-2k_0)n}$ at some finite length on halting, but $L_n\le2^{(w-2k_0-a)n}$ at every length on nonhalting. GW additionally requires
$$
k_0=16^j\ge2^{48},\qquad a=2^{-36}k_0,\qquad
\log|\mathcal A_2|\le(2^{2051}+2^{52})k_0<2^{2052}k_0 .
$$
The last condition is a **one-sided answer bound**. The proposed source is [the broadcast construction, (19) and Appendix B.3](../../broadcast-channel/manuscript/PAPER-BROADCAST-CHANNEL.md), if the entire second answer consists of four missing slots of $2d+b_0$ bits with $d=2^{2048}k_0$ and $b_0=2^{50}k_0$. A bound of $2^{k_0}$ bits on both answers would not suffice. We do not assume this extra interface elsewhere.

Under G the supports (23) have a prescribed gap of at least $a$ and a finite zero-error witness above the cut on the high branch. In Corollary 8C with $r_*>1$ take $f=w-2k_0$ for a gap of at least $\min(1,\lambda-1)a$ at fixed error. Under GW, **every fixed rational $\lambda\ge2-2^{-2089}$** gives a prescribed gap for literal PC and the indicated P3 direction, for each vanishing-error criterion and for zero error. Up to two the slack is less than $2^{-37}k_0=a/2$ by (25b); above two use the payload ceilings and the full-payload corner. Thus after offsets the high value exceeds $w-2k_0$, while the low value is at most $w-2k_0-a/2$. Choose power-of-two moduli and group enough copies for any prescribed absolute separation. These implications do not require clean-output coarsening.

### 7.8 When a protected game prefix gives a prescribed gap

The following results are conditional on more than SC. For a Boolean game $G$ on independent uniform bit questions $X,Y$ of widths $w_1,w_2$, put $w=w_1+w_2$. Let $\nu_j(G)$ be the maximum of
$$
\mathbb E\!\left[u(X^j)v(Y^j)\prod_{t=1}^j
 G(X_t,f_1(X^j)_t,Y_t,f_2(Y^j)_t)\right]
$$
over local word tables and nonnegative functions $u,v$ of second moment one. Write $v_j(G)$ for the maximum with both functions one, and take the empty value to be one.

**Premise W.** Given a machine, a horizon $T_*\ge1$ and a lower bound on $a$, suppose one can compute such a game and integers $k\ge1$, $a\ge4$ even and meeting that lower bound, with $w_i\ge 2k+a$, such that
$$
\nu_j(G)\le2^{-(2k+a)j}\quad
 \text{if }j\le T_*\text{ or the machine never halts};\qquad
\text{halting}\ \Longrightarrow\ \exists n:\ v_n(G)>2^{-2kn}.
$$
Call the upper-bound lengths protected. **Premise P** additionally supplies a projection $J(X,Y)$ onto $c=w-b$ bits, $b=2k+2$, such that on halting some pair of local tables at some length wins on a set projecting onto **every** $c$-bit output word of that length. A count of wins alone does not imply P.

For precision, the proposed weighted input is the estimate in [the broadcast construction, (16), Appendix A](../../broadcast-channel/manuscript/PAPER-BROADCAST-CHANNEL.md), not its conclusion about broadcast capacity. One sufficient extra interface for P is the following honest strategy. At each site two positive ports are paired by a fixed routing with negative ports. The players copy complementary slots so the two ends of each edge check the identical equation
$$
 U\cdot W'+W\cdot U'+F_\ell(U,U')=0
$$
over $\mathbb F_{2^k}$ with two nonempty vector slots per variable. The first question supplies slot 1 of $U$ at negative ports and the second supplies slot 1 of $W'$ at positive ports. Edges use disjoint question coordinates; honest labels and routing do not depend on these entries. Delete one basis bit of the first field element in the indicated $U$ slot at each negative port, and the entire first field element of the indicated $W'$ slot at each positive port. This deletes $2+2k$ bits per site. Set the missing bits to one. Each equation now has nonzero slope in its one missing field element, so the clean sender can solve all equations separately. The local tables still use full questions. This proves P given that interface, not the existence of the required machine reductions.

**Matching the modes.** For $d\le\min_i w_i$ let each local answer select active or idle, requiring equal tags. On active use $G$; on idle require the first $d$ bits of the questions to agree and allow arbitrary idle answers. Call this game $H$. If $\nu_j(G)\le2^{-dj}$ for $j\le n$, then $v_n(H)=2^{-dn}$. Indeed partition the local question spaces by the two schedules of active positions, with cell probabilities $\alpha_S,\beta_S$. Only identical schedules contribute. Freeze the idle questions and apply the weighted bound on the active positions to the two cell indicators divided by their conditional second-moment norms. A zero norm contributes zero. The result is at most $2^{-d|S|}$ times the product of the norms. The idle agreement test has row and column means $2^{-d(n-|S|)}$, so Cauchy–Schwarz under this test bounds the average by $2^{-dn}\sqrt{\alpha_S\beta_S}$. Sum by Cauchy–Schwarz; all idle attains equality. The upper argument also works with nonnegative active payoffs.

**Literal projections under W.** Take $d=2k+a$, $D=d-b=a-2$, give each idle answer $D$ free bits $z_i$, and embed each tagged answer alphabet in a cyclic group of size $2^\ell$, assigning idle values $0,\ldots,2^D-1$. At every protected length $j$ the count for $H$ is $2^{j(w-d)}$. Thus (23) equals $2\ell+w-d$ on nonhalting, while a finite all-active code exceeds this by more than $a$ on halting. This gives a prescribed gap with exact agreement of the normalized finite maxima through $T_*$. Equality of the limiting support to any specified positive level $j$ is $\Pi^0_1$-complete under W: choose $T_*\ge j$ for hardness; strict improvement is witnessed by $L_n^j>L_j^n$. This says nothing similar about (24).

**Proposition 8.3 (under W and P).** Keep these inputs and payload receivers but give receiver 0 only
$$
C=\begin{cases}
 J(X,Y),&\text{active},\\
 (X,Y_{>d},z_1\oplus\pi(z_2)),&\text{idle},
\end{cases}
$$
where $\pi$ swaps the two halves of the $D$ bits. Both outputs have width $c=w-d+D$ and no mode flag. Put $(u,\omega)=((c,\ell,\ell),(1,1,1))$ for P3 and $((c,\ell),(1,2))$ for PC. Write $B^\Box=[0,u]$ and $K_D=B^\Box\cap\{r:\omega\cdot r\le\omega\cdot u-D\}$. For all three reliability criteria the region is $K_D$ on nonhalting and $B^\Box$ on halting. Each PC state individually has the full box on both branches.

**Proof.** Individual caps follow from the clean output and payload input sizes. At every protected length the count bound of Section 7.1 gives the cut, since $2\ell+w-d=\omega\cdot u-D$. On halting choose one winning completion per visible word using P. The payload decoders subtract the answers given by the local tables. This attains the top of the box at zero error.

In idle mode vary $X,Y_{>d}$ freely. Fixing both $z_i=0$ sacrifices $D$ clean bits. Alternatively vary just $z_i$ freely and restrict payload $i$ to multiples of $2^D$, sacrificing $D$ bits there instead. Dropping the low bits decodes it. For PC vary the low halves of both $z_i$: the swapped XOR is injective and the common payload uses multiples of $2^{D/2}$. This sacrifices just $D/2$ payload bits. Each separate state can instead vary only the other mask, attaining the full box. These variations also show that the two interfering partitions are incomparable. The stated one-use points generate $K_D$ by time sharing and downward closure: the deficit $D$ can be allocated to any one coordinate, and $D\le\min_j u_j$. Repetition gives the same downward convex hull at every protected length. $\square$

The **ordinary** compound sum now differs by $D/2$ between branches, unlike the literal model. At allowed worst-state average error in $[1/2,1)$ the region is the box on both branches. More generally, for $v\ge0$,
$$
d_{H,\infty}(B^\Box,K_D)=D/\|\omega\|_1,\qquad
d_{H,2}(B^\Box,K_D)=D/\|\omega\|_2,\qquad
h_{B^\Box}(v)-h_{K_D}(v)=D\min_j(v_j/\omega_j).
$$
For support spend the deficit in the least expensive coordinate. For distance apply (18) at $\omega$; attain the bound at the top by subtracting the constant vector of entries $D/\|\omega\|_1$ or the vector $D\omega/\|\omega\|_2^2$, respectively. Taking coordinatewise minima with another box point cannot increase that point's required displacement.

Thus every strictly positive rational support and membership versus prescribed distance have one-instance gaps under W and P. Equality of the full region to the downward convex hull of one-use zero-error rates is $\Pi^0_1$-complete on deterministic three-user and two-state compound tables for each criterion. Indeed the finite hull is computable by enumerating codes, whose message sizes cannot exceed the input sizes. It is included, and strict enlargement is witnessed by strict excess in a rational support by separation. Enumerate finite codes for zero or maximal error. For average error use (1) with independent word laws for every sender and the minimum over states for each decoder: the same proof sums the expected error bounds over finitely many receivers and states. This proves enumerability of strict enlargement; Proposition 8.3 supplies hardness.

### 7.9 A relative gap only for modified projection models

**Additional width premise.** Require W and P with effectively arbitrarily large powers of 16 as $k\ge2^{48}$, and
$$
a=2^{-36}k,\qquad w_1=(8\cdot2^{2048}+2^{50})k,\qquad
w_2=(8\cdot2^{2048}+4\cdot2^{50})k,
$$
with fixed-length injective encodings of active answers in at most $2^k$ bits. This specifies the extra input suggested by [the broadcast construction, (19), Appendix B](../../broadcast-channel/manuscript/PAPER-BROADCAST-CHANNEL.md) and the honest strategy above. Neither W without width control nor SC supplies it.

Set $p=4k$, $\ell=2p+1$, $d=2k+a/2$, $D=d-b$, retaining $b,c$ and the clean observation of Proposition 8.3. Replace each payload by $(S,V)$ of $p,p+1$ bits. Receiver $i$ sees
$$
(Q_i,S,V\oplus\sigma_i(A_i,S)),\qquad
\sigma_i((0,z),s)=(0,\operatorname{pad}_p z),\quad
\sigma_i((1,A),s)=(1,f_A(s)).
$$
Idle bits are in the low positions. Over $\mathbb F_{2^p}$ use the padded answer bits as coefficients of powers $1,\ldots,2^k$. Distinct polynomials collide for a uniform argument with probability at most $\gamma=2^{-3k}$ by the root bound. The seed here is a **sender input**, not random channel noise. The idle codes still work with the sacrificed bits set to zero, and full-rate active decoding uses the observed seeds.

**Protected converse.** Work with three independent messages, using the virtual payload copies of Section 7.1 for PC. Condition on joint success of probability $s_*>0$ and use this conditional law below. For a record word $t$ and a seed word $s$ put
$$
K_i(t,s)=\Pr_{\widehat A_i\sim P_{A_i\mid Q_i=q_i}}
 \{\sigma_i(\widehat A_i,s)=\sigma_i(a_i,s)\},\qquad
Z_i(t)=\mathbb E_{s\ {\rm uniform}}K_i(t,s).
$$
The output determines message $J_i$ and mask $\sigma_i$ on success. Since $S_i$ is determined by $J_i$ and $T$ by $J_0$,
$$
\begin{aligned}
H(J_i\mid J_0)&\le H(S_i\mid T)+n(p+1)-H(\sigma_i\mid Q_i,S_i)\\
&\le n\ell+\mathbb E\log Z_i(T)+I(A_i;S_i\mid Q_i).
\end{aligned}
$$
For the first line, bound $H(J_i\mid J_0,S_i)$ by $H(J_i\mid Q_i,S_i,\sigma_i)$ and use the masked output width. For the second, replacing the conditional mask law by the image of $P_{A_i\mid Q_i}$ costs conditional divergence at most $I(A_i;S_i\mid Q_i)$ by log-sum. Thus the negative mask entropy is at most $\mathbb E\log K_i(T,S_i)$ plus this cost. At fixed $t$, log-sum bounds the seed entropy plus the expected log mass by $np+\log Z_i(t)$.

Let $W'$ record the questions, schedule and **idle** answers only. It determines $C$. Guess the two answer words independently from the indicated conditional laws. For both hashes to agree the schedules and idle answers must be correct. At an active site where the guesses fail $G$, at least one differs from the true answer, costing at most $\gamma$ under independent uniform seed resampling. Thus $Z_1(t)Z_2(t)\le F(W'(t))$, where $F$ averages the matching indicators times the product of the softened payoffs $G_\gamma=\gamma+(1-\gamma)G$ on active sites. In particular $F$ does not involve the hidden active answers. Hence
$$
H(C)+\sum_i\mathbb E\log Z_i(T)
\le H(W')+\mathbb E\log F(W')
\le\log\sum_{w'}F(w')\le nw+\log v_n(H_\gamma).
$$
Indeed at each question pair a guess pair specifies at most one schedule and idle answer pair, and idle questions must agree on their prefixes. Averaging over the guess tables gives the last bound for the matched-mode game with active payoff $G_\gamma$. Summing over hidden active answers instead could multiply the bound.

At every protected $j$ expand the product of softened payoffs over the subset using $G$. Freeze unused questions, apply W to the remaining subword with conditional second-moment norms, and average the two norms, each of mean at most one. All shorter lengths are protected. Thus $\nu_j(G_\gamma)\le(2^{-(2k+a)}+\gamma)^j\le2^{-dj}$, since each summand is at most $2^{-d-1}$. The matching argument bounds the preceding display by $n(w-d)$. Finally
$$
\sum_i I(A_i;S_i\mid Q_i)\le\sum_{i=1}^2 I(J_0;J_i)
\le\sum_{i=0}^2H(J_i)-H(J_0,J_1,J_2)\le-\log s_* .
$$
Use data processing, conditional subadditivity and the uniform product law before conditioning. With $H(J_0)=H(C)$ this gives $M_0M_1M_2s_*^2\le2^{n(c+2\ell-D)}$. In PC set $M_1=M_2=M$ and use $s_*\ge1-e_1-e_2$. This proves the same box dichotomy for vanishing error and zero error, without asserting a general region formula for seed-dependent masks.

Here $2^{-38}k\le D=a/2-2\le p$, $D$ is even, and $c+2\ell=(2^{2052}+5\cdot2^{50}+14)k<2^{2053}k$. Therefore $2\delta(c+2\ell)<D/3$ for $\delta=2^{-2094}$. The two possibilities are separated by more than twice the allowed error even at relative tolerance $\delta$ for P3 sum, PC support $(1,2)$ or coarsened PC sum. The same holds for Hausdorff error $\delta$ times the true region's diameter in either norm, since both diameters are at most $c+2\ell$. This conditional result concerns neither the literal projections nor an ordinary two-user IC.

## 8. A switch giving only an exact threshold

The next reduction is independent of the four-choice argument. It explains why a strict excess witnessed at an unknown length is not in itself a numerical lower bound.

**External hypothesis MX.** Assume an effective machine reduction to games with $u$-bit and $v$-bit questions $x,y$, answers $a,b$, a legal answer pair at every question pair, and an integer $k\ge0$, $v>2k+1$. Put $K=2k+4$. Require the following two statements:

* On nonhalting, at every length $l$ and for every fixed pattern of ordinary and transposed copies, arbitrary local word tables win at most fraction $2^{-Kl}$ of the mixed question pairs. Transposition interchanges both question and answer roles.
* On halting, some length $n_*$ admits two fixed tables with at least $2^{(v-2k)n_*}$ winning $y$ words for **every** $x$ word.

This requires both mixed orientations and a per-word completeness guarantee. Neither follows here from a strict cut on one-orientation average success. In fact take $u=v=K$ and require $a=y,b=0$. For an unmixed length $n$ the first player must guess all $Kn$ hidden bits, giving fraction $2^{-Kn}$. With one ordinary and one transposed copy each player can guess the hidden $y$ by the visible $y$ from the other copy, winning with probability $2^{-K}$ rather than $2^{-2K}$. The difference also affects the entropy comparison below: with independent uniform $V,W$, set $x=V$ and $y_1=y_2=W_1$. For patterns $01,10$ the respective conditional mask entropies are $K,0$, since only the former leaves $W_2$ unknown.

**Proposition 9 (conditional switch transfer).** Under MX it is undecidable whether the following ordinary rational two-user IC has sum equal to its explicit integer baseline or strictly greater. The proof gives no effective lower bound on the excess.

Let $m=u+v,\ c=K,\ d=c+2k+2$. Sender 1 supplies a legal record $(x,a,y,b)$, freely selectable fields of widths $u,v$ denoted by $V,W$ and a bit $T$ (arbitrary dependence is allowed in a code). Sender 2 supplies a switch bit $C$, a group pad $P$ of size $2^p$ sufficient to inject either $(V,a)$ or $(W,b)$, and $c$ bonus bits. Receiver 1 sees $(V,W,T\oplus C,Z)$ where $\Pr(Z=1\mid C=1)=1$, $\Pr(Z=1\mid C=0)=2^{-d}$, independently across uses. Receiver 2 sees $C$, the selected question $x$ or $y$, and $P$ plus the corresponding injected mask, with $x$ selected at zero. It sees the bonus at zero and a constant at one. This is a sender input, not an external state.

The baseline $B_*=m+1+p+c$ is attained at the all-zero switch: send free $V,W,T$, set $x=V$ and select a fixed legal record as a function of $x$. Receiver 2 then knows the mask. On words let $S=C^n$, $Q_s$ select the questions and $M_s$ the masks, and put $\delta=nm-H(V,W)$ and $h_s=H(M_s\mid Q_s)$. The two informations minus $nB_*$ are at most
$$
I(S;Z^n)-c\,\mathbb E|S|-\delta-\mathbb E h_S .                          \tag{26}
$$
Indeed the first information is at most $H(V,W)+n-H(S\mid Z^n)$ and the second at most $H(S)+np+c(n-\mathbb E|S|)-\mathbb E h_S$. The bounds are attained for any fixed record/string and switch laws by taking $T$, pads and bonuses independent uniform. Equation (1) applies.

In the low case let $D$ be the differing positions of two patterns $s,t$ and $F$ the rest. On $F$ the selected questions $Q_F$ and selected extra strings $B_F$ have the same total width $L_F$. With $E_D$ the full records on $D$,
$$
H(V,W)\le m|F|-L_F+H(Q_F)+H(E_D\mid Q_F)
                  +H(B_F,V_D,W_D\mid Q_F,E_D).
$$
Use $H(Q_F)\le L_F$. Apply (21) given $Q_F$ to the mixed game on $D$, using $s$ and $t$ to pick the two sides. This bounds the record term by $(m-K)|D|+\sum_{j=s,t}H(A_{j,D}\mid Q_j)$ for the selected answers there. If $B_j$ denotes all extra strings selected by pattern $j$, the last term is at most $\sum_{j=s,t}H(B_j\mid Q_j,A_{j,D})$ by subadditivity and dropping conditions. The two pairs of terms total at most $h_s+h_t$. Thus $\delta+h_s+h_t\ge K|D|$.

For independent copies of $S$, writing $p_i=\Pr(S_i=1)$, this implies $\delta+\mathbb E h_S\ge K\sum_i p_i(1-p_i)$ by averaging, dividing by two and using $\delta\ge0$. Memorylessness gives $I(S;Z^n)\le\sum_i\min(dp_i,h_2(p_i))$: use average row divergence to the zero row or input entropy. For $p_i\le1/K$ we have $K(1-p_i)\ge K-1>d-c$; otherwise $cp_i\ge1$. Thus (26) is nonpositive and the sum equals $B_*$. If the mixed soundness bound is supplied on both branches only through some horizon, the same proof gives exact equality of the independent-input block sum optima through that horizon, not of HK.

In the high case repeat the witness to a sufficiently large multiple $n$ of $n_*$. Assign the $y$ words independently and uniformly to $2^{n(v-2k-1)}$ bins. The probability that some $x$ misses a bin among its winning neighbors is at most $2^{n(u+v-2k-1)}\exp(-2^n)<1$. Fix a successful assignment. Use independent uniform $V,W$, set $x=V$ and choose a winning $y$ in the bin indexed by the first $n(v-2k-1)$ bits of $W$. Use the witness tables. Then $\delta=h_{0^n}=0$ and $h_{1^n}\le n(2k+1)$ because $y$ identifies the bin and its own answer. Set $S=1^n$ with probability $\xi$ and $0^n$ otherwise. At this fixed length,
$$
\lim_{\xi\downarrow0} I(S;Z^n)/\xi
=D(P_{Z^n\mid1^n}\Vert P_{Z^n\mid0^n})=nd .
$$
In fact subtract the mixture divergence to the zero row from $\xi nd$; the subtracted term is $O_n(\xi^2)$ by Taylor expansion at a full-support law. Since $d-c-(2k+1)=1$, (26) is positive for small enough $\xi$ with the attaining pads.

For switches constant across an entire block, however, the per-use excess is at most
$$
\frac1n\max_\xi\{h_2(\xi)-cn\xi\}=\frac1n\log(1+2^{-cn}),
$$
by binary divergence to the distribution proportional to $(1,2^{-cn})$. The supremum restricted to these synchronized laws is computable by finite optimization and effective truncation, since the baseline is available at every length. Still, under MX, testing strict excess for this restricted supremum or for the unrestricted channel is $\Sigma^0_1$-complete: the witness above is synchronized and strict lower bounds can be enumerated by (1). The tail bound is **not** a converse for arbitrary patterns. The mixed-orientation hardness construction itself is not asserted here.

## 9. Boundaries and open questions

**Injective interference.** In the [solvable deterministic class, conditions (5)–(6) and Theorem 1](https://ieeexplore.ieee.org/document/1056466) one has $V_j=g_j(X_j)$, $Y_i=F_i(X_i,V_j)$ and $V_j$ recoverable from $(X_i,Y_i)$. The cited average-error characterization is single-letter and effective by convexifying its finite entropy tuple and using (2). For a full table the structural hypothesis is equivalent, at each receiver, to the partition of the interfering alphabet by equality of outputs being independent of the fixed own input. Necessity follows from factorization and recovery; for sufficiency use the common equivalence-class index. In (6) flip one positive bit private to choice $a$, leaving the registry and negative tables alone. At receiver 2 this changes the output for selector $a$ but not for a different selector. No relabeling repairs the partition. Each individual PC state, by contrast, has recoverable cross statistic $D_i$. A common such statistic for both states would require identical partitions by $D_1,D_2$, hence comparable projections covered by (25).

**Gaussian approximation.** The [one-bit approximation theorem, Definition 1 and the region bounds](https://arxiv.org/abs/cs/0702045v2) concerns scalar complex linear Gaussian ICs with power constraints. In its normalization the guarantee is per rate coordinate: after including the single-user axes and taking downward closure one loses at most one bit from each coordinate, hence at most two bits in the sum. This is not a one-bit guarantee for arbitrary finite tables. Grouping also leaves the scalar model. No Gaussian or zero-error Gaussian conclusion is drawn here.

**Relative versus additive error.** For any two-user table let $D_i$ be the largest single-user capacity of marginal $i$ with the other input fixed to a single letter, and $D=\max_i D_i$. For average and maximal error,
$$
D\le C_\Sigma\le D_1+D_2\le2D .
$$
Send only one message for the lower bound; single-user average error can be made maximal by deleting the worse half of the messages. This coding is also in HK, so $D\le H_1\le C_\Sigma^{\rm av}$. For the upper bound reveal the independent other word to each receiver and apply the chain rule and memorylessness, giving at most $nD_i$ bits for user $i$. The interval includes the zero-error sum on deterministic tables, where $D_i$ is the log of a largest image size. The $D_i$ are computable by (2) and point-to-point optimization. The interval has width $\min_iD_i\le\log\min\sigma$, giving a linear additive upper bound to compare with Section 6.8.

The computable real $\sqrt{D(D_1+D_2)}$ estimates every positive sum in this interval within a multiplicative factor $\sqrt2$; $4D/3$ estimates it within relative error $1/3$. Any slightly looser rational-output guarantee is effective, since $D=0$ is decidable by testing equality of the pertinent rows. In particular, for supplied positive rational thresholds $u>2l$, the promise $C_\Sigma\ge u$ versus $C_\Sigma\le l$ is decidable: distinguish $D\ge u/2$ from $D\le l$. Grouping preserves ratios.

**A limitation of the probe construction.** For (6) write $k_S=2g$ and $k_U=gh$. Even without a perfect action there are one-use zero-error codes of sums $B-k_S$ and $B-k_U$. First freeze both selector lists to a known constant and, for every first input, fill each negative table so its one requested projection equals the corresponding positive read. This is possible even for failure labels because each projection consists of distinct positions. Alternatively drop $U$ and take $R=S$, so neither receiver needs any probe relation.

There is also a code of sum $B-b$ whenever the Boolean predicate accepts a bit vector marking every freely trivial word fixed. This qualification is necessary for the following construction; an input admitting no such vector is recognizably impossible. Use a finite action moving every nontrivial tested word **at every vertex**. To construct it, for each reduced nonempty word make a path through distinct points, orienting edges according to inverses. For each generator its prescribed edges give a partial bijection: successive inverse letters would be the only possible conflicts. Complete each partial bijection on those points. The word acts nontrivially since it moves the first point to the last. Take the tuple of these permutations in the product of the finite groups, one factor per word, and use the regular action of the generated finite group in traversal order. Every tested nonidentity now acts without fixed points. If there are none, use one point.

Freeze all challenges to zero, color the actual endpoints as in Section 2.2 and record their true entries, but report the accepting bit vector. Every claimed move changes color; every claimed fixation passes because all challenges agree. The matching thus works and only $b$ free bits per use were lost. In this case
$$
0\le B-C_\Sigma^0\le\min(b,k_S,k_U).
$$
Even without the qualification, $(B-C_\Sigma^0)/B\le2/(F+h+4)$ for (6). The analogous bound uses $\log q$ in place of two and $2\log q$ in place of four in Proposition 3.2. This explains why reducing the table widths while leaving them unbounded does not by itself yield a fixed relative hardness gap.

**Not established.** For ordinary two-user ICs the results do not give arbitrary-precision hardness on one fixed alphabet shape, a particular table with a noncomputable capacity real, or hardness at any fixed relative tolerance. Fixed noise per physical bit in Section 6.6 is not a fixed probability of replacing an entire output word by a uniform word. The exact complexity of literal PC supports between weights one and two, and the external game constructions SC, W, P and MX, are not settled by this paper.

## Appendix A. Other consequences of the counting lemma

For comparison we give the two non-IC transfers of the same game quantity. Neither is an input to Theorems 1, 4 or 5. This appendix uses vanishing average error.

### A.1 A private broadcast bound

We use the following constant-cloud [private-message binning bound](https://arxiv.org/abs/1006.5166). For any law $(V_1,V_2)\to X\to(Y_1,Y_2)$, nonnegative rates satisfying
$$
R_i\le I(V_i;Y_i),\qquad
R_1+R_2\le I(V_1;Y_1)+I(V_2;Y_2)-I(V_1;V_2)
$$
are achievable in closure. Here is a proof. For strict inequalities choose nonnegative list rates $b_i$ with $R_i+b_i<I(V_i;Y_i)$ and $b_1+b_2>I(V_1;V_2)$. At length $k$ approximate the auxiliary joint law by a joint type supported on its support. For each message of each user independently draw $2^{kb_i}$ words, rounded up, uniformly from the respective marginal type class. A pair has the chosen joint type with probability $2^{-k(I(V_1;V_2)+o(1))}$ by multinomial counts. The indicators for distinct pairs in the selected lists are pairwise independent, even with a shared index: the conditional success probability is constant for any fixed marginal word. The mean number of such pairs tends to infinity and its variance is at most its mean. Select one if available, then generate inputs conditionally by the prescribed memoryless kernel.

The true marginal pairs with the outputs are typical with probability tending to one by concentration within each joint-type cell. Words in competing message lists are independent of the output. For a fixed typical output, the fraction in a jointly typical conditional type is at most $2^{-k(I(V_i;Y_i)-o(1))}$ as the tolerance tends slowly to zero, by the same type counts and polynomially many types. Union bounds and averaging fix the lists and encoder choices. Closure yields the boundary; on an axis the single-user bound suffices by data processing.

**Proposition A.1.** For the game of Section 7 encode each answer $A_i$ injectively in $d_i=\lceil\log|\mathcal A_i|\rceil$ bits. A single transmitter chooses a legal record $T$ and two payloads $B_i$ of widths $p_i$. Receiver $i$ observes
$$
O_i=(Q_i,S_i,B_i\oplus S_i A_i),
$$
where $S_i$ is a fresh independent uniform binary $p_i$ by $d_i$ matrix. With $\kappa_i=\log(1+(|\mathcal A_i|-1)2^{-p_i})$, the private sum capacity satisfies
$$
0\le C_{\rm BC}-p_1-p_2-\Gamma\le\kappa_1+\kappa_2 .
$$

**Proof.** On a block take a uniform won record of maximizing tables and uniform independent payloads. Each $(Q_i,B_i)$ is locally recovered. Using these pairs as auxiliaries in the preceding bound achieves their joint entropy, $n(p_1+p_2)+\log L_n$. This step does not require the won set to be a rectangle.

For the reverse let $M_i$ be the independent messages and $Z_i$ the masked payload word. We claim
$$
H(Z_i\mid S_i,M_i,Q_i)\ge H(A_i\mid M_i,Q_i)-n\kappa_i .
$$
Given the message and questions, draw a dictionary assigning a payload word to each answer word according to its conditional law, independently of the true answer and seeds. Using its entry for the true answer preserves the marginal law in the claim. Given dictionary and true answer, a rival differing in $l$ letters collides with probability at most $2^{-p_i l}$ over the matrices: each differing position applies independent fair rows to a nonzero difference. Summing gives expected list size at most $(1+(|\mathcal A_i|-1)2^{-p_i})^n$, including the true word. Conditional entropy of the answer after seeing dictionary, masked output and seeds is at most the logarithm of this expectation by concavity. With the dictionary fixed the masked word is a function of the answer and seeds. Apply the chain rule and remove the dictionary from the conditioning of the masked-word entropy to get the claim.

Thus $I(M_i;O_i)\le n(p_i+\kappa_i)+H(Q_i)-H(D_i\mid M_i)$. Independence gives
$I(D_1;D_2)\le I(D_1,M_1;D_2,M_2)\le H(D_1\mid M_1)+H(D_2\mid M_2)$.
The remaining sum $H(Q_1)+H(Q_2)-I(D_1;D_2)$ is exactly the left side of (21). The decision bound proves the result. $\square$

Under SC, increasing the payload widths effectively makes the error arbitrarily small, giving numerical hardness by comparison with the strict cut. Grouping excludes any uniform finite additive error on general broadcast laws. The same applies to a cognitive IC in which the sender knowing both messages controls the entire broadcast input and the other input is ignored.

### A.2 Saturation of a two-relay diamond

Let $W$ be a private broadcast law with marginals $W_1,W_2$. Its average-error region depends only on the marginals, by the union bound. Use $W_1W_2$ as the first hop to two separate relays. Relay $i$ sends an index $J_i=f_i(Y_i^n)$ with at most $2^{nc_i}$ values on its own noiseless link. A single destination must recover one source message from both indices; there is no direct link. Call the capacity $D_W(c_1,c_2)$. Sending the preceding block's indices during the next block implements strict causality: for block error $p_n\to0$ use $k_n$ blocks with $k_n\to\infty$ and $k_np_n\to0$, so both total error and the one-block overhead fraction vanish.

**Proposition A.2.** For the closed broadcast region,
$$
D_W(c_1,c_2)=c_1+c_2\quad\Longleftrightarrow\quad
(c_1,c_2)\in\mathcal C_{\rm BC}(W).
$$

**Proof.** From a broadcast code split the source message into the two independent messages and forward the two local decisions, approaching boundary rates from below. The link sizes bound the sum. Conversely, along a saturating sequence, data processing and the decision bound give
$$
n(c_1+c_2)-o(n)\le I(X^n;J_1,J_2)\le H(J_1,J_2)\le n(c_1+c_2).
$$
In particular $H(J_i)\ge nc_i-o(n)$ and $H(J_i\mid X^n)=o(n)$. Draw **fresh** outputs $\widetilde Y_1^n,\widetilde Y_2^n$ from $W^n$ given the input, independently of the indices conditional on that input. We show $H(J_i\mid\widetilde Y_i^n)=o(n)$.

For fixed input $x$ and index $j$ of positive joint mass the divergence of the original output law conditioned on $(x,j)$ from $W_i^n(\cdot\mid x)$ is $-\log P(j\mid x)$, since the index is deterministic. Section 2.1 couples these two words with mean mismatch fraction, after averaging, at most $\sqrt{(\ln2)H(J_i\mid X^n)/(2n)}=o(1)$. The old word determines $j$, and the second marginal is fresh even given $(x,j)$. Describing the mismatches as in (2), with concavity over positions, proves the entropy assertion. This argument is needed only for each pair marginal separately. It does not assert small whole-word decision error for the old index.

Use $(J_1,J_2,X^n)$ as auxiliaries and input in A.1 on a superletter. Freshness gives the required Markov chain. The individual bounds are at least $nc_i-o(n)$ and the sum bound is
$H(J_1,J_2)-\sum_i H(J_i\mid\widetilde Y_i^n)\ge n(c_1+c_2)-o(n)$.
Take closure, using only the nonzero arm on an axis. $\square$

An arbitrary-precision diamond oracle would compute the broadcast sum **without** testing real equality. Use a rational grid of mesh $h$ on a square bounded per coordinate by $\lceil\log|\mathcal X|\rceil$, including the origin. Discard points when certified diamond upper bounds fall strictly below the link sum. Precisely the infeasible points eventually disappear. The largest surviving sum plus $2h$ is always an upper bound by rounding both coordinates down. In parallel enumerate lower bounds from A.1 on every block and rational auxiliary law. These converge: the independent messages of any reliable code give admissible auxiliaries whose bounds approach the code rates by the decision inequality. Continuity permits rational approximation. Since the grid is finite, the two bounds eventually differ by less than $3h$. A saturation decision algorithm suffices as well. Rational link budgets can be grouped by a common denominator. Grouping the same first hop and scaling both budgets multiplies capacity by the grouping factor by flattening and padding. Thus numerical broadcast hardness alone excludes every uniform fixed-additive-error diamond solver and a saturation decision algorithm.

### A.3 Why this is not a single-relay proof

Take $X=(A,B)$ binary in each coordinate. One observer sees $X$ and the other sees $Y=(K,L_K(X))$ for uniform independent $K$ selecting $A,B,A\oplus B$. If the first observer is a relay with a one-bit link to the second, the capacity is two. For a codebook of $\lfloor2^{n(2-\delta)}\rfloor$ distinct words chosen uniformly without replacement, randomly bin into $2^n$ bins and forward the bin. Each $Y^n$ is compatible with $2^n$ inputs. The expected number of rivals in the true bin is at most
$$
2^{n(2-\delta)}\frac{2^n-1}{2^{2n}-1}2^{-n}\le2^{-n\delta}.
$$
Pipeline blocks and take closure; input entropy gives the converse. Without the link the capacity is one by uniform input and the single revealed bit.

In the corresponding broadcast problem the point $(1,1)$ is impossible. For every upstream $V$, any two of the three forms determine $X$, so $I(X;Y\mid V)=\frac13\sum_k H(L_k(X)\mid V)\ge H(X\mid V)/2$. With weak message $M$ expand $H(Y^n\mid M)$ and condition further at time $i$ on $X^{i-1}$. Past output randomness then drops by memorylessness and no feedback. The result is at least $n\log3+H(X^n\mid M)/2$. Since the strong message is independent and decoded from $X^n$, the two decision bounds imply $R_{\rm weak}+R_{\rm strong}/2\le1$. The destination's side information for interpreting a relay bin is not available to a separate broadcast receiver.

## Appendix B. Verification record

### B.1 Lean 4 cross-references

The mathematical proofs above do not rely on executable experiments. The following cross-references distinguish the declarations with recorded successful Lean 4 imports and client `#print axioms` results from the remaining proof obligations. They refer to the modules in the accompanying formalization, not to a formal proof of this entire paper.

| Manuscript | Module | Declaration in its namespace | Checked content | Limit of the correspondence |
|---|---|---|---|---|
| Sections 1, 5 | `IC.Defs` | `IC.DetIC2.primrec_of_table`, `IC.DetIC2.computable_iff`, `IC.ICCode.avgJointError_eq_zero_iff` | Effective deterministic tables, product codes, joint average error and its zero set | Not the information formula (1) |
| Sections 1, 5.3 | `IC.Defs` | `IC.ICCode.inICCapacityRegion_of_zeroError`, `IC.icZeroErrorSumCapacity_le_icSumCapacity`, `IC.ICCapacityRegionUncomputable.noComputableICAlphabetFamily` | Finite zero-error attainment implies average achievability; a uniformity implication | The last declaration takes region uncomputability as a hypothesis |
| Sections 5.1, 5.3 | `IC.Defs` | `IC.ICCode.primrec_zeroError`, `IC.isCompact_icCapacityRegion`, `IC.exists_approximatesICCapacityRegion`, `IC.exists_fixedICAlphabetProgram`, `IC.noComputableICAlphabetFamily_iff` | Finite checking, compactness, rational nets and the distinction between fixed dimensions and computable generation | Nonuniform existence at a fixed positive tolerance does not compute the family |
| Section 2.1 | `IC.RegistryCoupling` | `IC.Registry.sequential_pinsker`, `IC.Registry.sequential_coupling` | Sequential transport and the uniform-word entropy-deficit bound in bits | The arbitrary product target used in Appendix A is proved in the text |
| Section 2.2 | `IC.Registry` | `IC.Registry.primrec_rawLabel`, `IC.Registry.yes_model`, `IC.Registry.yes_all_agree` | Effective labels and the model matching fixed before the challenges | The formal label index is zero based; (5) uses the index plus one |
| Lemma 2 | `IC.Registry` | `IC.Registry.repair_matching`, `IC.Registry.expected_collisions`, `IC.Registry.no_mismatch` | The $16\alpha N$ bound for a fixed matching, a finite probability space and an all-model soundness hypothesis | The fixed-size and conditional versions are proved here, not inferred by conditioning on labels |
| Lemma 3 | `IC.FourColor` | `IC.FourColor.coincidence_expansion`, `IC.FourColor.degree_two_energy_lower`, `IC.FourColor.four_color_small`, `IC.FourColor.four_color` | For $N>0$ and normalized nonnegative kernel rows, the quadratic lower bound, small-collision estimate and (16) | Not the linear improvement of Section 4.4 or the subsequent matching argument |
| Section 4.1 | `IC.FourColor` | `IC.FourColor.four_color_observable` | A four-valued observation of a stochastic kernel, as for $R_j$ | No independence of different ports is required |

The reported axiom dependencies for these declarations are contained in `propext`, `Classical.choice` and `Quot.sound`. The registry development uses a weighted subgroup test, with a chart padded through the maximum query depth. `IC.Registry.halting_registry_reduction` uses `K2.FA.halting_reduction`. That interface is distinct from the explicit source conversion and loss parameter in Section 2. In particular no fixed numerical value of the external constant $C$ is inferred from the formalization.

The assembly targets `IC.ChannelAndConverse` (channel and block converse) and `IC.MainTheorem` (grouping and computability) are not counted as completed end-to-end proofs here. A definition of an uncomputability predicate is not a proof of that predicate. No Lean certificate is claimed for the HK extensions, the positive-channel arguments, the projection regions, the switch or Appendix A.

### B.2 Independent finite checks

The following pairs have separate implementations and require no generated fixture. Run each file separately as `python3 -B -I -O <file> --replay`. They use explicit failures rather than optimizable assertions. Discrete comparisons use integers or exact rationals; where logarithmic enclosures are needed, the checks use native `libmpfr.so.6` at 256 bits with outward rounding to multiples of $2^{-80}$. Small rational gaps themselves are not rounded to that grid.

| Proof location | Finite scope | Replay A | Replay B |
|---|---|---|---|
| Sections 2–4 | Registries, selector kernels, probe geometry, entropy charges, derangements | [`IC/MainTheorem.lean`](../../lean4/IC/MainTheorem.lean) | Lean 4 kernel |
| Sections 3.4, 4.4 | Rare label fibers, cut comparison, quadratic projection, linear stability and both choices of width | [`IC/MainTheorem.lean`](../../lean4/IC/MainTheorem.lean) | Lean 4 kernel |
| Sections 4.3, 5–6 | Isometries, noise, register exchange, two-use code, split optimization and gap selection | [`IC/MainTheorem.lean`](../../lean4/IC/MainTheorem.lean) | Lean 4 kernel |
| Sections 6.6–6.8 | Fixed physical noise, logical swaps, mode bounds, noisy register exchange, packing and scaling | [`IC/MainTheorem.lean`](../../lean4/IC/MainTheorem.lean) | Lean 4 kernel |
| Sections 7.1–7.5 | Winning counts, cyclic codes, type sampling, tags and the two model changes | [`IC/MainTheorem.lean`](../../lean4/IC/MainTheorem.lean) | Lean 4 kernel |
| Sections 7.6–7.9 | State successes, the half-error example, sampling, schedules, projections, masks and box distances | [`IC/MainTheorem.lean`](../../lean4/IC/MainTheorem.lean) | Lean 4 kernel |
| Sections 3–6, 8 and Appendix A | Conditional information charges, grouped margins, outer-code damage, mode bounds, rare switches, masks and fresh observations | [`IC/MainTheorem.lean`](../../lean4/IC/MainTheorem.lean) | Lean 4 kernel |

For example the last pair checks entropy inequalities by count products versus conditional likelihood products, the switch by output entropy versus row likelihood ratios, and the fresh observation by explicit coupling versus binary prefix variations. These checks concern finite instances and inequalities. They cannot certify the quantifiers over all blocklengths, the existence of a machine reduction, or any of FA, SC, W, P and MX.
