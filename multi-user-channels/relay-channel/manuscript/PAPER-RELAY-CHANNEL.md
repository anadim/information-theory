# Capacity gaps for a strictly causal relay and saturation of a two-relay diamond

**Abstract.** A strictly causal relay that learns nothing about the message can still be essential for communication. We construct a finite memoryless channel in which the relay observes independent random tables. High information rate forces one nearly consistent matching of their uses, even if the relay never forwards a table intact. Under an effective finite permutation-action gap hypothesis, neither ordinary nor zero-error capacity admits a uniform algorithm of any fixed finite additive accuracy. For ordinary capacity this holds even on strictly positive dyadic tables. At fixed alphabet sizes, by contrast, ordinary capacity is continuous and a program exists for each fixed positive error. Under the same hypothesis, optimality of direct transmission, full or partial decode-forward and compress-forward is individually and simultaneously $\Pi^0_1$-complete even without relay self-interference. Unrestricted cut-set equality has the opposite hardness direction. We also prove that, for two separate relays with individual bit budgets, the last cut is attained exactly at the rate pairs in the closed private broadcast region. Quantitative bounds transfer broadcast sum noncomputability to the diamond without an equality oracle. We distinguish this input from the stronger hypotheses used for a proportional gap or a fixed shape at varying precision. Giving one observer its entire word instead of a bounded index changes the saturation criterion.

## 1. Models and results

All alphabets are finite and nonempty. Algorithms receive entire tables with exact rational entries. Rates, entropies, divergences and logarithms are in bits unless $\ln$ is written. Operational messages are uniform and, when there are two, independent. The source has no feedback. Relays have only their specified observations, not the message or any additional assistance. Random choices internal to a code can be fixed by averaging its error. This does **not** fix the channel noise. We use vanishing average error and rates in the closure: for each tolerance and every sufficiently large blocklength there must be codes within that tolerance in rates and error.

In the **ordinary relay channel** a single message $M$ determines the source word $W^n$. At use $i$ the relay sends $T_i=f_i(X^{i-1})$, and the channel draws the relay observation $X_i$ and destination observation $Y_i$ from one joint law $P(x,y\mid w,t)$ independently of the past given the current inputs. The destination decodes from $Y^n$. Write $C$ for the supremum of rates achievable with vanishing average error and $C_0$ for the supremum of $n^{-1}\log|\mathcal M|$ over finite zero-error codes. Repetition with resets gives $C_0\le C$. Expurgation gives the same $C$ with vanishing maximal error in this one-message model. Full support means **every joint entry** is positive.

In the **primitive diamond** one source sends one message through a memoryless first hop to two separate relays. Each sends a bounded index to a common destination, which has no direct observation. No cooperation precedes compression. This is not the reverse diamond. Nor is it a **primitive single relay**, in which one of the two observations goes directly to the destination and only the other is rate limited.

The following table separates mathematical reductions from their hardness inputs. FA is the finite-action input of Section 2. Section 10 states the numerical broadcast input BC and a separate fixed-shape input F. Section 11 states a sufficient strict-cut game hypothesis SC and a width-controlled game input WG. We do not assume these follow from FA. The ordinary finite-alphabet coding theorems used below are specified where applied.

| Model and restrictions | Quantity | Comparison | Conclusion | Hardness input |
|---|---|---|---|---|
| One strictly causal relay, dyadic, correlated outputs | $C,C_0$ | $B$ versus at most $B-\eta$; powers amplify | No uniform fixed additive error; strict rational lower cuts are $\Sigma^0_1$-complete | FA |
| Same construction, NO test | List success at blocklength $n$ | Exponential decay above $B-\eta$ after subtracting list rate | Finite-block bound, not a strong converse at the unknown capacity | Test loss promise only |
| One relay, strictly positive dyadic joint law | $C$ | Intervals separated by any prescribed additive gap | Same numerical obstruction; here $C_0=0$ | FA for hardness |
| One relay, positive dyadic, no self-interference | Equality to direct, full DF, partial DF or CF (separate or pooled constraints) | Simultaneous equality versus an arbitrarily large excess, even with any fixed cut shortfall promised | Each equality, their conjunction and equality to their maximum are $\Pi^0_1$-complete | FA for hardness |
| One relay, dyadic | $C=C_{\rm cut}$ | Equality on halting; effective shortfall otherwise | $\Sigma^0_1$-hard, not co-enumerable; in $\Pi^0_2$ | FA for hardness |
| One relay, positive, destination cut active at every optimizer | $C=C_{\rm cut}$ | Equivalent to partial DF attaining the cut-set bound | Co-enumerable on this promise; decidable with a promised fixed shortfall off equality | None |
| One relay, dyadic, no self-interference | At least one of full DF, CF and cut-set is exact | With equality or a fixed shortfall promised at the cut | Complement is complete for differences of enumerable sets on the promise | FA for hardness |
| One relay, positive dyadic, independent fresh tape | Cut-set shortfall | Strictly positive but arbitrarily small versus arbitrarily large | Promise undecidable; not a reduction to equality | FA |
| One relay, two independent two-bit packets | Operational capacity versus (17) on every power | $C=3$; best normalized grouped CF is $\tfrac12\log40$ | Strict separation persists under a positive reset | None |
| Two separated relays, product first hop | Last-cut shortfall $\Delta$ | $\Delta=0$ iff the budget pair is broadcast-feasible | Quantitative two-sided distance bounds | None |
| Same, lists or a bounded transcript | Full-grid success exponent | Positive exactly outside the broadcast region without assistance | List size and transcript count multiply the success bound | None |
| Positive dyadic product first hop, equal positive integer pipes | Capacity, full-grid exponent and last-cut saturation | Strictly smallest last cut at a known input; capacity may allow a fixed finite conference rate | No uniform fixed additive error; saturation not co-enumerable | BC |
| Masked product diamond, even identical additive arms up to input relabeling | Ordinary capacity; also zero error before smoothing | Saturation versus eventually unbounded shortfall | No uniform fixed additive error; saturation not co-enumerable | SC |
| Product diamond, even relabeled additive arms, equal integer pipes | Ordinary capacity, even after positive dyadic smoothing | Saturation versus a proportional gap | No relative error $2^{-2095}$ | WG |
| Two relabeled additive arms, two 17-bit pipes | Ordinary capacity at identical optimized cut values | $34$ versus at most $34-\tfrac12\log(8/3)$ | The input permutation alone can change saturation | None |
| Positive dyadic product diamond, shape $(236519936,34,34)$, pipes $(4,4)$ | Ordinary capacity | $8$ versus $8-\rho_e$ or less | One query at instance-dependent precision, not a constant gap | F |
| One primitive relay, product observations, orthogonal pipe | Direct capacity plus pipe rate | Saturation iff partial decode-forward attains this value | Fixed-shortfall promise decidable; the broadcast test fails | None |
| One primitive relay, arbitrary observation coupling | Sequences with $H(J\mid X^n)=o(n)$ | Rate versus partial decode-forward | No asymptotic excess over the computable marginal benchmark | None |
| Ordinary relay, any fixed four alphabet sizes | $C,C_0$ | Any one fixed positive additive tolerance | Nonuniform approximation programs exist; $C$ is continuous even at boundary tables | None |
| Unmodified four-probe family and its powers | $C,C_0$ | Fixed multiplicative tolerance | An algorithm exists for each such tolerance; not a uniform precision scheme | None |

Here DF denotes decode-forward and CF compress-forward. The exact optimizations, including the convention for pooling constraints, are in Section 5. The class $\Sigma^0_1$ consists of computably enumerable sets, $\Pi^0_1$ is its complement class, and $\Pi^0_2$ means a universal quantifier followed by an existential quantifier over a decidable predicate. Completeness uses computable many-one reductions; for a promise, the reduction must always produce promised inputs and the decision or enumeration procedure is required to be correct only there. A numerical algorithm of error $E$ must return a rational within $E$ on **every** input in the class, for a common finite $E$. Requested precision instead takes a positive tolerance as part of the input. A test of exact equality can fail to be decidable even when requested precision is computable; a reduction to equality alone is not a numerical gap.

**Organization.** Sections 2-4 prove the ordinary relay gap for a given finite test. Sections 5-6 turn it into computational lower bounds. Section 7 is an independent, exactly solvable example. Sections 8-10 prove the diamond equivalence and its numerical consequences; Section 11 supplies separate game-to-diamond reductions. Sections 12-13 identify what fails for one orthogonal pipe, for relative error and for fixed alphabets. Section 14 specifies the finite checks and the scope of the formal results.

### Two elementary tools

For a fixed deterministic block relay policy the map from $W^n$ to $Y^n$ is an ordinary finite channel. Consequently

$$
C=\sup_{n,f,P_{W^n}}\frac1n I(W^n;Y^n). \tag{1}
$$

Indeed, repeat the block with the relay reset and use the resulting memoryless channel. For clarity, on any such channel $P_{B\mid A}$ take independent random codewords of length $k$ from $P_A^k$ at rate $r<I(A;B)$. Decode a unique word whose information density $\log(P_{B^k\mid A^k}/P_{B^k})$ exceeds $k(r+\delta)$, with $0<\delta<I(A;B)-r$. The true word passes with probability tending to one by the law of large numbers. Under the independent word-output law the likelihood ratio has mean one, so a union bound costs at most $2^{-k\delta}$ for the other words. Fix a codebook and pad the unused suffix of an arbitrary length. Conversely, data processing and the error-indicator bound
$(1-P_e)\log|\mathcal M|\le I(M;Y^n)+1$ give the upper bound: given the decision, describe the error bit and, only on error, the message.

In particular any block trial, not necessarily reliable or uniform, has $I(M;Y^n)\le nC$ when it uses a valid policy. Independent relay randomization is harmless by revealing its seed for this bound. Enumerating all blocklengths, policies and rational input laws with certified lower estimates of the information makes $C$ uniformly lower semicomputable. The same holds for $C_0$ by enumerating finite codes and checking disjoint output supports. The obstruction is not finite-level optimization.

We will also use the following **product coupling**. For $P$ on a word of length $l$ and product law $Q=\prod_i Q_i$, one can couple $U\sim P$ and $V\sim Q$ so that

$$
\mathbb E d_H(U,V)\le\sqrt{l(\ln 2)D(P\Vert Q)/2}\le\sqrt{lD(P\Vert Q)}. \tag{2}
$$

Given both pasts, maximally couple $P(U_i\mid U^{i-1})$ to $Q_i$. The second conditional marginal is always $Q_i$; the first is unchanged. The mismatch probability is total variation. Pinsker's inequality in bits, Cauchy-Schwarz and the relative-entropy chain rule give (2). For a uniform alphabet of size $k$, $D(P\Vert Q)=l\log k-H(U)$. A coupling with actual mean mismatch fraction $u$ also gives
$H(U\mid V)\le l[h_2(u)+u\log k]$ on a common $k$-symbol alphabet: describe the mismatch indicators and then the changed symbols, using concavity of binary entropy $h_2$. Both arguments work conditionally, with the square root averaged by concavity.

## 2. The finite-action input and a test of a fixed wiring

**FA.** Effectively associate to a machine finitely many words in permutation generators and their inverses, a Boolean predicate on their fixation bits at a common vertex, and a rational $0<\eta\le1$. A model assigns permutations of a nonempty finite set. On halting there is a model passing at every vertex (YES); on nonhalting every model fails at a fraction at least $\eta$ of the vertices (NO).

Here is the exact external interface behind FA. [arXiv:2501.00173v1, Theorems 1.1 and 2.31](https://arxiv.org/html/2501.00173v1#S2.Thmtheorem31) supplies effective tailored games, with a perfect $Z$-aligned permutation strategy commuting along edges versus synchronous quantum value at most $1/2$. [arXiv:2408.00110v1, Sections 1.1, 1.3, 6.1 and 7](https://arxiv.org/html/2408.00110v1#S7.Thmthm3), specifically Definitions 6.5 and 7.1 and Theorem 7.3 in the convention of Corollary 7.5, supplies the associated finite subgroup test: perfection gives a perfect finitely described strategy, and loss $d$ of any such strategy gives a quantum strategy of loss at most $C_* \lambda^4 2^{6\lambda}d$, where $\lambda\ge1$ is the maximum answer length and $C_*$ is universal. If all answers are empty, the game value is computable by the finite sampler alone; in that degenerate case use the corresponding constant predicate.

Fix an integer $K_*\ge\max(1,C_*)$ once and for all. The nonhalting loss is at least $(2K_*\lambda^4 2^{6\lambda})^{-1}$; a universal integer majorant suffices for existence of a computable reduction, not for specifying a practical table size. The finite challenge sampler can be unrolled, as can the finitely many branches of the membership tests. A finitely described strategy chooses a uniform vertex of a finite permutation action and queries its stabilizer. Membership is precisely fixation. Conjoin all positive-probability challenge predicates on the union of their word lists. Perfect finite success implies success at every vertex for every supported challenge; the fraction failing the conjunction dominates the average challenge loss. Reverse word order if necessary to use traversal order. This explains the import, including its effective gap; we do not reprove the two external theorems. Exact finite satisfiability without a loss bound would not suffice.

**Theorem 1 (finite-action reduction).** Given any test as in FA with loss parameter $\eta$, one can compute a dyadic ordinary relay law and an integer $B$ such that

$$
\begin{array}{ll}
\mathrm{YES}: & C_0=C=B,\\
\mathrm{NO}: & C_0\le C\le B-\eta .
\end{array} \tag{3}
$$

The relay observes a fresh uniform letter independent of both inputs. Let $\theta_n$ be the minimum failure fraction of the original test on exactly $n$ points. For $0\le d\le1$,

$$
I(M;Y^n)\ge n(B-d)
\quad\Longrightarrow\quad
\theta_n\le\tfrac23(d+5\eta/128). \tag{3a}
$$

This holds for every finite message distribution, even if the relay input word is an arbitrary function of the entire random tape, but not of the message. The reduction as an implication about a given test is unconditional. We give both the elementary challenge-coupling proof of a smaller gap $\epsilon$ and the two-order argument giving (3a); the smaller gap already suffices for every hardness application below.

### A clock

Add a generator $c$. In traversal order replace each $a$ by $a c^{-1}$ and each $a^{-1}$ by $c a^{-1}$, without cancelling letters. Write $\mathcal W$ for the new list and $g$ for the new generator count. In any new model the old action is recovered by taking $c^{-1}\circ a$ for the original generator. Thus NO is preserved. In YES, lift the original model to $q\ge2$ layers. Every generator advances one layer cyclically; $c$ leaves the old coordinate alone, and each $a$ applies its old permutation. Every substituted letter returns to its original layer with the correct action. The clock is in the code design, not a channel state: only the edges from the last layer to the first go backwards in transmission order.

### Local labels

Put

$$
s=1+|\mathcal W|+\sum_{v\in\mathcal W}|v|,\qquad
\alpha=\frac{\eta}{32gs},\qquad
\epsilon=\left(\frac{\eta}{16s}\right)^2 .
$$

Choose $b\ge1$ integral with $s2^{-b}\le\eta/8$. A use represents a vertex. It has a positive and a negative port for each generator. A generator-preserving bijection from positive to negative ports gives $g$ permutations, from tails to heads.

The source provides a $b$-bit challenge $z$, a registry $\mathcal R$ with one (challenge, paint) pair for every distinct suffix of a tested word including the empty word, and one claimed fixation bit per word. Include the empty suffix even for an empty list. There are $2|\mathcal W|+1$ paints. Check that the empty challenge is $z$, the bits pass the predicate, a claimed fixed word has the root challenge in its entry, and a claimed moving word has paint different from the root's. A successful label contains its generator and the following list, in the same predetermined order on both sides of a prospective $a$-edge $i\to j$:

$$
\begin{array}{c|cc}
\text{suffix}&\text{positive at }i&\text{negative at }j\\ \hline
av&\mathcal R_i(av)&\mathcal R_j(v)\\
a^{-1}v&\mathcal R_i(v)&\mathcal R_j(a^{-1}v).
\end{array}
$$

On failure all ports get exceptional labels identifying generator and sign, distinct from ordinary labels and never equal across signs. Number the finite catalogue $1,\ldots,L$, padding to $L\ge2$. All these operations are local to the source letter.

In YES, join each vertex to every distinct tested endpoint by an undirected edge. Each word permutes vertices, so the maximum degree is at most $2|\mathcal W|$. Greedy coloring with the available paints separates every moved endpoint from its root. Fill the registry with the actual endpoint data. For **every** challenge vector the matched labels agree, even on wrap edges.

**Fixed-wiring lemma.** Give each port $P\ge1$ copies, all repeating its label. Let $N=gnP$ be the number of ports of either sign after copying. In NO, for every fixed bijection of the copies, if the challenge word satisfies $H(Z)\ge nb-n\epsilon$, then the number $D_{\rm bad}$ of unequal linked labels satisfies

$$
\mathbb E D_{\rm bad}\ge16\alpha N. \tag{4}
$$

The wiring may depend on the code and its distribution, not on the realized message. Registries and claims may depend on the entire message.

**Proof.** First take $P=1$. Keep all same-generator links and complete the remaining partial bijections generator by generator before sampling a message. Deleted links were necessarily bad, so this cannot increase the count. In the resulting model at most $sD_{\rm bad}$ roots fail locally or encounter a bad link on a tested path. A failed root has a bad outgoing port. At a given word step, the map taking a root to the traversed tail (or head for an inverse) is a permutation, so at most $D_{\rm bad}$ roots are affected. At every other root the suffix equalities propagate the word entry to the actual endpoint's empty entry. A fixed word cannot be reported moving. Reporting a moved word fixed requires equal challenges at distinct vertices.

For each fixed word permutation the expected number of such moved collisions under independent uniform challenges is at most $n2^{-b}$. Changing one challenge changes at most two comparisons. By (2) the true challenges can be coupled to uniform ones with mean distance at most $n\sqrt\epsilon$. The expected total collision count is therefore at most
$sn(2^{-b}+2\sqrt\epsilon)\le\eta n/4$.
Thus the true failure fraction of the repaired model is at most $s\,\mathbb E D_{\rm bad}/n+\eta/4$. In NO at least $\eta n$ roots fail, giving $\mathbb E D_{\rm bad}\ge3\eta n/(4s)=24\alpha gn$, more than required.

For arbitrary $P$, collapse the copies to obtain a $P$-regular bipartite multigraph on the original ports. Every subset on the left has at least as many neighbors by counting incident edges. The marriage theorem gives a perfect matching; remove it and repeat. Fix this decomposition before sampling. Summing the one-copy estimate over the $P$ matchings proves (4), including for wirings that mix copy numbers. $\square$

### A sharper obstruction from two reading orders

For a fixed replicated wiring let $\bar\theta$ be the mean failure fraction of its $P$ repaired actions. Undoing the clock gives $\theta_n\le\bar\theta$. For **any** challenge law,

$$
\frac32\bar\theta\le\frac{nb-H(Z)}n+2sg\,\frac{\mathbb E D_{\rm bad}}N . \tag{4a}
$$

**Proof.** Fix a factor $\nu$ in the decomposition. Write $D_\nu$ for its mismatch count before repair, $F_\nu$ for the failure set after repair and $f_\nu=|F_\nu|$. For $i\in F_\nu$ let $J_i$ consist of the distinct tested endpoints other than $i$. These sets depend on the wiring, not on the message. Let $C_\nu(z)$ count roots in $F_\nu$ having the same challenge as some member of $J_i$. The path argument above gives $f_\nu\le sD_\nu+C_\nu(z)$ pointwise. Here each colliding root is counted only once.

Put $K=2^b$. Read the vertices in a fixed order. At a failing root $i$ let $A_i$ be the set of challenge symbols already seen at earlier members of $J_i$. Assign the next symbol $x$ conditional mass

$$
\frac{1+15\mathbf1_{\{x\in A_i\}}}{K+15|A_i|}.
$$

At nonfailing roots use uniform mass. This is a probability law since $A_i$ uses only the past. Write $L_+$ for its likelihood ratio against product uniform $U_K$ on all challenges, and $L_-$ for the ratio using the reverse order. Both have uniform mean one. At a colliding root the geometric mean of the numerator factors is at least four. The two sets of earlier neighbors partition $J_i$ before projecting to symbols. If $r$ counts nonempty words, then $3r\le s-1$ by the clock substitution. Thus the geometric mean of the two denominator factors in the likelihood ratios is at most

$$
1+\frac{15(|A_i^+|+|A_i^-|)}{2K}
\le1+\frac{15r}{2K}\le\frac{21}{16}<\sqrt2 .
$$

Consequently $(L_++L_-)/2\ge 2^{2C_\nu(z)-f_\nu/2}\ge 2^{3f_\nu/2-2sD_\nu}$. Average these likelihoods over the predetermined factors, obtaining $\bar L$ of uniform mean one. By concavity of the logarithm and $\sum_\nu D_\nu=D_{\rm bad}$,

$$
\log\bar L(z)\ge\tfrac32 n\bar\theta-2sD_{\rm bad}/P .
$$

This holds simultaneously for all local data at the given $z$. In particular, under uniform challenges the probability that **some** local data have $D_{\rm bad}\le u$ is at most $\min\{1,2^{2su/P-3n\bar\theta/2}\}$ by Markov's inequality. For the actual challenge law, $D(P_Z\Vert\bar L U_K)\ge0$ gives $nb-H(Z)\ge\mathbb E\log\bar L(Z)$. Division by $n$ proves (4a). There is no union bound over registries or matchings. $\square$

## 3. Four probes and a delayed code

Use the following integers and auxiliary scales. All ceilings can be computed by exact arithmetic, using bit length for $\ell$:

$$
\begin{aligned}
\ell&=\lceil\log L\rceil,& w&=4L,&
\tau&=\alpha/(64w),& \rho&=2^{-68}\tau^2,\\
m&=\lceil(w+2)/\rho\rceil,& J&=\lceil8(4+\ell)/\alpha\rceil,&
\zeta&=\alpha/[8(m+w)],&P&=\lceil(1+2\ell)/\zeta^2\rceil,\\
F&=J(4m+2w),& h&=J(m+w),&
B&=b+gP(2+h).
\end{aligned} \tag{5}
$$

The three perfect matchings on $\{0,1,2,3\}$ are $01|23$, $02|13$, $03|12$. Label $l$ assigns weights $(0,l,w-l)$ to them. An $F$-bit table starts with four private $Jm$-bit chunks at **label-independent positions**, one per symbol. Partition the remaining bits, in a fixed ordering, into a chunk per pair of each matching, of length $J$ times that matching's weight. The probe at $a$ reads its private chunk and its three incident pair chunks in that order, hence $h$ bits.

Two probes with the same label read $h+Jd_l(a,a')$ distinct positions in union, where

$$
d_l(a,a')=m\,\mathbf 1_{\{a\ne a'\}}+t_l(a,a').
$$

Here $t_l$ is zero on the diagonal; its three matching values off the diagonal are $(w,w-l,l)$, since distinct symbols share exactly their common pair chunk. Their sum is $2w$ and their unordered triple determines $l$, since $1\le l\le w/4$. A permutation $\sigma$ of the four symbols permutes the three matchings. For any labels $l,l'$ there is a matching on both of whose pairs

$$
t_l(a,a')-t_{l'}(\sigma(a),\sigma(a'))\ge\mathbf 1_{\{l\ne l'\}}. \tag{6}
$$

Indeed the three integer differences sum to zero and are not all zero for distinct labels. Take a largest one. For possibly different labels the union size is between
$h+Jm\mathbf 1_{\{a\ne a'\}}$ and this quantity plus $Jw$: only the private positions need align.

**Transition law.** The source chooses the local test data, two lists $S,R$ of $gP$ four-symbol choices each, and a free $gPh$-bit payload $U$. The relay input $T$ is a list of $gP$ tables. Draw $gP$ independent uniform fresh tables $X$ and give precisely $X$ to the relay. Concatenate the positive probes of $X$ selected by $S$ into $A$, and the negative probes of $T$ selected by $R$ into $D$. The destination sees

$$
Y=(z,S,D,U\oplus A). \tag{7}
$$

For each input pair every possible $X$ and the corresponding (7) have mass $2^{-gPF}$, all other joint outputs zero. This is a single finite dyadic transition matrix. The source controls **both** lists. Neither $R$ nor the labels nor the registry are separately output. The relay neither knows the message nor selects a probe of the current noise. Its input interacts with the source's hidden control. The outputs are correlated given both inputs; this is not a product-output channel or an orthogonal bit pipe. Equivalently, $X$ is an independent channel state known strictly causally at the relay, with both conferencing rates zero in the model of [arXiv:1102.0755v1](https://arxiv.org/abs/1102.0755v1).

**YES code.** Order the vertices layer by layer and preserve the copy number along each edge. Use all challenges and all positive choices freely. Fill truthful cyclic registries, and set each negative choice equal to the corresponding positive one. The source can do so from its own message. The relay sends the entire earlier table at the paired position in the next layer, with arbitrary first-layer inputs. Every table used this way is strictly in the past. By label and choice equality, each later $D$ chunk on a nonwrap edge is the corresponding earlier $A$ chunk. The matching is part of the code, so the destination can undo these pads without knowing the registry. Fix the last-layer payloads and use all others freely. The zero-error rate is $B-gPh/q$. Neither the table nor its alphabet depends on $q$ or the witness size. Let $q\to\infty$; attainment at a finite blocklength is not required.

## 4. The converse: one matching for all messages

### 4.1. The hidden controls cost entropy

Fix a deterministic length-$n$ experiment with arbitrary finite message law. Use capitals for whole words; thus $N=gnP$ and the tape consists of $N$ independent tables. In fact allow any fixed relay function of the full tape. For a fixed message $u$ denote its two reads by $A_u,D_u$. Each $A_u$ is uniform on $Nh$ bits. Consequently $H(Y^n\mid M)=Nh+H(D\mid A,M)$ and $H(Y^n)\le H(Z,S)+H(D\mid Z,S)+Nh$. Subtraction gives

$$
nB-I(M;Y^n)\ge
[nb+2N-H(Z,S)]+[Nh-H(D\mid Z,S)]+H(D\mid A,M). \tag{8}
$$

The omitted nonnegative slack is exactly $Nh-H(U\oplus A\mid Z,S,D)$. This proves the universal ceiling. For a strictly causal deterministic code the first relay input is constant, so the first $D$ packet has entropy at most $2gP+g\ell$. The second bracket is then at least $gP(h-2)-g\ell>0$ by (5): no finite zero-error block attains $B$. This startup argument is not used for a noncausal relay.

Suppose that $I(M;Y^n)\ge n(B-d)$ for $0\le d\le1$. Each deficit is at most $nd$. In particular $H(Z)\ge nb-nd$ and $H(S)\ge2N-nd$. We will not use the NO promise until the last step.

Let $\Lambda=(\Lambda^+,\Lambda^-)$ be all labels **before copying**. Given $R,\Lambda^-$ the law of $D$ is independent of $M$, because the relay tape and its transformation are independent of $M$. Thus

$$
\begin{aligned}
H(D\mid M)&\ge H(D\mid Z,S)-2N-gn\ell,\\
b_u&=H(A_u\mid D_u),\\
\beta:=\mathbb E b_M
 &=Nh+H(D\mid A,M)-H(D\mid M)\\
 &\le nd+2N+gn\ell\le(3+\ell)N\le(4+\ell)N .
\end{aligned} \tag{9}
$$

The first inequality charges $I(D;R,\Lambda^-\mid Z,S)$ by $H(R,\Lambda^-)$. The second and third deficits in (8) together cost at most $nd$. Treating $D$ as pure noise would miss a possible source-to-destination signal.

### 4.2. Comparing two messages on one tape

Evaluate messages $u,u'$ on the **same** fresh tape in a mathematical coupling. The relay input word is the same for both. By the chain rule

$$
H(A_u,A_{u'})\le H(D_u,D_{u'})+b_u+b_{u'} .
$$

The left side equals the positive union size in bits. The first term on the right is at most the negative union size, even if the relay tables are dependent nonlinear functions. Denote the two choices by $s,r$ and $s',r'$. Section 3 gives

$$
m\,d_H(s,s')\le m\,d_H(r,r')+wN+(b_u+b_{u'})/J . \tag{10}
$$

When the two label vectors agree, write $l_i,l'_j$ for their positive and negative labels repeated over copies. In that case the finer bound is

$$
\sum_i d_{l_i}(s_i,s_i')\le
\sum_j d_{l'_j}(r_j,r_j')+(b_u+b_{u'})/J . \tag{11}
$$

These are inequalities on message pairs; no physical decoder sees two trials.

Conditionally on each supported $\Lambda$, couple $S$ by (2) to a uniform product word $V$ on four symbols, then draw the rest of $M$ by its conditional law. This defines a **single** joint law of $(M,V)$ with $V$ independent of $\Lambda$. Since $H(\Lambda)\le2gn\ell$,

$$
\mathbb E d_H(S,V)
\le\sqrt{N(2N-H(S\mid\Lambda))}
\le N\sqrt{(d/g+2\ell)/P}\le\zeta N. \tag{12}
$$

This is why many choices share a label. Take any coupling of two uniform product words $V,V'$ and, given them, draw messages independently from the fixed kernels $M\mid V$ and $M'\mid V'$. Both one-copy marginals are preserved. By (9), (10), (12),

$$
m\,\mathbb E d_H(V,V')\le
m\,\mathbb E d_H(R,R')+(w+\alpha)N, \tag{13}
$$

because $2(m+w)\zeta+2(4+\ell)/J\le\alpha/2$. No equality of labels is assumed yet.

### 4.3. A stability lemma for four symbols

This is a randomized version of a stability problem for colorings of graph products; see [*Graph Products, Fourier Analysis and Spectral Techniques*](https://doi.org/10.1007/s00039-004-0478-3) for related background. We prove the quantitative estimate we use.

**Lemma.** For $N\ge1$, draw $V$ uniformly on $\{0,1,2,3\}^N$ and independently change each coordinate to a uniformly chosen different symbol to get $V'$. Apply the same randomized four-symbol kernel to each word, independently conditional on the pair, obtaining $C,C'$. If $p=\Pr(C=C')$, some coordinate $i$ and permutation $\sigma$ satisfy

$$
\Pr(C\ne\sigma(V_i))\le1024p\le 2^{32}\sqrt p . \tag{14}
$$

**Proof.** For $p\ge1/1024$ the bound is trivial. Otherwise let $F_a=\mathbf 1_{\{C=a\}}$, $f_a=\mathbb E(F_a\mid V)$, $\mu_a=\mathbb E f_a$. In a tensor orthonormal basis with constants and mean-zero functions in each coordinate, write $f_a^{=j}$ for the projection using exactly $j$ nonconstant coordinates. The transition is $-1/3$ on the one-coordinate mean-zero space, hence $(-1/3)^j$ on degree $j$. Conditional independence gives $p$ as the sum over $a$ of the inner products of $f_a$ with its transition average. Eliminate the degree-one masses using $\sum_a\mathbb E F_a^2=1$ to get

$$
p=\tfrac43\sum_a(\mu_a-1/4)^2+
\tfrac13\sum_a\mathbb E\mathrm{Var}(F_a\mid V)+
\sum_a\sum_{j\ge2}\big(1/3+(-1/3)^j\big)\|f_a^{=j}\|_2^2 .
$$

The last coefficients are at least $1/4$. For one color put $F_*=F_a$, $S_1=\sum_i G_i$ and $G=\mu_a+S_1$, where $G_i=\mathbb E(F_*\mid V_i)-\mu_a$. With $v_i=\mathbb E G_i^2$, $v=\sum_i v_i$ and $\delta_a=\mathbb E(F_*-G)^2$, orthogonality gives

$$
\sum_a\delta_a\le4p,\quad |\mu_a-1/4|\le\sqrt p,\quad
1/4\ge v=\mu_a(1-\mu_a)-\delta_a\ge1/8 .
$$

Here $\delta_a$ includes the conditional variance and the higher degrees. In particular, with $\mu=\mu_a$ and $\delta=\delta_a$, we have $7/32\le\mu\le9/32$, $\delta\le1/256$ and $v\ge3/16-\sqrt p/2-5p$.

Fix a coordinate $i$. Let $q_x=\mathbb E(F_*\mid V_i=x)$ and $\delta_x=\mathbb E((F_*-G)^2\mid V_i=x)$. Compare slices $x\ne y$ with all the other coordinates identical and with their prescribed conditional color laws. This is a separate comparison, not a change to the original collision experiment. The difference $D_*$ of the indicators is integer-valued, so $\mathbb E D_*^2\ge|\mathbb E D_*|$. The difference of their projections is the constant $q_x-q_y$. With $u=|q_x-q_y|$ this gives

$$
u(1-u)\le\mathrm{Var}D_*\le2(\delta_x+\delta_y)\le8\delta .
$$

Suppose every coordinate's range of conditional means is at most $1/2$. The preceding inequality makes each range at most $16\delta$, so $|G_i|\le16\delta$. Independence and centering give $\mathbb E S_1^3\le16\delta v$ and $\mathbb E S_1^4\le(16\delta)^2v+3v^2\le4v^2$: only fourth powers and products of two squares survive in the fourth moment. But $\mathbb E F_*S_1=v$. By Cauchy-Schwarz,

$$
v^2\le\mu\,\mathbb E(F_*S_1^2),\qquad
\mathbb E(F_*S_1^2)\le\mu v+\mathbb E S_1^3+\sqrt{\delta\,\mathbb E S_1^4}.
$$

The first bound uses $F_*^2=F_*$, the second $F_*=G+(F_*-G)$. They imply the contradiction

$$
\tfrac38<1-2\mu-\delta/\mu=v/\mu-\mu\le16\delta+2\sqrt\delta\le\tfrac3{16}.
$$

Some coordinate therefore has range greater than $1/2$. For each of its four symbols compare its mean with the farther extreme. Now $u\ge1/4$, so $1-u\le32\delta<1/2$, and then $1-u\le16\delta$. Thus $\min(q_x,1-q_x)\le16\delta$ for every symbol. Round at $1/2$ for this color. The four rounded indicator errors sum to at most $64p<1/16$. Each class has measure a multiple of $1/4$ within $64p+\sqrt p<1/4$ of $1/4$, hence selects one symbol in one coordinate. Two classes on different coordinates would overlap on measure $1/16$, impossible for approximations to disjoint classes with this total error. Identical singletons are excluded as well. The resulting permutation of one coordinate miscolors with probability at most $32p$ in this small-$p$ case, since a wrong color counts twice. This proves (14). $\square$

**An independent moment argument.** For comparison with the square-root version of (14), one can also get a linear bound from the degree-two projection $Q=\sum_{i\ne j}G_iG_j$ of $G^2-G$. Write $q_2=\mathbb E Q^2=2(v^2-\sum_i v_i^2)\ge2v(v-\max_i v_i)$. Since $F_*^2=F_*$,

$$
q_2^2=\big(\mathbb E[Q(G-F_*)(G+F_*-1)]\big)^2
\le2\delta\big(q_2+\mathbb E[Q^2 S_1^2]\big).
$$

In a sixth moment, equality partitions of the six indices without singletons have shapes $6,4+2,3+3,2+2+2$, in counts $1,15,10,15$. In $Q^2S_1^2$ the first two and the next two indices must differ within their pairs. For two blocks the first pair names both blocks, the next pair has two orders and the last two slots have two choices each: eight partitions. For three blocks exclude the two forbidden pairs, leaving $15-3-3+1=10$ partitions. Since $|\mathbb E G_i^j|\le v_i$ for $j\ge2$, each pattern costs at most $\sum_{i\ne j}v_iv_j=q_2/2$, times $v$ if there is a third block. Thus $\mathbb E[Q^2S_1^2]\le(4+5v)q_2$ and $q_2\le(25/2)\delta$. For $p<1/8192$ the best coordinate has squared prediction error $\delta+v-\max_i v_i\le51\delta$. Rounding costs at most twice this by $\min(t,1-t)\le2t(1-t)$. The sum of errors is at most $408p<1/16$, and $408p+\sqrt p<1/4$. The same disjointness argument yields error at most $204p$ in this range, hence $8192p$ for all $p$. This alternative does not require the slice comparison.

### 4.4. Three couplings, with different purposes

**Find coordinates.** Use the all-different coupling of the lemma in (13). Then

$$
\frac1N\sum_j p_j\le(w+\alpha)/m\le\rho,\qquad
p_j=\Pr(R_j=R'_j).
$$

The kernel for $R_j$ is the one induced by $M\mid V$. By (14) and concavity there are fixed predictors $\widehat R_j=\sigma_j(V_{i(j)})$ with total expected Hamming error at most $2^{32}\sqrt\rho\,N\le\tau N$. They depend on the unconditional law, not on a particular label vector.

**Repair duplicates.** Let $I$ be the missed positive coordinates. Change exactly these coordinates of $V$ by fixed derangements, using the same message kernels as in (13). The predictions are unchanged, so $\mathbb E d_H(R,R')\le2\tau N$. Thus $|I|\le(2\tau+\rho)N\le3\tau N$. Keep one representative for each used coordinate and reassign duplicate occurrences bijectively to $I$. This costs at most $|I|$ further errors. We now have one fixed bijection $j\mapsto i(j)$ with expected prediction error at most $4\tau N$.

**Compare labels.** Draw one $\Lambda=\lambda$ and an independent uniform $V$. At each paired $i=i(j),j$, select a matching from (6) for $l_i,l'_j,\sigma_j$. Replace $V_i$ by its partner in this matching to form $V'_i$. Conditional on every $\lambda$, both ideal words have uniform product marginals. This time use the kernels $M\mid(V,\Lambda)$ and $M'\mid(V',\Lambda)$. By (12) both full one-copy laws are still the original one, including their prediction-error bounds. The labels now agree **across the two trials**, not necessarily across a link.

Apply (11). Replacing the two positive words by their ideals costs at most $2(m+w)\zeta N$ in expectation; the two entropy charges cost $2\beta/J$. Hence

$$
\mathbb E\sum_i d_{l_i}(V_i,V'_i)
\le \mathbb E\sum_j d_{l'_j}(R_j,R'_j)+\alpha N/2 .
$$

Every positive distance includes $m$ since every symbol changed. Each actual negative distance includes at most $m$. Cancel this large part **before** replacing the negative symbols by predictions. The remaining $t$ terms cost at most $8w\tau N$ to replace. By (6),

$$
\mathbb E\#\{j:l_{i(j)}\ne l'_j\}
\le(\alpha/2+8w\tau)N=(5/8)\alpha N .
$$

Invert this fixed bijection. For the elementary argument at $d=\epsilon$, choose the perfect matching of least expected cost in its decomposition from Section 2. Its expected cost is at most $(5/8)\alpha gn$. Repair the generators and undo the clock. The resulting action on $n$ points fails on at most a fraction

$$
s(5/8)\alpha g+\eta/4=69\eta/256<\eta .
$$

In NO this is impossible; equivalently (4) contradicts the mismatch bound. For the sharper conclusion, at arbitrary $d\le1$ use (4a) on this very same wiring:

$$
\tfrac32\theta_n\le\tfrac32\bar\theta\le d+2sg(5/8)\alpha=d+5\eta/128 .
$$

This proves (3a). At $d=\epsilon\le\eta/256$ it gives $\theta_n\le11\eta/384$; even at $d=\eta$ it gives $\theta_n\le133\eta/192<\eta$. Thus in NO every trial has $I(M;Y^n)<n(B-\eta)$. The error-indicator bound gives (3), with no slack necessary for zero error. A randomized function of the tape independent of the message also satisfies the upper bound by conditioning on an independent seed. This proves Theorem 1. $\square$

**Parameter choices.** Only the square-root estimate of (14) was needed for (5). The linear estimate also permits $\rho=\tau/1024$ with the dependent integers recomputed: the total prediction error is then at most $1024\rho N=\tau N$ and $\rho\le\tau$ still holds. Independently, $w=2L+1$ suffices in (6), since $0<l<w-l<w$ keeps the label identifiable. Even using just $1024p\le2^{14}\sqrt p$ one can take $\rho=2^{-32}\tau^2$, since $2^{14}\sqrt\rho=\tau/4$. For the arithmetic test point $(g,s,L,\eta)=(3,16,2^{12},1/2)$, using this last choice and $w=2L+1$ reduces the bit count $gPF$ by a factor exceeding $2^{116.99}$. This is an integer comparison: for the old and new counts $x,y$ from (5) one checks $x^{100}>2^{11699}y^{100}$, without materializing either channel. We keep (5) in the main results.

### 4.5. Success above the NO bound

**Proposition 1a (unconditional given the test promise).** In NO, a length-$n$ code with $K$ uniform messages and decoder lists of size at most $L_{\rm dec}\ge1$ satisfies

$$
\frac{K}{L_{\rm dec}}\,P_{\rm succ}^2<2^{n(B-\eta)}, \tag{14a}
$$

where success means inclusion of the transmitted message. In particular ordinary success at rate $B-\eta+\delta$ is less than $2^{-n\delta/2}$ for $\delta>0$. The reference rate is the **proved NO ceiling**, not necessarily capacity.

**Proof.** Fix a deterministic code with positive success (the zero case is immediate). Condition the original uniform pair $(M,X)$ on success, where $X$ denotes all $NF$ tape bits. All entropies in this proof use this conditioned law. Set

$$
c=-\log P_{\rm succ},\qquad
a=NF-H(X\mid M),\qquad
nd=nB-\log(K/L_{\rm dec})+2c.
$$

The divergence from the original product is $c$, so $a\le c$, $I(M;X)\le c$ and $H(M)=\log K+a-c$. The list gives $H(M\mid Y^n)\le\log L_{\rm dec}$. At each message the positive reading projects onto $Nh$ of the original tape bits, so $H(A\mid M)\ge Nh-a$ by the entropy bound on the remaining bits. Substitution in (8), now with an extra $a$ in the information upper bound, gives

$$
[nb+2N-H(Z,S)]+[Nh-H(D\mid Z,S)]+H(D\mid A,M)\le nd-c .
$$

In particular $nd\ge c$. Suppose $d\le\eta\le1$. Then $H(Z\mid X)\ge nb-nd$ and $H(S\mid X,\Lambda)\ge2N-nd-2gn\ell$. In (9) the hidden-control charge increases by at most $I(M;X)\le c$: after adjoining $R,\Lambda^-$ the remaining information is at most $I(M;X\mid Z,S,R,\Lambda^-)\le I(M;X)$, since all these controls are functions of $M$. Thus $\beta=H(A\mid D,M)\le nd+2N+gn\ell\le(3+\ell)N$. Apply (2) conditionally on $(X,\Lambda)$ to get $V$ uniform independent of **both together**, with the cost in (12).

Perform the three experiments of Section 4.4 conditionally on the common $X$. In the first two, draw messages independently given $X,V,V'$ using the kernels given $(X,V)$ and $(X,V')$. In the last draw one $\Lambda$ given $X$ and use the corresponding common-label kernels. The conditional maps of the ideal words may depend on $X$, but preserve their uniform marginals. In each experiment $M$ and $M'$ are independent given $(X,V)$ in the first two cases, or $(X,V,\Lambda)$ in the last. In particular $I(M;M'\mid X)\le 2N+2gn\ell$. The one-copy laws are unchanged.

The common tape is **not** uniform given the messages. Let $U_+,U_-$ count distinct addresses read across the two messages on the positive and negative sides, respectively. By conditioning on $(M,M')$, the omitted tape positions cost at most $NF-U_+$ bits, and the negative reads use at most $U_-$ bits. Thus

$$
\begin{aligned}
\mathbb E U_+ - e
&\le H(A,A'\mid M,M')\le H(D,D'\mid M,M')+2\beta
\le\mathbb E U_-+2\beta,\\
e&=NF-H(X\mid M,M')\\
&=a+I(X;M'\mid M)\le 2c+I(M;M'\mid X)
\le(4+2\ell)N .
\end{aligned}
$$

The middle inequality drops conditioning separately on each residual entropy. The bound on $e$ follows by adjoining $M$ to $X$ in the information about $M'$. It is paid **once per pair**, not for each table. Consequently the averaged coarse and fine comparisons hold with normalized slack at most

$$
2(m+w)\zeta+(2\beta+e)/(JN)
\le \alpha/4+(10+4\ell)/J\le3\alpha/4.
$$

The first experiment bounds the collision probability averaged over $(X,j)$ by $\rho$. Apply (14) at each supported tape and each coordinate, then average to obtain predictors of mean total error at most $\tau N$. Derange the missed coordinates separately at each tape in the second experiment. The averaged coarse inequality bounds the mean number missed by $(2\tau+\rho)N$, so repairing duplicates gives error at most $4\tau N$ on average. This fixes **one wiring for each tape**, before choosing the common labels for the third experiment. In that experiment cancel $m$ as before. The mean number of unequal labels is at most $(3\alpha/4+8w\tau)N=(7/8)\alpha N$.

For each given tape apply (4a) to its fixed wiring and the conditional challenge law. The minimum failure $\theta_n$ is independent of the tape. Averaging gives

$$
\tfrac32\theta_n\le (nb-H(Z\mid X))/n+2sg(7/8)\alpha
\le d+7\eta/128 .
$$

At $d\le\eta$ this forces $\theta_n\le45\eta/64$, impossible in NO. Thus $d>\eta$, proving (14a). For randomized codes fix a choice with at least the original success probability. The proof also permits an arbitrary noncausal relay function of the tape, not of the message. $\square$

## 5. Numerical approximation and exact comparisons

**Corollary 2 (under FA).** Neither $C$ nor $C_0$ admits a uniform algorithm of any fixed finite additive error on finite dyadic relay channels. For $C$ this remains true with strictly positive joint entries. On the corresponding classes the strict rational comparison $C>q$ (respectively $C_0>q$ without positivity) is $\Sigma^0_1$-complete; its complement is $\Pi^0_1$-complete. No computable generator of approximation programs indexed by the four alphabet sizes exists for these tasks.

**Proof.** We retain $\epsilon=(\eta/(16s))^2\le\eta$ in the constructions that follow. The threshold $B-\epsilon/2$ already distinguishes the branches of (3). The membership direction follows from (1) and finite support enumeration. For the numerical assertion, group $t$ independent copies of the **same** transition matrix into a single vector use. Both capacities multiply by $t$. For the lower bounds split the message into $t$ independent parts and run the codes in parallel; the error is at most the sum of the errors. Conversely serialize any vector code: before each group of $t$ scalar uses compute the entire relay vector from the preceding groups only, and ignore observations within the current group until it ends. This is strictly causal even for a relay mixing all earlier lanes. The joint transcript after regrouping and the error are unchanged. The scalar rate divides by $t$; to fill an arbitrary scalar length append fewer than $t$ unused symbols. There is no assertion of additivity for different channels.

Given a claimed error $E$, hardwire an integer upper bound on it and choose $t\epsilon>2E$. The answer compared with $t(B-\epsilon/2)$ distinguishes halting. This is an effective constant-gap construction for any prescribed additive gap, with growing alphabets.

For positivity, the output in (7) has $L_0=B+gPh\le2B$ bits and the relay already has full support. Independently replace **only** the destination letter by a uniform one with probability $p=2^{-d}$. Every joint entry becomes at least $p\,2^{-L_0-gPF}$. Every policy sees the original relay process, so its induced destination channel is just postprocessed. Data processing and (1) give

$$
C-h_2(p)-pL_0\le C_{\rm new}\le C. \tag{15}
$$

Indeed, the reset pattern and the lost symbols describe the old word given the new one. Since $h_2(p)\le p(d+2)$, choose $d$ with $(d+2+L_0)2^{-d}\le\epsilon/4$. The positive YES capacity is at least $B-\epsilon/4$ and NO at most $B-\epsilon$. The same threshold works, and $t\epsilon>4E$ suffices after powering. This does not assume continuity for arbitrary changes to the relay observation. Full joint support forces $C_0=0$, since every destination word is possible for every message.

The finite success bound (14a) transfers to these powers as well, with $n$ replaced on its right side by $nt$: serialize and simulate all destination resets locally at the decoder. This is a success bound on the NO branch, not a zero-error achievability claim after smoothing.

Finally, read the alphabet tuple, generate its proposed program and run it on the table. This would be a uniform algorithm. The same objection applies to generators taking a common size bound or a requested accuracy. It does not exclude nonuniform families merely by excluding a computable index map. $\square$

**Finite horizons.** Under FA there is no total computable bound, as a function of the instance, on the first length with $I(M;Y^n)/n\ge B-\eta$ on YES instances. Such a length exists by the delayed code. Given a bound, enumerate all actions through that size and test whether any failure fraction is below $\eta$. The finite inverse (3a) guarantees success in YES; FA precludes it in NO. The same argument works for a bound on the first zero-error code at this rate or at $B-\epsilon$. Separately, a computable cutoff in the alphabet sizes sufficient for any common finite additive accuracy in (1) would contradict Corollary 2: each finite maximum is computable by the mesh argument below, so one could allow one additional bit of approximation error.

### One-letter benchmarks

In the general model of Section 1 the cut-set upper bound and full decode-forward lower bound are

$$
\begin{aligned}
C_{\rm cut}&=\max_{P_{W,T}}\min\{I(W;X,Y\mid T),\,I(W,T;Y)\},\\
C_{\rm DF}&=\max_{P_{W,T}}\min\{I(W;X\mid T),\,I(W,T;Y)\}.
\end{aligned} \tag{16}
$$

For single-letter compress-forward use

$$
C_{\rm CF}=\max_{P_WP_TP_{V\mid X,T}}
\min\{I(W;Y,V\mid T),\,I(W,T;Y)-I(X;V\mid W,T,Y)\}. \tag{17}
$$

For the cut converse, expand $I(M;Y^n)$ and $I(M;X^n,Y^n)$ by time. The former is at most $\sum_i I(W_i,T_i;Y_i)$ by conditioning also on the relay past in the subtracted entropies. The latter is at most $\sum_i I(W_i;X_i,Y_i\mid T_i)$ since the past determines $T_i$ and the message determines $W_i$. Both single-use expressions are concave in the joint input law, so its time average works for both bounds.

We also consider direct transmission and partial decode-forward:

$$
\begin{aligned}
C_{\rm dir}&=\max_{t,P_W}I(W;Y\mid T=t),\\
C_{\rm PDF}&=\max_{P_{U,W,T}}\min\{I(U;X\mid T)+I(W;Y\mid U,T),\,I(W,T;Y)\}.
\end{aligned}
$$

These are the classical inner bounds of [*Capacity theorems for the relay channel*](https://doi.org/10.1109/TIT.1979.1056084); see [arXiv:2101.11139v3, (10)-(11)](https://arxiv.org/html/2101.11139v3#S2.E11) and [arXiv:1002.3188v2, (1)-(2)](https://arxiv.org/html/1002.3188v2#S1.E1). We give the achievability arguments to specify exactly which conventions we use. In (17) the second term minus the first is $I(T;Y)-I(X;V\mid T,Y)$, by $V-(X,T)-(W,Y)$. If negative, independently retain the description with probability $I(T;Y)/I(X;V\mid T,Y)$ and otherwise output a marked erasure. The two terms then meet and the second has not decreased. Thus (17) is equivalently the first term under $I(X;V\mid T,Y)\le I(T;Y)$. A constant description and fixed relay input allow direct transmission. Partial DF includes direct transmission and full DF by taking $U$ constant or $U=W$, respectively.

**Coding details.** Use a fixed number of independent blocks, each of length $k$, plus one termination block. First let $k$ grow, then let the number of blocks grow. Messages of the separate blocks are independent parts of the one uniform message. All operations of the relay within a block use earlier blocks only. To justify the probability estimates below, call words typical if their joint frequencies approach the specified law and forbidden letters never occur. One can use successive fixed multiples of $k^{-1/4}$ as tolerances, increasing the multiple at each extension. Given a typical word, a memoryless conditional draw produces a typical extension with probability tending to one, by the variance bound for each of finitely many counts. For a joint law of $(A,B,C)$, on typical triples the likelihood ratio

$$
\frac{P_{B\mid A,C}^k(b\mid a,c)}{P_{B\mid C}^k(b\mid c)}
=2^{k(I(A;B\mid C)+o(1))}
$$

uniformly, by summing log ratios on the support. Consequently a conditional draw from $P_{B\mid C}^k$ at fixed $(a,c)$ passes the joint test with probability at most $2^{-k(I(A;B\mid C)-o(1))}$, and at least $2^{-k(I(A;B\mid C)+o(1))}$ for typical $(a,c)$ with the smaller tolerance. This gives the packing and covering estimates used here. Where decoding uses earlier decisions, bound the first error by analyzing each test with the correct earlier indices supplied.

For **partial DF** split each block message into a common index $a_j$ of rate $r$ and a private index $b_j$ of rate $s$. Set $a_0$ and both terminal indices to known constants. Generate a relay word $T^k(a_{j-1})$ for each previous common index; conditionally generate $U^k(a_{j-1},a_j)$ for each new common index and then $W^k(a_{j-1},a_j,b_j)$ for each private index. Use the specified memoryless laws in this order, independently across children of each word. The relay sends the first word and recovers $a_j$ by the $(T,U,X)$ test if $r<I(U;X\mid T)$. The destination decodes backwards. Given $a_j$, test $(T,U,W,Y)$ for $(a_{j-1},b_j)$. A wrong private index with correct previous index costs exponent $I(W;Y\mid U,T)$; an incorrect previous index gives an independent triple and costs $I(W,T;Y)$. The union bound requires $s<I(W;Y\mid U,T)$ and $r+s<I(W,T;Y)$. Omit each test for which there are no competitors. Splitting the sum and taking closure gives the displayed minimum.

For **CF** put $q=I(X;V\mid T)$, $g=I(V;Y\mid T)$ and $l=I(T;Y)$. First suppose $q-g<l$. Choose rates $a>q$ and $0<b<l$ with $a-b<g$. Generate independent source words for the block messages and relay words for the previous bin indices from $P_W^k$ and $P_T^k$. For each relay word generate $\lceil 2^{ka}\rceil$ descriptions independently from $P_{V\mid T}^k$ and assign them independently to uniform bins among $\lceil2^{kb}\rceil$ choices. The relay chooses the first description jointly typical with $(X,T)$, **without consulting the bins**, and transmits its bin in the next block. The chance of no match tends to zero by the lower probability estimate above. The selected word is jointly typical also with $(W,Y)$ with high probability: conditional on $(X,T)$ the true $(W,Y)$ is a memoryless conditional draw independent of the description search in the random coding experiment.

Decode each transmitted bin by the $(T,Y)$ test, treating the independent new source word as noise. A known dummy source message uses a fresh random word in the termination block. For the preceding block, recover a unique description typical with $(T,Y)$ in the decoded bin. For each unselected competitor the bin collision has probability at most $2^{-kb}$ given all current words and the bin-blind selection. Dropping the condition that the competitor was not selected then bounds its typicality probability by $2^{-k(g-o(1))}$, since before selection it was independent of the output given the relay word. Thus the expected number of competitors vanishes. Finally test source words against $(V,Y,T)$; each wrong word is independent of the correct trial, giving rate $I(W;V,Y\mid T)$ in closure. At $q-g=l>0$ thin the description by an arbitrarily small erasure probability. At $q-g=l=0$, $I(W;V\mid T,Y)\le I(X;V\mid T,Y)=0$ and direct transmission suffices. In both coding arguments average error tends to zero, so deterministic books exist. The termination loss vanishes, and (1) converts arbitrarily good finite codes to the stated operational lower bounds.

**Two CF conventions.** There is no pooling across a time-sharing variable in (17). If its two entries in one trial are $A,B'$, define separately $C_{\rm pool}=\max\min\{\mathbb E A,\mathbb E B'\}$ over mixtures of trials. It too is achievable: realize rational proportions by independent coordinates on a power of the channel, apply (17) there and serialize. Take closure for real proportions. In general the minimum must not be moved through the average; Section 7 gives a strict example.

All these numbers are uniformly computable. In (17), for each supported $t$ preserve the posterior mixture on $X$ and the averages of $H(W\mid Y,t,V=v)$ and $H(X\mid W,t,Y,V=v)$ over $v$. These are functions of the individual posterior on $X$, since the law of $(W,Y)$ given $X,t$ is fixed on support. The convex-hull theorem in dimension $|\mathcal X|-1+2$ needs at most $|\mathcal X|+2$ posterior points. Recover the kernel by Bayes' rule and reuse indices across $t$; null inputs do not matter. The two CF entries are preserved separately, so three trials suffice for $C_{\rm pool}$ by the same theorem in the plane. For partial DF preserve $P_{W,T}$ and the average of $H(Y\mid T,U=u)-H(X\mid T,U=u)$, so $|\mathcal W_{\rm in}||\mathcal T|+1$ values suffice, where $\mathcal W_{\rm in}$ is the source alphabet. The objectives now optimize continuous functions on finite products of simplexes with no information constraint to decide. Joint laws are polynomial in the parameters and the entropy error at total variation $u\le1/2$ on $d$ letters is at most $h_2(u)+u\log d$ by coupling. Rational meshes therefore give certified approximations, including at zero entries.

**Cut-set polarity.** For (7), $H(Y\mid W,T)=gPh$, so the destination cut is at most $B$. Use independent uniform relay tables, uniform independent $z,S,U$ and fixed remaining source fields. Each $D$ is uniform conditional on $z,S$ and the masked packet is uniform independent of the inputs and $D$. This attains $B$ on the destination cut. Given $T,X$, the fields $z,S,U\oplus A$ still have entropy $B$ because the payload is free and independent. Since $X$ is independent of the inputs and $Y$ deterministic given $W,T,X$, the source cut is at least $B$ at the same law. Hence $C_{\rm cut}=B$ on **both** branches, and the same computation scales on powers.

By (3), under FA, equality to the cut-set bound is halting-hard and thus **not** $\Pi^0_1$. In general it belongs to $\Pi^0_2$ since it is equivalent to $(\forall j\ge1)\ C>C_{\rm cut}-2^{-j}$. With the promise of equality or a shortfall at least a fixed rational $\gamma>0$, equality is $\Sigma^0_1$-complete in the promise sense: use powers for hardness and semidecide $C>C_{\rm cut}-\gamma/2$ for membership. These cut-set hardness statements concern the unsmoothed family. Equality to a computable **lower** bound instead has a semidecidable complement.

### What smoothing does to the cut

**Reset lemma (unconditional).** Suppose the relay always observes a fresh independent tape letter $X$. Write $A_{\rm mac}=\max_{P_{W,T}}I(W,T;Y)$ for the destination cut alone. Suppose that with fixed probability $p$ an independent flag replaces the destination output by a draw depending only on $(W,T)$, not on $X$. For the resulting channel,

$$
C\le pC_{\rm dir}+(1-p)A_{\rm mac}.
$$

This specializes a type of converse in [arXiv:2101.11139v3, Theorem 1](https://arxiv.org/html/2101.11139v3#Thmtheorem1). Here is a direct proof. In a deterministic trial let $V_i=(X^{i-1},Y_{i+1}^n)$, which determines $T_i$, and put

$$
d=\sum_i I(V_i;X_i\mid W_i,T_i),\qquad b=\sum_i I(V_i;Y_i\mid W_i,T_i).
$$

Given $(W_i,T_i,X_i)$ the current output is independent of $(M,V_i)$: the future relay sees $X_i$ but not $Y_i$. Revealing the independent current reset flag and applying data processing gives $b\le(1-p)d$. Telescope $I(M;X^{i-1},Y_i^n)-I(M;X^i,Y_{i+1}^n)$ and use $M\perp X^n$:

$$
\begin{aligned}
I(M;Y^n)
&=\sum_i[I(M;Y_i\mid V_i)-I(M;X_i\mid V_i)]\\
&\le\sum_i[I(W_i;Y_i\mid V_i)-I(W_i;X_i\mid V_i)]\le n C_{\rm dir}+b .
\end{aligned}
$$

The first inequality uses conditional data processing after adjoining $W_i=W_i(M)$ to both terms. For the second, drop the subtracted term and use $I(W_i;Y_i\mid V_i)\le I(W_i;Y_i\mid T_i)+I(V_i;Y_i\mid W_i,T_i)$. On the other hand, expand the first entropy below forward in pairs and the second forward in tape letters:

$$
\begin{aligned}
H(Y^n\mid M)
&=H(X^n,Y^n\mid M)-H(X^n\mid M,Y^n)\\
&\ge\sum_i[H(X_i,Y_i\mid W_i,T_i)-H(X_i\mid V_i,W_i,T_i,Y_i)]\\
&=\sum_i H(Y_i\mid W_i,T_i)+d-b .
\end{aligned}
$$

The equality uses the same conditional independence. Thus $I(M;Y^n)\le nA_{\rm mac}-d+b$. Weight the two upper bounds by $p,1-p$ and apply (1). $\square$

On the strictly positive fresh-tape class one can always take $p>0$ by subtracting a sufficiently small common uniform component of the conditional destination rows. Thus $C=A_{\rm mac}$ iff $C_{\rm dir}=A_{\rm mac}$. The latter equality is even decidable for rational rows. In the point-to-point problem with rows $P_i=P_{Y\mid w,t}$ ask for an optimal input distribution $(s_i)$ supported on one relay letter. For $Q=\sum_i s_iP_i$, optimality means $D(P_i\Vert Q)\le a$ for every row, with equality when $s_i>0$. Necessity follows by differentiating toward each row and averaging; sufficiency follows from $\sum_i r_iD(P_i\Vert Q)=I_r+D(\sum_i r_iP_i\Vert Q)$ for every competing law $r$. With $N$ a common denominator, the inequalities become

$$
\prod_y P_i(y)^{NP_i(y)}\le z\prod_y Q(y)^{NP_i(y)},\qquad z=2^{Na}>0 .
$$

All rows are positive. Quantify over $z$ and the simplex, impose equality on the support, and use real closed field quantifier elimination. This decides equality with the destination cut, not with a possibly smaller optimized minimum of two cuts.

**When the relay observation depends on the inputs.** Draw $X$ from an arbitrary marginal given $(W,T)$ and retain the destination reset of probability $p$ after this draw. In a block trial write $r=I(M;Y^n)/n$ and $\bar a=n^{-1}\sum_i I(W_i,T_i;Y_i)$. With $V_i,b,d$ as above the entropy argument still gives $nr\le n\bar a-d+b\le n\bar a-pd$. The telescope now starts with the additional term
$I(M;X^n)\le\sum_i I(W_i;X_i\mid T_i)$
by the forward chain rule. Weight the two bounds as before, without maximizing over input laws:

$$
nr\le (1-p)n\bar a+
p\sum_i\big[I(W_i;X_i\mid T_i)+I(W_i;Y_i\mid T_i)\big]. \tag{17a}
$$

Alternatively keep the negative term in the telescope. Since $V_i$ determines $T_i$,
$I(W_i;X_i\mid T_i)-I(W_i;X_i\mid V_i)=I(V_i;X_i\mid T_i)-I(V_i;X_i\mid W_i,T_i)$.
It follows that

$$
nr\le\sum_i\big[I(V_i;X_i\mid T_i)+I(W_i;Y_i\mid V_i)\big]-d . \tag{17b}
$$

**Active-cut criterion (unconditional).** Suppose the joint law is strictly positive and at every optimizer in (16) for $K=C_{\rm cut}$ the destination term equals $K$. Then

$$
C=K\quad\Longleftrightarrow\quad C_{\rm PDF}=K .
$$

The hypothesis holds if $K=A_{\rm mac}$ or if $K<\max_{P_{W,T}} I(W;X,Y\mid T)$. In the latter case an optimizer with slack at the destination could be mixed slightly with a source-cut maximizer; concavity would make both terms strictly larger than $K$.

**Proof.** One direction is achievability. For the other, take trials with $r\to K$ and pass to a convergent subsequence of their time-averaged input laws. Both cut terms at the averaged law are at least $r$, so the limit optimizes (16). Since $r\le\bar a$ and the destination term at the averaged law dominates $\bar a$, the hypothesis implies $\bar a\to K$. Positivity permits a common reset weight $p>0$, so $d/n\to0$.

Choose an independent uniform time $\Theta$, use the letters at that time and put $U=(\Theta,V_\Theta)$. Their law $\pi$ satisfies $I_\pi(U;X\mid T)+I_\pi(W;Y\mid U,T)\ge r$ by (17b). It need **not** be an admissible partial DF law: the future in $V_i$ can depend on $X_i$. Replace $\pi$ by $\widehat\pi=\pi_{UWT}P_{XY\mid WT}$. The $(W,T,X,Y)$ marginal is unchanged and

$$
D(\pi\Vert\widehat\pi)=I_\pi(U;X,Y\mid W,T)=d/n .
$$

Indeed the channel is the same at every time, and the current $Y_i$ is independent of $V_i$ given $(W_i,T_i,X_i)$. The variation tends to zero. Couple given the common $(U,W,T)$ and apply the mismatch description after (2) to $X,Y$ to bound the changes of $H(X\mid U,T)$, $H(Y\mid U,T)$ and $H(Y\mid W,U,T)$. These errors vanish regardless of the size of $U$. The replacement is admissible, its destination term is unchanged, and its other term is at least $r-o(1)$. This proves the criterion. On the stated promise equality is therefore co-enumerable, and decidable with an additional promised fixed shortfall off equality, by approximating $K-C_{\rm PDF}$. $\square$

**A promise about two strictly positive shortfalls.** Fix rationals $0<\delta<1$ and $G>\delta$. Power (7) first, choosing $t\epsilon>G+\delta$, then reset the entire $tL_0$-bit destination letter to uniform with dyadic probability $p>0$ so small that $h_2(p)+ptL_0<\delta$. Put $a_p=H((1-p)\delta_0+p\,{\rm Unif}(\{0,1\}^{tB}))$, where $\delta_0$ is point mass at zero. Then

$$
C_{\rm cut}=A_{\rm mac}=tB-a_p,\qquad
C_{\rm dir}\le tB-\sigma,\qquad \sigma=tg[P(h-2)-\ell]\ge1 .
$$

Indeed at fixed inputs the public fields and negative reads have a translate of the displayed mixture law, while the masked payload is still independent uniform. The uniformizing input from the unsmoothed calculation works again. Given the tape and relay input the projection onto challenges, positive choices and masked payload is uniform, with noise entropy $a_p$ given also the source, proving the source-cut bound at the same law. At a fixed relay input the unsmoothed negative read can convey only the hidden choices and negative labels, at most $t(2gP+g\ell)$ bits in addition to $t(b+2gP)$ public bits. Resetting cannot increase this direct rate.

By the lemma, $C_{\rm cut}-C\ge p(\sigma-a_p)>0$ on **both** branches. By (15) the shortfall is less than $\delta$ on halting and greater than $G$ on nonhalting. Under FA this promise is undecidable, even though exact equality never occurs on the promise.

## 6. Exact optimality on strictly positive channels

**Theorem 3 (under FA).** On strictly positive dyadic ordinary relay channels, equality of $C$ to any of $C_{\rm dir},C_{\rm DF},C_{\rm PDF},C_{\rm CF},C_{\rm pool}$ is $\Pi^0_1$-complete. So are simultaneous equality and equality to the maximum, for any nonempty subcollection. The excess over the inner bounds on the strict branch can exceed any prescribed constant. These statements hold even **without self-interference** (the marginal law of the relay observation does not depend on its own input), and even under the additional promise $C_{\rm cut}-C\ge\Gamma$ on both branches for any fixed rational $\Gamma>0$.

Membership follows from (1) and Section 5. For hardness we need an exact achievable fallback: simply perturbing a channel with an equality need not preserve it. We give two constructions with the same switching converse. The first has an integer fallback but permits self-interference. The second makes the observation independent of the relay input, at the price of a larger alphabet. This is not conditional independence of the two outputs.

Fix any integer $u\ge1$. Power (7) by $t=\lceil128u/\epsilon\rceil$, with ceiling $B_*=tB\ge128u$, destination width $L_*=tL_0\le2B_*$ and fresh tape letter $X$. In NO its capacity is at most $B_*-128u$. The terminals choose source and relay tags $a,f$, respectively. A star carries the corresponding hard input. A nonstar source tag carries a payload $v$. At $a=f=*$ let $Z$ be the hard output, otherwise an independent uniform $L_*$-bit filler. The relay always receives $X$ along with a packet. The destination receives $\widetilde Z$, formed by resetting $Z$ to uniform with positive dyadic probability $p_0$ satisfying $p_0(L_*+1)\le1$, and some other packets. All packet randomness is independent of the tape and hard output noise at fixed inputs. In YES always using the hard component gives $C\ge B_*-2$ by (15).

In both constructions we exhibit a computable $R_0\in[B_*-5u,B_*-4u]$ with $C_{\rm dir}\ge R_0$ and $C_{\rm DF}=R_0$. To bound adaptive switching, fix a deterministic trial with any message law. Let $e,k,m_0$ be the expected numbers of equal nonstar, equal star and unequal tag pairs, respectively, summing to $n$. Write $Q$ for a clean packet transcript, $X,Z$ for the corresponding words. The actual destination output is a postprocessing of $(Q,Z)$. We will verify the following bounds with $d_0=1/(64B_*^2)$:

$$
\begin{aligned}
I(M;Y^n)&\le R_0 e+B_* k+(R_0/2+1)m_0,\\
I(M;Q)&\le R_0(n-k)+d_0m_0,\qquad
d_X:=I(X;Q)\le d_0m_0,\qquad M\perp X\mid Q .
\end{aligned} \tag{18}
$$

### 6.1. An integer fallback with two packets

Use tags $\{*,d,0,1\}$ and set

$$
R_0=B_*-4u,\quad D_0=2^{\lceil\log(256B_*^2)\rceil},\quad
p=1/D_0,\quad q=p/4,\quad r=4R_0D_0 .
$$

Here $v$ is a string of $r$ two-bit symbols. A nonstar relay tag carries no other data.

Generate two packets $Q_D=(J_D,P_D)$ and $Q_R=(J_R,P_R)$ independently given the inputs and independently of $X$. Each flag has law $\pi_f$: mass $p$ at $f$, mass $q$ at each other tag, and the remaining $1-p-3q$ at an idle symbol. Packet $D$ is active when $J_D=a=d$, and packet $R$ when $J_R=a\in\{0,1\}$. An active payload is $v$ XOR independent symbol noises of law $(1/2,1/4,1/8,1/8)$; an inactive payload is independent uniform on $2r$ bits. At most one packet is active.

The relay observes $(X,Q_R)$. The destination observes $(\widetilde Z,Q_D,\widetilde Q_R)$. Independently replace $Q_R$ by a flag of law $\pi_*$ and a uniform payload with probability $2^{-j}$, where $j\ge1$ and $(j+2+2r+3)2^{-j}<p/4$.

The symbols $X,Q_R,Q_D$ have product full support at each input pair. Both resets can occur together with any prescribed replacement values. This proves strict **joint** positivity, and all probabilities are dyadic.

The active noise entropy is $7r/4$ bits, leaving $r/4$ bits of information for a uniform string. At $a=f=d$ this gives direct rate $pr/4=R_0$ and hence $C_{\rm CF}\ge R_0$ by a constant description. Given the relay input, $X$ and the relay flag carry no source information, and the relay payload gives at most $pr/4$. Thus $C_{\rm DF}\le R_0$. To attain it use a uniform common tag $a=f$ on $\{0,1\}$ and independent uniform $v$ in the joint input law of (16). The incoming term is $R_0$. Before resetting the relay packet its information about the input pair is

$$
R_0+(p+q)[1-h_2(1/5)]>R_0+p/4 .
$$

Only flags 0 and 1 distinguish the common tag, with crossover $1/5$ conditional on this event. The strict inequality uses $h_2(1/5)=\log 5-8/5<4/5$, since $5^5<2^{12}$. A flag and payload take at most $2r+3$ bits, so the reset loss is less than $p/4$ by the description argument of (15). The outgoing term thus still exceeds $R_0$, proving $C_{\rm DF}=R_0$.

Use the clean pair $Q_i=(Q_{D,i},Q_{R,i})$. At a fixed transcript $q^n$, the joint weight of a message $v_0$ and tape $x^n$ factors as

$$
\left[P_M(v_0)\prod_{i=1}^n\prod_{b\in\{D,R\}}
 P(P_{b,i}=p_{b,i}\mid J_{b,i}=j_{b,i},M=v_0)\right]
\left[P_X(x^n)\prod_{i=1}^n\prod_{b\in\{D,R\}}
 \pi_{f_i(x^{i-1},q_R^{i-1})}(j_{b,i})\right].
$$

Here the relay subscript denotes the tag of its chosen input. The flag law depends on the relay tag, while the payload kernel at a fixed flag uses only the source letter. Hence $M\perp X\mid Q$; the posterior tape need **not** remain uniform.

Condition on the full tape and the past packets. The relay tag is fixed and the flags convey no new message information. The two payloads have at most $4r$ bits of entropy; given also the message and flags, they have exactly $4r$ minus $r/4$ for each activation. At most one can activate, with probability $p$ at a nonstar match, zero at a star match and at most $q$ on a mismatch. Conversely, conditional on the message and past packets, compare each flag to the reference law for the **source** tag. For a mismatched tag its divergence is $(p-q)\log(p/q)=3p/2$; the payload kernels at a given flag are unchanged. Average divergence to a reference bounds mutual information by the chain rule. Since initially $M\perp X$, the two bounds give

$$
\begin{aligned}
I(M;Q)&\le I(M;Q\mid X)\le R_0 e+(R_0/4)m_0,\\
d_X:=I(X;Q)&\le I(X;Q\mid M)\le3p m_0\le m_0/(64B_*^2).
\end{aligned} \tag{19}
$$

At fixed $Q=q^n$ write $d_q=D(P_{X\mid q^n}\Vert P_X)$, with mean $d_X$. In the chain rule for $H(Z\mid M,q^n)$ further condition on the past tape. Earlier private fillers give no additional information on the current tape once the message, transcript and past tape are fixed. On a hard match the output entropy is $L_*-B_*$ minus its divergence from the original uniform row on its support, by (7). By data processing and the factorization this divergence is at most that of the posterior next tape letter given its past from a fresh letter. Every other slot contributes $L_*$ independent bits. Summing by the divergence chain rule gives

$$
I(M;Z\mid Q)\le B_* k+d_X .
$$

Adding (19) proves (18), since $R_0/4+d_0\le R_0/2+1$.

### 6.2. Removing self-interference

Now use tags $\{*,d\}\sqcup\mathcal C$, with a cyclic set $\mathcal C$ specified below. In this construction put

$$
p=2^{-B_*},\quad \gamma=p^2,\quad r=2(B_*-4u)/p,\quad
\mathcal A=\mathbb Z_{2^r},\quad U={\rm Unif}(\mathcal A),\quad N=(\delta_0+U)/2 .
$$

The nonstar payload $v$ belongs to $\mathcal A$. The fallback is $R_0=p(r-H(N))$. Conditioning on the mixture bit and bounding its entropy by one gives $B_*-4u-p\le R_0\le B_*-4u$. The idea is to give the destination a noisy copy of the relay packet, then return the **exact information loss** through a common tag.

**Balancing the tag.** Set

$$
c=1-\gamma(1-p),\quad b=(1-\gamma)^2+\gamma^2,\quad
\tau=1-cb\le3\gamma,\qquad N'=(1-\tau)N+\tau U .
$$

Choose a power of two $d_c$ with $d_c\tau/2^r$ integral and put $\mathcal C=\mathbb Z_{d_c}$. Form a list $l$ on this cycle with each nonzero element of $\mathcal A$ occurring $d_c\tau/2^r$ times, filling the rest with zero. Write $L_a$ for the law of $(j,l(j+a)+N)$ with uniform $j$ and independent additive noise of law $N$. Uniform $a$ gives mixture $\overline L={\rm Unif}(\mathcal C)\times N'$: the list frequencies are $(1-\tau)\delta_0+\tau U$. Hence

$$
D(L_a\Vert\overline L)=H(N')-H(N) . \tag{20}
$$

Indeed all divergences are equal by cyclic symmetry and their average is the entropy difference. Two shifts differ on at most a $2\tau$ fraction of the list. Since each conditional noise mass is at least $2^{-r-1}$, the divergences among the $L_a$ and their mixture in either direction are at most $2\tau(r+1)\le1$, by convexity. Here $3\gamma(r+1)\le p(6B_*+3)\le1/2$ for $B_*\ge128$.

**Channel law.** An inactive payload is independently uniform on $\mathcal A$. Use fresh independent draws except for the stated dependencies.

1. Draw $J\sim{\rm Bern}(p)$. Let $P=v+N$ if $J=1$ and $a\in\mathcal C$, inactive otherwise. The relay observes exactly $(X,J,P)$, a law independent of $f$ and of every other relay input field.
2. Given $J=1$, draw a bit vector $G$ with independent coordinates indexed by all tags, of success probability $1-\gamma$ at $f$ and $\gamma$ elsewhere. Flip $G_a$ with probability $\gamma$ to obtain a gate bit $A$. At $J=0$ set $G,A$ to null internal symbols. Independently copy $J$ to $J'$ with probability $1-\gamma$, otherwise redraw $J'$ from ${\rm Bern}(p)$. Use $P'=P$ when $J=J'=A=1$, inactive otherwise.
3. Draw $O\sim{\rm Bern}(2p)$. If $O=0$ set $J_D=0$ and $F$ null. At $O=1$ draw $F$ with success probability $3/4$ at $f=d$ and $1/4$ otherwise, then draw $J_D$ with success probability $1/2$ at $a\ne d$ and $1/8+F/2$ at $a=d$. Let $P_D=v+N$ for $J_D=1,a=d$, inactive otherwise.
4. The tag packet $E$ consists of a flag of probability $p$ and a pair. On success with $a\in\mathcal C$ draw the pair from $L_a$; in every other case use $\overline L$.

The destination observes $(\widetilde Z,J',P',J_D,P_D,E)$ only. Both values of $J'$ are possible given either relay flag. Even given $J=J'=1$, the gate can fail, giving all payloads positive mass. The other packets have full support, and the hard reset covers every word given every $X$. This proves strict joint positivity. All draws are dyadic; internal null symbols are not output letters.

**Attainment.** At $a=f=d$ the direct success probability is $2p(1/8+3/8)=p$, yielding $R_0$ with uniform $v$. At the relay only $P$ given $J=1$ can convey source information, at most $r-H(N)$ bits on that event. For DF choose a common uniform cooperative tag $a=f$ and independent uniform $v$. This attains the incoming bound $R_0$. The copy flag has marginal $p$ with $\Pr(J=1\mid J'=1)=c$; the matching gate succeeds with probability $b$ given $J=1$. Thus $P'$ given $J'=1$ and the inputs has law $v+N'$. It is uniform after averaging $v$ for each fixed tag. The copy and tag packets are independent under this input law and conditionally on the inputs. Their joint information is

$$
p(r-H(N'))+p(H(N')-H(N))=R_0
$$

by (20), proving the DF equality.

**Destination budget.** Compare the destination row at each input pair with a reference having uniform hard word, independent flags $J',J_D$ of probability $p$, independent uniform payloads and a tag packet with pair law $\overline L$ at either flag. The packets are independent at fixed inputs after marginalizing the relay observation. A matched nonstar row has divergence $R_0$ by (20) or the direct rate calculation. A matched star costs at most $B_*$ by (7) and data processing. A mismatched star source costs zero. At $a=d\ne f$, the direct probability is $p/2$, costing $R_0/2+D({\rm Bern}(p/2)\Vert{\rm Bern}(p))\le R_0/2+1$. At $a\in\mathcal C$, $a\ne f$, the copy retains weight $c\,2\gamma(1-\gamma)\le2\gamma$ given $J'=1$, so the cost including the tag is at most $2\gamma R_0+p\le R_0/2+1$. Average row divergence bounds one-use information, so the destination cut argument of Section 5 gives the first line of (18).

**Clean transcript.** Give the destination $Z$ and the transcript with letters
$Q_i=(J,P,G,A,O,F,J_D,P_D,E)_i$.
It can simulate its actual observations from these by independent postprocessing. For fixed $Q$ the joint weight of $M,X$ factors as before. The message prior and kernels for $P,A,J_D,P_D,E$ depend only on the message and the fixed transcript. The tape prior and the kernels for $J,G,O,F$ depend only on the tape and transcript, since the relay tag uses past $(X,J,P)$. This proves $M\perp X\mid Q$.

Expand $I(M;Q\mid X)$ in time and in generation order, so the relay tag is known at each step. Compare the payloads to uniform and the remaining source-dependent kernels to the reference source tag $a=f$. The two payloads cost at most $R_0$ per nonstar source slot, since their activating source types are disjoint. Only mismatches charge for $A,J_D,E$, at most $p\log(1/\gamma)=2B_*p$, $2p\log 8=6p$ and $p$ respectively, by the minimum bit masses and the tag divergence bound. For $I(X;Q\mid M)$ take reference relay tag $f=a$. On a mismatch only two exchanged coordinates of $G$ and the bit $F$ cost anything, at most $2p\log(1/\gamma)+2p\log4$. These conditional comparisons are made with all earlier fields fixed, then averaged over the opportunities. Since $M\perp X$ before conditioning, both estimates imply the second line of (18): $(4B_*+8)p\le d_0$ because $64B_*^2(4B_*+8)\le2^{B_*}$ at $128$ and the polynomial grows by a factor less than two per step thereafter.

### 6.3. A switching bound for both constructions

Suppose the hard component has capacity at most $B_*-g_*$ for $2\le g_*\le B_*$. Since $B_*\ge128u$ and $R_0\ge B_*-5u$, we have $R_0/2-1\ge5B_*/12$. The first line of (18) therefore gives

$$
I(M;Y^n)\le R_0(n-k)+B_*k-(5B_*/12)m_0 .
$$

For each transcript retain the deterministic set
$S(q^n)=\{i:\Pr(a_i=*\mid q^n)>1/2\}$ and put $K=\mathbb E|S(Q)|$. The tags are independent conditional on the transcript by (18). Outside $S$ a hard match is no likelier than a nonstar source with star relay. Inside $S$ an equal nonstar pair is no likelier than a star source with nonstar relay. Thus

$$
k-m_0\le K\le k+2m_0 .
$$

After the retained outputs, the omitted ones contribute at most $L_*m_0$ additional bits in expectation: condition also on $M,X,Q$ and the retained outputs in the subtracted entropy, leaving independent uniform fillers at every omitted non-hard slot.

Fix a supported transcript $q^n$, and put $d_q=D(P_{X\mid q^n}\Vert P_X)$, of mean $d_X$. Simulate its posterior tape sequentially. At retained times maximally couple the next simulated letter, given its simulated past, to an independent fresh hard-channel letter. At omitted times sample from the posterior kernel. The argument of (2) bounds the expected number of changed retained letters by $\sqrt{|S|d_q}$. This simulation is independent of the message conditional on the transcript. Equivalently, the virtual relay uses fresh hard observations at retained times and obtains the simulated letters by the conditional coupling kernels with private coins. At each retained time its action uses only the simulated past, not the current fresh letter. Both terminals use their star fields when present and fixed legal substitutes otherwise. The transcript is a fixed design parameter of this trial, not side information supplied in the original code.

By (1) the virtual hard trial on $|S|$ positions has information at most $(B_*-g_*)|S|$, including zero for the empty set. Inside $S$ the expected number of non-hard positions is at most $2m_0$ by the tag comparison above. The coupled retained outputs differ only there or at changed tape letters, of expected total at most $2m_0+\sqrt{K d_X}$ by Cauchy-Schwarz. For the virtual word $Z^*$, use $I(M;Z_S\mid Q)\le I(M;Z^*\mid Q)+H(Z_S\mid Z^*,Q)$. Describe the differences by a bitmap of length $|S|$ and the changed letters. Adding the omitted-slot charge yields

$$
\begin{aligned}
I(M;Z\mid Q)
&\le (B_*-g_*+1)K+3L_*m_0+L_*\sqrt{Kd_X}\\
&\le (B_*-g_*+2)K+(6B_*+1/64)m_0\\
&\le (B_*-g_*+2)k+(8B_*+1/64)m_0 .
\end{aligned}
$$

Here $L_*\sqrt{Kd_X}\le K+L_*^2 d_X/4\le K+m_0/64$ by (18) and $L_*\le2B_*$. Add the bound on $I(M;Q)$ in (18); the coefficient of $m_0$ is at most $8B_*+1$. Average this upper bound with the first bound of Section 6.3 in proportions $1:23$. Since $23(5B_*/12)>8B_*+1$, the mismatch term drops out. Maximizing over $0\le k\le n$ gives

$$
C_{\rm selector}\le\max\{R_0,\ B_*-(g_*-2)/24\}. \tag{21}
$$

For $g_*=128u$ we have $(128u-2)/24\ge5u$. Consequently $C=R_0$ in NO and all five achievable benchmarks equal it. For the construction of Section 6.2 the proof of (21) also works with $p_0=0$ and any hard component having a fresh tape, deterministic output given inputs and tape, $L_*\le2B_*$ and row divergences at most $B_*$ from uniform. These suffice for the destination budget and the causal simulation.

### 6.4. Separating the achievable benchmarks

**Keeping the cut strictly loose.** In Section 6.2 let $A_*=B_*-a_{p_0}>B_*-2$, with the entropy of the $B_*$-bit mixture defined in Section 5. Every hard match costs exactly $A_*$ against the destination reference; every other row costs at most $R_0$. The hard-only law of Section 5 attains $A_*$ on the destination cut and at least that much on the source cut. Its other packets have the reference law independent of the hard fields. Thus $C_{\rm cut}=A_*$ and $A_*-R_0>2u$.

In fact $C_{\rm dir}=R_0$ even in YES. For a fixed nonstar relay input the row budget suffices. At a fixed star relay input charge one bit for whether the source is star. On star source letters use the hard direct bound of Section 5, with $\sigma=tg[P(h-2)-\ell]\ge t$; otherwise use the mismatch budget. Thus the direct information is at most $1+\max\{B_*-\sigma,R_0/2+1\}\le R_0$. Also, if a hard match has probability $q$, the information about the source in the **entire** relay observation given the relay input is at most $R_0(1-q)$: only cooperative source tags have nonzero divergence to the reference with uniform payload.

Let $\xi$ be the smaller of $1/B_*$ and the least joint entry of the positive selector. Each conditional destination row given both inputs and the relay observation contains a uniform component of weight $\xi$. Apply (17a) with this reset, now writing $q$ for the time-averaged hard-match probability:

$$
\begin{aligned}
r&\le(1-\xi)[q A_*+(1-q)R_0]+\xi[(1-q)R_0+R_0]\\
 &=(1-\xi)A_*+\xi R_0+(1-q)[R_0-(1-\xi)A_*].
\end{aligned}
$$

The last coefficient is negative since $\xi A_*\le1$. Hence $C_{\rm cut}-C\ge\xi(A_*-R_0)>2u\xi$ on **both** branches. To require shortfall at least $\Gamma$, take the $s=\lceil\Gamma/(2u\xi)\rceil$ power of this selector; otherwise set $s=1$. Its capacity multiplies by $s$, and its cut-set bound is $sA_*$ by product inputs and subadditivity at the destination. Direct and DF product trials attain at least $sR_0$, hence so do all five lower bounds. In NO all equal $sR_0$. We have not assumed additivity of optimized CF.

**Effective selection.** High capacity in YES does not by itself bound CF away from it. For machine $i$ let $G_i$ be the resulting channel, $R_i=sR_0$ its baseline and $F_i$ the maximum of the five achievable benchmarks. Compute a rational $b_i$ within $u/4$ of the **difference** $F_i-R_i$. Call $i$ low when $b_i<u/2$. This is decidable even though $R_i$ need not be rational. Every nonhalting index is low. Some **halting** index is low as well, or the low test would decide nonhalting. Find one, $i_0$, by dovetailing simulations with the low test; this search terminates.

Output $G_i$ on low indices and $G_{i_0}$ otherwise. Non-low inputs necessarily halt. On every nonhalting output all bounds equal capacity. On every halting output, writing $j$ for the selected index and using its parameters, $C(G_j)\ge s(B_*-2)\ge R_j+2u$ and

$$
C(G_j)-F_j>2u-3u/4=5u/4 .
$$

This total reduction proves Theorem 3 for every stated predicate simultaneously. Without the extra cut promise, the same selection works with Section 6.1 and $s=1$ when an integer fallback is desired. With the extra promise, the disjunction of either DF or CF optimality with cut-set equality is also $\Pi^0_1$-complete, since the cut alternative is then false. $\square$

### 6.5. A disjunction involving the upper bound

The literal union of the two lower-bound tests and the cut-set test is a different question. Write

$$
\mathcal P=\{C=C_{\rm DF}\}\cup\{C=C_{\rm CF}\}\cup\{C=C_{\rm cut}\}.
$$

**Corollary 3a (under FA).** On dyadic channels without self-interference, $\mathcal P$ is neither enumerable nor co-enumerable and is in $\Pi^0_2$. With the promise $C=C_{\rm cut}$ or $C\le C_{\rm cut}-\Gamma$ for any fixed rational $\Gamma>0$, its complement is complete for differences of two enumerable sets. Full support is not asserted.

**Proof.** The upper classification follows from Sections 5 and 6. On the promise the complement is the difference
$\{C>\max(C_{\rm DF},C_{\rm CF})\}\setminus\{C>C_{\rm cut}-\Gamma/2\}$.
For hardness we will arrange three ranges, indexed by two machines called top and middle.

Take their FA tests on disjoint generators and use the union of the word lists, one common clock and $\eta=\min(\eta_{\rm top},\eta_{\rm mid})/2$. A source type bit chooses the predicate checked at each site. Check registry consistency for the full list and include the type in every label, even on failure, before choosing the parameters (5). Write $B_0,L_0,\epsilon$ for the resulting scalar ceiling, width and gap. For any **fixed** pattern in which at least half the sites have nonhalting types, the information upper bound $n(B_0-\epsilon)$ holds. In Section 2 keep only links preserving both generator and type, then complete separately in each class, which has equal counts on both sides. Deleted links were necessarily unequal. Each nonempty type now supports its own action, with at least $\eta n$ failures in total. The prefix permutations, collision estimate and decomposition work unchanged. Section 4 compares messages with this same pattern, using only the row form, label sizes, probe inequalities and fixed-wiring obstruction. On a constant halting type extend a perfect model arbitrarily on the unused generators and use the layered code.

Choose an integer $u>24\Gamma+3$ and $t$ with $t\epsilon\ge128u+1$. In each use let one source type govern all $t$ parallel lanes, without outputting it separately. Include $2u$ extra independent fair bits on the relay tape. Append to the destination word $2u$ free source bits on top and the extra tape bits in the middle. Thus $B_*=tB_0+2u$, $L_*=tL_0+2u\le2B_*$ and the row divergences from uniform are $B_*$ and $B_*-2u$, respectively. A constant halting type attains its corresponding ceiling in closure.

For an upper bound condition on the type word, charging at most $n$ bits. Reveal the extra tape, still independent of the message given the pattern. The bonus field now costs at most $2u$ per top site. Serialize the ordinary lanes with the fixed extra tape incorporated into the relay policy. If neither machine halts the loss is at least $t\epsilon-1\ge128u$ per use. If top does not halt, either at least half the sites are top, giving the same bound, or the missing bonuses alone cost at least $u$ per use before charging the type word. Thus the hard capacity is at most $B_*-u+1$ whenever top does not halt.

Apply Section 6.2 with $p_0=0$. The destination budget gives $C_{\rm cut}\le B_*$; transmitting only hard top inputs with independent uniform public fields, payloads, bonuses and relay tables attains $B_*$ on both cuts as in Section 5. If top halts, $C=B_*$. If top does not halt, (21) gives $C\le B_*-(u-3)/24<B_*-\Gamma$. If neither halts then $C=R_0$, while if only middle halts then $C\ge B_*-2u\ge R_0+2u$.

Finally enforce the low test from Section 6.4, with $s=1$, without changing either halting status. For any two given programs $i,j$ compile a program with parameters $(p,z)$ that computes the two indices obtained by specializing program $p$ at $(p,1)$ and $(p,2)$. It tests the selector of that pair for lowness. On failure it loops forever; on success it runs $i$ or $j$ according to $z$. If $h$ is the compiled index, use the two specializations at $(h,1),(h,2)$ as top and middle. This is ordinary effective parameter substitution: it constructs program texts without running them. The low test itself is total on the texts. Failure would make both programs nonhalting, forcing all five lower bounds to equal $R_0$ and the test to pass. Thus it passes and the inner bounds are below $R_0+3u/4$. It follows that

$$
\neg\mathcal P\quad\Longleftrightarrow\quad j\text{ halts and }i\text{ does not halt}.
$$

Any difference of two enumerable sets reduces to the right side by using their semidecision programs. Fixing one status in turn gives both hardness directions, even on the promise. In particular, by fixing $j$ to halt, cut-set equality remains halting-hard when both inner bounds are known to be suboptimal. $\square$

## 7. An exactly solvable small relay

**Proposition 4 (unconditional).** Let $X=(X_0,X_1)$ be two independent uniform $h$-bit packets observed by the relay, $h\ge1$. Its input $T=(T_0,T_1)$ is another packet pair. The source chooses $W=(S,R,U)$ with binary $S,R$ and $h$-bit $U$. The destination receives

$$
Y=(S,D,Z)=(S,T_R,U\oplus X_S). \tag{22}
$$

Then $C_0=C=1+h$. At length $n$ with $K$ equiprobable messages, the optimal average success probability is $\min\{1,2^{n(1+h)-(h-1)}/K\}$. For $h=2$ the maximum zero-error log code size is $3n-1$, while $C_{\rm DF}=0$ and $C_{\rm CF}=\log 6<3$.

**Proof.** Subscripts select packets; parentheses denote time. Choose two distinct initial relay packets. Send $R(1)$ freely, since $D(1)$ reveals it. Set $T(i+1)=X(i)$ and $R(i+1)=S(i)$, and fix $U(n)$. Then $Z(i)\oplus D(i+1)=U(i)$. The code has $n+1+h(n-1)$ free bits. Conversely the first $D$ has at most two values by strict causality, so there are at most $2^{n(1+2h)-(h-1)}$ output words. At each fixed message $Z^n$ alone is uniform on $nh$ bits. Thus each complete output word has conditional probability at most $2^{-nh}$. Sum the maximum likelihood at each word and divide by $K$ to obtain the stated success bound. Restrict the zero-error code for smaller $K$; for larger $K$ assign the extra messages arbitrary codewords and retain the original decoder. This proves sharpness and both capacities. Even with the first $R$ fixed, five uses at $h=2$ transmit $13$ bits without error and $2^{13}>6^5$.

Take $h=2$. The relay observation gives $I(W;X\mid T)=0$. For product inputs and a description $V$ drawn from $(X,T)$, write
$p=\max_a\Pr(S=a)$, $d=H(D\mid S,T)\le1$, $g=I(V;Y\mid T)$ and $b_a=I(X_a;V\mid T)$. The masked packet is uniform independent of $(W,T)$, so $I(T;Y)\le2-d$. Conditional on $T$, $(V,X)$ is independent of $W$, and $b_0+b_1\le I(X;V\mid T)$ by independence of the two packets. The constrained version of (17) gives $I(X;V\mid T)\le I(T;Y)+g$. Hence

$$
\begin{aligned}
I(W;V,Y\mid T)
 &=h_2(p)+d-g+\sum_a\Pr(S=a)b_a\\
 &\le h_2(p)+d+p(2-d)-(1-p)g\\
 &\le h_2(p)+1+p
 =\log 6-D\big((p,1-p)\Vert(2/3,1/3)\big).
\end{aligned} \tag{23}
$$

The first equality subtracts $H(Y\mid W,V,T)=\sum_a\Pr(S=a)H(X_a\mid V,T)$ from $H(Y\mid T)-g$. In particular (23) holds with the stricter budget $I(X;V\mid T)\le I(T;Y)$ as well.

For equality use $\Pr(S=0)=2/3$, independent uniform $R,U$, and independent $T$ uniform over ordered pairs of distinct packets. Describe one bit of $X_0$, optionally through a binary symmetric channel of crossover $e$, appending three independent fair bits to make $16$ description symbols. Then $d=I(T;Y)=1$, $g=0$, and $I(V;X\mid T)=1-h_2(e)$. More generally put mass $\delta$ uniformly on diagonal relay pairs and the rest uniformly on distinct pairs. Then $d=1-\delta$, $I(T;Y)=1+\delta$ and the rate is $\log 6-\delta-(2/3)h_2(e)$. Set $\delta=e=0$ for the closed constraint, or let both decrease to zero through positive values for a full-support sequence of inputs and descriptions with strict constraint. For $I(X;V\mid T)<I(T;Y)$ the inequality using $pI(X;V\mid T)$ is strict, so only a supremum is obtained. $\square$

### Pooling the two compression constraints

For $h=2$ denote the two terms of (17) by $A,B'$ in their displayed order. Consider the different optimization $\min\{\mathbb E A,\mathbb E B'\}$ over mixtures of product-input trials, as in the two source-containing cuts of [arXiv:1002.3188v2, Theorem 1, (3)](https://arxiv.org/html/1002.3188v2#Thmtheorem1). Its maximum is $\tfrac12\log40$, strictly between $\log6$ and $3$. To see this, take $\lambda=(\log5-1)/2\in(1/2,1)$. By the chain rule $B'-A=I(T;Y)+g-I(X;V\mid T)$. In each mode use the first line of (23), $b_0+b_1\le I(X;V\mid T)$, $b_i\le2$ and $I(T;Y)\le2-d$:

$$
(1-\lambda)A+\lambda B'
\le h_2(p)+1+\lambda+2(p-\lambda)_+
\le 2+\lambda=\tfrac12\log40 .
$$

Only one selector probability can exceed $\lambda$. The last step uses $h_2(p)\le1$ and $h_2(p)+2p\le\log5$, the latter by nonnegative divergence from $(4/5,1/5)$. Average this same supporting line across modes. For equality take uniform independent $R,U$, an independent uniform distinct-pair $T$, and two equiprobable modes. With uniform $S$ and a constant description the pair is $(2,3)$. With $\Pr(S=0)=4/5$ and $V=X_0$ it is $(\log10,\log5)$. Both averages equal the bound. The relay-only cut of the cited bound is positive: $I(T;Y\mid W)=2$ and the description penalties are $0$ and $2/5$, respectively. Already the three-use zero-error code has $256$ messages, with $256^2>40^3$. This calculation does not assign a time-sharing convention to any proposed formula.

### Joint compression on arbitrarily many copies

**Proposition 4a (unconditional).** On $k\ge1$ copies of (22) with $h=2$ treated as one use, the value of (17) is

$$
A_k^*=\lfloor k/2\rfloor\log40+(k\bmod2)\log6 . \tag{23a}
$$

The same value is the supremum of the first objective with the stricter constraint $I(X;V\mid T)<I(T;Y)$. In particular $\sup_k A_k^*/k=\tfrac12\log40<3$ whereas both operational capacities are $3k$ on the power. Independence here is **between** the two input vectors; neither vector need have independent coordinates. The relay description may use its entire vector observation.

**Proof.** Write $A,B'$ for the two terms of (17) on the vectors, $q=I(X;V\mid T)$, $l=I(T;Y)$, $g=I(V;Y\mid T)$, and $d=H(D\mid S,T)\le k$. As before, $l\le2k-d$ and $B'-A=l+g-q$. Order the $2k$ independent state packets arbitrarily and write

$$
b_{ia}=I(X_{ia};V\mid T,X_{\rm earlier}),\qquad
0\le b_{ia}\le2,\quad\sum_{i,a}b_{ia}=q,\quad \pi_{ia}=\Pr(S_i=a).
$$

For each selector word $s$, $I(X_s;V\mid T)\le\sum_i b_{i,s_i}$: conditioning on all earlier packets rather than just the earlier selected ones leaves the first entropy unchanged and can only reduce the subtracted one. The first line of (23) now reads $A=H(S)+d-g+\mathbb E_s I(X_s;V\mid T)$. Since $\min(d-g,d+l-q)\le\min(k,2k-q)$,

$$
\min(A,B')\le k+\sum_i H(S_i)+\sum_{i,a}\pi_{ia} b_{ia}-(q-k)_+ .
$$

If $q>k$ reduce the entries of $b$ by a total of $q-k$, decreasing the weighted sum by at most that much. If $q<k$ increase them to sum $k$. Optimizing over the selector marginals by the log-sum inequality gives the upper bound

$$
k+\max_{\substack{0\le b_{ia}\le2\\\sum b_{ia}=k}}
\sum_i\log(2^{b_{i0}}+2^{b_{i1}}).
$$

By convexity a maximum occurs at a vertex. At most one entry is interior, since two could be perturbed in opposite directions. Thus all entries are zero or two, with a single one for odd $k$. There are at most $k$ nonzero entries. If two are at one site, move one to an empty site: the product of the two affected factors increases by $8\cdot2<5^2$ or $6\cdot2<5\cdot3$. Separating them all gives (23a).

For equality use independent coordinates, $\lfloor k/2\rfloor$ pairs of the two modes in the preceding calculation and, when $k$ is odd, one copy of the one-bit description in (23). Pad each description to four bits with independent fair bits. Then $q=l=k$, $g=0$, and the modes contribute $\log10$, $2$ and $\log6$, respectively. Mixing diagonal relay pairs uniformly with probability $\delta>0$ per coordinate gives $l=k(1+\delta)>q$ and loses just $k\delta$ in $A$. Take the limit. Operational scaling is Section 5. $\square$

### A version-specific comparison

The calculation also permits a precise comparison to [arXiv:2609.15709v2, Section IV, (80)-(98), Theorem 4](https://arxiv.org/html/2609.15709v2#S4). A different binary counterexample is discussed in [arXiv:2609.18727v1](https://arxiv.org/abs/2609.18727v1). We evaluate explicit conventions rather than infer an intended correction. The code above has zero maximal error, so the error convention in (79) does not affect the comparison.

Identify $(X_s,X_r,Y_r,\widehat Y_r,Y_d)$ there with $(W,T,X,V,Y)$. In this comparison equation numbers (79)-(98) refer to that source. Use the named input, prior $\pi(v\mid t)$ and reverse kernel $r(x\mid v,t)$ of (81); the tuples in (89)-(90) repeat a component. For one copy (80) permits $16$ description values. In (82) as printed the numerator is $P_T(t)\pi(v\mid t)/16$ and the denominator $P_T(t)/16$. Thus the quotient is $\pi(v\mid t)$, independent of $x$ and not generally normalized as a reverse channel. Requiring normalization in $x$ forces each supported value to be $1/16$. In (83) the numerator becomes $\sum_t P_T(t)\pi(v\mid t)^2$, and the denominator is $16$ times that numerator. The forward description consequently carries no state information. For an arbitrary genuine reverse kernel, (84) as printed gives

$$
K_{\rm cf}(v\mid x,t)=
\frac{\sum_{t'}P_T(t')\pi(v\mid t')r(x\mid v,t')}
{\sum_{t'}P_T(t')\pi(v\mid t')}.
$$

This need not sum to one over $v$. Only defined, normalized laws are considered here. The examples use uniform priors and doubly stochastic reverse matrices independent of $t$, so the displayed transpose is a channel. Under (85), or (86) with alignment (88), the description is state-independent given $T$. The objective is then at most $H(S,D\mid T)\le2$, even with correlated inputs.

1. Pair the independent condition (87) with (92) and (96) under (86), and alignment (88) with (93) and (97) under (85), retaining (91). Equation (23) and its crossover example give supremum $\log 6$; the aligned branch is at most $2$. Both state entropies in (91) equal $4$.
2. Retain the displayed memberships (94)-(95) and objective **subscripts**. Then (96) is aligned by (95), and (97) uses (85). Both are at most $2$, attained with uniform independent $W$, the distinct-pair relay input above and independent uniform description and reverse rows.
3. Retain (94)-(95) but follow the **sentence after (97)**, evaluating (96) under (85) and (97) under (86). Now (97) can give $4$. Take independent uniform $W$, the same relay input, uniform prior and reverse law $\mathbf 1_{\{x=v\}}$. Equation (83) gives a uniform description while (84) copies the state. Under (85) the constraint (93) is $0<1$; (87), (91) hold. Under (86), $(T,V,Y)$ reveals $S,R,U$ exactly.

In the third reading the overshoot persists with all input and reverse-kernel entries positive. Use $\delta=1/16$ in the relay law and mix the identity reverse matrix with the uniform matrix with weights $15/16,1/16$. Condition (93) under (85) is $0<17/16$. Under (86), conditional on the description, the selected state packet has masses $(61,1,1,1)/64$ up to permutation. Thus the objective is $4-1/16-H((61,1,1,1)/64)>3$; the strict inequality follows by raising to power $64$ and comparing $61^{61}>2^{324}$.

For $k$ copies replace $16$ by $16^k$ in the kernel calculation. The three suprema become $A_k^*,2k,4k$, respectively. For the first use Proposition 4a; the padded witnesses have uniform priors and doubly stochastic reverse matrices. For the other two, the same entropy ceilings and independent copies of the attaining laws suffice. Full DF remains zero.

The discrepancy survives **strictly positive channel entries** as well. Reset each five-bit destination letter independently to uniform with probability $1/256$. With $\omega=h_2(1/256)+5/256<15/256$, (15) gives $3-\omega\le C\le3$ and $3-\omega>11/4>\tfrac12\log40$ since $40^2<2^{11}$. On each power the degradation can only decrease $A,l,g$ and leaves $q$ unchanged, so the bound on $\min(A,B')=A+\min(0,l+g-q)$ still applies. The aligned objectives stay below or at $2k$. In the third reading the copy witness still yields at least $(4-\omega)k>3k$, since the right side of (93) under (85) remains at least $(1-\omega)k>0$. Both losses follow by the reset description in (15). No reduction uses the proposed characterization, or makes any assertion about an unspecified correction.

## 8. From separate broadcast decoders to separate relays

Let $W(y_1,y_2\mid x)$ now denote a two-receiver broadcast law with marginals $W_i$. The input is $X$, not the earlier relay tape. One encoder has both independent private messages; each receiver decodes its own. Write $\mathcal B(W)$ for the closed capacity region and $S(W)$ for its maximum sum. It is convex by time sharing and downward closed: restricting to a random Cartesian product of message subsets preserves the expected average error, so some restriction does no worse. The region depends only on the marginals, since the joint error lies between the larger marginal error and their sum. Pooling the receivers and applying the error-indicator bound gives $S(W)\le\log|\mathcal X|$; the closed region is compact.

In the physical **diamond** use the product first hop $W_1W_2$. Relay $i$ sends $J_i=f_i(Y_i^n)$ with at most $2^{nc_i}$ values on its own noiseless link. Only $(J_1,J_2)$ reaches the destination. This is the model of [arXiv:2610.12034v1, Section I-A](https://arxiv.org/html/2610.12034v1#S1.SS1). Write $D_W(c)$ for its one-message capacity, $c=(c_1,c_2)\ge0$, $s_c=c_1+c_2$. As in (1),

$$
D_W(c)=\sup_{n,f_1,f_2,P_{X^n}}\frac1n I(X^n;J_1,J_2). \tag{24}
$$

Write $D_n$ for the maximum at a fixed positive $n$, and $D^{(0)}$ for the supremum of finite zero-error rates, not the optimization in (24). The converse is data processing and the error-indicator bound. Repeating the finite channel with output the two indices proves achievability; index alphabet sizes multiply within budget. For integer budgets this block model is equivalent in capacity to strictly causal transmission: collect a block while sending the previous indices. With block error $e_n\to0$, use $k_n\to\infty$ blocks slowly enough that $k_ne_n\to0$ and flush once. A fixed such pipeline is itself a finite trial, so repetition and padding give all sufficiently large lengths as in (1). The same delay costs a vanishing fraction for a repeated zero-error block. Conversely each transmitted word is a function of its relay's observation word. Rational budgets can be grouped to clear denominators. There is no pooling before the two compressions.

**Broadcast coding lemma.** For any finite $(U_1,U_2,X^n)$ followed by $W^n$, the nonnegative rates satisfying

$$
nR_i\le I(U_i;Y_i^n),\qquad
n(R_1+R_2)\le \sum_i I(U_i;Y_i^n)-I(U_1;U_2) \tag{25}
$$

are in $\mathcal B(W)$. This is the constant-cloud, private-message specialization of [arXiv:1006.5166v2, (1)-(5)](https://arxiv.org/html/1006.5166v2#S1). The auxiliaries may be dependent.

**Proof.** Regard $n$ uses as one letter. With both rates positive, first take strict inequalities and choose $l_i>0$ with $nR_i+l_i<I(U_i;Y_i^n)$ and $l_1+l_2>I(U_1;U_2)=I_0$. For each message of user $i$ independently draw a bin of $N_i=\lceil 2^{kl_i}\rceil$ words of $k$ letters from $P_{U_i}^k$. Search the two selected bins for a pair with empirical joint frequencies within $k^{-1/4}$ of the prescribed ones and no off-support letters.

Under the joint product law this event has probability tending to one by the variance bound on each frequency. On the event, the likelihood ratio of that law to the independent one is $2^{k(I_0+o(1))}$ uniformly, by taking logarithms and summing over the fixed support. A random pair therefore qualifies with probability $p\ge2^{-k(I_0+o(1))}$. With either supported word fixed, a random partner qualifies with probability at most $2^{-k(I_0-o(1))}$ by the same ratio against the conditional law. The count of qualifying pairs has mean $N_1N_2p$. Pairs sharing neither word are independent; those sharing one have joint probability at most $p\,2^{-k(I_0-o(1))}$. Its variance divided by its squared mean is thus at most

$$
(N_1N_2p)^{-1}+2^{o(k)}(N_1^{-1}+N_2^{-1})=o(1).
$$

Choose a qualifying pair using only these bins and generate inputs independently using the conditional input kernel. Conditional frequency concentration gives, on arm $i$, information density $k(I(U_i;Y_i^n)+o(1))$ with probability tending to one. Indeed, given the pair each joint count with an output letter is a sum of independent indicators of total variance at most $k$ and the prescribed limiting mean after division by $k$. All wrong-message bins remain independent of the output. Decode a unique message having some word above an information-density threshold strictly between $k(nR_i+l_i)$ and $kI(U_i;Y_i^n)$, with a fixed positive per-letter margin. The likelihood-ratio bound of Section 1 and a union bound give vanishing error. Fix the random code and encoder by averaging, and take closure. If one rate is zero, ordinary coding on the other marginal suffices. $\square$

In particular the normalized sum expression never exceeds $S(W)$: when nonnegative it can be divided under the two individual ceilings, and otherwise use the origin. Its supremum over all blocks equals $S(W)$, since the two independent messages of each reliable code are admissible auxiliaries and their respective information losses are bounded by the decoding errors. Enumerating finite rational trials gives lower semicomputability of $S$; (24) gives the same for $D$ on rational data. For rational budgets the index-size inequality can be checked by integer powers.

**Theorem 5 (quantitative saturation, unconditional).** Put

$$
\Delta=s_c-D_W(c),\qquad
d=\mathrm{dist}_1(c,\mathcal B(W)),\qquad
A_i=\sum_y\max_x W_i(y\mid x)-1.
$$

For all $0<t\le1$,

$$
\boxed{\displaystyle
\Delta\le d\le\frac{\Delta}{t}+\sum_{i=1}^2\log(1+t A_i).} \tag{26}
$$

In particular, $D_W(c)=s_c$ if and only if $c\in\mathcal B(W)$, including the axes. For $0\le\Delta\le1$,
$d\le K\sqrt\Delta$ with $K=1+2(A_1+A_2)$.

**Proof.** Downward closure gives
$d=s_c-\max\{r_1+r_2:r\in\mathcal B(W),\,r\le c\}$
by clipping to $c$. A feasible pair below the budgets is usable by splitting a uniform source message, applying the broadcast code and forwarding the two local decisions. Approach boundaries from below by rectangular restriction; zero coordinates require no bits. This gives $\Delta\le d$.

In a trial of (24) put

$$
\delta=s_c-I(X^n;J_1,J_2)/n,\qquad
a_i=H(J_i\mid X^n)/n.
$$

By the product hop $J_1\perp J_2\mid X^n$, so
$\delta=s_c-H(J_1,J_2)/n+a_1+a_2\ge a_1+a_2$.
Generate **fresh** outputs $(\widetilde Y_1^n,\widetilde Y_2^n)$ by the actual broadcast law $W^n$, independent of the old observations and indices conditional on $X^n$. Now the old indices are legitimate auxiliaries in (25). Put $b_i=H(J_i\mid\widetilde Y_i^n)/n$. The individual ceilings in (25) are at most $c_i$; the normalized sum expression is $H(J_1,J_2)/n-b_1-b_2$. Splitting this sum, or using the origin if it is negative, gives

$$
d\le\delta-a_1-a_2+b_1+b_2. \tag{27}
$$

It remains to bound $b_i$ using only $a_i$ and the marginal channel. We give the details since a claim that the entire old index can be guessed with small error would be too strong.

**Fresh-output lemma.** For each arm,

$$
b_i\le a_i/t+\log(1+tA_i),\qquad 0<t\le1. \tag{28}
$$

For a probability measure $\mu$, write $\mu f$ for integration and $K_{\mu,t}f=(1-t)f+t\mu f$. If $\nu=\bigotimes_j\mu_j$ and $K_t=\bigotimes_jK_{\mu_j,t}$, then for $f\ge0$

$$
t\,\mathbb E_\nu\ln K_t f\ \ge\ \ln \mathbb E_\nu f^t . \tag{29}
$$

First take $f>0$ in one coordinate, normalized to mean one by homogeneity. For $v>0$,

$$
v^t-1\le t\ln(t+(1-t)v)+t^2(v-1).
$$

Indeed the derivative of the right minus left divided by $t$ is
$t+(1-t)/(t+(1-t)v)-v^{t-1}$. For $v\ge1$ the first two terms sum to at least $t+(1-t)/v\ge v^{t-1}$ by weighted arithmetic-geometric means. For $v\le1$ they sum to at most $1/(t+(1-t)v)\le v^{t-1}$. The difference vanishes at one. Average the scalar inequality and use $\ln z\le z-1$ to obtain (29) in one coordinate.

For the induction split off the first coordinate $x$, write $y$ for the rest and $g=K_{t,\mathrm{rest}}f$. The one-coordinate result bounds the left side of (29) below by $\mathbb E_y\ln\mathbb E_x g(x,y)^t$. Convexity of log-sum-exp bounds this below by
$\ln\mathbb E_x\exp(t\mathbb E_y\ln g(x,y))$,
which is at least the right side by induction. Use $f+\varepsilon$ and take a limit for nonnegative $f$.

On one arm write $P=W_i$, $m(y)=\max_x P(y\mid x)$, and let $f_j$ be the indicator of index cell $j$. The positive operator
$L_t=\bigotimes_{k=1}^n[(1-t)I+t m]$,
where $m$ acts by an unnormalized mean, dominates $K_t$ on nonnegative functions for each $\nu=P^n(\cdot\mid x^n)$. Also $L_t1=(1+tA_i)^n$. Thus
$q(j\mid y^n)=L_t f_j(y^n)/(1+tA_i)^n$
is a predictive distribution independent of the unknown input. Given $x^n,j$ of positive mass, the fresh observation has law $\nu$. By (29) and $f_j^t=f_j$, its expected negative log prediction is at most

$$
n\log(1+tA_i)-t^{-1}\log\Pr(J_i=j\mid x^n).
$$

Averaging and bounding conditional entropy by cross entropy proves (28). This finite resampling argument is related to [arXiv:1811.11303v1, Lemma 8](https://arxiv.org/html/1811.11303v1#Thmthm8).

Substitute (28) into (27), use $a_1+a_2\le\delta$, and take the infimum of $\delta$. This proves (26). Choose $t=\sqrt\Delta$ when $0<\Delta\le1$ and use $\log(1+x)\le2x$. At zero take $t\downarrow0$. $\square$

**What needs the product assumption?** Even for a nonproduct memoryless physical hop, replace $a_1+a_2$ in (27) and the identity for $\delta$ by $H(J_1,J_2\mid X^n)/n$, which dominates each $a_i$. Put $\ell=\lceil\log\max_i|\mathcal Y_i|\rceil$. A useful bound, also for product hops with large $A_i$, is

$$
\Delta\le d\le (9+2\ell)\Delta^{1/4}\qquad(0\le\Delta\le1).
$$

Indeed, conditional on $(x^n,j)$ on one arm, the old observation has the product row restricted to its index cell. Its divergence from the row is $-\log\Pr(j\mid x^n)$. Coupling by (2) gives a fresh observation with mean mismatch fraction $u_i\le\sqrt{a_i\ln(2)/2}$. The old word determines $j$, so $b_i\le h_2(u_i)+\ell u_i$ using the actual fraction. The two couplings can be separate because only one-arm marginals occur. Jensen gives $h_2(u)\le2\log(\sqrt u+\sqrt{1-u})\le4\sqrt u$. Thus $d\le\delta+8\delta^{1/4}+2\ell\sqrt\delta$. Take the infimum and simplify. More precisely, if $\Delta\le2^{-2j}$ for an integer $j\ge2$, along trials approaching $\Delta$ each limiting upper mismatch fraction is at most $2^{-j}$. By monotonicity of $h_2$ there,

$$
d\le 2^{-2j}+2(j+2+\ell)2^{-j}.
$$

This proves the same saturation equivalence, not equality of capacities away from saturation. With binary input and one-bit pipes, $(Y_1,Y_2)=(N,N\oplus X)$ for a fresh fair bit $N$ permits one bit by forwarding and taking the XOR, optimal by the input bound. The product of the same marginals carries no information. Neither hop saturates the sum of the pipes.

### Success at the full index grid

For each $n$ use index alphabets of sizes $m_i=\lfloor2^{nc_i}\rfloor$, padding unused indices. For fixed relay maps $f=(f_1,f_2)$ put

$$
p_i(j_i\mid x)=W_i^n(f_i^{-1}(j_i)\mid x),\quad
w_j=\max_{x\in\mathcal X^n}p_1(j_1\mid x)p_2(j_2\mid x),\quad
Z(f)=\sum_j w_j,\quad Z_n=\max_f Z(f).
$$

Here $j=(j_1,j_2)$ and the physical hop is product. Concatenation gives $Z_{n+k}\ge Z_nZ_k$: the peak of a product over independent input words is the product of the peaks. Since $1\le Z_n\le m_1m_2$, the following limit exists:

$$
D_\infty=\lim_{n\to\infty}n^{-1}\log Z_n=\sup_n n^{-1}\log Z_n,\qquad
\Delta_\infty=s_c-D_\infty .
$$

**Theorem 5a (unconditional).** For $M\ge m_1m_2$ uniform messages the largest diamond success probability is $Z_n/M$. At $M=m_1m_2$ this is also the largest probability of simultaneous correct decoding for private broadcast messages of sizes $m_1,m_2$ **on the physical product law**. Its negative normalized logarithm tends to $\Delta_\infty$. Moreover

$$
0\le\Delta_\infty\le\Delta\le d
\le\Delta_\infty/t+\sum_i\log(1+tA_i),\qquad 0<t\le1 . \tag{29a}
$$

In particular the full-grid exponent is positive precisely outside $\mathcal B(W)$. It is not in general the ordinary capacity deficit.

**Proof.** At each received pair the likelihood of any one message is at most $w_j$. Summing gives $MP_{\rm succ}\le Z(f)$ for every $M$. When there are enough messages, assign a distinct one to each pair, encode it with a maximizing input and decode to it on that pair. Extra messages can be ignored. With one message per pair the same input assignment and the two local maps are exactly a private broadcast code, and conversely. This last assertion concerns joint success at finite length, not just vanishing marginal errors. Since $n^{-1}\log(m_1m_2)\to s_c$, the exponent follows. The upper bound on success for arbitrary $M$ also gives $D_W(c)\le D_\infty$.

For the remaining inequality, draw $J=j$ with mass $w_j/Z(f)$, ignoring zero weights, and take $X^n=x(j)$ a maximizing word. This is a new auxiliary law, **not** the law resulting from running the relay maps at these inputs. Set

$$
a_i^*=\tfrac1n\mathbb E[-\log p_i(J_i\mid X^n)],\qquad
\delta_\infty=s_c-\tfrac1n\log Z(f).
$$

By construction $H(J)=\log Z(f)+n(a_1^*+a_2^*)$, so $a_1^*+a_2^*\le\delta_\infty$. Generate fresh broadcast observations given $X^n$. The pointwise cross-entropy estimate preceding (28) applies at each $(x(j),j_i)$ of positive weight. Thus $H(J_i\mid\widetilde Y_i^n)/n\le a_i^*/t+\log(1+tA_i)$ **without** identifying $a_i^*$ with a conditional entropy. As in (27), (25) gives

$$
d\le\delta_\infty+(1/t-1)(a_1^*+a_2^*)+\sum_i\log(1+tA_i).
$$

Take maximizing maps and then the limit to obtain (29a). $\square$

In particular $\Delta_\infty\ge\min\{1,(d/K)^2\}$ with $K$ from Theorem 5. Thus at any rate above $s_c-\min\{1,(d/K)^2\}$ outside the broadcast region, success decays exponentially. This need not cover all rates above $D_W(c)$.

**Lists and interaction.** Allow the relays to exchange a deterministic interactive transcript chosen from at most $B_n$ possibilities before sending their indices. For a fixed transcript, each final map is a function of its own word and the fixed incoming transcript. Extend it arbitrarily on inconsistent words. Dropping the consistency condition can only increase the probability of any index pair for each input. Sum the likelihood bound over transcripts, allowing even a destination that sees the transcript and produces a list of size $L_n^{\rm dec}$:

$$
M P_{\rm succ}\le L_n^{\rm dec}B_n Z_n. \tag{29b}
$$

Thus subexponential lists and transcript counts leave the full-grid exponent unchanged when optimized with the option of not using them. The estimate also applies to randomized schemes by averaging. It is not a claim that a positive conference rate preserves ordinary capacity.

**Strict inequalities.** Let both arms be binary symmetric channels of crossover $1/4$ with independent noise given a common bit, and $c_1=c_2=1$. Both words can be forwarded in full. Merging output cells cannot increase the sum of their maximum likelihoods. On one use the two agreeing cells each have peak $9/16$, the two disagreeing cells $3/16$; the sum multiplies over uses. Thus $D_\infty=\log(3/2)$. For ordinary capacity the first output contributes at most one bit of entropy, and the difference has entropy $h_2(3/8)$; uniform input makes the first output uniform independent of the difference. The broadcast region is the triangle of sum $1-h_2(1/4)$, by coupling its identical marginal outputs together for the converse and time sharing for the lower bound. Therefore

$$
0<\log(8/3)=\Delta_\infty
<1-h_2(3/8)+2h_2(1/4)=\Delta
<1+h_2(1/4)=d .
$$

The middle comparison follows from $2^{8\Delta}=2^{16}5^5/3^9>(8/3)^8$; the last uses monotonicity of $h_2$ below $1/2$.

## 9. One equal-link test for a broadcast sum threshold

**Theorem 6 (unconditional).** Let $m=\lceil\log|\mathcal X|\rceil$, $L=8m+1$ and $0\le q\le m$. Append to $W$ a bank of $L$ independent channels, each with one input $B\in\mathbb Z_8$ and outputs $B+N_1,B+N_2$ modulo eight. The two noises are independent and have common law

$$
p=(32,16,8,4,1,1,1,1)/64 .
$$

Denote the augmented broadcast law by $W^+$; take the product of its marginals for the physical diamond. With $c_1=c_2=(L+q)/2$,

$$
\begin{aligned}
S(W^+)&=S(W)+L,\\
\mathrm{dist}_1(c,\mathcal B(W^+))&=(q-S(W))_+,\\
D_{W^+}(c)=L+q&\quad\Longleftrightarrow\quad S(W)\ge q .
\end{aligned} \tag{30}
$$

Moreover, the final cut $L+q$ is strictly smaller than each other cut at a known common input law.

**Proof.** Each padding marginal has capacity one: $H(p)=2$ and the uniform input produces three output bits. Split an extra $L$ bits of rate between the two private messages and transmit them as one stream decoded by both receivers. A single code suffices because the marginals coincide. Together with a base code this proves the lower bound on $S(W^+)$.

For the reverse bound, **only in the broadcast problem**, couple the two padding outputs identically. Call their common word $Z$. For any code, $I(M_1,M_2;Z)\le nL$ by the memoryless padding channel bound. At each supported $Z=z$, the old outputs still follow $W^n$ given the old input and messages. Use the conditional law of $(M_1,M_2,X^n)$ in (25). The messages need not be independent after conditioning. The sum expression gives

$$
H(M_1,M_2\mid Z=z)-\sum_i H(M_i\mid Y_i^n,Z=z)\le n S(W).
$$

Average and use vanishing decoding error. This proves the first assertion without assuming additivity for different broadcast channels. For the distance, choose a base pair of sum $\min(q,S(W))$. Neither coordinate exceeds $q\le c_i$. The two unused budgets sum to at least $L$, so one can fit the entire common stream between them. The sum ceiling gives the reverse inequality. Apply Theorem 5.

In the **physical diamond** the two padding outputs must instead be generated independently given the input. Use independent uniform input components, including the base. Write $X^+,Y_1^+,Y_2^+$ for the resulting augmented variables. The four cut expressions are

$$
I(X^+;Y_1^+,Y_2^+),\quad c_1+I(X^+;Y_2^+),\quad
c_2+I(X^+;Y_1^+),\quad c_1+c_2 . \tag{31}
$$

Their minimum maximized over input laws is an upper bound by (24): keep both original observations, keep one and charge the other index its budget, or charge both budgets. Memorylessness and concavity of mutual information give the same time-averaged input law for all four bounds. Each marginal information is at least $L>c_i$. For each uniform padding symbol,

$$
I(B;B+N_1,B+N_2)=H(N_2-N_1)-1\ge 9/8 .
$$

Indeed the first output is uniform independent of the difference. The noise law contains the uniform law with mixture weight $1/8$ (subtract $1/64$ from every entry). Condition on the corresponding mixture flag for $N_1$. On the uniform branch the difference has entropy three; on the other branch it has entropy at least two by conditioning further on $N_1$. The joint information is therefore at least $9L/8>L+q$. This proves the strict inequalities at one law and fixes the optimized cut-set value on both sides of the test. $\square$

The smaller choice $L=\lfloor8m/5\rfloor+1$ also works. Indeed the cyclic difference has counts $(1364,711,382,213,120,213,382,711)$ out of $4096$, by summing products of the two noise counts at each displacement. For this vector $v$, $\prod_j v_j^{v_j}<2^{38400}$, so its entropy exceeds $21/8$ and the joint information exceeds $13/8$. Hence $5L/8>m$ suffices. The choice in (30) avoids this finite calculation.

**A tunable alternative.** The sum argument applies to any independent additional input whose two marginals are identical channels of capacity $K_{\rm pad}$: replace $L$ by $K_{\rm pad}$ in the common-stream argument and the bound on $I(M_1,M_2;Z)$. In particular if the equal pipes have rate $c\ge m$, a sum-maximizing base pair fits inside them. Filling the remaining space up to $K_{\rm pad}$ gives $d=(2c-S(W)-K_{\rm pad})_+$.

Use a common input bit with two independent binary symmetric noises of crossover $t\in[1/4,1/2]$. Each marginal capacity is $K(t)=1-h_2(t)$. Uniform input gives joint information

$$
1+H(N_1\oplus N_2)-2h_2(t)\ge (1+2t)K(t)\ge 3K(t)/2 .
$$

Indeed $N_1$ is a uniform bit with probability $2t$ and otherwise zero. Condition on this mixture flag to bound the difference entropy. Also $K(1/4)>1/8$ since $3^2>2^3$. Take $c=2m+2$ and $16c$ independent copies of this padding bit. For any rational $0\le q\le m$ and $h>0$ one can find a dyadic $t\in(1/4,1/2)$ with

$$
2c-q<K_{\rm pad}=16c\,K(t)<2c-q+h .
$$

Continuity and the endpoint bounds give a nonempty open set; dovetail certified logarithm intervals at dyadic points until both strict inequalities hold. Since $K_{\rm pad}>3c/2$, the last cut is strictly smallest at uniform independent inputs. We have
$(q-S(W)-h)_+\le d\le(q-S(W))_+$.
The alphabet sizes and integer pipes here depend on the base shape but not on the comparison or its precision.

## 10. Numerical and decision consequences for the diamond

**BC.** There is no uniform algorithm which, on input a finite rational two-receiver broadcast law and a positive rational tolerance, approximates its vanishing-average-error private-message sum capacity to within that tolerance.

**Theorem 7 (under BC).** No algorithm achieves any fixed finite additive error for diamond capacity, even with strictly positive dyadic product first hop, equal positive integer pipes and the strict cut inequalities of Theorem 6. On this class saturation is not co-enumerable. For each fixed rational $\gamma>0$, even the promise $\Delta=0$ versus $\Delta\ge\gamma$ is undecidable.

**Proof: reduction of precision.** First, BC persists for strictly positive dyadic marginals. Approximate each row of each marginal within total variation $\theta\le1/2$ by a positive dyadic row. One can mix in a small uniform component and round on a sufficiently fine dyadic mesh, adjusting the last entry. Couple the old and new output words coordinatewise at the same input. Given either word, the other has conditional entropy at most $n\eta_i$, where $\eta_i=h_2(\theta)+\theta\log|\mathcal Y_i|$, by the mismatch description after (2). Thus the mutual information with any fixed auxiliary changes by at most this amount, by adjoining the other word. Apply this in both directions to the supremum of the sum expressions in (25). The sum of the two per-letter bounds is an effective modulus for $S$, so requested precision on the restricted class would suffice on all inputs. The padding of Section 9 preserves positivity and dyadic probabilities.

Two further consequences will be useful. At any fixed input law the joint-output information on the product hops changes by at most $\eta_1+\eta_2$, using separate arm couplings. If $r\in\mathcal B(W)$, the perturbed region contains $((r_i-\eta_i)_+)_{i=1,2}$. Use the actual independent messages of reliable codes as auxiliaries in (25) on the new channel. Each ceiling drops by at most $\eta_i$ per use, the dependence penalty is zero, and we take closure. For an independent reset of probability $\theta$ the same bounds follow directly by describing the flag and lost symbol.

There is a qualitative reduction already in Theorem 5. On a square grid of mesh $h=1/k$ in $[0,m]^2$, discard a point when a certified upper estimate of its diamond capacity is less than the sum of its coordinates. The largest remaining sum plus $2h$ always bounds $S(W)$ from above by rounding down. Eventually all infeasible points are discarded; dovetail with the increasing lower estimates from (25) until the bounds differ by less than $3h$. This does not test equality of computed reals.

The quantitative bound gives a finite list of queries with tolerances fixed **in advance**, all with equal pipes. Compute $K$ of Theorem 5 for $W^+$ and put $\rho=(h/K)^2\le1$. For each $q=0,h,\ldots,m$, use the budgets of (30), estimate $\Delta$ to error at most $\rho/4$, and mark the point if the estimate is at most $\rho/2$. Every $q\le S(W)$ is marked. Every marked point has $\Delta\le3\rho/4$, so

$$
(q-S(W))_+\le K\sqrt\Delta\le h.
$$

The largest marked point is within $h$ of $S(W)$. In particular a deficit $q-S(W)>h$ forces a shortfall $\Delta>\rho$, not just failure of an exact equality.

Alternatively use the tunable binary bank of Section 9, and set $\rho=(h/(9+2\ell))^4$ with $\ell$ for the enlarged outputs. Every $q\le S(W)$ is again marked, and every mark has $d\le h$, hence $q\le S(W)+2h$. This version uses equal integer pipes and the same alphabet sizes for all the requested precisions for a given base shape.

For a purported fixed-error algorithm hardwire an integer upper bound $E$ on its error. Group $b$ uses of the same augmented channel, with $b$ clearing the budget denominators and $E/b\le\rho/4$. Then

$$
D_{(W^+)^{\otimes b}}(bc)=bD_{W^+}(c). \tag{32}
$$

Flatten a grouped block in one direction. In the other, split one uniform message into $b$ independent parts, run parallel codes, and combine each relay's indices. The error is at most $b$ times the original and the range sizes multiply. The same scaling holds for $D^{(0)}$. Equation (31) scales at the product input, so every grouped query meets the promised restrictions. Dividing the answer by $b$ would give the forbidden algorithm for $S$. Unlike tuning the bank, this amplification grows the alphabets.

**Proof: exact comparisons.** If nonsaturation were enumerable, (30) and denominator clearing would semidecide $S(W)<q$ on the restricted broadcast class. The cases $q<0$ and $q>m$ are trivial. The opposite strict comparison is already semidecidable by (25). Search in parallel for arbitrarily short rational intervals strictly bracketing $S(W)$, contradicting BC. This proves the claim about co-enumerability, which concerns equality, not an externally supplied tolerance.

If a promise solver existed, run it in parallel on all positive integer groupings of an equal-integer-pipe instance. Accept nonsaturation on the first answer reporting a gap. Saturated instances remain saturated under every grouping. For a nonsaturated instance some grouping has $b\Delta\ge\gamma$, so this procedure eventually accepts. Behavior off the promise cannot cause false acceptance on a saturated input. This again contradicts non-enumerability of nonsaturation. $\square$

Unconditionally, on rational data $D_W(c)>r$ is enumerable and saturation lies in $\Pi^0_2$ by (24), using $\forall j\ge1,\ D_W(c)>s_c-2^{-j}$. The analogous membership bounds for $D^{(0)}$ use finite support enumeration. Under BC a decider for all strict rational thresholds of ordinary capacity would give requested precision by bisection and is impossible. No completeness result for unrestricted saturation is inferred. On the restricted class in Theorem 7 this is also a test of optimality of the cut-set bound. A strictly positive first hop forces $D^{(0)}=0$: the same observation pair is possible for every message. Theorem 7 makes no zero-error hardness claim.

### Continuity at fixed diamond shape

**Unconditional lemma.** Ordinary diamond capacity is continuous jointly in the physical hop and the budgets at fixed alphabet sizes. This includes nonproduct physical hops. In this paragraph denote capacity for the actual joint row law $P$ by $D(P,c)$. If $P'=(1-\eta)P+\eta R$, then

$$
D(P',c)\le D(P,c)+\eta\log|\mathcal X|,\qquad
|D(P,c)-D(P,c')|\le\|c-c'\|_1 .
$$

**Proof.** Reveal the independent replacement pattern in (24), then the source letters and both observations at the replaced positions. Their information cost is at most the expected number of replaced letters times $\log|\mathcal X|$: given those input letters and the pattern the observations reveal nothing about the remaining inputs. Conditional on the revealed values, the residual experiment can run on $n$ ordinary uses of $P$, putting dummy inputs at replaced sites and hardwiring the revealed observations into the two relay maps. This keeps the $nc_i$ budgets unchanged. The conditioned input distribution is allowed in (24), giving the first bound. As $P'\to P$ one can take $\eta=\max_{P(y\mid x)>0}(1-P'(y\mid x)/P(y\mid x))_+\to0$, where $y$ denotes both outputs. This proves upper semicontinuity; (24) gives lower semicontinuity at fixed budgets.

Coarsen the indices on each arm into at most $\lfloor2^{nc_i'}\rfloor$ bins of sizes differing by at most one. Each bin has size at most $\lceil 2^{nc_i}/\lfloor2^{nc_i'}\rfloor\rceil$, so the information loss is at most $n(c_i-c_i')_++2$ bits per arm. First repeat any given trial arbitrarily many times, to remove these rounding constants after normalization. Exchange the budgets for the other direction. $\square$

Larger budgets than $\lceil\log|\mathcal Y_i|\rceil$ on arm $i$ are redundant. On the resulting compact domain, uniform continuity gives a finite net and a rational estimate at each center for any one fixed positive accuracy. These can be hardwired nonuniformly. This is why the next implication concerns a **precision input**, not a fixed positive gap.

### A fixed-shape implication at varying precision

**Input F.** Assume an effective map from machines to rational broadcast laws of shape $(118259968,17,17)$, with rationals $0<u\le1/128$, $0<e_*\le1$ and a specified idle input law. Put $b=8(1-u)$. Assume $(b/2,b/2)\in\mathcal B(W)$, $S(W)=b$ on nonhalting and $S(W)\ge b+e_*$ on halting. Require the idle law to have marginal informations at least $b/2$ and joint information under the product coupling at least $b$. The idle condition holds, for example, for independent uniform four-bit inputs seen through erasures of probability $u$. This is a separate quantitative hypothesis; BC does not supply the shape, balance or idle law.

**Corollary 7a (under F).** At the fixed first-hop shape $(236519936,34,34)$ with positive dyadic product rows and two four-bit pipes, no algorithm computes ordinary diamond capacity to requested precision. The last cut is strictly smallest at a specified law.

**Proof.** Put $\gamma=ue_*$ and $\eta=\gamma/32$. Approximate each base marginal by a positive dyadic channel with information loss at most $\eta$ as above. Append just one common binary input with independent binary symmetric outputs. Choose dyadic $1/4<t<1/2$ by the open-interval search of Section 9 so that

$$
8u-5\gamma/8<K(t)<8u-3\gamma/8 .
$$

Both endpoints are positive and below $K(1/4)$. The input and each output alphabet double. In nonhalting instances the new sum is at most $b+2\eta+K(t)<8-5\gamma/16$. On halting one cannot assume a balanced sum gain. Mix the idle rate pair with weight $1-u$ and a sum-maximizing pair with weight $u$. The sum is at least $b+\gamma$ and each coordinate is at most $4(1-u)^2+5u<4$ since $\log17<5$. After perturbation a pair below the two budgets still has sum at least $b+\gamma-2\eta$. Adding $K(t)$ gives more than $8+5\gamma/16$, so split just enough common rate to fill both budgets. By Theorem 5 the diamond saturates.

At the idle input and independent uniform binary input, both marginal informations exceed $4(1-u)-\eta+8u-5\gamma/8>4+3u$. The joint information exceeds $8(1-u)-2\eta+\tfrac32(8u-5\gamma/8)\ge8+3u$. These are the three strict comparisons in (31). On nonhalting the distance is greater than $\gamma/4$. The fourth-root estimate of Section 8 with $\ell=6$ gives

$$
\text{halting}:\ D=8,\qquad
\text{nonhalting}:\ D\le8-\rho_e,\qquad
\rho_e=(\gamma/128)^4 ,
$$

since $4(9+2\ell)=84<128$; $\Delta>1$ is immediate. One query within $\rho_e/4$ decides halting. The number of table entries is fixed, not the bit lengths of their probabilities. This is **not** a fixed positive gap. $\square$

## 11. Game inputs and direct diamond gaps

### 11.1. A sufficient input for BC

Here is a separate route to BC which makes the additional hypothesis explicit. A game has finite question alphabets $\mathcal Q_i$, answer alphabets $\mathcal A_i$, independent uniform questions and a nonempty relation of winning records
$E\subseteq\mathcal Q_1\times\mathcal A_1\times\mathcal Q_2\times\mathcal A_2$.
Let $L_n$ be the maximum number of question-word pairs won in all coordinates by two deterministic local tables $a_i^n=f_i(q_i^n)$. Each table may read its entire local word. Set

$$
\Gamma=\sup_{n\ge1}\frac1n\log L_n .
$$

Concatenation makes $\log L_n$ superadditive, hence this supremum is a limit. Every $L_n$ is computable by finite enumeration.

**Strict-cut hypothesis SC.** Machines map effectively to such games with
$\Gamma>\log(|\mathcal Q_1||\mathcal Q_2|)-6$ on halting and
$\Gamma<\log(|\mathcal Q_1||\mathcal Q_2|)-6$ on nonhalting. Equivalently, the limiting $n$th root of the all-win probability lies strictly above or strictly below $1/64$. This hypothesis is not proved here. It is not part of FA.

**Proposition 8 (unconditional transfer).** For any such game and positive integers $p_i$ one can compute a broadcast channel with

$$
0\le S-p_1-p_2-\Gamma\le\kappa_1+\kappa_2,\qquad
\kappa_i=\log(1+(|\mathcal A_i|-1)2^{-p_i}). \tag{33}
$$

**Proof.** First suppress word superscripts. For any law on $T=(Q_1,A_1,Q_2,A_2)\in E^n$,

$$
H(T)-H(A_1\mid Q_1)-H(A_2\mid Q_2)\le\log L_n . \tag{34}
$$

Give a record $t$ weight $w(t)=\prod_i P(a_i\mid q_i)$, completing the kernels off support arbitrarily. Independently sample the two local tables using those kernels, one answer word for each question word. The sum of weights over legal records is their expected winning count, at most $L_n$. The left side of (34) is $\mathbb E\log(w(T)/P(T))$, so the bound follows by concavity of the logarithm. Equality holds for the uniform law on the won records of maximizing tables. This trial law need not have independent questions.

The channel input is a legal record and two payloads $B_i$ of $p_i$ bits each. Represent each answer injectively by $d_i=\lceil\log|\mathcal A_i|\rceil$ bits. Receiver $i$ observes

$$
O_i=(Q_i,G_i,Z_i),\qquad Z_i=B_i\oplus G_i A_i ,
$$

where $G_i$ is a fresh independent uniform binary $p_i$ by $d_i$ matrix and multiplication is over the binary field. For the lower bound use the uniform won set at length $n$ and independent uniform payloads. The auxiliaries $(Q_i,B_i)$ are recovered exactly on their own arms, since $Q_i$ determines the local answer word. The sum in (25) is their joint entropy $n(p_1+p_2)+\log L_n$. No Cartesian product structure of the won set is assumed.

For the upper bound, again let variables be words of length $n$. In any code, condition on $(M_i,Q_i)$. Independently of the actual answer and fresh seeds, draw a dictionary assigning to each answer word a payload word with the correct conditional law given that answer and the conditioning variables. Use the entry of the actual answer. This preserves the joint law on the arm under discussion. Conditional on the dictionary and actual answer, a rival at Hamming distance $j$ collides with the same masked word with probability at most $2^{-p_i j}$: at each differing position the seed maps a fixed nonzero difference to an independent uniform string. Including the true word, the expected list size is at most

$$
\sum_{j=0}^n\binom nj(|\mathcal A_i|-1)^j2^{-p_i j}=2^{n\kappa_i}.
$$

The remaining answer entropy given the dictionary, seeds and masked word is at most $n\kappa_i$ by the list bound and concavity. Before seeing the masked word the dictionary and seeds gave no information on the answer under the conditioning. Consequently

$$
H(Z_i\mid G_i,M_i,Q_i)\ge H(A_i\mid M_i,Q_i)-n\kappa_i .
$$

Writing $D_i=(Q_i,A_i)$ and using $H(Z_i)\le np_i$ gives
$I(M_i;O_i)\le n(p_i+\kappa_i)+H(Q_i)-H(D_i\mid M_i)$.
The messages are independent, so

$$
I(D_1;D_2)\le I(D_1,M_1;D_2,M_2)
\le H(D_1\mid M_1)+H(D_2\mid M_2).
$$

Thus the residual sum is bounded by $H(Q_1)+H(Q_2)-I(D_1;D_2)$, exactly the left side of (34). The error-indicator bound and passage to the limit prove (33). $\square$

Since $\kappa_i\le2(|\mathcal A_i|-1)2^{-p_i}$, requested precision for $S$ would compute $\Gamma$ by increasing the widths and subtracting the known offset. Under the strict-cut hypothesis, refine the resulting interval and an interval for the threshold until they are disjoint. This would decide halting. Thus the hypothesis suffices for BC and then Theorem 7. There is no need for a uniform distance from the game threshold, but **strictness on both branches** is essential to this argument.

### 11.2. Charging a relay for selecting its index using a seed

We next bypass the distance modulus. Its constants depend on the first-hop alphabets, and a statement about vanishing error alone cannot transfer zero-error hardness.

For a nonnegative site weight $H$ write $v_n(H)$ for the maximum expected product of its $n$ weights under independent uniform questions and deterministic local tables on whole words. Randomizing the tables cannot improve the maximum. For a Boolean game $H$ let $H_\theta=\theta+(1-\theta)H$, $0<\theta\le1$. A new first-hop input consists of a legal record of $H$, two free $p$-bit packets $U_i$ and a common $L$-bit word $B$. The outputs are

$$
Y_i=(B,Q_i,F_i,Z_i),\qquad Z_i=U_i+f^i_{A_i}(F_i).
$$

The seeds $F_i$ are fresh independent uniform $s_i$-bit strings. Addition is in an abelian group of order $2^p$. Assume the shifted collision bound

$$
\Pr\{f^i_a(F_i)-f^i_{a'}(F_i)=z\}\le\theta\qquad(a\ne a',\ \text{every }z).
$$

For instance the binary matrix masks of Section 11.1 work with $\theta=2^{-p}$. Set $\ell_i=\log|\mathcal Q_i|$.

For questions $(q,t)$ and guessed answers $(\hat a,\hat b)$ define $G_*(q,\hat a,t,\hat b)$ as $\theta$ to the power

$$
\min_{a,b:H(q,a,t,b)=1}(\mathbf1_{\{a\ne\hat a\}}+\mathbf1_{\{b\ne\hat b\}}),
$$

with weight zero when there is no legal record. Thus $G_*\le H_\theta$; an illegal guess may require **both** answers to change.

**Lemma 8a (unconditional).** For this product hop, at every positive length,

$$
2D_n\le s_c+L+\ell_1+\ell_2+2p+\frac1n\log v_n(G_*). \tag{34a}
$$

In particular one may replace $G_*$ by $H_\theta$. If $v_n(H)\ge2^{-Ln}$ for some $n$, integer budgets $c_i\le\ell_i+p$ give $D^{(0)}=D=s_c$. With strict inequality in the game condition, a finite zero-error code covers every permitted index pair at some length.

**Proof of the upper bound.** Suppress word superscripts. In any trial of (24), put $I_n=I(X^n;J_1,J_2)$ and $\sigma_i=H(J_i\mid X^n)$, in bits per block. On one arm omit $i$ and put $K=(B,Q,J)$, $R=(A,U)$. At each supported $k$ compare the law of $(R,F)$ given $K=k$ to $P_{R\mid k}\times{\rm Unif}(F)$. The divergence $\delta_k$ has mean

$$
ns_i-H(F\mid K,R)\le ns_i-H(F\mid X^n,J)
=I(F;J\mid X^n)\le\sigma_i .
$$

Under the comparison law, at seed $f$ the ciphertext mass is
$P_f(z)=\sum_{a',u'}P(a',u'\mid k)\mathbf1_{\{u'+f_{a'}(f)=z\}}$,
with masks applied coordinatewise. Project divergence onto $(F,Z)$ to obtain

$$
H(F,Z\mid K=k)\ge ns_i-\mathbb E[\log P_F(Z)\mid k]-\delta_k .
$$

For fixed $r=(a,u)$ put $g(f)=P_f(u+f_a(f))$. Jensen applied after dividing by the likelihood ratio gives

$$
\mathbb E_{F\mid r,k}\log g(F)
\le\log\mathbb E_{\rm unif} g(F)+D(P_{F\mid r,k}\Vert{\rm Unif}).
$$

Under uniform seeds the shifted collision bound gives
$\mathbb E_{\rm unif}g(F)\le z_k(a):=\sum_{\hat a}P(\hat a\mid k)\theta^{d_H(a,\hat a)}$.
Each changed answer requires a prescribed mask difference, independently across sites. The last divergence averages to the same charge as before. Restoring indices and writing $z_i=z_{K_i}(A_i)$ gives

$$
H(F_i,Z_i\mid K_i)\ge ns_i-\mathbb E\log z_i-2\sigma_i .
$$

In particular we have not assumed the seed uniform **after** observing the relay's decision. Since $J_i$ is a function of the output, expand $H(J_i\mid B)=I(J_i;Q_i,F_i,Z_i\mid B)$ and bound $H(F_i,Z_i\mid B,Q_i)\le n(s_i+p)$. Using conditional independence of the indices given $X^n$,

$$
\begin{aligned}
I_n&\le H(B)+H(J_1,J_2\mid B)-\sigma_1-\sigma_2\\
&\le n(L+2p)+\sigma_1+\sigma_2+\Psi,\\
\Psi&=\sum_i I(J_i;Q_i\mid B)-I(J_1;J_2\mid B)+\mathbb E\log(z_1z_2).
\end{aligned}
$$

At fixed $(B,Q_1,J_1,Q_2,J_2)$ draw independent guesses from $P_{A_i\mid K_i}$. Let $V$ be their conditional expected product of $G_*$ weights. Relative to any actual legal word the number of answer changes dominates the sum of the distances to legality. Averaging over the guesses gives $z_1z_2\le V$ pointwise. The information terms in $\Psi$ equal $H(J_1,J_2\mid B)-\sum_i H(J_i\mid Q_i,B)$. Adjoin the questions to the first entropy. At each $B=b$ use the log-sum inequality as in (34), now with weights $V\prod_i P(j_i\mid q_i,b)$. The sum of these weights over indices and question words is at most $2^{n(\ell_1+\ell_2)}v_n(G_*)$: first sample an index and then an answer locally on each arm, completing unsupported kernels arbitrarily. Thus

$$
\Psi\le n(\ell_1+\ell_2)+\log v_n(G_*).
$$

Finally $\sigma_1+\sigma_2=H(J_1,J_2)-I_n\le ns_c-I_n$, proving (34a). This upper bound survives independent output degradation even at finite length: simulate the degradation at the relays, reveal its independent random seeds, and apply the bound at each fixed seed. $\square$

**Proof of zero-error achievability.** Repeat maximizing local tables to a length $N$ divisible by $n$. Form a bipartite graph on the two sets of vertices $(Q_i^N,U_i^N)$, with an edge for every pair of packet words whose question pair is won by the repeated tables. The density is at least $v_n(H)^{N/n}$. On an edge each relay recovers its vertex exactly: it computes its own answer word from its questions and removes the mask using its observed seed.

For each of the $2^{NL}$ common words choose a uniform permutation of each vertex set, independently on the two sides and across common words. Each relay sends the permuted vertex number if in its permitted range, an arbitrary valid index otherwise. The ranges fit by $c_i\le\ell_i+p$. For a fixed permitted index pair the two inverse images are independent uniform vertices. The probability that no common word covers this pair is at most

$$
\exp\{-2^{NL}v_n(H)^{N/n}\}.
$$

Some fixed permutations therefore cover at least a fraction $1-e^{-1}$. Index those pairs by a single message and choose a witnessing word and edge for each. This gives zero error at rates tending to $s_c$. In the strict case the failure bound is doubly exponentially small, so a union bound covers every pair for large multiples. Randomness was used to choose the code, not shared during transmission. $\square$

### 11.3. Keeping the other cuts strictly larger

Before making the channel, allow one further way of winning a game $G$: both players must choose a disjoint fallback tag and correctly name the other's whole question. Call the enlarged game $H$. Every question pair then has a legal record. Use uniform independent questions, their fallback answers, independent uniform packets and a uniform common word. Each marginal information is $L+\ell_i+p$ and the joint information is $L+\ell_1+\ell_2+2p$. Indeed the marginal ciphertext is uniform given the question, common word and seed; the joint observer recovers all free fields. An independent reset costs at most the per-arm quantities in Section 10.

Suppose $v_j(G)\le\alpha^j$ for $1\le j\le n$ and both log question sizes are at least $w$. For any $0<\lambda<1$,

$$
v_n(H_\theta)\le(\alpha^{1-\lambda}+2^{-\lambda w}+\theta)^n. \tag{34b}
$$

For a specified set of $d$ fallback sites, freeze the questions there. Success on all other sites has probability at most $\alpha^{n-d}$, because the restricted strategies induce ordinary tables there, with nonordinary answers replaced arbitrarily. Separately, freezing one player's entire word fixes guesses of the other questions at the $d$ sites, at cost at most $2^{-wd}$. Bound the minimum of these bounds by their weighted geometric mean, not their product, and sum over patterns. This proves the bound without $\theta$ at every sublength. Expand the softened product over subsets of tested sites and freeze the unused questions, giving at most $[\theta+(1-\theta)(\alpha^{1-\lambda}+2^{-\lambda w})]^n$. This implies (34b). Adding independent unused question bits to $G$ does not change its values, by freezing them for the upper bound and ignoring them for the lower bound.

### 11.4. Zero-error consequences of SC

**Corollary 8b (under SC).** Even for the unsmoothed product diamond with equal positive integer pipes and a strictly smallest last cut at a specified input, both ordinary and zero-error capacity lack a uniform algorithm of any fixed additive accuracy. For each capacity, saturation is not co-enumerable, even a fixed-shortfall promise is undecidable, and the ordinary conclusions persist on strictly positive dyadic rows.

**Proof.** Put $r=\sup_n v_n(G)^{1/n}$ for the SC game. For each integer $m\ge1$ group $m$ sites and require all to win. Put

$$
w=\max\{8m(m+1),\lfloor\log|\mathcal Q_1|^m\rfloor,\lfloor\log|\mathcal Q_2|^m\rfloor\}.
$$

Pad each grouped question with unused bits to give log sizes $\ell_i\in[w,w+1)$. Add the fallback. Use the matrix masks, $p=8m$, $L=6m$ and both budgets $c=w+p-1$. Use either the raw hop or independent dyadic resets to positive dyadic laws with per-arm loss below $1/2$. Such laws exist even on alphabets of size not a power of two. The three other cuts are strictly larger by Section 11.3.

On halting some $n$ has $v_n(G)>2^{-6n}$. Running these tables on each of the $m$ lanes gives a grouped length-$n$ witness above $2^{-6mn}$. By Lemma 8a the raw channel saturates even at $c+1$ on both pipes, with zero error. Theorem 5 gives broadcast feasibility there, so Section 10 gives feasibility at $c$ after reset, hence ordinary saturation.

On nonhalting use (34b) with $\alpha=r^m$, $\lambda=1/(m+1)$ and $\theta=2^{-8m}$. Uniformly in $n$,

$$
v_n(H_\theta)^{1/n}\le r^{m^2/(m+1)}+2\cdot2^{-8m}\le2^{9-\beta m},
\qquad \beta=\min(8,-\log r)>6 .
$$

Here $m^2/(m+1)>m-1$ and $2^8+2<2^9$. Since $\ell_1+\ell_2+2p-2c<4$, (34a) gives $2c-D\ge[(\beta-6)m-13]/2$. This diverges without a computable choice of a sufficient $m$ from SC alone.

All $m$ saturate on halting; on nonhalting all sufficiently large $m$ have any prescribed shortfall. Dovetail over $m$. An enumerator of nonsaturation, a fixed-shortfall promise solver, or a fixed-error evaluator would semidecide nonhalting. For the evaluator accept when its estimate plus a fixed integer error bound falls below $2c$. No off-promise behavior can cause acceptance on a halter. This argument needs no known margin at the game threshold. $\square$

### 11.5. A proportional gap given width control

**Input WG.** From a machine, a horizon $T\ge1$ and any lower bound on $k$, effectively obtain a power of $16$, $k\ge2^{48}$ meeting the bound, and a Boolean game $G$ on independent uniform binary-string questions of widths at most $w=2^{2052}k$, with each answer encodable in at most $2^k$ bits. For $a=2^{-36}k$ require

$$
\begin{array}{ll}
v_j(G)\le2^{-(2k+a)j} & \text{through }T\text{ on both branches and for all }j\text{ on nonhalting},\\
v_n(G)>2^{-2kn}\text{ for some }n & \text{on halting}.
\end{array}
$$

This is a hypothesis on ordinary, unweighted all-win values. No width bound or effective separation of this kind is inferred from SC.

**Corollary 8c (under WG).** There is a many-one reduction to ordinary saturation versus a proportional shortfall, even for equal positive integer pipes and strictly positive dyadic product rows with density bounded below relative to uniform. On the raw hop the same conclusion holds for zero error.

**Proof.** Pad both questions to $w$ bits and add the fallback. Since $w\le2^k$, the extended answers have fixed encodings of length at most $2^{k+1}$ bits including the tag. Set

$$
p=4k,\qquad L=2k,\qquad c_1=c_2=w+p-a/8 .
$$

The budgets are integers. Use a uniform seed in the field of $2^p$ elements. Take the answer bits as coefficients of the **positive** powers in a polynomial and evaluate at the seed. Distinct answers give a nonconstant difference even after an arbitrary constant shift. Root counting proves the shifted collision bound with $\theta=2^{1-3k}$. The field is effective, for example by exhaustive search for an irreducible polynomial.

At each protected length $j$ apply (34b) with $\lambda=2^{-40}$. Since $\lambda(2k+a)<a/4$, $\lambda w\ge2k+a$ and $3k-1\ge2k+a$, the three terms sum to at most $2^{-(2k+3a/4-2)}$. Consequently (34a) gives

$$
D_j\le s_c-a/4+1\le s_c-a/8,
$$

using $a\ge4096$. On halting the raw channel saturates with zero error even at the larger budgets $w+p$ by Lemma 8a.

Reset each arm independently to an unmarked uniform letter with probability $2^{-2100}$. The product row masses are at least $2^{-4200}/(|\mathcal Y_1||\mathcal Y_2|)$. Each output has width $w+2p+L<2^{2053}k$, so the per-arm loss is less than $1+2^{-47}k<a/8$. Section 10 and Theorem 5 preserve ordinary saturation at the stated budgets on halting. Degradation preserves the finite upper bounds, and Section 11.3 still gives the three strict cut inequalities. In summary,

$$
\text{halting}:\ D=s_c,\qquad
\text{nonhalting}:\ D\le s_c-2^{-39}k,\qquad
2^{-39}k>2^{-2093}s_c ,
$$

because $s_c<2^{2054}k$. Thus the two intervals for $|\widehat D-D|\le2^{-2095}D$ are disjoint. We can also require the additive shortfall to exceed any prescribed constant. For each fixed rational $g>0$, equality under the promise $D=s_c$ or $D\le s_c-g$ is therefore $\Sigma^0_1$-complete in the promise sense: use $D>s_c-g/2$ for semidecision. The strict comparison $D>q$ for a supplied rational $q$ is likewise $\Sigma^0_1$-complete. On the raw hop one may substitute $D^{(0)}$ using finite support enumeration. No classification of unrestricted equality follows. $\square$

### 11.6. Identical additive arms up to one input permutation

**Proposition 8d (unconditional construction).** The game can be encoded solely in a permutation of the input to one of two copies of a square binary additive-noise channel. Uniform input then maximizes all the cuts simultaneously, and the optimized cut values are independent of the game at fixed dimensions. This remains true after independent uniform resets. The two marginals need not coincide **on the same input**, and the permutation need not be linear.

**Proof.** Let the game $G$ have two $w$-bit questions $q,t$. Represent each answer $a,b$ by $2d-1$ bits, decoding surplus strings to existing answers, where $2d-1\ge w$ and $1\le p\le d$. Split $a=(a_0,a_1)$ and $b=(b_0,b_1)$ with first parts of width $w$. Take $L\ge0$ and the input

$$
x=(B,q,t,a,b,U_1,U_2,h),\qquad |B|=L,\quad |U_i|=p,\quad |h|=1,
\qquad N=L+2w+4d+2p-1 .
$$

Define flags $h_1=h$, $h_2'=h\oplus(1-G(q,a,t,b))$. Permutation $P_i$ writes $(B,Q_i,A_i,U_i,\mathrm{tail}_i)$ according to

$$
\begin{array}{c|ccc}
\text{arm, flag}&Q_i&A_i&\mathrm{tail}_i\\ \hline
1,\ h_1=0&q&(0,a)&(t,b,U_2)\\
1,\ h_1=1&q&(1,t,a_1)&(a_0,b,U_2)\\
2,\ h_2'=0&t&(0,b)&(q,a,U_1)\\
2,\ h_2'=1&t&(1,q,b_1)&(b_0,a,U_1).
\end{array}
$$

Each output determines $q,t,a,b$ before the bit flip is undone; both maps are bijective. Let $H$ be the relation on $(Q_1,A_1,Q_2,A_2)$ obtained by projection. Every question pair has a legal record, and the packets and common word are free for each record. Two zero flags imply a win of $G$; every such win has a zero-flag realization. Every label with flag one names the opposite question correctly.

For a $2d$-bit string interpreted as $(r,s)\in\mathbb F_{2^d}^2$ put $\phi(r,s)=\mathrm{proj}_p(rs)$ for a surjective binary linear projection. Use independent copies of the noise

$$
E=(0^L,0^w,R,\phi(R),T),\qquad Y_i=P_i(x)\oplus E_i ,
$$

where $R,T$ are independent uniform strings of lengths $2d$ and $w+2d+p-1$. Renaming the input by $P_1$ gives the arms $x'\oplus E_1$ and $(P_2P_1^{-1})(x')\oplus E_2$. The tail outputs are independent uniform private randomness. They can be simulated locally and fixed by averaging, or revealed as independent coins for an information upper bound. The remaining outputs have the form of Lemma 8a with seeds $F_i=A_i\oplus R_i$ and masks $f_a(F)=\phi(F\oplus a)$. For distinct labels with difference $(u,v)$ the unprojected mask difference is a translate of $vr+us$, a surjective field-linear map. Therefore every shifted collision probability equals $\theta=2^{-p}$.

Under uniform input the two raw outputs are independent uniform off the common prefix: the questions are independent, the hidden labels are masked by uniform seeds, and the free packets make both ciphertexts uniform given those seeds. Row entropies are constant. Thus the marginal information maxima are both $K=L+w+p=N-H(E)$ and the joint maximum is $2K-L$, attained at the same input. No input can increase the joint output entropy since the prefixes agree.

Replace each noise independently by a uniform $N$-bit word with probability $\varepsilon$. Write $E'$ for the new noise and $C_1,C_2$ for its two independent prefix noises. The marginal and joint maxima become

$$
K'=N-H(E'),\qquad 2K'-L+H(C_1\oplus C_2).
$$

Indeed the prefix pair has entropy at most $L+H(C_1\oplus C_2)$ by taking its difference. Uniform input attains this and makes the remaining parts independent uniform even given the prefix pair, as seen by conditioning first on the reset flags. Subtract the joint row entropy $2H(E')$. This proves the cut assertion, including for positive dyadic $0<\varepsilon<1$. $\square$

**A reset cost independent of the label width.** On one arm the loss in information with any upstream auxiliary over $n$ uses is at most $n\gamma$, where

$$
\gamma=h_2(\varepsilon)+\varepsilon K. \tag{34c}
$$

Revealing the reset flags costs at most their entropy. With flags revealed the retained raw letters are available. Conditional on them, the mutual information in the deleted raw letters is at most their count times the raw marginal capacity $K$, by data processing and memorylessness without feedback. Average over flags. The proof also works with the other arm's observations as side information, by conditional independence given the input. Hence joint information loses at most $2n\gamma$. As in Section 10, using actual independent messages in (25) transfers a feasible raw pair $r$ to $((r_i-\gamma)_+)_i$ after reset. Charging the output width $N$ instead of $K$ here could destroy a proportional gap.

### 11.7. Exact restricted rates and a pair with identical cuts

In Proposition 8d take $L=0$ and $c_i=w+p$. Restrict each relay to guessing a label word from its question word and forwarding the question and packet after unmasking with that guess. Its pair of maps has optimized normalized information, maximizing also over the input law, equal to

$$
F_n^*=2(w+p)+n^{-1}\log v_n(G_*),\qquad
F_n^*\le D_n\le(s_c+F_n^*)/2 . \tag{34d}
$$

Indeed, for fixed guessing tables, each mistaken label makes the corresponding corrected packet uniform by the exact shifted collision identity. These errors are independent given the input. At fixed question words let $D(q^n,t^n)$ be the sum of the site distances to legality. It is possible to choose minimizing legal records independently at each site. Block information is at most

$$
2np+H(Q_1^n,Q_2^n)-p\mathbb E D
\le 2np+\log\sum_{q^n,t^n}2^{-pD(q^n,t^n)}.
$$

Equality uses question mass proportional to $2^{-pD}$, minimizing records and independent uniform packets. Optimize the tables and apply (34a) for the unrestricted upper bound. This does not assert optimality of guessing among all relay maps.

For a small instance let $w=p=d=1$ and require $a=t,b=q$ in $G$. Each guessed label consists of a flag and a guess of the opposite bit. On a question pair both correct guesses always suffice. A single correct guess suffices exactly when it has flag one and the other has flag zero. No correct guess is never enough. In the four-cell question array each side guesses correctly twice, once on each local question. If the correct cells are disjoint, every cell has a sole correct guess and at most two cells can win: two wins in the same row would require opposite flags there. Otherwise at most three cells have any correct guess. For three wins there must be one double hit and two single hits. The single hits must be in different rows and columns, since sharing a local question would again force opposite flags. The remaining uncovered cell then has two wrong guesses with flags one, and requires both labels to change. These three wins are attained by guessing zero on both sides with each flag equal to the local question. Two wins or fewer give total distance weight at most $2+2/2=3$. Thus

$$
v_1(H)=3/4,\qquad v_1(H_\theta)=7/8,\qquad v_1(G_*)=13/16,\qquad
\log13\le D_1\le\tfrac12\log208 .
$$

The restricted optimum $\log13$ persists for rules forwarding $(Q_i,Z_i\oplus f_i(Q_i,F_i))$ with arbitrary Boolean corrections. At each question a two-bit Boolean function is affine or a translate of the product of the two bits up to a constant, by its binary multilinear expansion. A translated product is equivalent to a label guess. With an affine correction every label leaves entropy $h_2(1/4)$, since product plus affine has one or three ones. Such a rule at one question affects two cells, giving a variational sum at most $2+2\cdot2^{-h_2(1/4)}<13/4$, since $27/256<(5/8)^4$.

**Unrestricted relays.** If $v_j(G)\le\alpha^j$ for all $1\le j\le n$, the analogue of (34b) is

$$
v_n(G_*)\le v_n(H_\theta)
\le(\alpha^{1-\lambda}+2\cdot2^{-\lambda w/2}+\theta)^n,\qquad 0<\lambda<1 . \tag{34e}
$$

Designate a site normal if both flags are zero, and otherwise designate one side with flag one. For a fixed pattern of $j$ designated guesses, freeze the questions there. The probability of winning on the remaining normal sites is at most $\alpha^{n-j}$. At least $j/2$ guesses are on one side. Fix that player's entire question word to bound the probability of correct opposite guesses by $2^{-wj/2}$. Interpolate these two bounds as in (34b) and sum over patterns with two choices of side per guessed site. Expanding the softened product as before proves (34e).

**Example with identical optimized cuts.** Use $w=12,d=7,p=6,L=1$, so $N=64$, $K=19$ and the raw pooled maximum is $37$. Set both pipes to $17$. Use either the raw arms or independent resets with $\varepsilon=1/256$; (34c) costs at most $29/256<1$ per arm. Thus $34$ is strictly the smallest cut in both cases.

For $G\equiv1$ use fixed zero-flag labels. The raw question and packet on each side fill pipes of $18$ bits each with zero error. Theorem 5 and (34c) preserve saturation at $17$ after reset. For $G\equiv0$ every legal site has a designated guess, so directly $v_n(H)^{1/n}\le2^{1-w/2}$. Softening gives $v_n(G_*)^{1/n}\le 2^{1-w/2}+2^{-p}=3/64$. By (34a),

$$
D\le34-\tfrac12\log(8/3)<34-\tfrac12 .
$$

The noise, alphabet sizes, marginal capacities, pooled capacity and optimized cuts coincide between the two games at each reset level. Only the input permutation changes.

### 11.8. Transferring both game hypotheses to additive arms

**Corollary 8e.** The conclusions of Corollaries 8b and 8c hold, under their respective inputs, even for the relabeled additive arms of Proposition 8d. The joint density floor in the positive case of Corollary 8c is relative to uniform on the enlarged output alphabets.

**Under SC.** Group $m$ game sites as in Section 11.4. Choose an integer $w\ge16m(m+1)$ with $2^w$ at least both grouped question sizes. Reduce each uniform $w$-bit integer modulo its grouped alphabet size. Every question probability is within factors $1/2$ and $2$ of uniform, by counting preimages. At length $n$ the score therefore changes by factors between $4^{-n}$ and $4^n$. For the upper bound condition on the original questions and simulate each player's preimages locally: this is randomized local play. For the lower bound ignore the extra local randomness. Choose $p=8m$, $L=6m+2$, $c_i=w+p-1$ and $d\ge p$ large enough for the answer encodings and $2d-1\ge w$. Use raw arms or a positive dyadic reset with (34c) less than one.

On halting the repeated witness still scores more than $4^{-n}2^{-6mn}=2^{-Ln}$. Lemma 8a fills both raw pipes even at $c_i+1$ with zero error. Theorem 5 and (34c) give ordinary saturation after reset. On nonhalting take $\alpha=4r^m$, $\lambda=1/(m+1)$ and $\beta=\min(8,-\log r)>6$. Equation (34e) gives $v_n(G_*)^{1/n}\le2^{10-\beta m}+3\cdot2^{-8m}\le2^{11-\beta m}$, since $m^2/(m+1)>m-1$. Equation (34a) yields $\Delta\ge[(\beta-6)m-15]/2$. The strict cut comparisons follow from $K=L+w+p$ and the bound on reset loss. The same dovetailing as in Section 11.4 applies; there is still no known effective choice of $m$ from SC alone.

**Under WG.** Use the parameters of Section 11.5 with $2d-1\ge\max(w,2^k)$ and $d\ge p$. The labels are now masked by field multiplication as in Proposition 8d. For $\lambda=2^{-40}$ we have $\lambda w/2\ge2k+a$ and $p\ge2k+a$. The four summands in (34e), counting the two guesses separately, therefore sum to at most $2^{-(2k+3a/4-2)}$ at every protected length. This gives the same shortfall $a/4-1\ge a/8$ by (34a). The halting witness again fills raw pipes $w+p$. Even though the output width $N$ can be much larger than $w$, here $K=w+6k<2^{2053}k$. Hence $\varepsilon=2^{-2100}$ gives $\gamma<1+2^{-47}k<a/8$ in (34c), preserving ordinary saturation and the strict comparisons with the other cuts. Every joint row mass is at least $2^{-4200}/2^{2N}$. The remaining promise and relative-error conclusions are those of Section 11.5. $\square$

## 12. What changes with one orthogonal link?

In a primitive single relay, the destination keeps its entire observation $Z^n$ and receives an index $J=f(Y^n)$ of rate at most $c$ from the relay. The source chooses $X^n$; the memoryless first hop has law $P(y,z\mid x)$. Write $C_{\rm p}$ for capacity and $C_{\rm dir}=\max_{P_X}I(X;Z)$. The relevant cut here is $C_{\rm dir}+c$, not necessarily the smaller of the two cuts. We first assume the **product** law $P_Y(y\mid x)P_Z(z\mid x)$, then isolate the part that survives arbitrary coupling.

### 12.1. A quantitative comparison with partial decode-forward

The exact saturation criterion is given in [arXiv:2101.11139v3, Remark 10](https://arxiv.org/html/2101.11139v3#Thmremark10). We give a quantitative proof using (28). The coding input is the partial decode-forward lower bound, in the form

$$
R_{\rm pd}=\max_{P_{U,X}}\min\{I(X;Z)+c,\ I(U;Y)+I(X;Z\mid U)\}\le C_{\rm p}, \tag{35}
$$

with $U-X-(Y,Z)$. This differs from the **full** decode-forward value in (16). In the ordinary partial decode-forward bound [ibid., (11)](https://arxiv.org/html/2101.11139v3#S2.E11), take an independent uniform noiseless relay input of $c$ bits received alongside $Z$. For rational $c$ group enough uses to clear the denominator and take independent copies of $(U,X)$. Block forwarding implements the pipe as in Section 8; approaching from below suffices for arbitrary real budgets.

**Proposition 9 (unconditional, product observations).** Put $A=\sum_y\max_x P_Y(y\mid x)-1$ and $\delta_*=C_{\rm dir}+c-C_{\rm p}$. For every $0<t\le1$,

$$
\delta_*\le C_{\rm dir}+c-R_{\rm pd}
\le\delta_*/t+\log(1+tA). \tag{36}
$$

**Proof.** As in (24), optimize the block trial $r=I(X^n;Z^n,J)/n$. Set $a=H(J\mid X^n)/n$ and $\delta=C_{\rm dir}+c-r$. The product assumption gives $J\perp Z^n\mid X^n$, so

$$
r\le n^{-1}I(X^n;Z^n)+c-a,\qquad a\le\delta .
$$

Draw a fresh $\widetilde Y^n$ from the relay marginal given $X^n$, independently of $(J,Z^n)$ there. Write $b=H(J\mid\widetilde Y^n)/n\ge a$. The chain rule gives

$$
nr=I(J;\widetilde Y^n)+I(X^n;Z^n\mid J)+n(b-a).
$$

Let $U_i=(J,\widetilde Y^{i-1},Z_{i+1}^n)$. Telescope the entropies of $(\widetilde Y^i,Z_{i+1}^n)$ given $J$ to obtain

$$
H(Z^n\mid J)-H(\widetilde Y^n\mid J)
=\sum_i[H(Z_i\mid U_i)-H(\widetilde Y_i\mid U_i)].
$$

Here $U_i-X_i-(\widetilde Y_i,Z_i)$ and $H(Z^n\mid X^n,J)=\sum_i H(Z_i\mid X_i)$. Subadditivity of $H(\widetilde Y^n)$ therefore bounds the first two information terms together by
$\sum_i[I(U_i;\widetilde Y_i)+I(X_i;Z_i\mid U_i)]$.
Choose an independent uniform time $I$ and take $U=(I,U_I)$ and $X=X_I$. Including the time can only increase the first mutual information relative to its time average, and concavity gives $I(X;Z)\ge n^{-1}I(X^n;Z^n)$. Thus both terms in (35) are at least $r-(b-a)$ for this common trial. By (28),

$$
C_{\rm dir}+c-R_{\rm pd}
\le\delta+b-a\le\delta+(1/t-1)a+\log(1+tA)
\le\delta/t+\log(1+tA).
$$

Take the infimum in $\delta$; the other inequality in (36) is achievability. $\square$

Letting $t$ decrease to zero proves that saturation is equivalent to $R_{\rm pd}=C_{\rm dir}+c$. Both sides of this last equality are computable on rational data: for (35) preserve the marginal of $X$ and the mean of $H(Y\mid U=u)-I(X;Z\mid U=u)$, so $|\mathcal X|+1$ auxiliary values suffice by the convex-hull argument of Section 5. Thus saturation is co-enumerable, and equality versus a promised shortfall $\delta_*\ge\gamma>0$ is decidable by approximating $C_{\rm dir}+c-R_{\rm pd}$ to within $\gamma/4$. This does not compute $C_{\rm p}$ in general, decide unrestricted equality, or characterize saturation of the pooled-observation cut.

### 12.2. Correlated observations and a nearly deterministic index

**Proposition 9a (unconditional).** For arbitrary $P(y,z\mid x)$ retain the same computable marginal benchmark (35), which is achievable by the same partial decode-forward theorem. In a length-$n$ trial put $r=I(X^n;Z^n,J)/n$, $a=H(J\mid X^n)/n$ and $\gamma=\sqrt{a(\ln 2)/2}$. If $\gamma\le1/2$, then

$$
r\le R_{\rm pd}+\Phi(a),\qquad
\Phi(a)=a+2h_2(\gamma)+\gamma(\log|\mathcal Y|+\log|\mathcal Z|). \tag{36a}
$$

In particular any reliable sequence with $H(J\mid X^n)=o(n)$ has limiting upper rate at most $R_{\rm pd}$. A sequence approaching a capacity strictly above $R_{\rm pd}$ must have $\liminf a>0$.

**Proof.** Form a new joint law by retaining $(X^n,J)$ and generating independent fresh words $\widetilde Y^n,\widetilde Z^n$ from the two product marginals given $X^n$, independently of $J$ there. Conditional on $(X^n,J)$, the mean divergence of the old relay word from its fresh row is $I(J;Y^n\mid X^n)=na$; for the old destination word it is $I(J;Z^n\mid X^n)\le na$. Couple each old word separately to its fresh row by (2). These comparisons use only one fresh marginal at a time. The mismatch fractions average at most $\gamma$, so, with $e_{\mathcal A}=h_2(\gamma)+\gamma\log|\mathcal A|$,

$$
H(J\mid\widetilde Y^n)\le n e_{\mathcal Y},\qquad
H(Z^n\mid J)\le H(\widetilde Z^n\mid J)+n e_{\mathcal Z}.
$$

The first inequality uses that the old relay word determines $J$. Also $H(Z^n\mid X^n,J)\ge\sum_i H(Z_i\mid X_i)-na$. Expanding $nr$ and bounding $I(X^n;J)$ by $H(J)$ gives

$$
nr\le I(J;\widetilde Y^n)+H(\widetilde Z^n\mid J)
-\sum_i H(\widetilde Z_i\mid X_i)+n\Phi(a).
$$

Now both words in the telescope of Section 12.1 are fresh. With $U_i=(J,\widetilde Y^{i-1},\widetilde Z_{i+1}^n)$ we have $U_i-X_i-(\widetilde Y_i,\widetilde Z_i)$. Thus the same time mixture gives the second term of (35) at least $r-\Phi(a)$. Its first term is at least $r$, since $nr\le I(X^n;Z^n)+nc$. The two terms use only marginals, so the trial applies to the original joint law. This proves (36a); the sequence statements follow from the error-indicator bound and $\Phi(a)\to0$ as $a\downarrow0$. $\square$

Correlation prevents us from inferring $a\le\delta$ as in Section 12.1. In the binary example $(Y,Z)=(N,N\oplus X)$ of Section 8, both marginals are uninformative, so $R_{\rm pd}=C_{\rm dir}=0$. With $c=1$ the relay forwards $N$ and achieves $C_{\rm dir}+c=1$ with $a=1$.

### 12.3. A concrete failure of the broadcast test

Let $X=(A,B)$ be two bits. The relay receives $Y=X$; the destination receives $Z=(K,L_K(X))$ where $K$ is independent uniform on three choices and the linear forms are $A,B,A\oplus B$. The direct capacity is one bit, attained by uniform input. With a one-bit pipe the capacity is two: in (35) take $U=X$ uniform, and use the input alphabet bound for the converse.

An explicit coding argument shows the use of the destination observation. For $0<\xi<2$ choose $\lfloor 2^{n(2-\xi)}\rfloor$ distinct words uniformly without replacement and assign independent uniform $n$-bit bin labels. The relay knows the word and forwards its label. The destination seeks a unique compatible word in the bin. There are exactly $2^n$ compatible words in the whole space. Conditional on the true word and observation, the expected number of other compatible codewords in its bin is at most

$$
2^{n(2-\xi)}\,\frac{2^n-1}{4^n-1}\,2^{-n}\le2^{-n\xi}.
$$

Some deterministic code does at least this well in average error. Pipeline the indices with one block of delay and take closure.

Yet $(1,1)$ is not in the corresponding private broadcast region. Any two forms determine $X$, so summing their three pairwise entropy bounds gives, for every upstream variable $V$,

$$
I(X;Z\mid V)=\tfrac13\sum_{k=1}^3 H(L_k(X)\mid V)\ge\tfrac12 H(X\mid V).
$$

For the weak message $M_{\rm w}$ expand $H(Z^n\mid M_{\rm w})$ and condition additionally on $X^{i-1}$ at time $i$. Given that prefix the earlier observation noise provides no further information on $X_i$. Hence
$H(Z^n\mid M_{\rm w})\ge n\log 3+\tfrac12 H(X^n\mid M_{\rm w})$.
The independent strong message is decoded from $X^n$, so $H(X^n\mid M_{\rm w})\ge nR_{\rm s}-o(n)$. Applying the error-indicator bound also to the weak receiver yields

$$
R_{\rm w}+\tfrac12 R_{\rm s}\le1 . \tag{37}
$$

For the diamond with budgets $(1,1)$ the distance is therefore at least $1/2$. The two constants $A_i$ of Theorem 5 are $3$ and $1$, so $\Delta\ge1/324$ (immediate if $\Delta>1$). Pooling the observations before sending two bits, or giving one observation directly to the destination, would instead permit two bits. Neither modification preserves the diamond problem.

## 13. Limits of the reductions

### 13.1. Absolute error is not relative error

**Proposition 10 (unconditional).** For each fixed rational $\delta>0$ there exists an algorithm on the exact family (5)-(7) and all its positive integer powers which, for either capacity $C'$ in $\{C,C_0\}$, returns a number in $[C',(1+\delta)C']$. This is an existence statement for each tolerance separately, not a computable choice of the algorithms from $\delta$.

**Proof.** There is a zero-error strategy independent of the test result. Echo the preceding table in the same port and copy, and set the next negative choice to the preceding positive choice. Use only the **private** $Jm$ payload bits per probe, fixing the others and the terminal payload. All challenges and positive choices remain free. Even two different labels read the same private positions when the symbols agree. The first $Jm$ bits of the next negative read therefore undo precisely the used mask. Taking limits gives

$$
B_-:=b+gP(2+Jm)\le C_0\le C\le B,\qquad
\frac{B-B_-}{B_-}=\frac{gPJw}{b+gP(2+Jm)}<\frac{w}{m}<\rho. \tag{38}
$$

In particular the constants are not a route to small alphabets: $w\ge8$, $\tau\le2^{-14}$, $\rho\le2^{-96}$ and $m\ge10\cdot2^{96}$. Even the destination alphabet alone has more than $10^{80}$ letters.

There are only finitely many unpowered tables, up to relabeling, for which the fraction in (38) exceeds $\delta$. Indeed $\rho=2^{-80}(\eta/(32gsw))^2>\delta$ bounds $g,s,w$ and bounds $\eta$ away from zero. Equation (5) then bounds every rounded parameter there. The fraction exceeding $\delta$ bounds $b$ as well. The numbers of words, suffixes, generators and paints are bounded, and there are only finitely many possible Boolean predicates on the resulting claim lists. The rational denominator of $\eta$ is not a field of the channel; all rows are generated by a bounded number of fair bits.

For those finitely many exceptions fix rational upper estimates with the desired relative accuracy, possible since $B_->0$. Membership in their power families is decidable by finite table comparison, allowing alphabet permutations: the destination alphabet size bounds the exponent since each base has at least two output letters. Multiply the stored estimate by that exponent. Otherwise, for any input pair $(w,t)$ return

$$
\log\frac{|\mathcal Y|}{|\mathrm{supp}P_{Y\mid w,t}|}.
$$

On a base this integer is $\log(2^{B+gPh}/2^{gPh})=B$ and on a power it scales exactly. Section 5 and (38) prove the assertion. $\square$

Widening a payload without changing its key cannot by itself turn a small key equivocation into a large rate loss. If $H(U\mid Y_{\rm mask},A)=0$, then for any side information $D$,

$$
H(U\mid Y_{\rm mask},D)\le H(A\mid Y_{\rm mask},D)\le H(A\mid D),
\qquad
I(U;Y_{\rm mask}\mid D)\ge H(U\mid D)-H(A\mid D).
$$

The first inequality follows by adjoining $A$ and using recoverability. There is no independence or linearity requirement.

### 13.2. Two changes of model that lose the obstruction

**Exposing the complement.** Moving the fresh table into the source alphabet lets the source choose it. Revealing the unused positions need not enforce the intended forwarding rule. For example, let the source choose bits $s,r,u,x_0,x_1$, the relay observe $(x_0,x_1)$, and the destination observe $(s,x_{1-s},T_r,u\oplus x_s)$, with binary relay packets. Fix $r=0$ throughout and send the preceding $x_0\oplus x_1$ in $T_0$, initially zero. Together with the earlier complement this recovers the earlier selected bit without the relay knowing $s$. Fix $x_s=0$ at the last use. The $n$ selectors, $n$ payloads, $n$ complements and $n-1$ remaining selected bits are all recovered. The resulting $4n-1$ free bits approach the four-bit output ceiling. With all source fields except $r$ uniform, instead of fixing the last selected bit, the last mask has exactly two preimages and the same output entropy $4n-1$. This example refutes a general inference from complement disclosure, not every deterministic construction.

**Giving an orthogonal relay the hidden choices.** Suppose one keeps $(z,S,U\oplus A)$ from (7), replaces $D$ by a pipe of $gPh$ bits, and gives the relay $(X,\Lambda^-,R)$ in an attempt to simulate the negative read. Make the empty challenge deliberately wrong at every site; all positive labels are then known exceptional labels. Set $R=S$. The relay can compute $A$ directly and send it over the pipe. The destination recovers all $B$ free bits; the direct observation carries at most $b+2gP$ bits of information since its mask is fresh. Thus the intended ceiling is attained on both branches. This is not the primitive model of the three-form example with its original marginals.

### 13.3. Which parameters are fixed?

**Proposition 11 (unconditional).** With the four ordinary relay alphabets fixed, $C$ is continuous on the entire compact space of joint transition tables, including tables with zeros. For each fixed positive additive tolerance there exist programs for $C$ and $C_0$ on rational tables of this shape. They need not be supplied uniformly in the shape or the tolerance.

**Proof.** Equation (1) is a supremum of continuous functions of the channel: for a fixed trial the joint word law is polynomial in its entries. This proves lower semicontinuity. For the reverse direction fix a table $P$ and let $p_+$ be its smallest positive entry. For another table $P'$ with $0<\|P'-P\|_\infty<p_+$ set $\theta=\|P'-P\|_\infty/p_+$. Entrywise $P'\ge(1-\theta)P$, even at the zeros, so $P'=(1-\theta)P+\theta Q$ for a transition law $Q$. We claim

$$
C(P')\le (1-\theta)C(P)+\theta(\log|\mathcal W_{\rm in}|+\log|\mathcal Y|). \tag{39}
$$

In a trial of $P'$ generate the mixture pattern independently of the message, using $P$ on a set $S$ of times and $Q$ on its complement. Reveal $S$ and the source letters $W_{S^c}$, paying at most $\mathbb E|S^c|\log|\mathcal W_{\rm in}|$. For each supported realization these letters are fixed, and the conditional message is still independent of the channel draws because the source has no feedback. The relay can run a trial of $P$ on the retained times alone: between them it computes its original actions in order and samples the missing relay observations locally from the relay marginal of $Q$ at the fixed source letters and those actions. It uses independent private coins. No simulated destination output is needed, because the relay never observes it. Induction in time gives exactly the conditional law of $(M,Y_S)$; revealing the private coins bounds its information by $|S|C(P)$ by (1), with zero for the empty set. Finally charge $Y_{S^c}$ at most $|S^c|\log|\mathcal Y|$ bits. Averaging and taking the supremum proves (39) and upper semicontinuity.

The continuous maxima of (1) over lengths through $N$ increase to $C$. For any fixed tolerance the open sets on which the error is less than half that tolerance are nested and cover the compact space. Thus some finite $N$ works everywhere. Hardwire it and approximate the finite maximum by Section 5. For $C_0$ only the joint support pattern matters: each positive-probability transcript uses a finite product of positive entries along the policy. Changing positive masses preserves every zero-error code. A finite table of rational approximations indexed by patterns therefore suffices. $\square$

In particular a fixed positive threshold with a fixed positive multiplicative separation also gives a decidable promise at any one fixed shape, by using additive accuracy below half the separation. This does not address relative error near zero. The compactness argument gives no algorithm for choosing $N$ across shapes; Corollary 2 rules out such a choice under FA.

There is a simple explicit **two-sided** modulus when the relay marginal $P(x\mid w,t)$ stays fixed, including the uniform marginal in (7). Suppose two such tables have maximum joint row total variation $\theta\le1/2$. Run any source trial and policy with the same relay observations in both experiments. They continue to use the same inputs because there is no destination feedback. Couple the two destination symbols maximally conditional on the common relay observation. The mismatch probability averaged over that observation is the joint row total variation. In both directions the conditional entropy of one destination word given the other is at most $n[h_2(\theta)+\theta\log|\mathcal Y|]$. By (1),

$$
|C(P)-C(P')|\le h_2(\theta)+\theta\log|\mathcal Y|. \tag{40}
$$

The common-marginal coupling does not justify (40) for arbitrary changes of the relay law. Conversely, (39) is local and one-sided; its coefficient can diverge as a positive entry goes to zero.

### 13.4. Open questions

The ordinary relay reduction needs correlated outputs **and** a nonorthogonal interaction. It leaves open numerical hardness for a primitive single relay, for product outputs in the ordinary model, and at **requested precision** for arbitrary laws of one fixed ordinary relay shape. Proposition 10 concerns only the indicated raw construction and its powers; a general fixed-factor hardness result for a single relay would require another argument. The exact classification of unrestricted cut-set equality, and of diamond saturation beyond the bounds given here, also remains open in this analysis. No reduction here exhibits a specific rational channel whose capacity is a noncomputable real.

## 14. Reproducibility and formal correspondence

### Finite certificates

The supplementary programs are paired, standalone computations. Each pair uses different finite representations or methods of evaluation. The tests use exact integer counts and rational comparisons, with Q80 enclosures and native 256-bit MPFR (`libmpfr.so.6`) for logarithmic checks. The small instances are regression tests, **not** searches over arbitrary blocklengths, numerical estimates of the hard channels' capacities, or proofs of FA or BC.

* `companion manuscript`: traversal and clock orientation, registry and replication, probe unions, entropy charges, coupling marginals, randomized four-symbol estimates, serialization and the sharp finite version of (22).
* `companion manuscript`: direct and cooperative information, positive resets, the selector inequalities and an adaptive two-use experiment, by forward counts and reverse likelihoods.
* `companion manuscript`: the three conventions in Section 7, finite delay decoding, the smoothing inequality on binary cells and the padding calculations in (30)-(31).
* `companion manuscript`: positive thresholds and the equal-pipe grid, the winning-count and mask inequalities, the primitive comparison and three-form separation, the private-bit lower bound and common-relay coupling. The primitive trials use two letters, a binary symmetric relay channel of crossover $1/4$, a binary erasure destination channel of erasure probability $1/2$, and all binary-valued maps of the relay word.

From the supplementary archive root, the following Bash commands run both members of each pair. Checks remain active with Python optimization enabled.

```bash
export CUDA_VISIBLE_DEVICES='' OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
for check in verify/rl-{companion manuscript,companion manuscript,companion manuscript,companion manuscript}-r1-{a,b}.py; do
    nice -n 19 python3 -B -I -O "$check" --replay || exit 1
done
```

All eight replays passed. For example, direct outward rounding of the binary logarithm and independent integer-series bounds checked against directed natural-log ratios agree on
$\lfloor 2^{80}\log 6\rfloor=3125027909857405195755531$.
The proof of the strict comparison with three bits uses only $6<8$.

### Lean 4 correspondence

The following is a map to the **reported** Lean 4 components in the companion verification record. A reported build is not an independent rebuild for this manuscript. A target is an interface specification, not a theorem credited as proved. The mathematical arguments above do not invoke an end-to-end formal certificate.

| Paper | Module | Namespace | Selected declarations | Recorded scope |
|---|---|---|---|---|
| Section 1 | `Relay.Defs` | `Relay` | `RationalRelayChannel`, `RelayCode`, `RelayAchievable`, `RelayCapacity`, `RelayZeroErrorCapacity` | Build reported; operational definitions, probability facts and rational encodings |
| Section 2 and (4) | `Relay.ClockAndReplication` | `Relay.Clock`, `Relay.Replication` | `value_eq`, `yes`, `no`, `layered_forward`, `layered_past`, `konig`, `replicated_no` | Build reported; clock and arbitrary replicated matchings |
| (2), (4) | `IC.Registry`, `IC.RegistryCoupling` | `IC.Registry` | `sequential_coupling`, `yes_model`, `no_mismatch`, `primrec_rawLabel` | Build reported; the specified model matching is used in YES |
| (6), (8)-(12) | `Relay.BudgetAndCoupling` | `Relay.Budget` | `label_separation`, `relay_budget`, `relay_beta_le`, `two_message_coarse`, `two_message_fine`, `relay_coupling` | Build reported; finite-tape budget and coupling |
| (14) | `IC.FourColor` | `IC.FourColor` | `four_color` | Build reported; randomized kernel, not only deterministic colorings |
| (3), (7), Section 4.4 | `Relay.ChannelAndConverse` | `Relay.Channel` | `relayChannelOfFA`, `benchB`, `yes_zero_error_capacity`, `no_capacity_le` | Channel-level targets; no complete gap certificate assumed |
| Section 5 | `Relay.MainTheorem` | `Relay` | `relayCapacity_parallel`, `relayZeroErrorCapacity_parallel` | Amplification targets; no final impossibility theorem assumed |

Three conventions matter for comparing statements. The formal word encoding acts rightmost first, so the stored order of a traversal is reversed. The registry implementation can pad the suffix array, counts tested words with multiplicity in $s$, and uses the natural value of a zero-based label plus one in a probe. The announced specialization to `K2.FA.halting_reduction` uses loss $1/2$, giving $\epsilon=1/(32s)^2$; the paper allows a supplied $\eta$ and does not assume the external subgroup-test loss equals $1/2$.

In the recorded `#print axioms` outputs for `Relay.RelayCode.sum_blockProb`, `Relay.Clock.yes`, `Relay.Replication.replicated_no`, `IC.Registry.no_mismatch` and `IC.FourColor.four_color`, the listed axioms are `propext`, `Classical.choice` and `Quot.sound`. In particular `RelayCapacityUncomputable`, `RelayZeroErrorUncomputable` and `NoComputableRelayAlphabetFamily` in `Relay.Defs` **define propositions**. Printing their dependencies is not a proof of those propositions. No formal verification of the positive selector, the diamond theorems or the external hardness inputs is claimed here.

## References

* L. Bowen, M. Chapman, A. Lubotzky, and T. Vidick, [The Aldous-Lyons Conjecture I: Subgroup Tests](https://arxiv.org/abs/2408.00110v1), arXiv:2408.00110v1, Definition 7.1, Theorem 7.3 and the proof of Corollary 7.5.
* L. Bowen, M. Chapman, and T. Vidick, [The Aldous-Lyons Conjecture II: Undecidability](https://arxiv.org/abs/2501.00173v1), arXiv:2501.00173v1, Theorems 1.1 and 2.31.
* M. Li, O. Simeone, and A. Yener, [Message and State Cooperation in a Relay Channel When the Relay Has Strictly Causal State Information](https://arxiv.org/abs/1102.0755v1), arXiv:1102.0755v1.
* T. M. Cover and A. A. El Gamal, [Capacity theorems for the relay channel](https://doi.org/10.1109/TIT.1979.1056084), IEEE Transactions on Information Theory 25 (1979), 572-584.
* S. H. Lim, Y.-H. Kim, A. El Gamal, and S.-Y. Chung, [Noisy Network Coding](https://arxiv.org/abs/1002.3188v2), arXiv:1002.3188v2, (1)-(2).
* J. Ponniah, [The Capacity of the Relay Channel](https://arxiv.org/abs/2609.15709v2), arXiv:2609.15709v2, Section IV. Only the versioned expressions in Section 7 are compared.
* C. H. M. Shiu, [Counterexample to a Proposed Capacity Characterization of the Relay Channel](https://arxiv.org/abs/2609.18727v1), arXiv:2609.18727v1.
* D. Gündüz, Y. Liu, and Y. Liu, [An Improved Upper Bound on the Capacity of the Primitive Diamond Relay Channel](https://arxiv.org/abs/2610.12034v1), arXiv:2610.12034v1, Section I and (1a)-(1d).
* A. A. Gohari, A. El Gamal, and V. Anantharam, [On Marton's Inner Bound for the General Broadcast Channel](https://arxiv.org/abs/1006.5166v2), arXiv:1006.5166v2, (1)-(5).
* J. Liu and A. Özgür, [Capacity Upper Bounds for the Relay Channel via Reverse Hypercontractivity](https://arxiv.org/abs/1811.11303v1), arXiv:1811.11303v1, Lemma 8.
* A. El Gamal, A. Gohari, and C. Nair, [A Strengthened Cutset Upper Bound on the Capacity of the Relay Channel and Applications](https://arxiv.org/abs/2101.11139v3), arXiv:2101.11139v3, (10)-(11) and Remark 10.
