# Multi-User Information Theory Is Uncomputable

> **Capacity of the broadcast, interference, Z-interference, relay, two-relay diamond, feedback broadcast, cognitive interference, 2×2 X and generalized-feedback MAC channels, and the minimum sum rate of 3-encoder distributed lossy source coding, cannot be approximated by any algorithm to within any fixed additive error. The exact capacity thresholds of single-unicast index coding, multiple-unicast network coding (even with 2 sessions) and multiple descriptions are undecidable. Lean 4 checks **all 12 rows (rows 1–12)** of Table 0 — plus our flagship positive results (universal one-letter Marton bounds, exact padded two-unicast capacities/region, and the polynomial-time up-set cut test) — with no proof gaps and only the standard axioms; the no-decider conclusions in rows 9, 10, and 12 take the external almost-entropic matroid theorem as an explicit hypothesis.**

**How many bits per use can one sender deliver to two receivers who decode separately?** For one finite memoryless link, a calculation on a single use gives the capacity. For two private messages without feedback, no algorithm can always estimate the best total rate to within even 100 bits per use.

[Table 0](#table-0-what-can-an-algorithm-compute) · [Achievable (Part C)](#c-what-we-can-achieve-compute-and-approximate) · [Positive proofs & verifiers](positive-results/) · [Visual proof walkthrough](#visual-proof-walkthrough) · [Channel reductions](#channel-reductions) · [Papers and proofs](#papers-and-proofs) · [Detailed results](RESULTS-TABLES.md) · [Unifying paper (PDF)](paper/paper.pdf)

## Table 0: What can an algorithm compute?

### A. No fixed additive approximation

Choose any tolerance $\varepsilon > 0$ in bits per channel use or source sample. For each rate or region in part A, **no algorithm can guarantee that accuracy on every instance**, even if designed for that one tolerance. The probability tables are finite, explicit and rational. The channels are memoryless, but the alphabet sizes can grow.

The **capacity region** consists of rates achievable together. **Sum capacity** is the supremum of their sums. A region estimate is a finite list of rational points: every achievable point must be within $\varepsilon$ per coordinate of a listed point, and vice versa.

For channels, the default is **vanishing average error**: with independent uniform messages, the probability of any decoding mistake tends to zero. **Maximal error** takes the worst case over message tuples. **Zero error** requires correct decoding for every tuple on every output it can produce. A limiting rate need not be attained by a finite code.

Rows **1–8** and **both halves of row 11** (`NoisyIndexCoding.lean` and `NoisyNetworks.lean`) link to unconditional Lean 4 results. The numbers match [Figure 3](#channel-reductions).

| Model | What cannot be estimated uniformly | Scope |
|---|---|---|
| **1. [Broadcast without feedback](lean4/ExtraChannels/BroadcastKReceivers.lean#L995-L1045)** | Private sum capacity and region for **each fixed number of receivers** $K \ge 2$. | One sender has a private message for each receiver. Two informative outputs suffice. The input can be the marginal laws or the full joint table. |
| **2. [Two-user interference (IC)](interference-channel/README.md)** | Average-error sum capacity and region, and **zero-error sum capacity**, for [Lean 4: deterministic IC](lean4/IC/MainTheorem.lean#L2066-L2085) and [Lean 4: rational IC](lean4/IC/MainTheorem.lean#L2200-L2219). Each sender knows only its own message. | In a Z-channel, sender 2 cannot affect receiver 1. [Lean 4: deterministic Z](lean4/ExtraChannels/ZInterference.lean#L1942-L1961): both sums. [Lean 4: strictly positive Z](lean4/ExtraChannels/ZInterferencePositive.lean#L589-L602): **average-error sum only**, even with conditionally independent outputs and a common power-of-two denominator. |
| **3. [Single relay](lean4/Relay/MainTheorem.lean#L3325-L3345)** | Capacity and zero-error capacity. For either value $C$, the [rational threshold tests](lean4/Relay/MainTheorem.lean#L3399-L3429) $C > q$ and $C \ge q$ for a supplied rational $q$ are undecidable. | The relay uses only past observations. It can observe just fresh noise independent of both inputs but correlated with destination noise. |
| **4. [Primitive two-relay diamond](lean4/NetworkCoding/DiamondRelay.lean#L1050-L1125)** | Single-message capacity $C$. With total exit budget $B$, distinguishing $C = B$ from $C \le B - g$ ([Lean 4](lean4/NetworkCoding/DiamondRelay.lean#L974-L1020)) is undecidable for any fixed rational $g > 0$. | Each relay compresses its block onto a noiseless link. Equal positive integer link rates may vary by instance. Even a strictly positive first hop with a common power-of-two denominator and independent outputs given the input suffices. |
| **5. [Broadcast with full noiseless feedback](lean4/ExtraChannels/FeedbackBCConverse.lean#L1713-L1746)** | **Private sum capacity only**, separately for vanishing average, vanishing maximal and zero error. | The sender sees both receivers' past outputs. All nonzero probabilities can equal the same $2^{-d}$. The [definitions](lean4/ExtraChannels/FeedbackBCDefs.lean#L743-L764) use arbitrarily long blocks for vanishing error and a supremum over finite codes for zero error. |
| **6. [Cognitive interference](lean4/ExtraChannels/CognitiveAndX.lean#L491-L519) and [2 × 2 X channels](lean4/ExtraChannels/CognitiveAndX.lean#L865-L893)** | Sum capacity and region for both. In the cognitive model, sender 1 knows both messages. Each X sender has one message per receiver. | Give sender 2 just one input symbol. The cognitive region then equals the two-receiver broadcast region. The X region appends two zero rates in sender order. |
| **7. [Multiple access with generalized feedback (GF-MAC)](#relay-and-feedback-what-can-the-past-reveal)** | **7a. Two senders:** region, unweighted sum $R_1 + R_2$ ([Lean 4: 2-sender sum](lean4/ExtraChannels/GFMACSum.lean)), and maxima of $R_1$ and $wR_1 + R_2$ for every fixed $w > 1$ ([Lean 4: two senders](lean4/ExtraChannels/GFMAC.lean#L2095-L2106)). **7b. Three senders:** **unweighted sum** ([Lean 4: three senders](lean4/ExtraChannels/GFMAC.lean#L2170-L2190)). | Each holds under vanishing average and zero error. Only sender 2 needs feedback in 7a. In 7b, senders 2 and 3 see the same past signal; sender 1 sees none. |
| **8. [Three-encoder distributed lossy source coding](lean4/ExtraChannels/SourceCoding3.lean#L873-L896)** | Minimum total rate as expected loss per sample tends to zero, and the infimum over codes with zero loss on **every supported word**. | Each encoder sees one component of an i.i.d. sequence of triples. One decoder incurs a joint loss of 0 or 1. Every supported triple admits a reconstruction with loss 0. |
| **11. [Noisy index coding and noisy multi-terminal networks](#from-two-private-messages-to-one-diamond-message)** | Sum capacity for noisy index coding; single-message capacity for general noisy networks ([Paper: scope](paper/paper.tex#L5840-L5843)). | With empty side information and unequal rates allowed, noisy index coding includes private broadcast ([Lean 4](lean4/ExtraChannels/NoisyIndexCoding.lean#L45-L50) · [paper](index-coding/manuscript/paper.tex#L496-L498)). General noisy multi-terminal networks include the primitive diamond ([Lean 4](lean4/ExtraChannels/NoisyNetworks.lean) · [paper](network-coding/manuscript/paper.tex#L4494-L4504)). |

### B. Exact thresholds, not approximation gaps

**Is a promised bound tight in the limit?** The Lean 4 reductions show that a solver for any test below would recognize *almost-entropic matroids*: finite matroids whose rank tables are limits of joint entropy profiles. By the [matroid case of the external recognition theorem (§7)](https://arxiv.org/abs/2509.06302v1), **each test is undecidable**: no algorithm always finishes with the correct answer on promised inputs. The theorem is an [explicit hypothesis](lean4/IndexCoding/Defs.lean#L836-L838) of the conclusions, not of the reductions.

These tests use unrestricted codes, separately under vanishing joint average block error and asymptotic zero error. They **do not rule out numerical approximation**: the reductions give no computable positive lower bound on how far a failed equality misses the target.

| Model | Quantity | Exact question |
|---|---|---|
| **9. [Single-unicast index coding](lean4/IndexCoding/MainTheorem.lean#L1391-L1430)** | Each receiver wants a different message and may know others. The noiseless broadcast rate $\beta$ counts bits sent per bit of **one** message. | Given a positive integer $k \le \beta$, is $\beta = k$? Equivalently, is symmetric capacity $1/k$? |
| **10. [Multiple-unicast network coding](network-coding/README.md)** | Symmetric capacity is the supremum of common rates across source–destination pairs in a directed acyclic graph (DAG) with noiseless unit-capacity edges. | **10a. Many sessions:** given $C \le 1$, is $C = 1$? ([Lean 4: many sessions](lean4/NetworkCoding/MainTheorem.lean#L1794-L1850)). **10b. Two sessions:** given $C_2 \le v$, is $C_2 = v$? ([Lean 4: two sessions](lean4/ExtraChannels/TwoUnicastDAG.lean#L1307-L1407)). The supplied positive integer $v$ counts vertices in the index graph and **grows**. |
| **12. [Multiple descriptions](lean4/ExtraChannels/MultipleDescriptions.lean#L1356-L1384)** | One encoder describes independent fair bits. Pay for one common word and one per directed arc of the index graph, with no free side information. For $a$ arcs the [minimum total](lean4/ExtraChannels/MultipleDescriptions.lean#L367-L379) is $S = a + \beta$ bits per source vector. | Given a positive integer $\ell \le S$, is $S = \ell$? The [same identity](lean4/ExtraChannels/MultipleDescriptions.lean#L902-L911) and test apply when the expected fraction of wrong bits tends to zero **for each demand**. |


### C. What we can achieve, compute and approximate

Parts A and B do not conflict with this part. Part A rules out a **fixed additive** tolerance on **all** finite channels, and its hard instances require growing alphabets. Every row below achieves one of three things: (i) a **multiplicative** guarantee (whose additive error grows with capacity), (ii) a guarantee on a named **slice** such as binary-input channels, or (iii) an **exact capacity**, **explicit multi-use separation**, or **decidable test** on a structured family or explicit channel.

**Proof tiers:** **[AN]** analytical proof · **[CA]** computer-assisted proof (analytical reduction plus exact rational/interval certificates) · **[EST]** computable estimator (not an achievable rate) · **[Lean 4]** kernel-checked structural/family capacity identity · **[CL]** classical prior work. All supporting anonymous proofs and assert-free standalone Python verifiers live in [`positive-results/`](positive-results/).

| # | Model and scope | What we can achieve, compute, or approximate | Kind | Tier |
|---|---|---|---|---|
| **C1** | Two-receiver broadcast, private messages; **all** finite channels with $C_\Sigma > 0$ | $M_1 > \tfrac{3}{4} C_\Sigma$ (sharp infimum, unattained, unchanged at every fixed superletter length $k$). Along rate-split ray $(\theta, 1-\theta)$, exact sharp guarantee $1 - \theta(1-\theta)$ on each rate. Since $M_1$ is computable on rational tables [Gohari–Anantharam 2012; AGN 2019], $C_\Sigma \in [M_1, \tfrac{4}{3} M_1)$ gives a computable factor $4/3$ approximation. Prior qualitative sub-optimality: [Huang–Liu–Liu 2026]. | sharp constant; multiplicative | [AN] · [proof](positive-results/proofs/03-broadcast-sharp-k2-k3.md) |
| **C2** | Same, bounded input alphabet size $a \ge 2$ | $M_1 / C_\Sigma \ge \tfrac{3}{4} + \tfrac{1}{24\lceil \log_2(16a) \rceil} > \tfrac{3}{4} + \tfrac{1}{333\log_2 a}$; certified floors $0.764312$ ($a \le 3$) and $0.762944$ ($a \le 4$). | lower bound | [AN]; floors [CA] · [proof](positive-results/proofs/03-broadcast-sharp-k2-k3.md) |
| **C3** | $K$-receiver broadcast, private messages; **all** finite channels | Sharp one-letter sum fractions: private satellites only $\tfrac{1}{K}$; common cloud + private $\tfrac{1}{K-1}$ ($K \ge 3$); all seven decoding subsets at $K = 3$ [Tang–Xie–Wu 2021]: $\gamma_3 = \tfrac{11}{18}$ (about 61.11%) (sharp). Certified brackets: $\gamma_4 \in [\tfrac{477}{1000}, \tfrac{25}{48}]$, $\gamma_5 \in [\tfrac{77}{200}, \tfrac{137}{300}]$, $\gamma_6 \in [\tfrac{161}{500}, \tfrac{49}{120}]$. For $K \ge 6$: $\tfrac{483}{250K} \le \gamma_K \le \tfrac{H_K}{K}$ and $\gamma_K \sim \tfrac{\ln K}{K}$. | sharp ($K \le 3$); brackets; asymptotic order | [AN] + [CA] · [proof](positive-results/proofs/03-broadcast-sharp-k2-k3.md) |
| **C4** | Two-receiver broadcast, **binary input**, arbitrary finite outputs | $M_1 \ge \tfrac{9751}{10000} C_\Sigma$ (97.51%) and additive loss $0 \le C_\Sigma - M_1 < 0.00999$ bits/use (building on [NWG 2010; GJNW 2013]). Computable midpoint **estimates** $C_\Sigma$ within $0.005$ bits/use; region **estimator** tracks the entire capacity region within $0.003495$ bits/use per coordinate. | lower bound; estimators | [CA]; [EST] · [proof](positive-results/proofs/04-broadcast-binary-estimators.md) |
| **C5** | Same slice; exact capacity thresholds | Capacity region = one-letter Marton region = Nair–El Gamal outer bound [NE 2007] whenever $C_{\min}/C_{\max} \le 0.547015512\ldots$ (sharp for inner = outer). Unicast attains exact sum capacity whenever $C_{\min}/C_{\max} \le 0.578163598\ldots$ (sharp for unicast). | exact on slice | [CA] · [proof](positive-results/proofs/05-broadcast-thresholds-bssc.md) |
| **C6** | $K$-receiver broadcast, **binary input**, arbitrary finite outputs | At $K = 3$, seven-subset Marton achieves $M_1^{(7)} \ge \tfrac{304655958747}{329351168000} C_\Sigma$ (more than 92.5018607% of positive sum capacity) (34.7M-node forest, independent sector replay). For **any** $K$, unicast keeps more than 71.58% ($C_\Sigma < 1.397 L_{\mathrm{best}}$, where $L_{\mathrm{best}} = \max_i C_i$, estimator within $1/7$ bit/use); under input-reflection symmetry, unicast keeps at least 93.45% ($C_\Sigma \le 1.07 L_{\mathrm{best}}$; cf. [GNSW 2013]). | lower bound; constant-factor value approx; estimator | [CA]; [EST] · [K=3](positive-results/proofs/01-broadcast-binary-k2-k3.md) · [all-K](positive-results/proofs/02-broadcast-binary-allk.md) |
| **C7** | Explicit broadcast separations | (a) $3 \times 2 \times 2$ rational channel (denom. 24): two uses beat $M_1$ by $> 2.259 \times 10^{-5}$ bits/use. (b) Rational channel with exact $C_\Sigma = M_2/2 \approx 206.58$ and $M_n = n C_\Sigma$ iff $n$ is even. (c) Strictly positive $3 \times 2 \times 2 \times 2$ channel with three positive private rates beating $M_1^{(7)}$ by $> 2^{-16}$ bits/use. (d) 32-input three-receiver channel with $C_\Sigma = 4$ and $4 - M_n^{(7)}/n = \Theta(n^{-1/2})$. | exact capacity; explicit separations | (a),(c) [CA]; (b),(d) [AN] · [proof](positive-results/proofs/06-broadcast-explicit-separations.md) |
| **C8** | Half skew-symmetric binary broadcast channel (Half-BSSC) | $0.3616428844 < C_\Sigma < \tfrac{745122693}{2032000000} < 0.366695$ (lower end classical [HP 1979; NWG 2010]); exact $M_2 = 2M_1$ on the full family and $M_4 = 4M_1$ at $e = 1/2$. Exact capacity remains open. | enclosure; finite-letter additivity | [CA] · [proof](positive-results/proofs/05-broadcast-thresholds-bssc.md) |
| **C9** | Two-user deterministic interference channel (explicit) | Two uses achieve exact zero-error, maximal-error, and average-error sum capacity $13$ bits/use at $(8,5)$, while optimized one-letter Han–Kobayashi is $\le 13 - \tfrac{7}{20480}$ (prior qualitative non-tightness: [NXY 2015]). Parametric family gives exact sum $16(G+2)$ with additive two-use gain $\ge G + \tfrac{1}{2}$ for every integer $G \ge 1$. | exact capacity; unbounded additive gain | [AN] + exact checks · [proof](positive-results/proofs/07-interference-2use-exact.md) |
| **C10** | Two-packet relay & diamond channels | Explicit relay observing only fresh noise has exact capacity $C_0 = C = 3$ bits/use (= cut-set), exact finite-block codebook optimum $N_n = 2^{3n-1}$, and optimal success $\min(1, N_n/K)$ for every $n, K$ (vs. DF $= 0$, PDF $= 2$, CF $= \log_2 6$, grouped CF $\le \tfrac{1}{2}\log_2 40 < 3$). Diamond with $k$ separate relays saturates the exit cut iff the exit rates lie in the closed private broadcast region of hop 1 (corollary of full-grid identity + [KK 2019]), with quantitative stability and PDF bounds. | exact capacity; sharp finite-length law; exact criterion | [AN] + exact checks · [relay](positive-results/proofs/08-relay-two-packet-exact.md) · [diamond](positive-results/proofs/09-diamond-relay-saturation.md) |
| **C11** | Single-unicast index coding (explicit graphs) | $9$-vertex and $208$-vertex (48 reduced) graphs save $> \tfrac{1}{14}$ over every finite-field linear code ($3^{53} > 2^{84}$). Joined graphs attain exact optima $(\beta, \beta_{\mathbb{F}}) = (184, 185)$ (down to 319 vertices) and $(64, 65)$ (199 vertices) over every finite field. Prior separations: [LS 2009; BKL 2011, 2013]. | exact values; explicit separation | [AN] + exact checks · [proof](positive-results/proofs/10-index-coding-nonlinear.md) |
| **C12** | Network coding (structured families & shallow DAGs) | Exact panel capacity $C = \min(1, k/\beta)$ (symmetric slice in [Lean 4](lean4/NetworkCoding/IndexToDAG.lean#L870-L885)) and padded two-unicast capacity $C_2 = n - [\beta - b]_+/4$ (analytical; original quarter-gap converse & threshold in [Lean 4](lean4/ExtraChannels/TwoUnicastDAG.lean#L672-L712)); decidable shallow depth $\le 2, 3$ routing via Hall-type conditions (cf. [WS 2007; SD 2010]). | exact formulas; decidable slices | [AN] + [Lean 4] · [proof](positive-results/proofs/11-network-coding-positive.md) |
| **C13** | Multiple descriptions, distributed source coding, and GF-MAC | Exact multiple-descriptions sum-rate identity $(a + \beta) R_X(D)$ (fair-bit zero-distortion core in [Lean 4](lean4/ExtraChannels/MultipleDescriptions.lean#L367-L379)); computable distributed rate-distortion for independent observations with bounded joint losses (cf. [Gastpar 2004; KM 1979]); computable GF-MAC slices (cf. [El Gamal–Aref 1982]). | exact identities; computable slices | [AN] + [Lean 4] · [proof](positive-results/proofs/12-md-source-gfmac-positive.md) |
| **C14** | Unifying theory: linear entropy objectives | Exact **polynomial-time up-set cut test** (maximum-weight closure [Picard 1976]) deciding when product-marginal splitting never lowers a rational linear entropy objective; passing implies exact single-letter collapse. Also a computable finite alphabet cap for deterministic-refinement auxiliary chains. | exact criterion; poly-time test | [AN] + exact checks · [proof](positive-results/proofs/13-universal-single-letter-test.md) |
| **C15** | Classical solved regimes | Single-user [Arimoto 1972; Blahut 1972]; MAC [EGK 2011]; degraded/less-noisy/more-capable broadcast [Cover 1972; Bergmans 1973; KM 1977; EG 1979]; degraded relay [CEG 1979]; El Gamal–Costa & strong IC [EGC 1982; Sato 1981]; 1-bit Gaussian IC & Gaussian network constant gaps [ETW 2008; LKEC 2011]; single-source multicast linear coding in poly-time [ACLY 2000; LYC 2003; Jaggi et al. 2005]. | exact / constant gap / algorithm | [CL] |


## Visual proof walkthrough

**How can a finite table encode a program that might run forever?** The channel never runs the program. The code can arrange an arbitrarily long block of symbols, and the table rewards arrangements that pass a finite test.

![Top: a program, a game and a permutation test lead to a masked broadcast channel with a capacity gap. Bottom: almost-entropic matroid recognition leads through a circuit graph to exact coding thresholds.](figures/fig1-proof-pipeline.svg)

*Figure 1. Two routes to impossibility. Route A (steps 1–5) compiles a halting instance into a fixed rational broadcast channel with a 1-bit sum-capacity gap, amplified past any fixed tolerance ε by grouping m > 2ε uses. Route B compiles almost-entropic matroid recognition into exact-threshold undecidability for noiseless index coding, network coding, and multiple descriptions.*

**Why every step in Route A is needed:**
1. **Halting problem** — Start with a Turing machine $M$: no algorithm can decide whether $M$ eventually halts.
2. **Tailored two-player game (turning infinite time into a finite check)** — A *tailored game* (from the $\mathrm{MIP}^{\ast} = \mathrm{RE}$ reduction) is a finite quiz computed directly from $M$—without waiting for $M$ to stop—where two isolated players receive vertices and their readable answer bits select $\mathbb{F}_2$ parity equations that the referee checks. If $M$ halts, players win with probability $1$ using signed-permutation observables; if $M$ loops, no synchronous quantum strategy scores above $1/2$.
3. **Finite classical & $n$-letter parallel bridge (why Step 2 cannot plug straight into a channel)** — Communication channels use *finite classical* codebooks rather than quantum provers, and channel capacity allows arbitrary blocklength $n \to \infty$ with *correlated* inputs across all $n$ uses. Converting the tailored game into a finite permutation test and then into an $n$-fold parallel check proves that the YES/NO gap survives even coordinated $n$-letter classical strategies: $v_n \ge u^n$ for some $n$ if $M$ halts, versus $v_n \le (u/4)^n$ for every $n$ if $M$ loops.
4. **Hidden-game channel** — Build a rational broadcast channel whose input must be an accepted game transcript plus two payloads, masked by fresh random hashes $F_1, F_2$. Each receiver can unmask its payload cleanly only if its local question word lets it predict its local answer.
5. **Uncomputable capacity gap** — The factor-of-four score gap becomes a $1$-bit gap in private sum capacity ($C_\Sigma \ge B$ vs. $C_\Sigma < B - 1$). Grouping $m > 2\varepsilon$ independent uses scales that gap past any fixed additive tolerance $\varepsilon > 0$.

### Why one receiver is different

For a finite memoryless channel $W(y \mid x)$ without feedback, mutual information $I$ measures how much the output tells us about the input. Even dependent input letters satisfy

$$
\begin{aligned}
I(X^n; Y^n) &= H(Y^n) - H(Y^n \mid X^n) \\
&\le \sum_{t=1}^n I(X_t; Y_t) \\
&\le n \max_{P_X} I(X; Y).
\end{aligned}
$$

Given the inputs, the output entropy splits across uses. Without conditioning, it is at most the sum of the individual entropies. Independent copies of a maximizing input attain the information bound. The coding theorem gives

$$
C = \max_{P_X} I(X; Y),
$$

a concave optimization over one input distribution. For a rational table, a fine enough grid and an entropy continuity bound certify any requested accuracy. The **formula** needs one use, not the code.

![One receiver gives a computable optimization over input distributions. For two separate broadcast decoders, a lower bound can stay flat for arbitrarily many block lengths before increasing.](figures/fig2-one-vs-two-users.svg)

*Figure 2. One receiver gives a computable maximum. With separate broadcast receivers, a long run of identical bounds can hide a later gain.*

Why not pool both outputs and use the one-link formula? Send a bit to one randomly chosen receiver and an erasure to the other, using a fresh fair coin each time. Together they recover one bit per use. Separately, each sees a half-erasure channel. Now let **both** see the bit or **both** see an erasure. Without feedback the individual error probabilities $p_1, p_2$ are unchanged, and joint error lies between $\max(p_1, p_2)$ and $p_1 + p_2$. The two channels therefore have the same vanishing-error region.

In the second channel one observer can run both decoders on the same word, so the sum is at most half a bit per use. Sending to just one receiver reaches that limit. **Pooling would have doubled the answer.**

This example is solvable. So is the [sum capacity of ordinary multiple access without feedback](paper/paper.tex#L442-L452): for two senders and one receiver, maximize $I(X_1, X_2; Y)$ over product inputs. The issue is not just the number of users. It is which observations the terminals can combine.

### 1. Start with a program

Will a program $M$ halt on its input? No algorithm always answers correctly. The [tailored-game construction](https://arxiv.org/abs/2501.00173) adapts the $\mathrm{MIP}^{\ast} = \mathrm{RE}$ [proof](https://arxiv.org/abs/2001.04383) to turn this question into a finite two-player game **without waiting for the program to stop**. A referee sends each player a question and checks their answers. The players may share entanglement but cannot communicate. In a synchronous strategy, identical questions get identical answers.

Halting gives a perfect finite strategy using signed permutations. Otherwise no synchronous quantum strategy wins with probability above $1/2$. The communication models below are entirely classical.

### 2. Test a pattern of permutations

Record each sign with an extra bit, turning signed permutations into ordinary permutations on twice as many points. In a [subgroup test](https://arxiv.org/abs/2408.00110), start at a random point, follow a word of permutations and inverses, and ask: **did you return?** The test checks a pattern of such answers at the same starting point.

- **YES:** on some nonempty finite set, permutations pass every supported check at every point.
- **NO:** every such choice fails with probability at least a known $\eta > 0$ over the random check and a uniform point. The [restricted construction](broadcast-channel/lean4/K2/ZPCtoFA.lean#L957-L1007) gives $\eta = 1/2$. A test-dependent positive loss suffices.

The test is finite, but it sets no limit on the number of points. **Use the positions of a codeword as the points.** For each permutation, pair outgoing slots with incoming slots. Each position reports what it finds along the tested paths. If $i$ points to $j$, the report at $i$ for “take that step, then follow $w$” should match the report at $j$ for “follow $w$.”

For a fixed pairing, independent uniform $b$-bit tags at two different endpoints match with probability $2^{-b}$. The hard part is [recovering the pairing before it can depend on the other player's private tags](broadcast-channel/manuscript/paper.tex#L2952-L3024).

### 3. Put the test in the channel table

The [classical repetition test](broadcast-channel/manuscript/paper.tex#L503-L541) gives each player an independent uniform question word. Let $v_n$ be the best probability of passing **all** $n$ checks. Each player can use its **entire local word**. The test supplies a computable power of two $0 < u \le 1$ such that

$$
\begin{aligned}
\text{YES:}\quad &v_n \ge u^n &&\text{for some } n \ge 1, \\
\text{NO:}\quad &v_n \le (u/4)^n &&\text{for every } n \ge 1.
\end{aligned}
$$

Matched positions can duplicate a check instead of paying for two independent successes. Conversely, a high score would reveal a nearly consistent pairing, contradicting the NO case. The proof does **not** assume $v_n = v_1^n$ or require $v_n = 1$ in YES.

The broadcast sender chooses a winning question–answer record and two payloads. A losing record is not an input letter. The channel masks each payload using the corresponding answer and a fresh random function. A receiver that knows its local answer can undo the mask. [Figure 4](#inside-the-broadcast-channel) shows the rule and why a joint encoder cannot bypass the test.

### 4. Turn a factor of four into a bit

Give receiver $i$ a payload three bits longer than needed to label its possible answers. Write $L$ for the total question and payload width in bits and set

$$
\rho = \sup_{n \ge 1} v_n^{1/n}.
$$

If no record passes, a finite check already answers NO. Otherwise the [masked-payload bounds](broadcast-channel/manuscript/paper.tex#L635-L721) give

$$
L + \log_2 \rho \le C_\Sigma < L + \log_2 \rho + 1.
$$

Why a logarithm? If only one in $2^{dn}$ question pairs works with the best local rules, the count of usable pairs loses $dn$ bits, or $d$ bits per use. The upper bound allows **any** code, not just one that follows these rules.

Set $B = L + \log_2 u$. In YES, $C_\Sigma \ge B$. In NO, dividing by four costs two bits, and mask collisions give back less than one: $C_\Sigma < B - 1$.

### 5. Make the gap larger than the tolerance

For broadcast sum capacity $C = C_\Sigma$ without feedback, suppose YES gives $C \ge B$ and NO gives $C \le B - \delta$ with known $\delta > 0$. Group $m$ independent uses of the **same channel** into one larger symbol. Parallel codes reach $mC$ in the limit. Conversely, a length $n$ grouped code runs in $mn$ original uses, so it cannot do better. This is not an additivity assumption for different channels.

Choose $m\delta > 2\varepsilon$. Comparing an estimate to $m(B - \delta/2)$ would decide halting. With a one-bit gap and a tolerance of **100 bits**, $m = 201$ suffices: NO estimates are at most $201B - 101$, YES estimates at least $201B - 100$. A two-sided region estimate would also estimate the largest two-user sum within $2\varepsilon$.

This comparison uses the paper's accept/reject test. The [Lean 4 broadcast proof](broadcast-channel/lean4/K2/MainTheorem.lean#L81-L110) instead enumerates tests. On halting **every** candidate meets its benchmark; on nonhalting **some** candidate falls a known distance below it. With an estimator, run the program and [search for a low candidate](broadcast-channel/lean4/K2/MainTheorem.lean#L344-L456) in parallel. Exactly one search would finish.

#### Why waiting for a plateau or optimizing a bounded formula cannot work

Let $s_n$ be the [full cloud-and-binning sum bound](broadcast-channel/manuscript/paper.tex#L313-L370) on $n$ uses divided by $n$. Each $s_n$ is computable and

$$
C_\Sigma = \sup_n s_n.
$$

For any positive integers $T, A$, a [separate paper construction](broadcast-channel/manuscript/paper.tex#L835-L850) makes the first $T$ values equal a known rate $r$. If the program never halts, no length improves on $r$. If it halts, some later value exceeds $r + A$. A long plateau is not a stopping rule.

The [unifying paper](paper/paper.tex#L768-L844) also explains why a uniformly effective single- or finite-letter entropy formula would give an algorithm. Suppose block length and auxiliary alphabet sizes have computable bounds, the nonempty compact feasible set has rational polynomial constraints in a computable box, and the objective combines entropies of rational polynomial probability maps by rational linear combinations, minima and maxima. Real quantifier elimination finds feasible grid cells and algebraic points in them; entropy continuity bounds the error. The numerical results exclude formulas of **this kind**, not arbitrary analytic identities or solved subclasses.


## Channel reductions

Read $A \to B$ as **a solver for** $B$ **would solve** $A$ on the indicated instances. Simulating a good code proves only the YES direction. The reverse argument, called a *converse*, must prevent the new terminals from rescuing a NO instance.

Some models contain broadcast directly. Interference, relay and distributed source coding encode the **same permutation test** in different ways, each with its own benchmark $B$. Noiseless index coding starts from **matroid recognition** instead. The arrows do not claim that arbitrary channels are equivalent.

[Broadcast](#inside-the-broadcast-channel) · [Wiretap](#wiretap-who-must-learn-nothing) · [Diamond](#from-two-private-messages-to-one-diamond-message) · [Interference](#interference-two-independent-senders) · [Relay and feedback](#relay-and-feedback-what-can-the-past-reveal) · [Source coding](#three-source-encoders-the-gap-points-up) · [Index coding and networks](#noiseless-index-coding-preserving-equality)

![Reduction map: finite permutation tests lead to broadcast, interference, relay, feedback and source problems; almost-entropic recognition leads through noiseless index coding to networks and multiple descriptions.](figures/fig3-channel-reductions.svg)

*Figure 3. Badges give the Table 0 row. Indigo and teal paths give a detectable rate gap; amber paths preserve equality. All twelve models have Lean 4 reductions: indigo arrows are direct reductions, teal arrows are unconditional transfers (including both halves of Row 11), and dashed amber arrows are exact-threshold noiseless reductions.*

### Inside the broadcast channel

For row **1**, an [input letter](broadcast-channel/lean4/K2/BoolAndTransfer/Converse.lean#L820-L854) contains an accepted transcript $(q_1, q_2, a_1, a_2)$ and payloads $c_1, c_2$. The sender chooses all six entries **before** the channel draws independent uniform hash functions $F_1, F_2$. Receiver $i$ gets

$$
Y_i = (q_i, F_i, c_i \oplus F_i(a_i)).
$$

![An accepted transcript and two payloads enter the broadcast channel. Each branch draws a fresh hash and returns a local question, hash and masked payload.](figures/fig4-hidden-game-gadget.svg)

*Figure 4. The sender chooses the questions; only the hashes are fresh randomness. A receiver can undo the XOR if its rule predicts the answer from its entire question word. The upper bound allows any decoder.*

**Counting usable pairs.** For question and answer alphabets $\mathcal{Q}_i$ and $\mathcal{A}_i$, take $b_i$ payload bits and total width $L$, where

$$
\begin{aligned}
b_i &= \lceil \log_2 \lvert\mathcal{A}_i\rvert \rceil + 3, \\
L &= b_1 + b_2 + \log_2(\lvert\mathcal{Q}_1\rvert \cdot \lvert\mathcal{Q}_2\rvert).
\end{aligned}
$$

Fix the best two local answer rules at length $n$. With all payload choices, the rules unlock $2^{nL}v_n$ pairs of local records.

The usable pairs are not independent messages. Over repeated blocks, group the local records into message bins. The sender chooses a compatible pair in the requested bins. The achievable sum approaches the joint entropy of a uniform usable pair, $nL + \log_2 v_n$ bits per block.

**Why not just pick easy questions?** Doing so reduces question entropy. Using the other receiver's question to choose an answer instead makes that answer harder to predict locally. The converse charges both costs without assuming the receivers actually decode answers.

#### The two costs in one inequality

Let $P$ be the actual joint law of the records $(Q_i^n, A_i^n)$. Compare it with $P_{\mathrm{loc}}$, which draws the question words independently and uniformly, then draws answers independently from the two local conditionals $P(A_i^n \mid Q_i^n)$. Assign arbitrary answers to unseen questions. Every actual record passes, but the comparison law passes with probability at most $v_n$. Thus

$$
D(P \Vert P_{\mathrm{loc}}) \ge -\log_2 v_n.
$$

This divergence equals the sum of the two marginal question entropy deficits plus the mutual information between the records.

At fixed message and question word, sample a dictionary independently of the actual answer word: for each possible answer word draw a payload from its conditional law. Using the corresponding entry preserves the receiver's marginal law. Now draw the hashes. A rival answer differing at $d$ sites collides with the true masked word with probability at most $2^{-db_i}$. Summing over rivals bounds the expected list size by $2^{n\kappa_i}$, where

$$
\kappa_i = \log_2(1 + (\lvert\mathcal{A}_i\rvert - 1)2^{-b_i}).
$$

For message counts $N_i$ and joint error $p_e$, independence of the messages and the [entropy bounds](broadcast-channel/manuscript/paper.tex#L583-L704) give

$$
\begin{aligned}
(1 - p_e)\log_2(N_1 N_2) - 2 &\le n(L + \kappa_1 + \kappa_2) - D(P \Vert P_{\mathrm{loc}}) \\
&\le n(L + \kappa_1 + \kappa_2) + \log_2 v_n.
\end{aligned}
$$

The uncertainty allowance cannot erase the two-bit separation because

$$
\kappa_1 + \kappa_2 \le 2\log_2(9/8) < 1.
$$


### When extra terminals cannot help

- [**Two receivers to any fixed K ≥ 2**](lean4/ExtraChannels/BroadcastKReceivers.lean#L859-L914) **(1).** Give each extra receiver a constant output. It can guess only one message value. Once joint error is below $1/2$, its message set must be a singleton. Conversely, append trivial messages to any two-receiver code. The region gains only zero coordinates.
- **[Broadcast to cognitive interference](lean4/ExtraChannels/CognitiveAndX.lean#L439-L471) (1 → 6).** Sender 1 knows both messages. Give sender 2 one input symbol. The active encoder and both decoders are unchanged in either direction, so the region is identical.
- **[Broadcast to a 2 × 2 X channel](lean4/ExtraChannels/CognitiveAndX.lean#L742-L819) (1 → 6).** Again fix input 2. Its two messages are independent of both outputs. [Joint success](lean4/ExtraChannels/CognitiveAndX.lean#L598-L627) is at most the reciprocal of the product of their message counts. In sender order the region consists exactly of $(r_1, r_2, 0, 0)$ for broadcast pairs $(r_1, r_2)$.

### Wiretap: who must learn nothing?

Private messages specify who must decode, not who must learn nothing. Adding a constant eavesdropper observation $Z$ **while keeping two legitimate receivers** changes none of their codes and automatically gives

$$
I(M_1, M_2; Z^n) = 0.
$$

An ordinary wiretap channel has **one** legitimate receiver. A constant eavesdropper then leaves a point-to-point link. This is why Figure 3 has no arrow to ordinary wiretap capacity. The proofs here also do not establish hardness for secrecy between receivers.

### From two private messages to one diamond message

**Broadcast → diamond (1 → 4).** Use the [product of the broadcast marginals](lean4/NetworkCoding/DiamondFresh.lean#L20-L34) as the first hop. Each relay compresses its own observation block into a noiseless link of rate $c_i$. The destination sees only the two indices. For nonnegative rational budgets, [saturation](lean4/NetworkCoding/DiamondSaturation.lean#L490-L497) means

$$
D_W(c_1, c_2) = c_1 + c_2 \Longleftrightarrow (c_1, c_2) \in \mathcal{C}(W).
$$

Split one message into two independent parts, broadcast them and forward the decisions. Conversely, near saturation the two indices must fill their links with little duplication or noise. Pass the same input through a **fresh** first hop. Each old index then has little remaining uncertainty per use given its fresh local observation. The [quantitative converse](lean4/NetworkCoding/DiamondSaturation.lean#L462-L475) recovers a broadcast pair close to the link budgets.

Query a grid of budget pairs. Grouping the first hop and scaling **both** budgets multiplies any shortfall. Feasible points saturate; points far from the region have a detectable deficit. A [diamond estimator would approximate the broadcast region](lean4/NetworkCoding/DiamondRelay.lean#L685-L708) without comparing real numbers for equality. [Balancing and rounding](lean4/NetworkCoding/DiamondRelay.lean#L596-L624) give the positive, equal-link examples in Table 0.

Even there, no [one-sided search](lean4/NetworkCoding/DiamondRelay.lean#L974-L1020) can flag every shortfall **greater than** $g$ without ever flagging saturation. A decision procedure for saturation versus a shortfall of **at least** $g$ would give just such a search.

**Noisy families (1 → 11 and 4 → 11).** In [noisy index coding](index-coding/manuscript/paper.tex#L496-L499), give receivers no side information and allow unequal private rates. That is broadcast. A [general noisy network](network-coding/manuscript/paper.tex#L4472-L4504) can contain the entire primitive diamond. These are inclusions, not consequences of adding noise to rows 9 and 10.

### Interference: two independent senders

**Permutation test → interference (2).** In the [deterministic construction](lean4/IC/Channel.lean#L637-L665), sender 1 supplies tables $T, T'$, a challenge $z$, a path record and two-bit symbols $V$. Sender 2 supplies four-way selectors $S, R$ and bits $U$. The path labels and selectors pick out reads $A, D$ of $T, T'$ respectively. The outputs are

$$
\begin{aligned}
Y_1 &= (z, T, S, V \oplus R), \\
Y_2 &= (S, R, D, U \oplus A).
\end{aligned}
$$

With a perfect pairing, sender 1 copies tables into paired slots and sender 2 independently copies selectors in the same order. Receiver 1 recovers $R$ from $S$; receiver 2 reorders $D$ to recover $A$. Both masks cancel for every pair of messages.

Changing a selector exposes fresh table bits. Near the rate ceiling, the [four-choice argument](lean4/IC/FourColor.lean#L1154-L1183) forces most counterpart selectors to follow single coordinates up to relabeling. Repairing duplicates would give the forbidden pairing in NO. Thus [a finite zero-error code attains the benchmark pair in YES](lean4/IC/MainTheorem.lean#L2036-L2053), but even the average-error sum falls short in NO. Deterministic tables are already rational tables.

**One-sided interference.** The [Z construction](lean4/ExtraChannels/ZInterference.lean#L1294-L1335) moves the challenge and record to sender 2. The outputs are now

$$
\begin{aligned}
Y_1 &= T, \\
Y_2 &= (z, S, D, U \oplus A).
\end{aligned}
$$

Receiver 1 sees no interference and cannot see $T'$. A bit of that hidden table can affect one selected read but not another. A [separate converse](lean4/ExtraChannels/ZInterference.lean#L1771-L1825) retains the gap.

**Deterministic Z → positive Z.** Independently [reset each output](lean4/ExtraChannels/ZInterferencePositive.lean#L24-L85) to a uniform symbol with a small alphabet-dependent probability. This preserves the Z condition and gives full support, conditional independence and a common power-of-two denominator. Noise cannot improve the average-error sum; [thinning the codebooks](lean4/ExtraChannels/ZInterferencePositive.lean#L524-L557) costs at most three bits per user. Amplify **before** adding noise so the gap exceeds $6 + 2\varepsilon$. This does not transfer zero-error hardness: every output is now possible for every input.

### Relay and feedback: what can the past reveal?

**Permutation test → single relay (3).** A read from a [fresh random table](lean4/Relay/ChannelAndConverse.lean#L2116-L2154) masks the destination's payload. The relay sees the table, not the source's selectors. It can help by forwarding noise, but only **after** observing it. A [layered code](lean4/Relay/ChannelAndConverse.lean#L2626-L2685) uses a later read to unmask an earlier payload and freezes the last layer's payload. The lost fraction tends to zero. In NO, comparing different messages under the same relay policy forces a common pairing if the rate is too high. Thus [zero-error rates approach the benchmark in YES, but even average-error capacity falls short in NO](lean4/Relay/MainTheorem.lean#L3291-L3325).

**A second route, using the constructed Z table (2 → 3).** Replace $T$ by fresh uniform relay noise, let the relay supply $T'$ from its past, and use the Z-channel's second output at the destination. To bound a relay code, [use the noise word as sender 1's message](lean4/ExtraChannels/GFMAC.lean#L1870-L1933) in the Z code. It determines all relay actions. Receiver 1 reads that word perfectly and receiver 2 has the original error. Subtract the known first rate from the Z sum bound. The [clock](lean4/ExtraChannels/GFMAC.lean#L2012-L2042) supplies the causal YES code. This is not a reduction from arbitrary Z-channels.

**Permutation test → feedback broadcast (5).** Ignoring feedback proves only a lower bound. Here a [fresh switch](lean4/ExtraChannels/FeedbackBC.lean#L613-L635) determines whether receiver 1's payload is masked with the encoder's table. Holding the past fixed and comparing the two possible outputs reveals that table, [limiting how much the encoder can hide](lean4/ExtraChannels/FeedbackBCConverse.lean#L64-L78). Receiver 2 sees fresh challenges that must match later claims. A layered code copies past data in YES; the [converse for adaptive encoders](lean4/ExtraChannels/FeedbackBCConverse.lean#L1657-L1699) bounds every block length in NO.

**Relay → two-sender multiple access (3 → 7a).** Give the relay its own message. Only this second sender sees the past relay observations. A singleton helper message recovers the relay code. Conversely, [fixing a good helper message](lean4/ExtraChannels/GFMAC.lean#L551-L684) leaves a relay policy with no worse error. Thus for either error criterion,

$$
C_1 = \max R_1 = C_{\mathrm{relay}}.
$$

On the hard instances $R_1 + R_2 \le B$, so a deficit $\delta$ in $C_1$ costs at least $(w - 1)\delta$ in the [weighted-sum maximum](lean4/ExtraChannels/GFMAC.lean#L1056-L1068) of $wR_1 + R_2$. The argument loses the gap at $w = 1$.

**First rate → three-sender sum (7a → 7b).** Replace the one-sided helper by [two helpers](lean4/ExtraChannels/GFMAC.lean#L1253-L1296) with independent messages and the same past observations. Use their common input if they agree, a fixed symbol otherwise. They can imitate the relay together. For a fixed input of the other helper, each can affect the channel through only one bit: agree or disagree. Hence the sum lies between $C_1$ and $C_1 + 2$ ([proof](lean4/ExtraChannels/GFMAC.lean#L1651-L1717)). Apply the agreement rule [after amplification](lean4/ExtraChannels/GFMAC.lean#L2056-L2074) so the allowance stays at two bits per grouped use.

**Why not the two-sender unweighted sum?** With no feedback to sender 1 and only input-independent noise at sender 2, the average-error sum still has the ordinary product-input formula. The [paper's separate construction](paper/paper.tex#L2573-L2610) proves hardness by making sender 2's feedback depend on sender 1's input and adding a parity check.

### Three source encoders: the gap points up

**Permutation test → source coding (8).** This is a new construction, not a general channel-to-source duality. Draw independent uniform tables $X, Y, W$ and an independent uniform query $Q$ containing a challenge and selectors. The encoders see $(X, Y)$, $(X, W)$ and $(W, Q)$. The [binary loss](lean4/ExtraChannels/SourceCoding3Model.lean#L37-L65) requires the query, $Y \oplus W$ and specified reads of $X, W$. The decoder can choose its path record and the selectors for $W$.

Given a good pairing $\pi$, [send](lean4/ExtraChannels/SourceCoding3Model.lean#L199-L264) the following in encoder order:

$$
\begin{aligned}
&Y \oplus \pi X, \\
&W \oplus \pi X, \\
&(Q, D).
\end{aligned}
$$

Here $D$ is the matched read of $W$. XOR the first two transmissions to obtain $Y \oplus W$. Read the second at the matched positions and XOR with $D$ to recover the requested bits of $X$. Neither of the first two encoders needs the query.

Conversely, changing the query leaves both of those transmissions fixed. Comparing the bits needed for different reads [forces a pairing if the cost is low](lean4/ExtraChannels/SourceCoding3FA.lean#L225-L271). YES costs at most $B$ with exact reconstruction under the loss. NO costs at least $B + 1$ even as expected loss tends to zero. Grouping $k$ samples ([proof](lean4/ExtraChannels/SourceCoding3.lean#L817-L825)) and charging a loss if any component fails gives a gap of at least $k$ bits per grouped sample.

### Noiseless index coding: preserving equality

**Matroid recognition → index coding (9).** Here broadcast means one noiseless word heard by all $v$ receivers. A matroid rank table gives the largest size of an independent subset of each set. The [circuit graph](lean4/IndexCoding/CircuitGraph.lean#L139-L161) has a main message per element and a share per occurrence in a minimal dependent set, or circuit. A main receiver knows its shares. A share receiver knows the other shares of that element and the other main messages in its circuit.

Among correctly decoded tuples with the same broadcast, each coordinate is determined by its neighbors. Such a collection is a *storage set*. Conversely, cover all tuples by XOR shifts of a large storage set and broadcast the shift index. The overhead per bit vanishes. This gives [storage–broadcast duality](lean4/IndexCoding/StorageDuality.lean#L651-L681): $\beta = v - \gamma$ under both error criteria, where $\gamma$ is the asymptotic log-size of the largest storage set per message bit.

For a [reduced matroid](lean4/IndexCoding/Defs.lean#L357-L361) on $m$ elements of rank $r$, a basis and all but one carefully chosen share per element determine a storage tuple. Reaching the counting bound forces the normalized main entropies toward the ranks. Conversely, approximate entropy realizations can be refined to enforce the circuit recoveries. The [result](lean4/IndexCoding/MainTheorem.lean#L260-L270) is

$$
\begin{aligned}
\beta &\ge k = 2m - r, \\
\beta &= k \Longleftrightarrow \text{the matroid is almost entropic}.
\end{aligned}
$$

A [reduction to the core](lean4/IndexCoding/MainTheorem.lean#L1249-L1287) handles arbitrary finite matroids. Since the resulting graph comes with the promise $\beta \ge k$, testing $\beta \le k$ is exactly testing equality. Three constructions preserve that question:

**[Index coding → many unicasts](lean4/NetworkCoding/IndexToDAG.lean#L862-L885) (9 → 10a).** Route side information directly and send the broadcast over $k$ central unit links. Each source has one unit exit. Conversely, the central transcript is an index broadcast. Thus

$$
C = \min\left(1, \frac{k}{\beta}\right),
$$

which equals 1 exactly when $\beta \le k$.

**[Index coding → two unicasts](lean4/ExtraChannels/TwoUnicastDAG.lean#L672-L712) (9 → 10b).** Split the two messages $X, Y$ into $v$ tracks each. Mixer $i$ estimates $X_i$ ([proof](lean4/ExtraChannels/TwoUnicastDAG.lean#L112-L133)) using the broadcast and side tracks, then sends $\hat{X}_i \oplus Y_i$ over a shared link. Opposite side tracks undo the XOR. Counting successes even for arbitrary mixers gives

$$
v - C_2 \ge \frac{\max(0, \beta - k)}{4}.
$$

Thus $C_2 = v$ exactly when $\beta \le k$. The target is the index graph's order, not unit rate or a sum.

**[Index coding → multiple descriptions](lean4/ExtraChannels/MultipleDescriptions.lean#L37-L55) (9 → 12).** Replace each side-information arc $i \to j$ by a paid description that alone recovers stream $j$. Receiver $i$ gets the common word and its outgoing descriptions. Copying the streams and sending an index broadcast approaches $a + \beta$. Conversely, for each arc, retain one description per decoded stream value. The remaining **correctly decoded** tuples with the same common word form a storage set. [Counting](lean4/ExtraChannels/MultipleDescriptions.lean#L226-L263) rules out a smaller total. The threshold shifts to $a + k$ and the number of descriptions grows with the graph.

**Why not amplify here?** A negative instance has $\beta - k > 0$, but the reduction supplies no computable positive lower bound on that excess. There is no way in this argument to choose the number of copies needed to beat a given tolerance.

<details>
<summary>What remains open about numerical approximation?</summary>

For $\beta$, [scaling disjoint copies](lean4/IndexCoding/MainTheorem.lean#L1825-L1837) makes a single fixed additive guarantee equivalent to uniform computation at requested precision. This scaling does not apply to the bounded reciprocal $1/\beta$. Computing $\beta$ would give a procedure that halts exactly on matroids that are **not** almost entropic. The [reverse implication](lean4/IndexCoding/MainTheorem.lean#L2420-L2442) uses a [second external theorem (Theorem 10.3)](https://arxiv.org/abs/2610.27892v1) [applied to index graphs](index-coding/manuscript/paper.tex#L2503-L2541). Whether such a procedure exists is open.

Its nonexistence would also imply [fixed-error hardness for general noiseless DAGs](lean4/NetworkCoding/MainTheorem.lean#L1865-L1879). No converse is claimed for arbitrary networks, nor are the two error criteria asserted to give equal capacity on all networks.

</details>


### Relation to prior and contemporaneous work

- **Memory and representation precedents:** Uncomputability of capacity was established earlier for finite-state channels with memory (Elkouss–Pérez-García 2018; Boche–Schaefer–Poor 2020) and for Banach–Mazur computability on continuous/represented channel parameters (Boche–Deppe 2021; Boche–Schaefer–Poor 2023). Our Rows 1–8 concern **unassisted, memoryless channels specified by explicit finite rational probability tables**, built from $\mathrm{MIP}^{\ast} = \mathrm{RE}$ via the tailored-game and subgroup-test framework of Bowen–Chapman–Lubotzky–Vidick ([arXiv:2408.00110](https://arxiv.org/abs/2408.00110); [arXiv:2501.00173](https://arxiv.org/abs/2501.00173)).
- **Single-letterization barriers & multi-user computability precedents:** Fundamental non-tightness and computability/single-letterization barriers in network information theory were pioneered by Chandra Nair and collaborators (Nair–El Gamal 2007; Nair 2010; Nair–Xia–Yazdanpanah 2015 on Han–Kobayashi sub-optimality; Anantharam–Gohari–Nair 2019 on Marton evaluation; El Gamal–Gohari–Nair 2021 on relay cut-set bounds) and Cheuk Ting Li (IEEE TIT 2023, [arXiv:2205.11461](https://arxiv.org/abs/2205.11461), proving undecidability of exact finite-alphabet network solvability, extending Dougherty–Zeger 2006).
- **Noiseless network and matroid precedents:** Building on Cheuk Ting Li (IEEE TIT 2023), almost-multilinear matroid undecidability to Kühne–Yashfe (2022), and almost-entropic matroid recognition undecidability to Geva Yashfe ([arXiv:2509.06302](https://arxiv.org/abs/2509.06302), 2025). Our Rows 9, 10, and 12 formalize direct reductions to unrestricted asymptotic thresholds—notably **two-session multiple-unicast network coding** on unit-capacity DAGs and **paid-arc multiple descriptions**—taking Yashfe's theorem as an explicit hypothesis.
- **Contemporaneous December 2026 preprints:** Overlapping public manuscripts and notes appeared contemporaneously in December 2026—including Peng (15 Dec 2026, covering variable-weight broadcast region, noise-only relay, and deterministic Z-IC while explicitly leaving unweighted two-receiver broadcast sum capacity open), a same-day fixed deterministic IC preprint, Salek–Smith ([arXiv:2612.20853](https://arxiv.org/abs/2612.20853), unbounded stationary broadcast auxiliaries), and early unverified public notes on index-coding and rate-1 network thresholds. Our repository contributes the unweighted two-receiver broadcast sum obstruction, the two-relay diamond, full-feedback broadcast, three-encoder lossy source coding, tilted/three-sender GF-MAC, unrestricted two-session multiple-unicast DAGs, paid-arc multiple descriptions, the companion positive theory (Part C), and end-to-end clean-room Lean 4 verification across the full suite.

## Papers and proofs

[Unifying paper](paper/paper.pdf) · [Text](PAPER-MULTIUSER-INFO-THEORY-UNCOMPUTABLE.md) · [LaTeX](paper/paper.tex) · [Bibliography](paper/paper.bib) · [Tables 0–5](RESULTS-TABLES.md) · [Lean 4 sources](lean4/) · [Additional models](lean4/ExtraChannels/)

| Topic | Manuscript | Lean 4 starting point |
|---|---|---|
| [Broadcast](broadcast-channel/) | [PDF](broadcast-channel/manuscript/paper.pdf) · [Text](broadcast-channel/manuscript/PAPER-BROADCAST-CHANNEL.md) · [LaTeX](broadcast-channel/manuscript/paper.tex) | [Two receivers](broadcast-channel/lean4/K2/MainTheorem.lean#L548-L593) · [Guide](broadcast-channel/lean4/README.md) |
| [Interference](interference-channel/) | [PDF](interference-channel/manuscript/paper.pdf) · [Text](interference-channel/manuscript/PAPER-INTERFERENCE-CHANNEL.md) · [LaTeX](interference-channel/manuscript/paper.tex) | [Two senders](lean4/IC/MainTheorem.lean) |
| [Relay and diamond](relay-channel/) | [PDF](relay-channel/manuscript/paper.pdf) · [Text](relay-channel/manuscript/PAPER-RELAY-CHANNEL.md) · [LaTeX](relay-channel/manuscript/paper.tex) | [Relay](lean4/Relay/MainTheorem.lean) · [Diamond](lean4/NetworkCoding/DiamondRelay.lean) |
| [Index coding](index-coding/) | [PDF](index-coding/manuscript/paper.pdf) · [Text](index-coding/manuscript/PAPER-INDEX-CODING.md) · [LaTeX](index-coding/manuscript/paper.tex) | [Thresholds](lean4/IndexCoding/MainTheorem.lean) · [Guide](lean4/README.md) |
| [Network coding](network-coding/) | [PDF](network-coding/manuscript/paper.pdf) · [Text](network-coding/manuscript/PAPER-NETWORK-CODING.md) · [LaTeX](network-coding/manuscript/paper.tex) | [Many sessions](lean4/NetworkCoding/MainTheorem.lean) · [Two sessions](lean4/ExtraChannels/TwoUnicastDAG.lean) |

<details>
<summary><strong>Further results and the limits of the formal statements</strong></summary>

**Also in Lean 4.** For broadcast without feedback, two-user interference and single-relay channels, no algorithm can generate the required approximation programs from alphabet sizes. This does not exclude a program for a particular size. The [deterministic interference examples](lean4/IC/MainTheorem.lean#L2174-L2198) fail the usual injectivity condition: whether receiver 2 can distinguish two inputs of sender 1 depends on sender 2's input. For a relay, [no computable length bound](lean4/Relay/MainTheorem.lean#L3488-L3491) guarantees a near-optimal zero-error code.

**Separate corollaries.** The feedback broadcast gap also holds when codes are required at every sufficiently large block length. For cognitive interference and X channels, rational rate feasibility is undecidable; no algorithm can even list exactly the infeasible rational channel and rate combinations.

**Paper results beyond the linked Lean 4 statements:**

- **Broadcast:** optimality of the one-use cloud-and-binning bound is undecidable. With fixed alphabets and 17 outputs per receiver, the impossibility concerns *requested precision*. A separate strictly positive family rules out even a relative error guarantee of $2^{-2095}$.
- **Interference:** testing whether one-use rate splitting with time sharing gives the sum or the whole region is undecidable. The paper also treats fixed-probability bit flips, maximal error with noise and three or more users. The network paper gives an X channel with two nontrivial extra rate intervals.
- **Relay and diamond:** for a single relay, it is [undecidable whether full decode-forward, single-letter compress-forward or the cut-set bound is tight](relay-channel/manuscript/paper.tex#L269-L285), separately for each bound. The papers also treat positive relay channels, diamond saturation for correlated observations, noisy exits and zero-error diamonds before adding noise.
- **Noiseless coding:** the papers treat vector-linear optimality, with a prescribed finite field for multiple descriptions. The index paper also treats vector-linear thresholds. The network paper covers unequal-rate sum thresholds, cut-set optimality and fractional routing with extra demands.

**Context.** Earlier results concern [existence of a finite exact network code](https://arxiv.org/abs/2205.11461), [exact entropy representation](https://arxiv.org/abs/2206.03465) or [channels with memory](https://arxiv.org/abs/2008.13270). Here the thresholds concern limiting rates and the numerical obstructions already arise for memoryless channels with rational tables.

</details>

[Back to Table 0](#table-0-what-can-an-algorithm-compute) · [Repository overview](../README.md)
