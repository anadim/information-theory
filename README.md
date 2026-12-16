# Information Theory

This repository collects new results on multiple problems in information theory: optimal detection for large Gaussian MIMO channels, the capacity of the binary deletion channel, and the computability of capacity in multi-user networks. Each result comes with a manuscript, a guide that walks through the proof, and verification code, exact numerical certificates or a Lean 4 formalization.

The Lean 4 proofs depend only on Mathlib (and, for the multi-user broadcast core, pinned git commits of the external `MIPRE` and `PFR` Lean 4 libraries). Every recorded audit reports no `sorry` and no custom axioms: each audited declaration depends only on the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Summary of results

| Problem | Main result | Folder | Resources |
|---|---|---|---|
| **Gaussian&nbsp;MIMO&nbsp;detection** | **Optimal bit- and block-error detection at every SNR in sub-cubic time.** | [`mimo/`](mimo-ml-detection/) | [Guide](mimo-ml-detection/README.md) · [Paper&nbsp;PDF](mimo-ml-detection/paper/paper.pdf) · [Lean&nbsp;4](mimo-ml-detection/lean4/) · [Code](mimo-ml-detection/code/) |
| **Binary&nbsp;deletion&nbsp;channel** | **Capacity to within 0.0069 bits at every deletion probability.** | [`deletion/`](deletion-channel/) | [Guide](deletion-channel/README.md) · [Linear&nbsp;plot](deletion-channel/figures/deletion-bounds-linear.svg) · [Log-d&nbsp;plot](deletion-channel/figures/deletion-bounds-logd.svg) · [Paper&nbsp;PDF](deletion-channel/paper/paper.pdf) · [Lean&nbsp;4](deletion-channel/lean4/) |
| **Multi&#8209;user&nbsp;overview** | **Capacities of the noisy multi-user models below are uncomputable and additively inapproximable (ruling out effective single-letter formulas), and exact capacity thresholds of the noiseless index, network, and multiple-descriptions models are undecidable.** | [`multi-user/`](multi-user-channels/) | [Guide&nbsp;&amp;&nbsp;Table&nbsp;0](multi-user-channels/README.md) · [Achievable](multi-user-channels/README.md#c-what-we-can-achieve-compute-and-approximate) · [Proofs](multi-user-channels/positive-results/) · [Unifying&nbsp;PDF](multi-user-channels/paper/paper.pdf) · [Lean&nbsp;4](multi-user-channels/lean4/) |
| **Broadcast&nbsp;channel** | **Capacity region and private sum capacity are uncomputable and additively inapproximable.** | [`broadcast/`](multi-user-channels/broadcast-channel/) | [Guide](multi-user-channels/broadcast-channel/README.md) · [PDF](multi-user-channels/broadcast-channel/manuscript/paper.pdf) · [Lean&nbsp;4](multi-user-channels/lean4/ExtraChannels/BroadcastKReceivers.lean) |
| **Interference&nbsp;&amp;&nbsp;Z&#8209;interference** | **Two-user IC region, sum, and zero-error sum capacity (and Z-IC sum capacity) are uncomputable and additively inapproximable.** | [`interference/`](multi-user-channels/interference-channel/) | [Guide](multi-user-channels/interference-channel/README.md) · [PDF](multi-user-channels/interference-channel/manuscript/paper.pdf) · [Lean&nbsp;4](multi-user-channels/lean4/IC/MainTheorem.lean) |
| **Relay&nbsp;channel** | **Capacity and zero-error capacity are uncomputable and additively inapproximable.** | [`relay/`](multi-user-channels/relay-channel/) | [Guide](multi-user-channels/relay-channel/README.md) · [PDF](multi-user-channels/relay-channel/manuscript/paper.pdf) · [Lean&nbsp;4](multi-user-channels/lean4/Relay/MainTheorem.lean) |
| **Two&#8209;relay&nbsp;diamond&nbsp;network** | **Single-message capacity is uncomputable and additively inapproximable.** | [`NetworkCoding/`](multi-user-channels/lean4/NetworkCoding/) | [Reduction](multi-user-channels/README.md#from-two-private-messages-to-one-diamond-message) · [PDF](multi-user-channels/relay-channel/manuscript/paper.pdf) · [Lean&nbsp;4](multi-user-channels/lean4/NetworkCoding/DiamondRelay.lean) |
| **Feedback&nbsp;broadcast&nbsp;channel** | **Private sum capacity with full noiseless feedback is uncomputable and additively inapproximable.** | [`ExtraChannels/`](multi-user-channels/lean4/ExtraChannels/) | [Table&nbsp;0](multi-user-channels/README.md#table-0-what-can-an-algorithm-compute) · [Unifying&nbsp;PDF](multi-user-channels/paper/paper.pdf) · [Lean&nbsp;4](multi-user-channels/lean4/ExtraChannels/FeedbackBCConverse.lean) |
| **Cognitive&nbsp;&amp;&nbsp;2×2&nbsp;X&nbsp;channels** | **Capacity regions and sum capacities are uncomputable and additively inapproximable.** | [`ExtraChannels/`](multi-user-channels/lean4/ExtraChannels/) | [Reduction](multi-user-channels/README.md#when-extra-terminals-cannot-help) · [Unifying&nbsp;PDF](multi-user-channels/paper/paper.pdf) · [Lean&nbsp;4](multi-user-channels/lean4/ExtraChannels/CognitiveAndX.lean) |
| **Generalized&#8209;feedback&nbsp;MAC** | **Capacity region, 2- and 3-sender sum capacities, and weighted sums (weight > 1) are uncomputable and additively inapproximable.** | [`ExtraChannels/`](multi-user-channels/lean4/ExtraChannels/) | [Reduction](multi-user-channels/README.md#relay-and-feedback-what-can-the-past-reveal) · [Unifying&nbsp;PDF](multi-user-channels/paper/paper.pdf) · [Lean&nbsp;4](multi-user-channels/lean4/ExtraChannels/GFMAC.lean) |
| **3&#8209;encoder&nbsp;lossy&nbsp;source&nbsp;coding** | **Minimum sum rate is uncomputable and additively inapproximable.** | [`ExtraChannels/`](multi-user-channels/lean4/ExtraChannels/) | [Reduction](multi-user-channels/README.md#three-source-encoders-the-gap-points-up) · [Unifying&nbsp;PDF](multi-user-channels/paper/paper.pdf) · [Lean&nbsp;4](multi-user-channels/lean4/ExtraChannels/SourceCoding3.lean) |
| **Noisy&nbsp;index&nbsp;&amp;&nbsp;noisy&nbsp;networks** | **Noisy index-coding sum capacity and general noisy-network capacity are uncomputable and additively inapproximable.** | [`paper/`](multi-user-channels/paper/) | [Table&nbsp;0](multi-user-channels/README.md#a-no-fixed-additive-approximation) · [Unifying&nbsp;PDF](multi-user-channels/paper/paper.pdf) · [Lean&nbsp;4](multi-user-channels/lean4/ExtraChannels/NoisyNetworks.lean) |
| **Single&#8209;unicast&nbsp;index&nbsp;coding** | **Exact broadcast-rate threshold is undecidable.** | [`index-coding/`](multi-user-channels/index-coding/) | [Guide](multi-user-channels/index-coding/README.md) · [PDF](multi-user-channels/index-coding/manuscript/paper.pdf) · [Lean&nbsp;4](multi-user-channels/lean4/IndexCoding/MainTheorem.lean) |
| **Multiple&#8209;unicast&nbsp;network&nbsp;coding** | **Exact symmetric-capacity threshold is undecidable (2 or more sessions).** | [`network-coding/`](multi-user-channels/network-coding/) | [Guide](multi-user-channels/network-coding/README.md) · [PDF](multi-user-channels/network-coding/manuscript/paper.pdf) · [Lean&nbsp;4](multi-user-channels/lean4/NetworkCoding/MainTheorem.lean) · [2-session](multi-user-channels/lean4/ExtraChannels/TwoUnicastDAG.lean) |
| **Multiple&nbsp;descriptions** | **Exact minimum sum-rate threshold is undecidable.** | [`ExtraChannels/`](multi-user-channels/lean4/ExtraChannels/) | [Reduction](multi-user-channels/README.md#noiseless-index-coding-preserving-equality) · [Unifying&nbsp;PDF](multi-user-channels/paper/paper.pdf) · [Lean&nbsp;4](multi-user-channels/lean4/ExtraChannels/MultipleDescriptions.lean) |

**Terminology:**
- **Uncomputable** — no Turing machine maps every finite rational channel table to its capacity (or capacity region) to arbitrary requested precision.
- **Additively inapproximable** — even stronger: for every fixed additive tolerance $\varepsilon > 0$ (even $\varepsilon = 100$ bits per use), no algorithm outputs an estimate within $\varepsilon$ on all finite rational tables.
- **Undecidable (exact threshold)** — given a promised integer bound, no algorithm decides whether the exact capacity attains that bound (for the three noiseless coding models, conditional on an external almost-entropic matroid recognition theorem).

For the complementary **positive multi-user results**—sharp universal multiplicative guarantees, binary-input near-exact bounds and computable estimators, exact multi-use capacities, and a polynomial-time single-letter test—see [Section 5](#5-multi-user-channels-what-can-we-achieve-compute-and-approximate).

---

## How this work came about

Given the recent successes of AI on long standing open problems, I was curious whether it could finally settle some of the hardest problems in information theory. Could we, for example, characterize the capacity of the broadcast channel?

The answer turned out to be no: provably, no algorithm can compute it. And it seems that that's the case for most of multi-user information theory.

The entire effort ran through GitHub Copilot, where I used Gemini 4 Neon for orchestration, GPT-6.2 and later GPT-6.3 Astra for mathematical discovery and proofs, Gemini 4 Carbon for alternate ideas, and Claude Opus 5.5 for review and criticism.

I ran swarms of up to 100 agents in parallel, across waves. Each wave shared its discoveries, partial proofs, and failed approaches with the next, with two goals: break through the theoretical walls, and once they did, certify the results in Lean 4. Alongside the agents, I used a few NVIDIA A100s and many V100s to run large numerical searches and counterexample treasure hunts.

The process was simple: try many ideas, try to break everything, and build on whatever findings persist. The goal at first was to find the capacity of the broadcast channel, and the first actual result was that it was Turing-uncomputable with six receivers and a galactic alphabet. The swarm then brought it down to three receivers, then to two, and down to a fixed alphabet of reasonable (less than atoms of the universe) size. At that point I asked whether you can do the "same" for the relay channel, and the answer was yes (in five minutes). Then I asked if there was some kind of reduction to all multi-user problems, and I guess there is, and the answer was mostly yes.

Some numbers for perspective: the GitHub Copilot session of this project (all done inside one) lasted about five days, with 9,400 agent runs, 550,000 model calls, 76 billion tokens processed, 555 million reasoning tokens generated, and 186 days of cumulative model execution time. These are lower bounds from the available logs.

---

## 1. Gaussian MIMO detection

![Gaussian binary MIMO channel schematic](mimo-ml-detection/figures/channel-mimo.svg)

A transmitter with $N$ antennas sends $N$ independent random signs through a Gaussian channel to $N$ receive antennas. The receiver observes

$$
y = \sqrt{\frac{\rho}{N}} H x^\star + w,
$$

where $x^\star \in \lbrace \pm 1 \rbrace^N$ is the transmitted sign vector, the channel matrix $H$ and the noise $w$ have independent standard Gaussian entries, and $\rho$ is the signal-to-noise ratio (SNR). Knowing $H$ and $y$, the receiver must recover $x^\star$.

There are two natural ways to score a detector, and they pull in different directions. The *bit-error rate* (BER) counts wrong signs. It is minimized by the bitwise maximum a posteriori (MAP) rule, which decides each sign by the majority of its posterior; call the optimal value $B_{\mathrm{bit}}$. The *block-error rate* counts wrong vectors. It is minimized by joint maximum-likelihood (ML) detection; call the optimal value $P_{\mathrm{ML}}$. In general neither rule is optimal for the other criterion, and exhaustive joint ML compares all $2^N$ sign vectors.

**One detector is optimal for both criteria at every SNR.** Let $B_{\mathrm{alg}}$ and $P_{\mathrm{alg}}$ be the bit- and block-error rates of our detector. As $N \to \infty$, with bounded work and no SNR-dependent tuning, it satisfies both

$$
\sup_{\rho > 0} \left(\frac{B_{\mathrm{alg}}}{B_{\mathrm{bit}}} - 1\right) \to 0
$$

and

$$
\sup_{\rho > 0} \left(\frac{P_{\mathrm{alg}}}{P_{\mathrm{ML}}} - 1\right) \to 0.
$$

In words, it attains the best possible bit-error rate and the best possible block-error rate at the same time, uniformly over every regime: constant SNR, the critical window where exact recovery first becomes likely, linear SNR $\rho = cN$, and very high SNR $\rho \gg N$.

**Sub-cubic worst-case time and near-quadratic expected time.** In the ideal real-arithmetic model with fast matrix multiplication, the detector uses $O_\varepsilon(N^{11/4+\varepsilon})$ arithmetic operations in the worst case for every fixed $\varepsilon > 0$, that is, $N^{11/4+o(1)}$. With standard dense linear algebra the bound is $O(N^{7/2}\log^2 N)$. Averaged over the Gaussian ensemble, the cost falls to $O(N^2\log N)$. Two devices keep the worst case below cubic: a rescaled feasibility step that needs only an $(N-1)$-row Newton system, and a signed linear lift at extreme SNR. Together they remove the large ellipsoids and uncapped search trees that would otherwise dominate the cost.

**The exact critical transition.** Exact recovery of the whole block switches on as the SNR passes through the window

$$
\rho = 2\ln N - \ln\ln N + c.
$$

There, the probability of recovering every bit tends to

$$
\exp\left(-\frac{e^{-c/2}}{2\sqrt{\pi}}\right).
$$

The detector traces this entire curve. Its error counts are asymptotically Poisson, and it agrees with ML asymptotically even where ML errs.

**Prototype verification.** A deterministic, bounded-work Python/NumPy prototype ([`code/`](mimo-ml-detection/code/)) checks the theory at small sizes. At $N = 16$, the bit-first detector has a lower BER than exhaustive joint ML at every constant SNR tested, exactly as bitwise optimality predicts, and it matches exact bitwise MAP at $\rho \in \lbrace 8, 16 \rbrace$. In extreme-SNR stress tests at $\rho = N^2$ with $N \in \lbrace 10, 12, 16 \rbrace$, started from the negation of the transmitted codeword on ordinary and adversarial channels, it disagreed with exhaustive ML in 0 of 192 trials.

**Status.** The unified monograph proves the complexity and all-SNR theorems in the ideal real-arithmetic model over the Gaussian ensemble. The clean-room Lean 4 formalization ([`mimo-ml-detection/lean4/`](mimo-ml-detection/lean4/), 4,551 declarations across 23 modules, standard axioms only) proves the linear-, middle-, growing-, high-, and extreme-SNR risk theorems, exact Craig genie asymptotics, bit-first circuit compilation, and dense work bounds unconditionally, and reduces the full all-SNR uniform bound and sub-cubic budget to two named statistical hypotheses and an external fast-multiplication exponent.

**Where to read.** The [folder guide](mimo-ml-detection/README.md) summarizes every SNR regime in one table, and the unified monograph [`mimo-ml-detection/paper/paper.pdf`](mimo-ml-detection/paper/paper.pdf) ([TeX](mimo-ml-detection/paper/paper.tex) · [BibTeX](mimo-ml-detection/paper/paper.bib)) presents the complete all-SNR risk and sub-cubic complexity proofs in one self-contained paper.

---

## 2. Binary deletion channel

![Binary deletion channel schematic](deletion-channel/figures/channel-deletion.svg)

Send a string of bits and let each one vanish independently with probability $d$. The receiver sees the surviving bits in their original order, with no mark where the missing ones used to be. If the gaps were marked, this would be the erasure channel, whose capacity is $1 - d$. Without the marks, no formula for the capacity $C_{\mathrm{del}}(d)$ is known, so the best one can do is trap it between certified bounds. We make that trap very tight.

**Capacity within 0.0069 bits at every deletion probability.** For every $0 < d < 1$, explicit certified bounds $L(d)$ and $U(d)$, in bits per input bit, satisfy

$$
\begin{aligned}
L(d) &\le C_{\mathrm{del}}(d) \le U(d), \\
\frac{U(d) - L(d)}{2} &< 0.006811407 < 0.0069.
\end{aligned}
$$

The midpoint $(L + U)/2$ is therefore within 0.0069 bits of capacity at every deletion probability, with uniform mean radius below $0.0040995 < 0.0041$ bits over $d$ (combining exact rational upper-bound certificates with externally archived row shards and lower-bound witnesses; clean-checkout `verify/bounds.py --only p070` and `--only bands` replay the shipped $d = 0.70$ anchor and small-deletion bands directly). The previous enclosure ([arXiv:2609.19412](https://arxiv.org/abs/2609.19412)) achieved 0.0095 bits in the worst case and 0.0065 bits on average. At $d = 1/2$, for example,

$$
0.115623 \le C_{\mathrm{del}}(1/2) \le 0.120063.
$$

**High-deletion upper bound:** $C_{\mathrm{del}}(d) \le 0.18622(1-d)$. When almost every bit is deleted, capacity is proportional to the fraction $1 - d$ of bits that survive, and the question is the constant. The upper bounds here come from signed reverse-window certificates: prices on short output windows that bound the information rate of every input process at once. An independent replay checks all 2,018,574,336 of the resulting integer inequalities and proves that

$$
C_{\mathrm{del}}(d) \le 0.186215656(1-d) \quad \text{for all } d \in [128/129, 1).
$$

Together with a Poisson-limit lower bound, this gives

$$
0.130110 \le \liminf_{d \to 1^-} \frac{C_{\mathrm{del}}(d)}{1-d} \le \limsup_{d \to 1^-} \frac{C_{\mathrm{del}}(d)}{1-d} \le 0.186216.
$$

The previous upper constants were 0.22177 ([arXiv:2609.19412](https://arxiv.org/abs/2609.19412)), 1/4 in Lean 4 (Soysal 2026, [arXiv:2609.13351](https://arxiv.org/abs/2609.13351)), and 0.3578 (Pinto–Ribeiro 2026, [arXiv:2604.05867](https://arxiv.org/abs/2604.05867)).

**Lean 4: the high-deletion limit is strictly below** $1/5$. Independently of the numerical certificates, the formalization in [`lean4/`](deletion-channel/lean4/) proves with kernel-checked theorems that

$$
C_{\mathrm{del}}(d) \le 0.19898959(1-d) \quad \text{for all } d \in [4/5, 1),
$$

and hence

$$
\limsup_{d \to 1^-} \frac{C_{\mathrm{del}}(d)}{1-d} < \frac{1}{5}.
$$

It also proves a six-anchor upper envelope on all of $(0, 1)$.

**Optimal inputs need infinite memory at every deletion probability (Lean 4).** A natural way to design inputs for this channel is a Markov source with finite memory. No such source is optimal. A stationary capacity-achieving input exists, and for every such input $\mu$ and every finite word $z$ with $\mu(z) > 0$, the Hankel matrix of $\mu$ around $z$ has infinite rank:

$$
\operatorname{rank}_{\mathbb{R}}[\mu(xzy)]_{x,y} = \infty.
$$

Consequently no finite-order Markov source, no finite-state hidden Markov source and no fixed-order run-length Markov chain attains capacity, at any deletion probability—extending the small-deletion bounded-state Markov/HMM obstruction of Kanoria–Montanari (2013, Remark I.2 and Thm. VI.1; cf. Zenodo 25110392 for small-deletion run-window models) to every $0 < d < 1$ and every supported marker, assuming neither ergodicity nor full support.

**Small deletion probabilities.** For $d \le 1/10$, with the [exact linear constant](https://arxiv.org/abs/0912.5176) $A_1 \approx 1.1541637651$,

$$
C_{\mathrm{del}}(d) \le 1 + d\log_2 d - A_1 d + 1.88 d^2.
$$

Kanoria and Montanari (IEEE TIT 2013, Thm. I.1) already determined the asymptotic quadratic coefficient with remainder $O(d^{3-\varepsilon})$; our contribution is explicit certified one-sided constants on specified finite intervals, including a proved finite-interval tail to zero.

**Finite-length codes at** $d = 1/2$. Capacity describes the limit of long blocks; at practical lengths, the right benchmark is a finite-length converse. Explicit codes carry 80 payload bits in blocks of $n = 1{,}000$ and 915 payload bits at $n = 10{,}000$, with block-error rate $10^{-3}$ measured on held-out trials. Reported finite-length converse benchmarks at those lengths and that error rate are 119 and 1,187 bits, respectively. These finite-length results are separate from the asymptotic capacity bounds.

**Where to read.** The [folder guide](deletion-channel/README.md) gives the full table of bounds, plots on [linear](deletion-channel/figures/deletion-bounds-linear.svg) and [logarithmic](deletion-channel/figures/deletion-bounds-logd.svg) axes, and reproduction instructions. The unified monograph [`paper.pdf`](deletion-channel/paper/paper.pdf) ([TeX](deletion-channel/paper/paper.tex) · [BibTeX](deletion-channel/paper/paper.bib)) and [`PAPER.md`](deletion-channel/PAPER.md) contain the analytical proofs, [`ALL_D_BOUNDS.md`](deletion-channel/ALL_D_BOUNDS.md) lists every anchor and the rules for transporting bounds between them, [`verify/`](deletion-channel/verify/) holds the exact integer verifier, and [`lean4/`](deletion-channel/lean4/) holds the formalization.

---

## 3. Multi-user channels: uncomputable and inapproximable capacity

For one sender and one receiver, Shannon reduced capacity to an optimization over a single input distribution,

$$
C = \max_{P_X} I(X; Y),
$$

which a computer can evaluate to any desired accuracy. For networks with several senders or receivers, comparable formulas have been sought for decades. We show that for many of the central models no such formula can exist, because no algorithm can even approximate their capacities.

**The main theorem.** For every fixed tolerance $\varepsilon > 0$, no algorithm can approximate to within $\varepsilon$ the capacity of the broadcast, interference, Z-interference, relay, two-relay diamond, feedback broadcast, cognitive interference, 2×2 X and generalized-feedback multiple-access channels, or the minimum sum rate of three-encoder distributed lossy source coding. In particular, none of these problems has an effective single-letter or finite-letter capacity formula with computable auxiliary-size bounds (contrast unbounded stationary-auxiliary representations such as Salek–Smith 2026, [arXiv:2612.20853](https://arxiv.org/abs/2612.20853)). For three noiseless problems (single-unicast index coding, multiple-unicast network coding, even with two sessions, and multiple descriptions), it is undecidable whether capacity equals a given integer threshold (conditional on an external almost-entropic matroid recognition theorem).

**Why several users change the picture.** With one receiver, a block of channel uses never carries more information than the sum of what the individual uses carry, so a single use tells the whole story. With two receivers who decode separately, a long code can coordinate its symbols in ways that no single use reveals. Our constructions exploit this. Starting from $\mathrm{MIP}^{\ast} = \mathrm{RE}$ through [tailored nonlocal games](https://arxiv.org/abs/2501.00173), each turns a program into a finite channel table whose capacity reaches a computable benchmark if the program halts and falls a fixed amount below it if the program runs forever. Grouping many uses of the same channel multiplies that gap until it exceeds any tolerance, so an algorithm that approximated capacity would solve the halting problem.

**What these theorems do not rule out.** The impossibility theorems rule out a *fixed additive* tolerance on *all* finite channels, and their hard instances require growing alphabets. Multiplicative approximation ratios, restricted slices such as binary-input channels, exact solutions of explicit channels, and decidable structural criteria remain open to positive theory. Section 5 collects our new constructive coding theorems, sharp universal guarantees, computable estimators, and exact capacities side by side with classical solved cases.

**Where to read.** The [multi-user guide](multi-user-channels/README.md) is the best place to start. It contains [Table 0](multi-user-channels/README.md#table-0-what-can-an-algorithm-compute), a [visual proof walkthrough](multi-user-channels/README.md#visual-proof-walkthrough) and a map of the [channel reductions](multi-user-channels/README.md#channel-reductions). The [unifying paper (PDF)](multi-user-channels/paper/paper.pdf) gives the full proofs, [`RESULTS-TABLES.md`](multi-user-channels/RESULTS-TABLES.md) the detailed tables, and [`lean4/`](multi-user-channels/lean4/) the clean-room Lean 4 suite.


Every instance in this part is a memoryless channel or source given by a finite table of rational probabilities; only the alphabet sizes grow. The tolerance $\varepsilon > 0$ is fixed in advance and may be as generous as one likes, say 100 bits per channel use, and still no algorithm meets it on every instance. Unless stated otherwise, codes must drive the joint average error probability to zero. Sections 3.1–3.8 and the noisy index-coding half of Section 3.9 (`NoisyIndexCoding.lean`) are verified in Lean 4 without conditions; general noisy multi-terminal networks follow by inclusion in the paper.

### 3.1 Broadcast channel

![Broadcast channel schematic](multi-user-channels/figures/channels/channel-01-broadcast.svg)

One sender has a private message for each of $K$ receivers, and each receiver decodes on its own. For every fixed $K \ge 2$, no algorithm can approximate the private sum capacity or the capacity region to within any fixed additive error. This holds whether the channel is specified by its marginal laws alone or by its full joint table. The paper also shows that it is undecidable whether the standard one-use cloud-and-binning inner bound is optimal. The diamond network, the cognitive and X channels and the noisy networks below inherit their hardness directly from this result.

[Folder guide](multi-user-channels/broadcast-channel/README.md) · [Paper (PDF)](multi-user-channels/broadcast-channel/manuscript/paper.pdf) · [Lean 4 proof](multi-user-channels/lean4/ExtraChannels/BroadcastKReceivers.lean#L995-L1045)

### 3.2 Two-user interference and Z-interference channels

![Two-user interference and Z-interference channels schematic](multi-user-channels/figures/channels/channel-02-interference.svg)

Two senders each have a message for their own receiver, but each receiver also hears the other sender. Each sender knows only its own message. No algorithm can approximate the capacity region, the sum capacity or the zero-error sum capacity, even when the channel is deterministic. The same holds for deterministic one-sided Z-interference channels, in which sender 2 cannot affect receiver 1. Adding noise so that every transition probability of the Z-channel is positive makes zero-error codes impossible, but the average-error sum capacity remains inapproximable, even with outputs independent given the inputs and a common power-of-two denominator. The paper also shows that it is undecidable whether one-use rate splitting with time sharing achieves the sum capacity or the capacity region.

[Folder guide](multi-user-channels/interference-channel/README.md) · [Paper (PDF)](multi-user-channels/interference-channel/manuscript/paper.pdf) · [Lean 4 proof (interference)](multi-user-channels/lean4/IC/MainTheorem.lean#L2066-L2085) · [Lean 4 proof (positive Z)](multi-user-channels/lean4/ExtraChannels/ZInterferencePositive.lean#L589-L602)

### 3.3 Discrete memoryless relay channel

![Discrete memoryless relay channel schematic](multi-user-channels/figures/channels/channel-03-relay.svg)

A relay listens to the sender and, using only what it has heard so far, transmits to help the destination. No algorithm can approximate the capacity or the zero-error capacity. Moreover, for either capacity $C$ and a supplied rational number $q$, it is undecidable whether $C > q$ and whether $C \ge q$. All of this holds even when the relay observes nothing but fresh noise, independent of both inputs but correlated with the noise at the destination; such a relay can help only by forwarding noise it has already seen. The paper also shows that it is undecidable whether decode-forward, compress-forward or the cut-set bound is tight.

[Folder guide](multi-user-channels/relay-channel/README.md) · [Paper (PDF)](multi-user-channels/relay-channel/manuscript/paper.pdf) · [Lean 4 proof](multi-user-channels/lean4/Relay/MainTheorem.lean#L3325-L3345)

### 3.4 Two-relay primitive diamond network

![Two-relay primitive diamond network schematic](multi-user-channels/figures/channels/channel-04-diamond.svg)

A single message leaves the source through a noisy broadcast hop to two relays, and each relay compresses what it has seen onto its own noiseless link to the destination. No algorithm can approximate the capacity $C$ of this network. Let $B$ be the total rate of the two relay links, so that $C \le B$. For every fixed rational $g > 0$, no algorithm can distinguish networks in which the relays fill their links completely, $C = B$, from networks in which they fall short by at least $g$. This holds even when every first-hop transition probability is positive and the relays' observations are independent given the input. The proof places the broadcast channel of Section 3.1 on the first hop: the relays can fill their links exactly when the link rates form an achievable broadcast rate pair. Several messages are therefore not the source of the difficulty; one message and two relays suffice.

[Channel reduction](multi-user-channels/README.md#from-two-private-messages-to-one-diamond-message) · [Paper (PDF)](multi-user-channels/relay-channel/manuscript/paper.pdf) · [Lean 4 proof](multi-user-channels/lean4/NetworkCoding/DiamondRelay.lean#L1050-L1125)

### 3.5 Broadcast channel with full noiseless feedback

![Broadcast channel with full noiseless feedback schematic](multi-user-channels/figures/channels/channel-05-feedback-bc.svg)

Now let the broadcast sender see every past output of both receivers. A code that ignores feedback is still a valid code, so feedback can only help; the difficulty is to show that it cannot rescue the hard instances, and this requires a separate construction. No algorithm can approximate the private sum capacity, whether errors must vanish on average, vanish for every message pair, or never occur. This holds even when every nonzero transition probability equals the same power of two (the vanishing-error definitions require arbitrarily long blocks; see Table 0).

[Table 0](multi-user-channels/README.md#table-0-what-can-an-algorithm-compute) · [Feedback construction](multi-user-channels/README.md#relay-and-feedback-what-can-the-past-reveal) · [Unifying paper (PDF)](multi-user-channels/paper/paper.pdf) · [Lean 4 proof](multi-user-channels/lean4/ExtraChannels/FeedbackBCConverse.lean#L1713-L1746)

### 3.6 Cognitive interference and 2×2 X channels

![Cognitive interference and 2x2 X channels schematic](multi-user-channels/figures/channels/channel-06-cognitive-x.svg)

In the cognitive interference channel, sender 1 knows both messages. In the $2 \times 2$ X channel, each of two senders has a separate message for each of two receivers. For both channels, no algorithm can approximate the capacity region or the sum capacity (Lean 4), and it is undecidable whether a given rational rate tuple is achievable (paper corollary). The reason is simple: give sender 2 a single input symbol. The cognitive channel then becomes exactly the two-receiver broadcast channel of Section 3.1, and the X channel becomes that broadcast channel with two extra messages whose rates must be zero.

[Channel reduction](multi-user-channels/README.md#when-extra-terminals-cannot-help) · [Unifying paper (PDF)](multi-user-channels/paper/paper.pdf) · [Lean 4 proof](multi-user-channels/lean4/ExtraChannels/CognitiveAndX.lean#L491-L519)

### 3.7 Multiple access channel with generalized feedback

![Multiple access channel with generalized feedback schematic](multi-user-channels/figures/channels/channel-07-gfmac.svg)

Several senders transmit to one receiver, and some of them also observe a noisy signal from the channel, which lets them cooperate. With two senders, no algorithm can approximate the capacity region, the largest rate $R_1$ of sender 1, or the largest weighted sum $wR_1 + R_2$ for any fixed weight $w > 1$. With three senders, no algorithm can approximate the ordinary sum capacity. Each statement holds both for vanishing average error and for zero error. The link to Section 3.3 is direct: give the relay a message of its own and it becomes a second sender with feedback, and the best rate of sender 1 is then exactly the relay capacity.

[Channel reduction](multi-user-channels/README.md#relay-and-feedback-what-can-the-past-reveal) · [Unifying paper (PDF)](multi-user-channels/paper/paper.pdf) · [Lean 4 proof](multi-user-channels/lean4/ExtraChannels/GFMAC.lean#L2095-L2106)

### 3.8 Three-encoder distributed lossy source coding

![Three-encoder distributed lossy source coding schematic](multi-user-channels/figures/channels/channel-08-source-coding-3.svg)

Three encoders each observe one component of a correlated source and describe it separately to a single decoder, which must reconstruct what it needs. No algorithm can approximate the minimum total rate to within any fixed additive error, whether the expected distortion per sample must tend to zero or the reconstruction must be exact on every source triple that can occur. This is a new construction, not a consequence of channel–source duality, and here the gap points upward: if the program halts, a benchmark rate suffices, and if it runs forever, at least one more bit per sample is needed.

[Channel reduction](multi-user-channels/README.md#three-source-encoders-the-gap-points-up) · [Unifying paper (PDF)](multi-user-channels/paper/paper.pdf) · [Lean 4 proof](multi-user-channels/lean4/ExtraChannels/SourceCoding3.lean#L873-L896)

### 3.9 Noisy index coding and noisy networks

![Noisy index coding and general noisy multi-terminal networks schematic](multi-user-channels/figures/channels/channel-09-noisy-networks.svg)

These broad families contain earlier models as special cases. Noisy index coding with no side information and unequal rates is exactly the private broadcast channel of Section 3.1, and a general noisy network can contain the entire diamond network of Section 3.4. Hence no algorithm can approximate the sum capacity of noisy index coding or the single-message capacity of general noisy multi-terminal networks. These are direct inclusions proved in the paper, not consequences of adding noise to the noiseless problems of Section 4.

[Channel reduction](multi-user-channels/README.md#from-two-private-messages-to-one-diamond-message) · [Unifying paper (PDF)](multi-user-channels/paper/paper.pdf) · [Lean 4 (noisy index coding)](multi-user-channels/lean4/ExtraChannels/NoisyIndexCoding.lean)

---

## 4. Noiseless networks and source coding: undecidable exact thresholds

The three problems in this part are noiseless: information moves over error-free links, and the only difficulty is combinatorial. The question is no longer how closely capacity can be approximated, but whether it equals a given value exactly. Machine-verified Lean 4 reductions show that deciding any of the thresholds below would recognize *almost-entropic matroids*, finite matroids whose rank tables are limits of joint entropy profiles. By the [matroid case of an external undecidability theorem](https://arxiv.org/abs/2509.06302v1), which enters the Lean 4 statements as an explicit hypothesis, each threshold is undecidable, both under vanishing average error and under asymptotic zero error.

These results concern exact equality. They do not rule out numerical approximation: the reductions give no computable lower bound on how far a failed equality misses its target, so the gap cannot be amplified as in Part A.

### 4.1 Single-unicast index coding

![Single-unicast index coding schematic](multi-user-channels/figures/channels/channel-10-index-coding.svg)

A server broadcasts over a noiseless channel to several receivers. Each receiver wants a different message and already knows some of the others. The broadcast rate $\beta$ is the number of bits the server must send per message bit. Suppose we are given a positive integer $k$ together with the promise that $\beta \ge k$. No algorithm can decide whether $\beta = k$, or equivalently whether the symmetric capacity is exactly $1/k$. The reduction turns a matroid into an index coding problem, its circuit graph, whose broadcast rate meets an explicit lower bound exactly when the matroid is almost entropic. The paper also shows that it is undecidable whether vector-linear codes are optimal.

[Folder guide](multi-user-channels/index-coding/README.md) · [Paper (PDF)](multi-user-channels/index-coding/manuscript/paper.pdf) · [Lean 4 proof](multi-user-channels/lean4/IndexCoding/MainTheorem.lean#L1391-L1430)

### 4.2 Multiple-unicast network coding

![Multiple-unicast network coding on unit-capacity DAGs schematic](multi-user-channels/figures/channels/channel-11-network-coding.svg)

Several sources each send a message to their own destination across a directed acyclic graph (DAG) of noiseless unit-capacity links, and intermediate nodes may combine what they receive. The symmetric capacity is the largest rate that every source–destination pair can achieve at once. With one session, capacity is the minimum cut and easy to compute. With many sessions, given the promise that the symmetric capacity $C$ satisfies $C \le 1$, no algorithm can decide whether $C = 1$. With just two sessions, given a positive integer $v$ and the promise that $C_2 \le v$, no algorithm can decide whether $C_2 = v$; here $v$ grows with the instance. The paper also shows that it is undecidable whether the cut-set bound or linear codes are optimal.

[Folder guide](multi-user-channels/network-coding/README.md) · [Paper (PDF)](multi-user-channels/network-coding/manuscript/paper.pdf) · [Lean 4 proof (many sessions)](multi-user-channels/lean4/NetworkCoding/MainTheorem.lean#L1794-L1850) · [Lean 4 proof (two sessions)](multi-user-channels/lean4/ExtraChannels/TwoUnicastDAG.lean#L1307-L1407)

### 4.3 Multiple descriptions

![Multiple descriptions source coding schematic](multi-user-channels/figures/channels/channel-12-multiple-descriptions.svg)

One encoder describes a source of independent fair bits through one common description and several individual ones. Each receiver gets the common description plus some of the individual ones, and must reconstruct the bits it demands. The construction starts from an index coding problem and replaces each piece of side information with a paid description, so the minimum total rate $S$ equals the number of such descriptions plus the broadcast rate $\beta$ of Section 4.1. Given a positive integer $\ell$ and the promise that $\ell \le S$, no algorithm can decide whether $S = \ell$. This holds under vanishing block error, under asymptotic zero error, and when only the expected fraction of wrong bits must vanish for each demand. The paper also shows that it is undecidable whether vector-linear codes are optimal.

[Channel reduction](multi-user-channels/README.md#noiseless-index-coding-preserving-equality) · [Unifying paper (PDF)](multi-user-channels/paper/paper.pdf) · [Lean 4 proof](multi-user-channels/lean4/ExtraChannels/MultipleDescriptions.lean#L1356-L1384)

---

## 5. Multi-user channels: what can we achieve, compute, and approximate?

Sections 3 and 4 establish what no algorithm can compute. This section presents the complementary positive theory: what explicit coding schemes, sharp universal guarantees, exact capacities, computable estimators, and polynomial-time criteria **can** achieve for the same models. Every result below is backed by an anonymous supporting proof and an assert-free standalone verifier in [`multi-user-channels/positive-results/`](multi-user-channels/positive-results/), and labelled by proof tier (**analytical**, **computer-assisted** exact rational/interval certificates, **estimator** [a computable number close to capacity, not itself an achievable rate], **Lean 4**, or **classical**). Except where noted for the network-coding and multiple-descriptions structural identities, the Lean 4 suite covers the impossibility side and the positive results below are analytical or computer-assisted.

### 5.1 Broadcast channel: sharp universal approximation guarantees

- **Arbitrary alphabets, $K = 2$ (sharp $3/4$ law, analytical).** One-letter Marton coding [Marton 1979] strictly exceeds $3/4$ of the private sum capacity on every finite two-receiver broadcast channel with $C_\Sigma > 0$. The infimum $3/4$ is sharp, never attained, and unchanged at every fixed superletter length $k$. Along any rate-split ray $(\theta, 1 - \theta)$, Marton preserves the exact sharp fraction $1 - \theta(1 - \theta)$ of each rate simultaneously. Because $M_1$ is computable on rational tables [Gohari–Anantharam 2012; Anantharam–Gohari–Nair 2019], this yields a computable factor $4/3$ multiplicative approximation $M_1 \le C_\Sigma < \frac{4}{3} M_1$ without contradicting Section 3 (whose additive error grows with capacity). With bounded input size $a \ge 2$, the guarantee strictly rises to $M_1 / C_\Sigma \ge \frac{3}{4} + \frac{1}{24\lceil \log_2(16a) \rceil} > \frac{3}{4} + \frac{1}{333\log_2 a}$, with certified floors $0.764312$ ($a \le 3$) and $0.762944$ ($a \le 4$). Qualitative sub-optimality of one-letter Marton is prior work ([Huang–Liu–Liu 2026](https://arxiv.org/abs/2608.19869)); the sharp constant, ray law, and input-size floors are new.
- **Arbitrary alphabets, $K = 3$ and growing $K$ (analytical + computer-assisted).** The sharp worst-case one-letter sum fraction depends cleanly on the decoding architecture: private satellites only give $1/K$; adding a common cloud decoded by all gives $1/(K - 1)$ for $K \ge 3$; enabling all seven nonempty decoding subsets at $K = 3$ [Tang–Xie–Wu 2021; cf. Padakandla–Pradhan 2018] yields the sharp constant $\gamma_3 = 11/18$ (about 61.11%) (lower bound certified over 10 analytic regions + 903 exact LP leaves). For $K = 4, 5, 6$, certified brackets are $\gamma_4 \in [477/1000, 25/48]$ (47.7% to 52.09%), $\gamma_5 \in [77/200, 137/300]$ (38.5% to 45.67%), and $\gamma_6 \in [161/500, 49/120]$ (32.2% to 40.84%); for all $K \ge 6$, $\frac{483}{250K} \le \gamma_K \le \frac{H_K}{K}$, with asymptotic scaling $\gamma_K \sim \frac{\ln K}{K}$.

### 5.2 Binary-input broadcast channels: near-exact bounds, estimators, and exact slices

For binary input and **arbitrarily large finite output alphabets** (computer-assisted exact rational/interval proofs):

- **Two receivers ($K = 2$):** One-letter Marton achieves at least **97.51%** of operational private sum capacity ($M_1 \ge \frac{9751}{10000} C_\Sigma$) and loses strictly less than **$0.00999$ bits/use** everywhere (building on [Nair–Wang–Geng 2010; Geng–Jog–Nair–Wang 2013]).
- **Computable estimators (not achievable rates):** On any rational binary-input channel, a computable midpoint estimates sum capacity within **$0.005$ bits/use**, and a computable region estimator tracks the entire capacity region within **$0.003495$ bits/use** per coordinate (max-norm Hausdorff distance).
- **Exact capacity thresholds:** When $C_{\min} / C_{\max} \le k$ with $k \in (0.54701551219137671, 0.54701551219137672)$, the capacity region equals the one-letter Marton region and the Nair–El Gamal outer bound [Nair–El Gamal 2007] (sharp for equality of inner and outer bounds; single-letter capacity above $k$ remains open). When $C_{\min} / C_{\max} \le c_{\ast}$ with $c_{\ast} \in (0.57816359811670, 0.57816359811671)$, unicast to the stronger receiver attains exact sum capacity at every block length.
- **Three receivers ($K = 3$):** Seven-subset one-letter Marton achieves at least **92.5018607%** of operational private sum capacity ($M_1^{(7)} \ge \frac{304655958747}{329351168000} C_\Sigma$, certified by a 34,724,188-node forest with independent sector replay).
- **Arbitrary $K$:** Simply serving the strongest receiver alone retains more than **71.58%** of operational sum capacity ($C_\Sigma < 1.397 L_{\mathrm{best}}$, where $L_{\mathrm{best}} = \max_i C_i$, yielding a computable constant-factor value approximation and an estimator within $1/7$ bit/use). When every receiver's marginal information profile is input-reflection symmetric, unicast retains at least **93.45%** ($C_\Sigma \le 1.07 L_{\mathrm{best}}$; cf. [Geng–Nair–Shamai–Wang 2013; Nair 2010; El Gamal 1979]).
- **Half skew-symmetric binary channel (Half-BSSC):** Starting from the classical one-letter Marton lower bound $0.3616428844\ldots$ [Hajek–Pursley 1979; Nair–Wang–Geng 2010], we certify the sharpened upper bound $C_\Sigma < \frac{745122693}{2032000000} < 0.366695$, exact two-letter Marton region additivity at half-skew and two-letter sum additivity on the full family (cf. [Geng–Gohari–Nair–Yu 2014]), and sum additivity $M_4 = 4 M_1$ through four uses.

### 5.3 Explicit multi-use separations and exact capacities

- **Broadcast separations:**
  - An explicit $3 \times 2 \times 2$ rational channel (denominator 24) where two uses strictly beat every one-letter Marton scheme by more than $2.259 \times 10^{-5}$ bits/use (computer-assisted; cf. [Huang–Liu–Liu 2026]).
  - An explicit rational channel where two-letter Marton achieves the **exact** sum capacity $C_\Sigma = M_2/2 \approx 206.58$ strictly above $M_1$, with $M_n = n C_\Sigma$ if and only if $n$ is even (analytical).
  - A strictly positive $3 \times 2 \times 2 \times 2$ channel where a two-use law with all three private rates strictly positive beats unweighted seven-subset one-letter Marton by more than $2^{-16}$ bits/use (computer-assisted; cf. Padakandla–Pradhan 2018 and Mergen 2026, [Zenodo 25173588](https://doi.org/10.5281/zenodo.25173588)).
  - An explicit 32-input three-receiver channel of capacity $4$ whose multi-letter Marton deficit decays at exact order $4 - M_n^{(7)}/n = \Theta(n^{-1/2})$ (analytical; multi-letter Marton convergence, distinct from finite-blocklength dispersion [Polyanskiy–Poor–Verdú 2010; Hayashi 2009]).
- **Interference channel (analytical + exact finite checks):** An explicit deterministic two-user channel with exact zero-error, maximal-error, and average-error sum capacity **$13$ bits/use**, achieved in two uses at rate pair $(8, 5)$, while optimized one-letter Han–Kobayashi coding is at most $13 - \frac{7}{20480}$ (prior qualitative non-tightness: [Nair–Xia–Yazdanpanah 2015]). A parametric family achieves exact sum capacity $16(G + 2)$ with additive two-use gain over single-letter Han–Kobayashi at least $G + \frac{1}{2}$ bits for every integer $G \ge 1$.
- **Relay and diamond channels (analytical + exact finite checks):** On an explicit two-packet relay channel whose relay observes only fresh noise, delayed forwarding achieves exact capacity **$C_0 = C = 3$ bits/use** (matching the cut-set bound), with exact finite-block optimal codebook size **$N_n = 2^{3n - 1}$** and optimal uniform-average success probability $\min(1, N_n / K)$ for every $n$ and $K$. By contrast, decode-forward gives $0$, partial decode-forward gives $2$, independent-input compress-forward gives $\log_2 6 \approx 2.585$, and even optimized grouped compress-forward achieves at most $\frac{1}{2}\log_2 40 \approx 2.661 < 3$. For the diamond channel with $k$ separate relays, exact exit-cut saturation holds if and only if the exit-rate tuple lies in the closed private broadcast capacity region of the first hop (a corollary of the full-grid identity and [Kosut–Kliewer 2019]), accompanied by quantitative near-saturation and partial decode-forward bounds.
- **Single-unicast index coding (analytical + exact finite checks):** Explicit $9$-vertex and $208$-vertex (48-vertex reduced) graphs where nonlinear codes save strictly more than **$1/14$** over vector-linear codes across every finite field (equivalent to $3^{53} > 2^{84}$). On joined graphs (down to 319 vertices; and optima 64 vs. 65 on 199 vertices), the exact attained optima are **$\beta = 184$** (unrestricted) versus **$\beta_{\mathbb{F}} = 185$** (vector-linear over every finite field). Prior nonlinear separations: [Lubetzky–Stav 2009; Blasiak–Kleinberg–Lubetzky 2011, 2013].

### 5.4 Network coding, source coding, and a polynomial-time single-letter test

- **Network coding:** Exact capacity formulas for constructed panel networks ($C = \min(1, k/\beta)$, symmetric slice formalized in Lean 4 [`IndexToDAG.lean`](multi-user-channels/lean4/NetworkCoding/IndexToDAG.lean)) and padded two-unicast networks ($C_2 = n - [\beta - b]_+ / 4$, sum $2n - e/2$, and full ordered region formalized unconditionally in Lean 4 [`TwoUnicastDAG.lean`](multi-user-channels/lean4/ExtraChannels/TwoUnicastDAG.lean) and [`TwoUnicastRegion.lean`](multi-user-channels/lean4/ExtraChannels/TwoUnicastRegion.lean)), plus decidable shallow routing regimes (depth $\le 2, 3$; cf. [Wang–Shroff 2007; Shenvi–Dey 2010]).
- **Multiple descriptions, distributed source coding, and generalized-feedback MAC:** Exact multiple-descriptions sum-rate identity $(a + \beta) R_X(D)$ on the constructed description families (zero-distortion core formalized in Lean 4 [`MultipleDescriptions.lean`](multi-user-channels/lean4/ExtraChannels/MultipleDescriptions.lean)), computable distributed rate-distortion for independent observations with bounded joint losses (cf. [Gastpar 2004; Körner–Marton 1979]), and computable generalized-feedback MAC slices (cf. [El Gamal–Aref 1982; Lapidoth–Steinberg 2010]).
- **Polynomial-time up-set cut test for single-letter optimality (Lean 4 [`UpSetCutTest.lean`](multi-user-channels/lean4/PositiveMultiUser/UpSetCutTest.lean) + exact checks):** For any rational linear combination of joint block entropies over unconstrained finite full-product laws (with at least two symbols per coordinate, plus any additive per-letter reward), replacing a joint law by the product of its block marginals never lowers the objective across all blocklengths if and only if every upward-closed family of nonempty index sets has nonnegative total weight. Checking this reduces to a maximum-weight closure problem [Picard 1976], running in polynomial time in the coefficient list; whenever the test passes, the asymptotic multi-letter optimum collapses to its single-letter maximum.

### 5.5 Classical solved cases

Sections 3 and 4 show that the classical solved models of network information theory are sharp structural exceptions rather than the norm: single-user capacity [Arimoto 1972; Blahut 1972]; the multiple-access channel [El Gamal–Kim 2011]; degraded, less-noisy, and more-capable broadcast channels [Cover 1972; Bergmans 1973; Körner–Marton 1977; El Gamal 1979]; the degraded relay channel [Cover–El Gamal 1979]; El Gamal–Costa deterministic and strong-interference channels [El Gamal–Costa 1982; Sato 1981]; constant-gap Gaussian interference and relay networks [Etkin–Tse–Wang 2008; Lim–Kim–El Gamal–Chung 2011]; and polynomial-time linear min-cut coding for single-source multicast [Ahlswede–Cai–Li–Yeung 2000; Li–Yeung–Cai 2003; Jaggi et al. 2005].

[Table 0 Part C](multi-user-channels/README.md#c-what-we-can-achieve-compute-and-approximate) · [Detailed achievable tables](multi-user-channels/RESULTS-TABLES.md) · [Proofs & standalone verifiers](multi-user-channels/positive-results/)
