# Relay Channel & Two-Relay Diamond Network

![Discrete memoryless relay channel schematic](../figures/channels/channel-03-relay.svg)

- **Compiled Paper:** [**PDF**](manuscript/paper.pdf) · [LaTeX](manuscript/paper.tex) · [BibTeX](manuscript/references.bib)
- **Markdown Source:** [`manuscript/PAPER-RELAY-CHANNEL.md`](manuscript/PAPER-RELAY-CHANNEL.md)
- **Lean 4 Formalization:** [`../lean4/Relay/`](../lean4/Relay/)

---

## Table 3 — Relay Channel and Two-Relay Diamond Network

**One message travels from source to destination.** A strictly causal relay transmits using past observations only. In the diamond, two relays observe the same source transmission and send separate descriptions to the destination.

| Result | Main Finding | Regime & Details | Verification & Lean 4 |
|---|---|---|---|
| **Single relay** | **No fixed bit error** for ordinary or zero-error capacity. | The relay can observe fresh randomness independent of both inputs. Both capacities equal a given integer in the high case; even ordinary capacity misses it by a computable positive gap in the low case. | Relay manuscript §2; **Lean 4:** `../lean4/Relay/MainTheorem.lean`. |
| **Strictly positive transitions** | **Ordinary capacity remains inapproximable.** | Randomly replacing only the destination output preserves at least **3/4** of the original separation. Every output becomes possible, so zero-error capacity is **0**. | Relay manuscript §3; unifying paper §6. |
| **Thresholds & block lengths** | **Undecidable** whether capacity exceeds a given rational rate. | Also true for zero-error capacity without strict positivity. No algorithm generates fixed-error solvers by alphabet size or bounds the first high-rate witness in the reduction. | Relay manuscript §5; **Lean 4:** `../lean4/Relay/MainTheorem.lean#L3399-L3429`. |
| **Decode-Forward / Compress-Forward** | **Undecidable** whether either strategy is optimal, whether both are, or whether their best rate is exact. | The same holds for direct transmission and partial decoding. All **4** rates can miss capacity by arbitrarily many bits, even with positive transitions and no relay self-interference. | Relay manuscript §4; unifying paper App. relay. |
| **Cut-set optimality** | **Undecidable** whether capacity reaches the cut-set upper bound. | Even a promise of **equality or a shortfall of at least 1 bit** does not help. On strictly positive examples, distinguishing a loss between **0 and 0.01** from a loss above **100 bits** is undecidable. | Relay manuscript §5. |
| **Is any bound exact?** | No algorithm can even list all and only the **yes** cases, or all and only the **no** cases. | The question is whether **at least one** of full decoding, compression or the cut-set bound gives capacity. | Relay manuscript §4. |
| **Small explicit relay** | **Capacity and zero-error capacity are both 3 bits/use.** | With two random **2-bit** packets, full decoding gives **0**, compression gives $\log_2 6$, and even joint compression over arbitrary block sizes tops out at $(\log_2 40)/2<3$ per use. | Analytical ([`08-relay-two-packet-exact.md`](../positive-results/proofs/08-relay-two-packet-exact.md)). |
| **Diamond · Link saturation** | **Undecidable** whether both final links can be fully used. | Saturation holds exactly when the first hop can send **two private messages** at the two link rates. This turns a broadcast feasibility test into a **single-message** capacity test. | Unifying paper §9; **Lean 4:** `../lean4/NetworkCoding/DiamondRelay.lean`. |
| **Diamond · Fixed bit error** | **No fixed error** for capacity, even with equal positive integer link rates. | With independent, strictly positive first-hop outputs given the input, **zero shortfall** versus **any fixed positive rational shortfall** is undecidable. Replacing both exits with independent noisy links of the same capacities preserves the result. | Unifying paper §9; **Lean 4:** `../lean4/NetworkCoding/DiamondRelay.lean`. |
| **Diamond · Zero error** | **No fixed bit error** for zero-error capacity either. | On the first hop **before** adding full-support noise, both the ordinary and zero-error saturation tests remain undecidable with any fixed positive shortfall promised. | Relay manuscript §6. |

## What can we achieve, compute, and approximate?

Alongside the general inapproximability results, we establish an exact finite-blocklength solution for the two-packet relay channel and an exact saturation characterization with quantitative stability for separate-relay diamond networks. Supporting proofs and assert-free verifiers: [`08-relay-two-packet-exact.md`](../positive-results/proofs/08-relay-two-packet-exact.md) · [`09-diamond-relay-saturation.md`](../positive-results/proofs/09-diamond-relay-saturation.md) · [`check_relay_two_packet.py`](../positive-results/verify/check_relay_two_packet.py) · [`check_diamond_relay.py`](../positive-results/verify/check_diamond_relay.py).

| Setting | Audited positive guarantee | Kind | Tier |
|---|---|---|---|
| **Explicit two-packet relay** (relay sees only fresh noise) | Exact capacity $C_0 = C_{\max} = C_{\mathrm{av}} = 3$ bits/use (matching the cut-set bound), exact finite-block optimal codebook size $N_n = 2^{3n - 1}$, and exact optimal uniform-average success probability $\min(1, N_n / K)$ for every block length $n$ and message count $K$. Classical inner bounds on the same channel: full DF $= 0$, direct / partial DF $= 2$, independent-input CF $= \log_2 6 \approx 2.585$, grouped CF $F_k = \lfloor k/2 \rfloor \log_2 40 + (k \bmod 2)\log_2 6$ (pooled ceiling $\tfrac{1}{2}\log_2 40 \approx 2.661 < 3$). Noisy reset variant ($p = 1/64$): $C \ge 179/64$. | exact capacity; sharp finite-length law | AN + exact |
| **Separate-relay diamond network ($k$ relays)** | Exact exit-cut saturation holds if and only if the exit-rate tuple lies in the closed private broadcast capacity region of the first hop (corollary of the full-grid identity and [Kosut–Kliewer 2019]), with quantitative near-saturation stability and partial decode-forward bounds. | exact criterion; quantitative stability | AN + exact |
| **Classical solved & constant-gap classes** | Physically degraded relay capacity = cut-set bound via decode-forward [Cover–El Gamal 1979]; Gaussian relay networks achieve a node-dependent constant gap via noisy network coding [Lim–Kim–El Gamal–Chung 2011]. | exact / constant gap | CL |
