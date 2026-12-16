# Interference Channel (All $K \ge 2$ Users)

![Two-user interference and Z-interference channels schematic](../figures/channels/channel-02-interference.svg)

- **Compiled Paper:** [**PDF**](manuscript/paper.pdf) · [LaTeX](manuscript/paper.tex) · [BibTeX](manuscript/references.bib)
- **Markdown Source:** [`manuscript/PAPER-INTERFERENCE-CHANNEL.md`](manuscript/PAPER-INTERFERENCE-CHANNEL.md)
- **Lean 4 Formalization:** [`../lean4/IC/`](../lean4/IC/)

---

## Table 2 — Interference Channel (All K ≥ 2 Users)

**Each sender knows only its own message.** The two-user constructions extend to any larger user count by adding users whose inputs are ignored and whose outputs carry no information.

| Result | Main Finding | Regime & Details | Verification & Lean 4 |
|---|---|---|---|
| **Deterministic channels** | **No fixed bit error** for the region or sum under average, maximal or zero error. | Two users suffice. A finite zero-error code attains a specified integer rate pair, or even the average-error sum falls short by a computable positive amount. Grouping uses multiplies the gap. | Interference manuscript §§2–4; **Lean 4:** `../lean4/IC/MainTheorem.lean`. |
| **Noisy channels** | **No fixed bit error** for average- or maximal-error sums and regions. | The outputs can be independent given the inputs. Even the same fixed rational bit-flip probability strictly between **0 and 1/2** on every output bit suffices. Full support forces zero-error capacity to **0**. | Interference manuscript §5; **Lean 4:** `../lean4/IC/MainTheorem.lean` (`DMIC_*`). |
| **One-sided Z-interference** | **Even the ordinary, unweighted sum is inapproximable.** | Receiver 1 sees **no interference** from sender 2. The result covers deterministic average and zero error, and average error with strictly positive transitions. | Unifying paper §5; **Lean 4:** `../lean4/ExtraChannels/ZInterference.lean` & `ZInterferencePositive.lean`. |
| **Exact rate decisions** | **Undecidable:** strict sum thresholds, equality to an integer, region membership and finite zero-error feasibility. | On deterministic channels, even distinguishing membership from lying at least **1 bit per coordinate** away in maximum-coordinate distance is impossible. Any prescribed positive distance works. | Interference manuscript §5. |
| **Han–Kobayashi optimality** | **Undecidable** for the sum and for the whole region, separately. | Includes time sharing and vanishing average error. Even asking whether the loss is at most a fixed rational tolerance, including **0**, is as hard as testing nonhalting. | Interference manuscript §5 & unifying paper App. HK. |
| **Explicit two-use gain** | **13 bits/use with zero error** beats the single-letter sum. | Input sizes **32,768** and **128**; both outputs **1,024**. The one-use bound is at most $13-7/20480$. Other examples give arbitrarily large two-use gains. | Analytical ([`07-interference-2use-exact.md`](../positive-results/proofs/07-interference-2use-exact.md)). |
| **Alphabet size & block length** | **No solver generator or computable stopping rule.** | Even error growing slower than the bit width of the smallest alphabet fails. At fixed accuracy the worst-case block length for the sum eventually exceeds every computable function of input bit width on the constructed families. | Interference manuscript §5; **Lean 4:** `../lean4/IC/MainTheorem.lean`. |
| **Three users & two-state channels** | **No fixed error** for the three-user sum or the two-state weighted sum in the projection models. | In the two-state model one code must work in either state. The hard total counts the second rate **twice**; the ordinary sum here is computable. Without the projection restriction, the ordinary sum is also hard. | Interference manuscript §6. |
| **Cognitive & X-channels** | **No fixed error** for sum or region. Even infeasible rational rate tuples cannot all be recognized. | The cognitive model reproduces the **2-receiver** broadcast region. The **2 × 2** X-channel adds two independent rate intervals. | Unifying paper §4; **Lean 4:** `../lean4/ExtraChannels/CognitiveAndX.lean`. |

## What can we achieve, compute, and approximate?

While general finite-alphabet interference channels admit no uniform additive approximation algorithm (with growing alphabets), explicit fixed-alphabet channels admit exact zero-error solutions and classical restricted classes remain solvable. Supporting proof and assert-free verifier: [`07-interference-2use-exact.md`](../positive-results/proofs/07-interference-2use-exact.md) · [`check_interference_2use.py`](../positive-results/verify/check_interference_2use.py).

| Setting | Audited positive guarantee | Kind | Tier |
|---|---|---|---|
| **Explicit deterministic channel**, alphabets $(2^{15}, 2^7; 2^{10}, 2^{10})$ | Two-use zero-error code achieves $(8, 5)$ bits/use, giving exact $H_2 = C_0 = C_{\max} = C_{\mathrm{av}} = 13$ bits/use, while optimized one-letter Han–Kobayashi satisfies $12 \le H_1 \le 13 - \tfrac{7}{20480}$ (prior qualitative non-tightness: [Nair–Xia–Yazdanpanah 2015]). | exact capacity; explicit separation | AN + exact |
| **Parametric family ($G \ge 1$)** | Exact sum capacity $16(G + 2)$ bits/use achieved with zero error in two uses at $(10(G+2), 6(G+2))$, with additive gain $C_\Sigma - H_1 \ge G + \tfrac{1}{2}$ (and a modified family with exact integer gap $G$ for every $G \ge 1$; ratio limit $16/15$, plus a tagged family with limit $11/10$). | unbounded additive separation | AN + exact |
| **Classical solved & constant-gap classes** | El Gamal–Costa deterministic [El Gamal–Costa 1982] and strong-interference [Sato 1981] channels have exact single-letter capacity; two-user Gaussian IC has the classical one-bit Han–Kobayashi gap [Etkin–Tse–Wang 2008]. | exact / constant gap | CL |
