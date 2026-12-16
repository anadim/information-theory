# Single-Unicast Index Coding

![Single-unicast index coding schematic](../figures/channels/channel-10-index-coding.svg)

- **Compiled Paper:** [**PDF**](manuscript/paper.pdf) · [LaTeX](manuscript/paper.tex) · [BibTeX](manuscript/references.bib)
- **Markdown Source:** [`manuscript/PAPER-INDEX-CODING.md`](manuscript/PAPER-INDEX-CODING.md)
- **Lean 4 Formalization:** [`lean4/`](../lean4/README.md) (`6` files, `16,993` lines, `0` `sorry`, `96/96` theorems verified strictly with `[propext, Classical.choice, Quot.sound]`; covers complete operational reduction with Yashfe's matroid theorem as an explicit hypothesis)

---

## Table 4 — Single-Unicast Index Coding

**One broadcast, one requested message per receiver.** The broadcast rate counts transmitted bits per bit of **one** message. The asymptotic results hold for both zero error and vanishing average error.

| Result | Main Finding | Regime & Details | Verification & Lean 4 |
|---|---|---|---|
| **Exact broadcast-rate threshold** | **Undecidable** whether a known integer lower bound is exact. | Given a rate of at least **$k$**, testing equality to **$k$** is equivalent to asking whether every receiver can get rate **$1/k$**. No program lists all and only the equality cases. | Index-coding manuscript §5; **Lean 4:** `../lean4/IndexCoding/MainTheorem.lean` (conditional on `AlmostEntropicUndecidable`). |
| **Two standard lower bounds** | **Undecidable** whether either bound gives the true rate. | The largest acyclic induced subgraph and the polymatroid linear program both give **the same integer $k$** on the hard examples. Both bounds themselves are computable. | Index-coding manuscript §5. |
| **Linear-code threshold** | **Undecidable** whether the best vector-linear rate equals a supplied integer lower bound. | Arbitrary block lengths, over the binary field, any other prescribed finite field, or the best choice across finite fields. | Index-coding manuscript §5. |
| **Linear-code optimality** | **Undecidable** whether linear codes match unrestricted codes. | This holds even when the unrestricted optimum is **an integer supplied with the instance**. The comparison is between limiting rates. | Index-coding manuscript §5. |
| **Finite attainment** | **Undecidable** whether some finite alphabet attains that optimum without error. | With integer optimum **$k$**, the least whole-symbol cost is **$k$ or $k+1$**. Searching finite codes recognizes attainment but cannot decide it. | Index-coding manuscript §5. |
| **Repeated demands** | **The same threshold and linear tests are undecidable** when several receivers can request one message. | Replacing repeated requests by single unicast adds exactly **one rate unit per original message**, including for linear codes over each field. | Index-coding manuscript §4. |
| **Multiple descriptions transfer** | **Exact sum rate and linear optimality are undecidable** with no decoder side information. | At zero distortion the minimum total rate is **the index broadcast rate plus the number of directed links** in the side-information graph. The same addition holds for each finite field. | Unifying paper §10; **Lean 4:** `../lean4/ExtraChannels/MultipleDescriptions.lean`. |

> **Noiseless vs. Noisy Index Coding:** The table above covers purely **noiseless** deterministic broadcast links, where exact-threshold undecidability is conditional on the external almost-entropic matroid recognition theorem (Yashfe 2025). **As soon as the broadcast link is a noisy discrete memoryless channel** (noisy index coding, which contains the private broadcast channel as the zero-side-information case), **fixed-error inapproximability holds unconditionally** (proved unconditionally in Lean 4 [`../lean4/ExtraChannels/NoisyIndexCoding.lean`](../lean4/ExtraChannels/NoisyIndexCoding.lean) by reduction from the `K2` broadcast core).

## What can we achieve, compute, and approximate?

Supporting proof and assert-free verifier: [`10-index-coding-nonlinear.md`](../positive-results/proofs/10-index-coding-nonlinear.md) · [`check_index_coding.py`](../positive-results/verify/check_index_coding.py).

| Setting | Audited positive guarantee | Kind | Tier |
|---|---|---|---|
| **Explicit $9$-vertex and $208$-vertex (48 reduced) graphs** | Vector-linear broadcast rate is $\tfrac{13}{3}$ (resp. $\tfrac{37}{3}$) over every finite field, while nonlinear codes achieve $\beta \le 3 + 2/\log_2 3$ (resp. $11 + 2/\log_2 3$), saving strictly more than $\tfrac{1}{14}$ over every finite field ($3^{53} > 2^{84}$). | explicit nonlinear separation | AN + exact |
| **Joined graphs ($3{,}304$, $904$, or $319$ vertices; $199$ vertices)** | Exact, attained optima $(\beta, \beta_{\mathbb{F}}) = (184, 185)$ and $(64, 65)$ across every finite field $\mathbb{F}$, both realized by finite zero-error codes. | exact values + separation | AN + exact |
| **Prior work & classical regimes** | Prior nonlinear-vs.-linear separations: [Lubetzky–Stav 2009; Blasiak–Kleinberg–Lubetzky 2011, 2013]. LP-tight graphs (e.g., perfect graphs) satisfy $\beta = \alpha$ [BKL 2013]. Groupcast-to-unicast receiver splitting is classical [Maleki–Cadambe–Jafar 2014; Effros–Rouayheb–Langberg 2015]. | classical / attribution | CL |
