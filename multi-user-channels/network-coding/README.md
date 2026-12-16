# Multiple-Unicast Network Coding

![Multiple-unicast network coding on unit-capacity DAGs schematic](../figures/channels/channel-11-network-coding.svg)

- **Compiled Paper:** [**PDF**](manuscript/paper.pdf) · [LaTeX](manuscript/paper.tex) · [BibTeX](manuscript/references.bib)
- **Markdown Source:** [`manuscript/PAPER-NETWORK-CODING.md`](manuscript/PAPER-NETWORK-CODING.md)
- **Lean 4 Formalization:** [`../lean4/NetworkCoding/`](../lean4/NetworkCoding/)

---

## Table 5 — Multiple-Unicast Network Coding

**Each session has its own source and destination.** Symmetric capacity is the highest common rate. The noiseless networks below are directed, have no cycles and use unit-capacity links unless noted. Both zero error and vanishing average error are covered.

| Result | Main Finding | Regime & Details | Verification & Lean 4 |
|---|---|---|---|
| **Just two unicast sessions** | **Undecidable** whether symmetric capacity reaches **$v$** (equivalently, sum capacity reaches **$2v$**, since each individual session cut is at most $v$). | Here **$v$** is the number of vertices in the input index graph and **grows**. Rescaling every link to **$1/v$** gives the fixed target **(1, 1)**, not a unit-link result at that target. | Network-coding manuscript §5; **Lean 4:** `../lean4/ExtraChannels/TwoUnicastDAG.lean`. |
| **Many sessions · Rate 1** | **Undecidable** whether every session can reach **1**. | With $k$ central links and index broadcast rate $\beta\ge k$, symmetric capacity is **$k/\beta$**. The test stays undecidable even when no perfect finite code exists. | Network-coding manuscript §4; **Lean 4:** `../lean4/NetworkCoding/MainTheorem.lean`. |
| **Cut-set optimality** | **Undecidable** whether the cut-set bound is exact. | The symmetric cut bounds are known: **1** for many sessions and **$v$** for two. No algorithm lists all and only the networks attaining them. | Network-coding manuscript §§4–5. |
| **Linear-code optimality** | **Undecidable** whether linear codes achieve unrestricted symmetric capacity. | **Two sessions suffice.** The result covers any prescribed finite field or the best field, even with the unrestricted integer capacity supplied. | **manuscript**, Theorem 6a. |
| **Shallow networks** | **Rate-one saturation is undecidable at depth 3**, or **depth 4** with one exit per source. | Depth counts links on a longest path. Both thresholds are sharp: one level shallower, each test is decidable. | Network-coding manuscript §3. |
| **Sparse networks** | **Rate-one saturation remains undecidable** with only **3 incident links** per internal node. | Terminals are leaves, depth grows logarithmically, and the best routing rate can be any prescribed rational number strictly between **0 and 1**. | **manuscript** · Network coding §5.2. |
| **Finite solvability** | **Undecidable** whether any finite common alphabet permits a perfect code. | This is a separate question from limiting capacity **1**. A search can recognize a finite solution if one exists; some networks reach 1 only in the limit. | **manuscript** · Network coding §5.1. |
| **Independent noisy links** | **The exact rate-one test remains undecidable.** | Every edge can use the same strictly positive **8-symbol** channel of capacity **1**. This transfer uses vanishing average error. | **manuscript**, Proposition 8a. |

**Exact thresholds are not numerical gaps.** For index coding, multiple descriptions and noiseless multiple unicast, deciding equality is impossible. These reductions do not rule out numerical approximation: a nonzero shortfall can be arbitrarily small.

> **Noiseless Networks vs. Noisy Multi-Terminal Networks:** Purely **noiseless** directed acyclic networks with deterministic unit-capacity links yield exact-threshold undecidability (even with just two unicast sessions), with exact-threshold undecidability conditional on the external almost-entropic matroid recognition theorem. **As soon as discrete memoryless channel noise is present in the network** — as in the **Two-Relay Primitive Diamond Network** or **General Noisy Multi-Terminal Networks** — **full fixed-error numerical uncomputability kicks right back in**, defeating every fixed bit allowance.

## What can we achieve, compute, and approximate?

Supporting proofs and assert-free verifiers: [`11-network-coding-positive.md`](../positive-results/proofs/11-network-coding-positive.md) · [`12-md-source-gfmac-positive.md`](../positive-results/proofs/12-md-source-gfmac-positive.md) · [`13-universal-single-letter-test.md`](../positive-results/proofs/13-universal-single-letter-test.md) · [`check_network_coding.py`](../positive-results/verify/check_network_coding.py) · [`check_single_letter_test.py`](../positive-results/verify/check_single_letter_test.py).

| Setting | Audited positive guarantee | Kind | Tier |
|---|---|---|---|
| **Constructed panel & padded two-unicast families** | Exact panel capacity $C = \min(1, k/\beta)$ (symmetric slice formalized in Lean 4 [`IndexToDAG.lean`](../lean4/NetworkCoding/IndexToDAG.lean)) and padded two-unicast capacity $C_2 = n - [\beta - b]_+ / 4$, sum capacity $2n - e/2$, and full ordered region formalized unconditionally in Lean 4 ([`TwoUnicastDAG.lean`](../lean4/ExtraChannels/TwoUnicastDAG.lean), [`TwoUnicastRegion.lean`](../lean4/ExtraChannels/TwoUnicastRegion.lean)). | exact formulas | AN + Lean 4 |
| **Shallow two-unicast DAGs (depth $\le 2, 3$)** | Decidable Hall-type routing tests and explicit depth-3 rate regions (the $(1, 1)$ characterization is classical [Wang–Shroff 2007; Shenvi–Dey 2010]). | decidable slices | AN + exact |
| **Linear entropy objectives (unifying theory)** | Exact polynomial-time up-set cut test (maximum-weight closure [Picard 1976]) deciding when product-marginal splitting never lowers a rational linear entropy objective (implying single-letter collapse), plus a computable finite alphabet cap for nested refinement chains. | exact criterion; poly-time test | AN + exact |
| **Classical solved regimes** | Single-source multicast reaches the min-cut capacity via linear codes constructed in polynomial time [Ahlswede–Cai–Li–Yeung 2000; Li–Yeung–Cai 2003; Jaggi et al. 2005]. | exact + poly-time algorithm | CL |
