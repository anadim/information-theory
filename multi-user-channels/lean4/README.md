# Multi-User Channels — Lean 4 Formalization (`NetInfo`)

Unified Lean 4 (`leanprover/lean4:v4.35.0-rc3`) formalization of the multi-user channel reductions and impossibility theorems across **all 12 rows (Rows 1–12)** of Table 0, plus positive-results formalizations (padded two-unicast exact capacities/region and the polynomial-time up-set cut test). The standalone 27-module Universal One-Letter Marton Lean 4 suite lives in [`../positive-results/lean4/`](../positive-results/lean4/).

## Dependencies and build

This package (`NetInfo`) depends on the local two-receiver broadcast core [`../broadcast-channel/lean4/`](../broadcast-channel/lean4/) (`K2Uncomputability`), which pins Mathlib and external Lean 4 formalizations of $\mathrm{MIP}^{\ast} = \mathrm{RE}$ (`vidick/MIPRE-formalization`) and PFR (`teorth/pfr`) via git commit hashes in `lake-manifest.json`. No separate manual sibling clone is required.

```sh
cd multi-user-channels/lean4
lake exe cache get     # optional: fetch prebuilt Mathlib cache
lake build             # builds all default targets including ExtraChannels.MasterAudit
```

`ExtraChannels.MasterAudit` imports every canonical module (including `K2`, `IC`, `Relay`, `IndexCoding`, `NetworkCoding`, `ExtraChannels` (including `NoisyIndexCoding`, `NoisyNetworks`, `GFMACSum`, `TwoUnicastPadding`, `TwoUnicastRegion`), and `PositiveMultiUser`) and checks that every declaration depends strictly on the three standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`, with zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms.

## Canonical modules and targets

| Model / row | Canonical Lean 4 module(s) | Scope |
|---|---|---|
| **1. Broadcast ($K \ge 2$)** | `../broadcast-channel/lean4/K2/MainTheorem.lean`, `ExtraChannels/BroadcastKReceivers.lean` | Unconditional |
| **2. Two-user IC & Z-IC** | `IC/MainTheorem.lean`, `ExtraChannels/ZInterference.lean`, `ExtraChannels/ZInterferencePositive.lean` | Unconditional |
| **3. Single relay** | `Relay/MainTheorem.lean` | Unconditional |
| **4. Two-relay diamond** | `NetworkCoding/DiamondRelay.lean` | Unconditional |
| **5. Feedback broadcast** | `ExtraChannels/FeedbackBCConverse.lean`, `ExtraChannels/FeedbackBCDefs.lean` | Unconditional |
| **6. Cognitive & $2 \times 2$ X** | `ExtraChannels/CognitiveAndX.lean` | Unconditional |
| **7. Generalized-feedback MAC** | `ExtraChannels/GFMAC.lean`, `ExtraChannels/GFMACSum.lean` (`GFMAC2`, `GFMAC3`) | Unconditional (incl. 2-sender unweighted sum) |
| **8. 3-encoder lossy source** | `ExtraChannels/SourceCoding3.lean` | Unconditional |
| **9. Single-unicast index coding** | `IndexCoding/MainTheorem.lean`, `IndexCoding/Defs.lean` | Reduction unconditional; threshold conditional on `AlmostEntropicUndecidable` |
| **10. Multiple-unicast network coding** | `NetworkCoding/MainTheorem.lean`, `ExtraChannels/TwoUnicast{Padding,DAG,Region}.lean` | Threshold conditional on `AlmostEntropicUndecidable`; padded exact capacities & region unconditional |
| **11. Noisy index & noisy networks** | `ExtraChannels/NoisyIndexCoding.lean`, `ExtraChannels/NoisyNetworks.lean` | Unconditional (both halves in Lean 4) |
| **Positive: Up-set cut test (Thm. 1)** | `PositiveMultiUser/{CutInformation,Picard,SecretSharing,ClosureAlgorithm,UpSetCutTest}.lean` | Unconditional (incl. executable Picard solver) |
| **12. Multiple descriptions** | `ExtraChannels/MultipleDescriptions.lean` | Reduction unconditional; threshold conditional on `AlmostEntropicUndecidable` |
| **Master axiom audit** | `ExtraChannels/MasterAudit.lean` | Checks all canonical modules |

*Note on premises:* Axiom checks verify proof dependencies, not the truth of explicit hypotheses. Rows 9, 10, and 12 take `AlmostEntropicUndecidable` (Yashfe, `arXiv:2509.06302`, §7) as an explicit hypothesis of the final undecidability conclusions, not as an axiom.
