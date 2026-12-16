# Gaussian MIMO Detection — Lean 4 Formalization (`MimoAllSNR`)

Standalone Lean 4 (`leanprover/lean4:v4.35.0-rc3`, pinned Mathlib only) formalization of uniform all-SNR optimal detection and arithmetic work reservations for real-valued Gaussian MIMO channels (**83 modules, 6,234 declarations**, zero `sorry`, zero custom axioms, strictly `[propext, Classical.choice, Quot.sound]`).

## Build and verify

```sh
cd mimo-ml-detection/lean4
lake exe cache get     # optional: download prebuilt Mathlib cache
lake build             # builds all 83 modules including MimoAllSNR.MasterAudit
```

`MimoAllSNR.MasterAudit` walks every `.lean` file in `MimoAllSNR/`, verifies 100% module import coverage, rejects `sorry`/`admit`/custom `axiom`/`opaque`/`unsafe`/`partial`/`implemented_by`/`extern`, checks that every declaration depends strictly on `[propext, Classical.choice, Quot.sound]`, and enforces pure Mathlib-only types on the headline risk statements.

## Headline theorems (`MimoAllSNR.AllSNR` / `MimoAllSNR`)

* **Unconditional all-SNR risk (`all_snr`, `all_snr_risk_unconditional`):**
  * `MimoAllSNR.AllSNR.fixedAMP : FixedAMP` (`BitFirst/StateEvolution.lean`, `BitFirst/AreaComparison.lean`) — unconditional AMP training state evolution and one-sided Bayes MSE lower bound.
  * `MimoAllSNR.AllSNR.regularRadiusEstimate : RegularRadiusEstimate` (`GaussianTails/MatrixNets.lean`, `GaussianTails/QuadraticIntervals.lean`, `GaussianTails/Shifted.lean`) — unconditional weighted matrix-covering nets and one-row signed quadratic small-ball estimates.
  * `MimoAllSNR.AllSNR.all_snr : UniformRelativeRisk bounded` (`MainTheorem.lean`) — **zero-hypothesis** uniform relative risk across all positive SNRs for the switched detector `bounded := detector (boundedPlan bitFirst)`.
  * `MimoAllSNR.all_snr_risk_unconditional` (`MasterAudit.lean`) — **zero-hypothesis**, pure Mathlib-only restatement of the all-SNR uniform risk conclusion (no project constants in its type; existential in the detector and does not encode runtime).
* **Per-regime unconditional theorems:** `bounded_linear` (with Mathlib-only `linear_risk_statement`), `bounded_middle`, `bounded_growing`, `bounded_high`, `bounded_extreme`, exact Craig genie asymptotics (`Q_craig`, `g_asymptotic`), `growing_optima`, and `training_excess`.
* **Arithmetic work reservations (`execute_spec`, `dense_work_bounds`, `all_snr_subcubic_reservation`):**
  * The `noncomputable` real-arithmetic specification `execute` returns the detector's output together with a reserved-work budget.
  * `dense_work_bounds` proves $O(N^{7/2}\log^2 N)$ worst-case and $O(N^2\log N)$ expected work reservations with schoolbook products unconditionally.
  * `all_snr_subcubic_reservation` takes **no statistical hypotheses** — only $0 < \varepsilon < 1/4$ and the stated external matrix-multiplication exponent assumption `Complexity.ProductBound Complexity.productSize (9/4 + ε/2)` — proving measurability, uniform relative risk, and worst-case reserved work $O(N^{11/4+\varepsilon}) = o(N^3)$. The work is a budget formula over the executed branches, not an operational cost semantics of Lean code.
