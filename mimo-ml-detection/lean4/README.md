# MimoAllSNR — Lean 4 formalization

Lean 4 (`leanprover/lean4:v4.35.0-rc3`) + Mathlib formalization accompanying the Gaussian MIMO all-SNR
detection manuscripts: model and risks, genie bound, bit-first detection, line-sweep
exactness, scaled feasibility and rank-one Newton reduction, shrinking relaxation, spectral
lists, linear lift, Gaussian tail bounds, work accounting and the all-SNR assembly.

Build:

    lake exe cache get   # optional: download Mathlib build cache
    lake build

`lake build` also elaborates `MimoAllSNR.MasterAudit`, which fails the build unless every
project declaration depends only on the standard axioms `propext`, `Classical.choice`,
`Quot.sound` (no `sorry`, `admit`, `native_decide`, custom `axiom`, `opaque`,
`implemented_by` or `extern`) and every source file is imported by the root.

Main results (namespace `MimoAllSNR.AllSNR`, module `MimoAllSNR.MainTheorem`; the detector
family is `bounded = detector (boundedPlan bitFirst)`):

* `concrete_implementation : Implementation (boundedPlan bitFirst)` — unconditional; the
  concrete detector is measurable and its pinned candidate list is the explicit
  `Tail.pinnedList` of polynomial size (`pins_card`).
* `bounded_linear (hc : 0 < c)` — **unconditional** linear-SNR result: eventually in `n`, at
  `ρ = c n` the BER and BLER of `bounded` are within the factor `1 + exp(-n·min(c,1/2)/40)/2`
  of bit-MAP and joint ML, and it disagrees with joint ML on an event of comparably small
  probability. `MimoAllSNR.linear_risk_statement` (module `MimoAllSNR.MasterAudit`) restates
  it using Mathlib definitions only (the audit rejects project constants in that statement).
* `bounded_middle (hε : 0 < ε)` and `bounded_growing (hε : 0 < ε)` — **unconditional**:
  relative BER and BLER excess at most `ε` for all `ρ` with `ρ/n < tailStart n` and
  `⌈log₂ n⌉/8 < ρ` (middle), respectively `b ≤ ρ` for a constant `b = b(ε) > 0` (growing).
  `bounded_extreme` (all `ρ` with `n⁶ < log₂ ρ`), `bounded_high` (all `ρ ≥ n^(70000 n²)`),
  `jointML_high_rate` and `training_excess` are also unconditional.
* Module `MimoAllSNR.BitFirst.Limits` (namespace `MimoAllSNR.BitFirst`), **unconditional**:
  `growing_optima` (`g ≤ B_bit ≤ B_ML ≤ (1+ε) g` for all `ρ ≥ c(ε)`), `optima_div_genie`
  (`B_ML ∼ B_bit ∼ g` along every diverging SNR sequence), `bounded_div_genie`, `log_snr`.
  `MimoAllSNR.Tail.pinned_high_statement` (module `MimoAllSNR.LinearLift`) states the
  high-SNR pinned-list bound with Mathlib definitions only.
* `ChannelEstimates.block_uniform` — block-error relative excess at most `ε` uniformly in
  `ρ > 0`, *conditional only on* `ChannelEstimates`.
* `bounded_all_snr (hb : BitEstimates) (hc : ChannelEstimates) :
  UniformRelativeRisk (detector (boundedPlan bitFirst))` — uniform relative excess bit and
  block risk at every SNR. The bundles reduce to single named statistical inputs:
  `FixedAMP.bits : FixedAMP → BitEstimates` (fixed-depth AMP mean-square error; the
  training-row margins are proved) and `ShiftedEstimate.channel : ShiftedEstimate →
  ChannelEstimates` (the signed part is proved). `all_snr_of_regular (ha : FixedAMP)
  (hr : RegularRadiusEstimate)` uses the narrower channel input, via
  `RegularRadiusEstimate.fixed` and `FixedRadiusEstimate.shifted`.
  `MimoAllSNR.all_snr_risk_statement (ha : FixedAMP) (hs : ShiftedEstimate)` (module
  `MimoAllSNR.MasterAudit`) restates the conclusion with Mathlib definitions only. These inputs
  are hypotheses of the theorems, not axioms, and are not proved in this development.
  `FixedAMP.of_scalar` derives `FixedAMP` from two narrower named inputs,
  `BitFirst.Scalar.StateEvolution` (fixed-depth AMP state evolution on the training rows) and
  `BitFirst.Scalar.BayesLower` (one-sided Bayes MSE bound at a fixed SNR).
* `execute_spec`, `all_snr_and_work`, `circuit_reservation`,
  `all_snr_subcubic_reservation` — the same `noncomputable` real-arithmetic specification `execute` returns the detector's
  output together with a reserved-work budget. `all_snr_subcubic_reservation (ha : FixedAMP)
  (hr : RegularRadiusEstimate) (hε : 0 < ε) (h₁ : ε < 1/4)
  (hm : Complexity.ProductBound Complexity.productSize (9/4 + ε/2))` gives measurability,
  uniform relative risk, the worst-case budget `O(n^(11/4+ε))`, and a budget eventually below
  `c·n³` for every `c > 0`. `Complexity.productSize n` is the least size of a certified
  `n × n` product circuit; its exponent bound `hm` is an assumption, not proved here.
  `work_bounds` gives `O(n^(w+1/2+ε))` for a general product exponent `w ≥ 2`;
  `dense_work_bounds` gives `O(n^(7/2) log² n)` worst case and `O(n² log n)` mean with
  schoolbook products, unconditionally. The work is a budget formula over the executed
  branches, not an operational cost semantics of Lean code.

Modules:
* `MimoAllSNR`
* `MimoAllSNR.AuditLemmas`
* `MimoAllSNR.Basic`
* `MimoAllSNR.BitFirst`
* `MimoAllSNR.BitFirst.Limits`
* `MimoAllSNR.BitFirst.Scalar`
* `MimoAllSNR.Complexity`
* `MimoAllSNR.Complexity.Detector`
* `MimoAllSNR.GaussianTails`
* `MimoAllSNR.GaussianTails.Box`
* `MimoAllSNR.GaussianTails.Entropy`
* `MimoAllSNR.GaussianTails.Penalty`
* `MimoAllSNR.GaussianTails.Regular`
* `MimoAllSNR.GenieBound`
* `MimoAllSNR.LineSweep`
* `MimoAllSNR.LinearLift`
* `MimoAllSNR.MainTheorem`
* `MimoAllSNR.MasterAudit`
* `MimoAllSNR.Model`
* `MimoAllSNR.ScaledNewton`
* `MimoAllSNR.ShrinkingRelaxation`
* `MimoAllSNR.ShrinkingRelaxation.Embedding`
* `MimoAllSNR.SpectralList`
