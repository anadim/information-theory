import MimoAllSNR.MainTheorem
import MimoAllSNR.BitFirst.Limits
import MimoAllSNR.BitFirst.Initialization
import MimoAllSNR.BitFirst.Bayes
import MimoAllSNR.BitFirst.AreaComparison
import MimoAllSNR.Complexity.Detector
import MimoAllSNR.GaussianTails.Entropy
import MimoAllSNR.GaussianTails.Derivative
import MimoAllSNR.GaussianTails.Shifted
import MimoAllSNR.GaussianTails.MatrixNets
import MimoAllSNR.LinearLift
import MimoAllSNR.ShrinkingRelaxation.Embedding
import MimoAllSNR.AuditLemmas

/-! Check declarations by *defining module*, not by declaration namespace.
This includes private helpers, generated declarations, and root-namespace
extensions. A new source file must be imported before the audit can pass. -/

open MeasureTheory ProbabilityTheory MimoAllSNR.GaussianTails in
/-- Singular penalties for the normalized rectangular channel, indexed
from one. The first two deficits give `17/5` for (4) and `5` for (11). -/
theorem MimoAllSNR.singular_penalty_statement :
    ∃ γ : ℝ, 0 < γ ∧ ∀ n p : ℕ, p + 3 = n → 2 ≤ p → ∀ a : ℝ, 0 < a →
      ∀ β : ℕ → ℝ, (∀ i, 1 ≤ i → i ≤ p → 0 ≤ β i ∧ β i + 1 ≤ 2 * (i : ℝ) + 2) →
        let μ := Measure.pi fun _ : Fin n => stdGaussian (EuclideanSpace ℝ (Fin p))
        let σ := fun (H : Fin n → EuclideanSpace ℝ (Fin p)) (i : ℕ) =>
          (Matrix.of fun r j => H r j / Real.sqrt n).toEuclideanLin.singularValues (p - i)
        let f := {H | σ H 2 ≤ a}.indicator (fun H =>
          ∏ i ∈ Finset.range p, (max 1 (γ * (i + 1 : ℝ) / (n * σ H (i + 1)))) ^ β (i + 1))
        Integrable f μ ∧ (∫ H, f H ∂μ) ≤ 2 * (n * a / γ) ^ ((4 - β 1) + (6 - β 2)) := by
  refine ⟨Penalty.gamma, Penalty.gamma_pos, ?_⟩
  intro n p hd hp a ha β hβ μ σ f
  have hn : 0 < n := by omega
  have hb : Penalty.Admissible p (fun i => β (i + 1)) := by
    intro i hi
    obtain ⟨h₀, h₁⟩ := hβ (i + 1) (by omega) hi
    refine ⟨h₀, ?_⟩
    simp only [Penalty.degree, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at h₁ ⊢
    linarith
  have hg (H : Fin n → EuclideanSpace ℝ (Fin p)) (i : ℕ) :
      Penalty.gain H i = n * σ H (i + 1) := by
    rw [Regular.gain_eq hn, show p - 1 - i = p - (i + 1) by omega]
    rfl
  have hf : f = Penalty.gated (n := n) (p := p) (fun i => β (i + 1)) (n * a) := by
    unfold f Penalty.gated Penalty.weight Penalty.factor
    simp only [hg, mul_le_mul_iff_right₀ (by positivity : 0 < (n : ℝ))]
  rw [hf]
  exact Penalty.moment hd hp hb (by positivity)

open Filter MeasureTheory ProbabilityTheory MimoAllSNR MimoAllSNR.AllSNR in
/-- Independent statement of the linear-SNR result. The three measurable
rules are fixed before `c`; both comparators are tested against every
measurable decision, and the block comparator minimizes squared residual. -/
theorem MimoAllSNR.linear_risk_statement :
    ∃ D L T : ∀ n : ℕ, ℝ → (Fin n → Fin n → ℝ) × (Fin n → ℝ) → Fin n → Bool,
      (∀ n ρ, 0 < ρ → Measurable (D n ρ) ∧ Measurable (L n ρ) ∧ Measurable (T n ρ)) ∧
      ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop,
        let ρ := c * n
        let ε := Real.exp (-(n : ℝ) * min c (1 / 2) / 40) / 2
        let μ : Measure (Fin n → ℝ) := Measure.pi fun _ => gaussianReal 0 1
        let ν : Measure (Fin n → Fin n → ℝ) := Measure.pi fun _ => μ
        let s := fun (H : Fin n → Fin n → ℝ) (x : Fin n → Bool) (r : Fin n) =>
          Real.sqrt (ρ / n) * ∑ i, H r i * (if x i then 1 else -1)
        let obs := ((PMF.uniformOfFintype (Fin n → Bool)).toMeasure.prod (ν.prod μ)).map
          fun u => (u.2.1, s u.2.1 u.1 + u.2.2)
        let loss := fun f : (Fin n → Bool) → (Fin n → Fin n → ℝ) × (Fin n → ℝ) → ℝ =>
          (Fintype.card (Fin n → Bool) : ℝ)⁻¹ *
            ∫ H, (∑ x, ∫ w, f x (H, s H x + w) ∂μ) ∂ν
        let bit := fun E : (Fin n → Fin n → ℝ) × (Fin n → ℝ) → Fin n → Bool =>
          (n : ℝ)⁻¹ * ∑ i, loss fun x z => if E z i = x i then 0 else 1
        let block := fun E : (Fin n → Fin n → ℝ) × (Fin n → ℝ) → Fin n → Bool =>
          loss fun x z => if E z = x then 0 else 1
        (∀ (z : (Fin n → Fin n → ℝ) × (Fin n → ℝ)) (x : Fin n → Bool),
           ∑ i, (z.2 i - s z.1 (L n ρ z) i) ^ 2 ≤ ∑ i, (z.2 i - s z.1 x i) ^ 2) ∧
        (∀ E : (Fin n → Fin n → ℝ) × (Fin n → ℝ) → Fin n → Bool,
          Measurable E → bit (T n ρ) ≤ bit E ∧ block (L n ρ) ≤ block E) ∧
        obs.real {z | D n ρ z ≠ L n ρ z} / bit (T n ρ) ≤ ε ∧
        (0 < bit (T n ρ) ∧ 0 ≤ bit (D n ρ) / bit (T n ρ) - 1 ∧
          bit (D n ρ) / bit (T n ρ) - 1 ≤ ε) ∧
        (0 < block (L n ρ) ∧ 0 ≤ block (D n ρ) / block (L n ρ) - 1 ∧
          block (D n ρ) / block (L n ρ) - 1 ≤ ε) := by
  refine ⟨bounded, jointML, bitMAP, fun n ρ hρ =>
    ⟨concrete_implementation.measurable n ρ hρ, measurable_jointML n ρ, measurable_bitMAP n ρ⟩, ?_⟩
  intro c hc
  filter_upwards [bounded_linear hc] with n h
  exact ⟨fun z => jointML_spec (c * n) z, fun E hE => ⟨B_bit_le _ hE, P_ML_le _ hE⟩, h⟩

open Filter MeasureTheory ProbabilityTheory MimoAllSNR MimoAllSNR.AllSNR in
/-- The statistical inputs are explicit. The conclusion uses only Mathlib:
one measurable decision family and one onset for both ratios and all SNRs.
The comparators attain their optima over all measurable competitors. -/
theorem MimoAllSNR.all_snr_risk_statement (ha : FixedAMP) (hs : ShiftedEstimate) :
    ∃ D L T : ∀ n : ℕ, ℝ → (Fin n → Fin n → ℝ) × (Fin n → ℝ) → Fin n → Bool,
      (∀ n ρ, 0 < ρ → Measurable (D n ρ) ∧ Measurable (L n ρ) ∧ Measurable (T n ρ)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, 0 < ρ →
        let μ : Measure (Fin n → ℝ) := Measure.pi fun _ => gaussianReal 0 1
        let ν : Measure (Fin n → Fin n → ℝ) := Measure.pi fun _ => μ
        let s := fun (H : Fin n → Fin n → ℝ) (x : Fin n → Bool) (r : Fin n) =>
          Real.sqrt (ρ / n) * ∑ i, H r i * (if x i then 1 else -1)
        let loss := fun f : (Fin n → Bool) → (Fin n → Fin n → ℝ) × (Fin n → ℝ) → ℝ =>
          (Fintype.card (Fin n → Bool) : ℝ)⁻¹ *
            ∫ H, (∑ x, ∫ w, f x (H, s H x + w) ∂μ) ∂ν
        let bit := fun E : (Fin n → Fin n → ℝ) × (Fin n → ℝ) → Fin n → Bool =>
          (n : ℝ)⁻¹ * ∑ i, loss fun x z => if E z i = x i then 0 else 1
        let block := fun E : (Fin n → Fin n → ℝ) × (Fin n → ℝ) → Fin n → Bool =>
          loss fun x z => if E z = x then 0 else 1
        (∀ (z : (Fin n → Fin n → ℝ) × (Fin n → ℝ)) (x : Fin n → Bool),
           ∑ i, (z.2 i - s z.1 (L n ρ z) i) ^ 2 ≤ ∑ i, (z.2 i - s z.1 x i) ^ 2) ∧
        (∀ E : (Fin n → Fin n → ℝ) × (Fin n → ℝ) → Fin n → Bool,
          Measurable E → bit (T n ρ) ≤ bit E ∧ block (L n ρ) ≤ block E) ∧
        (0 < bit (T n ρ) ∧ 0 ≤ bit (D n ρ) / bit (T n ρ) - 1 ∧
          bit (D n ρ) / bit (T n ρ) - 1 ≤ ε) ∧
        (0 < block (L n ρ) ∧ 0 ≤ block (D n ρ) / block (L n ρ) - 1 ∧
          block (D n ρ) / block (L n ρ) - 1 ≤ ε) := by
  refine ⟨bounded, jointML, bitMAP, fun n ρ hρ =>
    ⟨concrete_implementation.measurable n ρ hρ, measurable_jointML n ρ, measurable_bitMAP n ρ⟩, ?_⟩
  intro ε hε
  filter_upwards [bounded_all_snr ha.bits hs.channel ε hε] with n h
  intro ρ hρ
  exact ⟨fun z => jointML_spec ρ z, fun E hE => ⟨B_bit_le _ hE, P_ML_le _ hE⟩, h ρ hρ⟩

open MimoAllSNR MimoAllSNR.AllSNR in
/-- Exactly the Mathlib-only conclusion above, with both hypotheses discharged. -/
theorem MimoAllSNR.all_snr_risk_unconditional :
    type_of% (all_snr_risk_statement fixedAMP shiftedEstimate) :=
  all_snr_risk_statement fixedAMP shiftedEstimate

open Lean

#print axioms MimoAllSNR.singular_penalty_statement
#print axioms MimoAllSNR.GaussianTails.Penalty.integrate_rotations
#print axioms MimoAllSNR.GaussianTails.Entropy.vector_net
#print axioms MimoAllSNR.GaussianTails.RowCover.matrixNets
#print axioms MimoAllSNR.GaussianTails.RowCover.Quad.Scales.envelope
#print axioms MimoAllSNR.GaussianTails.RowCover.Quad.Cap.tilt
#print axioms MimoAllSNR.GaussianTails.RowCover.Quad.Scales.away
#print axioms MimoAllSNR.GaussianTails.RowCover.Quad.Scales.flat
#print axioms MimoAllSNR.GaussianTails.RowCover.Quad.Scales.zero_center
#print axioms MimoAllSNR.GaussianTails.RowCover.quadraticIntervals
#print axioms MimoAllSNR.GaussianTails.RowCover.regular_of_intervals
#print axioms MimoAllSNR.AllSNR.all_snr_of_intervals
#print axioms MimoAllSNR.AllSNR.all_snr_of_fibers
#print axioms MimoAllSNR.AllSNR.AMP.training_state_evolution
#print axioms MimoAllSNR.BitFirst.Area.bayes_lower
#print axioms MimoAllSNR.AllSNR.fixedAMP
#print axioms MimoAllSNR.AllSNR.bitEstimates
#print axioms MimoAllSNR.AllSNR.fiberEstimate
#print axioms MimoAllSNR.AllSNR.regularRadiusEstimate
#print axioms MimoAllSNR.AllSNR.shiftedEstimate
#print axioms MimoAllSNR.AllSNR.channelEstimates
#print axioms MimoAllSNR.AllSNR.all_snr
#print axioms MimoAllSNR.all_snr_risk_statement
#print axioms MimoAllSNR.all_snr_risk_unconditional
#print axioms MimoAllSNR.AllSNR.all_snr_of_radius
#print axioms MimoAllSNR.Spectral.approximate_of_qr
#print axioms MimoAllSNR.AllSNR.approximate_band_rate
#print axioms MimoAllSNR.AllSNR.training_excess
#print axioms MimoAllSNR.AllSNR.bounded_growing
#print axioms MimoAllSNR.AllSNR.bounded_linear
#print axioms MimoAllSNR.AllSNR.bounded_high
#print axioms MimoAllSNR.AllSNR.bounded_extreme
#print axioms MimoAllSNR.AllSNR.all_snr_and_work
#print axioms MimoAllSNR.AllSNR.circuit_reservation
#print axioms MimoAllSNR.AllSNR.all_snr_subcubic_reservation

run_cmd do
  let env := (← getEnv).setExporting false
  let root := `MimoAllSNR
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut groups : Array (Name × Array Name) := #[]
  let penalty ← getConstInfo ``MimoAllSNR.singular_penalty_statement
  let linear ← getConstInfo ``MimoAllSNR.linear_risk_statement
  let uniform ← getConstInfo ``MimoAllSNR.all_snr_risk_statement
  let .forallE _ (.const bit []) (.forallE _ (.const channel []) goal _) _ := uniform.type
    | throwError "Expected two named all-SNR hypotheses"
  unless bit == ``MimoAllSNR.AllSNR.FixedAMP && channel == ``MimoAllSNR.AllSNR.ShiftedEstimate do
    throwError "Unexpected all-SNR hypotheses: {bit}, {channel}"
  let unconditional ← getConstInfo ``MimoAllSNR.all_snr_risk_unconditional
  unless unconditional.type == goal do
    throwError "Unconditional all-SNR theorem does not match the original conclusion"
  for (stmt, type) in [(penalty.name, penalty.type), (linear.name, linear.type),
      (uniform.name, goal), (unconditional.name, unconditional.type)] do
    for dep in type.getUsedConstants do
      let some idx := env.getModuleIdxFor? dep | throwError "{stmt}: local dependency {dep}"
      if root.isPrefixOf env.allImportedModuleNames[idx.toNat]! then
        throwError "{stmt}: project constant in pure conclusion: {dep}"
  unless env.allImportedModuleNames.size == env.header.moduleData.size do
    throwError "Inconsistent imported module index"
  for (mod, data) in env.allImportedModuleNames.zip env.header.moduleData do
    if root.isPrefixOf mod then
      groups := groups.push (mod, data.constNames)
  let localNames := env.constants.foldStage2 (fun acc name _ => acc.push name) #[]
  groups := groups.push (env.mainModule, localNames)
  -- `run_cmd` refers to its keyword. Reparse from there as exactly one
  -- command, since later declarations would be invisible to getEnv.
  let source := (← getFileMap).source
  let some start := (← getRef).getPos? | throwError "Missing audit source position"
  if let .error e := Parser.runParserCategory env `command
      (String.Pos.Raw.extract source start source.rawEndPos) then
    throwError "MasterAudit must be the final command: {e}"
  -- The import-only umbrella cannot itself be imported here.
  unless (← IO.FS.readFile "MimoAllSNR.lean").trimAscii == "import MimoAllSNR.MasterAudit" do
    throwError "Keep the umbrella import-only; put new declarations in audited modules"
  groups := groups.push (root, #[])
  for src in ← System.FilePath.walkDir "MimoAllSNR" do
    if src.extension == some "lean" then
      let mod ← moduleNameOfFileName src none
      unless groups.any (·.1 == mod) do
        throwError "Unaudited local source module: {mod}"
  let mut total := 0
  let mut used : Array Name := #[]
  for (mod, names) in groups do
    for name in names do
      let some ci := env.find? name | throwError "Missing declaration {name} from {mod}"
      if ci matches .axiomInfo _ | .opaqueInfo _ then
        throwError "{mod}: unsupported declaration {name}"
      if (Compiler.getImplementedBy? env name).isSome || isExtern env name then
        throwError "{mod}: external implementation of {name}"
      if ci.isUnsafe || ci.isPartial then
        -- Lean emits a compiler-only companion for safe well-founded recursion.
        let .str base "_unsafe_rec" := name | throwError "{mod}: unsafe or partial {name}"
        let some (.defnInfo d) := env.find? base | throwError "{mod}: invalid companion {name}"
        unless d.safety == .safe do throwError "{mod}: unsafe base {base}"
      let deps ← Lean.collectAxioms name
      let forbidden := deps.filter fun dep => !allowed.contains dep
      unless forbidden.isEmpty do
        throwError "{mod}: {name} depends on {forbidden}"
      for dep in deps do
        unless used.contains dep do used := used.push dep
    logInfo m!"{mod}: {names.size} declarations"
    total := total + names.size
  if total == 0 then throwError "Empty project audit"
  logInfo m!"MasterAudit PASS: {total} declarations in {groups.size} modules; axioms used: {used}"
