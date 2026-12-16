import MimoAllSNR.BitFirst.Trajectory
import MimoAllSNR.BitFirst.Coupling
import MimoAllSNR.BitFirst.Bayes

/-! State evolution for the actual training rule, including the held-out
rows, empirical variances and an SNR converging to a positive constant. -/

noncomputable section

open Filter Finset MeasureTheory Real
open scoped Topology

namespace MimoAllSNR.AllSNR.AMP

open BitFirst BitFirst.Stability

variable {c : ℝ} {m n L t : ℕ}

namespace Innovation

theorem cut_design_law (h : m ≤ n) (p : ℕ) :
    MeasurePreserving (cut h) (gaussian n p) (gaussian m p) := by
  have hcut : MeasurePreserving (fun H : Design p n => fun i => cut h (H i))
      (gaussian p n) (gaussian p m) :=
    measurePreserving_pi _ _ (f := fun _ => cut h) fun _ => cut_law h
  exact (tr_law _ _).comp (hcut.comp (tr_law _ _))

def pack (s : Sample n) : Design n (n + 1) := fun i => Fin.cons (s.2 i) (s.1 i)

theorem pack_law (n : ℕ) : MeasurePreserving pack (law n) (gaussian n (n + 1)) := by
  have hm : Measurable (pack (n := n)) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    cases j using Fin.cases <;> simp only [pack, Fin.cons_zero, Fin.cons_succ] <;> fun_prop
  have he : pack ∘ (Validation.unpack (n := n)) = id := by
    funext H i j
    cases j using Fin.cases <;> rfl
  have hu : MeasurePreserving Validation.unpack (gaussian n (n + 1)) (law n) :=
    Validation.unpack_law n
  exact ⟨hm, by rw [← hu.map_eq, Measure.map_map hm hu.measurable, he, Measure.map_id]⟩

def matrix (d : Draw) := cut (trainingRows_le d.1) (pack d.2)

theorem matrix_law (n : ℕ) : MeasurePreserving (fun s => matrix ⟨n, s⟩)
    (law n) (gaussian (trainingRows n) (n + 1)) :=
  (cut_design_law (trainingRows_le n) (n + 1)).comp (pack_law n)

theorem matrix_action (d : Draw) (c : ℝ) (x : Vec d.1) :
    applyA (unitDesign (matrix d)) (augment (trainingRows d.1) c x) =
      response d c - applyA (design d) x := by
  funext i
  have hm : 0 < trainingRows d.1 := Fin.pos i
  simp only [applyA, Fin.sum_univ_succ, matrix, unitDesign, pack, cut, Pi.smul_apply,
    smul_eq_mul, augment, Fin.cons_zero, Fin.cons_succ, response, predict, design, plus,
    signVal, ↓reduceIte, noise, scaledData, Pi.add_apply, Pi.sub_apply, mul_sub,
    sum_sub_distrib, mul_one]
  field_simp
  ring

theorem matrix_decode (d : Draw) (a : ℝ) (p : Pair d) :
    decode (matrix d) a p = denoise (design d) p.1 p.2 a := rfl

theorem path_eq (d : Draw) (c : ℝ) (t : ℕ) : path (matrix d) c t = reference d c t := by
  induction t with
  | zero =>
    rw [path, reference, matrix_action]
    rw [show applyA (design d) 0 = 0 by ext; simp [applyA], sub_zero]
  | succ t ih => simp only [path, reference, ih, matrix_decode, matrix_action]

theorem output_eq (d : Draw) (c : ℝ) (t : ℕ) : output (matrix d) c t = estimate d c t := by
  rw [output, path_eq, matrix_decode, estimate]

def base : Rect L := fun z => cut ((trainingRows_le z.1).trans (Nat.le_succ _)) z.2.2

theorem base_controlled (L : ℕ) : Controlled (likely L) M base := by
  obtain ⟨t, a, _, ht⟩ := Correction.training_geometry
  refine ⟨6, by norm_num, inProbability_iff.mpr fun ε hε => ?_⟩
  have hε' := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).eventually
    (gt_mem_nhds hε)
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (ht.and hε'), eventually_gt_atTop 0,
    ratio_limit.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))] with n h hn hr
  rw [lt_div_iff₀ (by positivity)] at hr
  have hs : n + 1 ≤ 2 * trainingRows n := Nat.succ_le_of_lt
    (by exact_mod_cast (show (n : ℝ) < 2 * trainingRows n by linarith only [hr]))
  let E := {H | ¬TrainingGeometry H (plus (n + 1)) t a}
  refine (measureReal_mono (s₂ := (Set.univ : Set (Tape L (trainingRows n) (n + 1))) ×ˢ E)
    ?_).trans ?_
  · intro z hz
    exact ⟨trivial, fun hg => hz (cut_gain ((trainingRows_le n).trans (Nat.le_succ _))
      (Nat.succ_pos n) hs z.2 hg.gain)⟩
  rw [experiment, measureReal_prod_prod, probReal_univ, one_mul]
  exact (h.1 (plus _)).trans h.2.le

def planted (L : ℕ) (c : ℝ) : Rect L := assemble c L base

theorem planted_law (L : ℕ) (c : ℝ) (n : ℕ) :
    MeasurePreserving (fun w => planted L c ⟨n, w⟩) (experiment L n)
      (gaussian (trainingRows n) (n + 1)) :=
  (sweep_law c (le_refl L) _ _).comp ((MeasurePreserving.id _).prod
    (cut_design_law ((trainingRows_le n).trans (Nat.le_succ _)) _))

theorem planted_constraints (hc : 0 < c) (L : ℕ) : Planted c L (planted L c) :=
  (conditioning hc le_rfl (base_controlled L)).1

theorem test_limit (hc : 0 < c) (t : ℕ) {f : ℝ → ℝ} {K : ℝ} (hk : 0 ≤ K)
    (hf : Measurable f) (hb : ∀ x, |x| ≤ 1 → |f x| ≤ 4)
    (hl : ∀ {x y : ℝ}, |x| ≤ 1 → |y| ≤ 1 → |f x - f y| ≤ K * |x - y|) :
    TestLimit c t f := by
  let L := t + 1
  let b := ∫ w, f (tanh ((Scalar.variance c t)⁻¹ + √((Scalar.variance c t)⁻¹) * w))
    ∂ProbabilityTheory.gaussianReal 0 1
  have hp := planted_constraints hc L
  have ht : t < L := Nat.lt_succ_self t
  have h := (aligned hc hp ht).test hc hp ht hk hf hb hl
  unfold TestLimit
  simp_rw [← output_eq]
  refine Metric.tendsto_nhds.mpr fun ε hε => typical_iff.mpr fun δ hδ => ?_
  filter_upwards [inProbability_iff.mp (Metric.tendsto_nhds.mp h ε hε) δ hδ] with n hn
  let F := fun H : Design (trainingRows n) (n + 1) => avg f (output H c t)
  let E := {H | ¬dist (F H) b < ε}
  have hm : Measurable F :=
    (show Measurable (avg (n := n) f) by unfold avg; fun_prop).comp (measurable_output _ _ _ _)
  have he : MeasurableSet E := (measurableSet_lt (hm.dist measurable_const) measurable_const).compl
  change (law n).real ((fun s => matrix ⟨n, s⟩) ⁻¹' E) ≤ δ
  rw [(matrix_law n).measureReal_preimage he.nullMeasurableSet,
    ← (planted_law L c n).measureReal_preimage he.nullMeasurableSet]
  exact hn

end Innovation

theorem two_tests (hc : 0 < c) (t : ℕ) : TwoTests c t := by
  refine ⟨Innovation.test_limit hc t (by norm_num) (by unfold uncertainty; fun_prop)
    Innovation.uncertainty_bound uncertainty_lip,
    Innovation.test_limit hc t (by norm_num) (by unfold loss; fun_prop) ?_ loss_lip⟩
  intro x hx
  rw [abs_of_nonneg (show 0 ≤ loss x from sq_nonneg _)]
  exact loss_bound hx

theorem training_state_evolution :
    Scalar.StateEvolution (fun n ρ t => Training.soft (trainingRows_le n) ρ t) :=
  state_evolution fun _ hc => two_tests hc

theorem fixed_of_bayes (hb : Scalar.BayesLower) : FixedAMP :=
  FixedAMP.of_scalar training_state_evolution hb

theorem fixed_of_increments (h : Information.IncrementLower) : FixedAMP :=
  fixed_of_bayes (Information.bayes_lower h)

end MimoAllSNR.AllSNR.AMP
