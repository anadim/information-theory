import MimoAllSNR.BitFirst.Entropy
import MimoAllSNR.BitFirst

/-! A one-sided finite-dimensional I-MMSE inequality. Splitting an
observation at SNR `d` into two independent observations at `c` and
`d-c` gives an exact secant bound without differentiating a limit. -/

noncomputable section

open Finset MeasureTheory Real

namespace MimoAllSNR.BitFirst.Information

variable {m n : ℕ} {c d : ℝ}

private def splitMap (a b : ℝ) : (Vec m × Vec m) →ₗ[ℝ] Vec m × Vec m where
  toFun p := (a • p.1 + b • p.2, b • p.1 - a • p.2)
  map_add' := by intros; ext <;> simp <;> ring
  map_smul' := by intros; ext <;> simp <;> ring

private theorem split_volume {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    MeasurePreserving (splitMap (m := m) a b) := by
  let F := splitMap (m := m) a b
  have hi : F.comp F = LinearMap.id := by
    apply LinearMap.ext
    intro z
    apply Prod.ext <;> funext i
    · change a * (a * z.1 i + b * z.2 i) + b * (b * z.1 i - a * z.2 i) = z.1 i
      linear_combination z.1 i * h
    change b * (a * z.1 i + b * z.2 i) - a * (b * z.1 i - a * z.2 i) = z.2 i
    linear_combination z.2 i * h
  have hd : |LinearMap.det F| = 1 := by
    apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs, sq, ← LinearMap.det_comp, hi]
    simp
  have hn : LinearMap.det F ≠ 0 := abs_pos.mp (by rw [hd]; exact one_pos)
  have : (volume : Measure (Vec m × Vec m)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Vec m)) (volume : Measure (Vec m))
  refine ⟨F.continuous_of_finiteDimensional.measurable, ?_⟩
  change Measure.map F volume = volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn, abs_inv, hd]
  simp

private theorem split_density {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1)
    (x y z : Vec m) :
    density (a • x) y * density (b • x) z =
      density x (splitMap a b (y, z)).1 * density 0 (splitMap a b (y, z)).2 := by
  have he : sqNorm (y - a • x) + sqNorm (z - b • x) =
      sqNorm ((splitMap a b (y, z)).1 - x) + sqNorm ((splitMap a b (y, z)).2 - 0) := by
    rw [sqNorm, sqNorm, sqNorm, sqNorm, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change (y i - a * x i) ^ 2 + (z i - b * x i) ^ 2 =
      (a * y i + b * z i - x i) ^ 2 + (b * y i - a * z i - 0) ^ 2
    linear_combination ((x i) ^ 2 - (y i) ^ 2 - (z i) ^ 2) * h
  apply Real.log_injOn_pos (mul_pos (density_pos _ _) (density_pos _ _))
    (mul_pos (density_pos _ _) (density_pos _ _))
  rw [Real.log_mul (density_pos _ _).ne' (density_pos _ _).ne',
    Real.log_mul (density_pos _ _).ne' (density_pos _ _).ne']
  simp only [log_density]
  linarith only [he]

variable {ι : Type} [Fintype ι] [Nonempty ι]

private def joined (A B : ι → Vec m) (p : Vec m × Vec m) :=
  uncertainty fun i => weights A p.1 i * weights B p.2 i

private theorem integrable_joined (A B : ι → Vec m) : Integrable (joined A B) := by
  have hi (i) := (integrable_density (A i)).mul_prod (integrable_density (B i))
  refine ((integrable_finsetSum _ fun i _ => hi i).mul_const
    (log (Fintype.card ι))).mono_nonneg ?_
    (ae_of_all _ fun _ => uncertainty_nonneg fun _ => mul_pos (density_pos _ _) (density_pos _ _))
    (ae_of_all _ fun _ => uncertainty_le fun _ => mul_pos (density_pos _ _) (density_pos _ _))
  apply Measurable.aestronglyMeasurable
  unfold joined uncertainty weights density
  fun_prop

theorem split_entropy (A : ι → Vec m) (hc : 0 ≤ c) (hd : c < d) :
    (∫ p, joined (fun i => √c • A i) (fun i => √(d - c) • A i) p) =
      entropy (fun i => √d • A i) := by
  have hd₀ := hc.trans_lt hd
  have he := sub_pos.mpr hd
  let a := √c / √d
  let b := √(d - c) / √d
  have hab : a ^ 2 + b ^ 2 = 1 := by
    rw [show a = _ from rfl, show b = _ from rfl, div_pow, div_pow, Real.sq_sqrt hc,
      Real.sq_sqrt he.le, Real.sq_sqrt hd₀.le, ← add_div, add_sub_cancel, div_self hd₀.ne']
  let F := fun p : Vec m × Vec m =>
    uncertainty (weights (fun i => √d • A i) p.1) * density 0 p.2
  have hi : Integrable F := (integrable_uncertainty _).mul_prod (integrable_density _)
  have hf : joined (fun i => √c • A i) (fun i => √(d - c) • A i) = F ∘ splitMap a b := by
    funext p
    unfold joined F
    rw [Function.comp_apply, ← uncertainty_scale
      (p := weights (fun i => √d • A i) ((splitMap a b) p).1)
      (fun _ => density_pos _ _) (density_pos _ _)]
    apply congrArg uncertainty
    funext i
    have h := split_density hab (√d • A i) p.1 p.2
    rw [smul_smul, smul_smul, show a * √d = √c from div_mul_cancel₀ _ (by positivity),
      show b * √d = √(d - c) from div_mul_cancel₀ _ (by positivity)] at h
    exact h
  have hv := split_volume (m := m) hab
  rw [hf, Function.comp_def, ← integral_map (f := F) hv.measurable.aemeasurable
    (by rw [hv.map_eq]; exact hi.aestronglyMeasurable), hv.map_eq]
  change (∫ p, F p ∂(volume.prod volume)) = _
  unfold F
  rw [integral_prod_mul (fun y => uncertainty (weights (fun i => √d • A i) y)) (density 0),
    density_integral, mul_one]
  rfl

theorem entropy_secant (A : ι → Vec m) (hc : 0 ≤ c) (hd : c < d)
    {T : Vec m → Vec m} (hm : Measurable T)
    (hi : ∀ i, Integrable (fun w => sqNorm (A i - T (√c • A i + w))) (normalVec m)) :
    entropy (fun i => √c • A i) - entropy (fun i => √d • A i) ≤
      (d - c) / 2 * ∑ i, ∫ w, sqNorm (A i - T (√c • A i + w)) ∂normalVec m := by
  let U := fun i => √c • A i
  let V := fun i => √(d - c) • A i
  obtain ⟨ht, he⟩ := weighted_sum U (f := fun i y => sqNorm (A i - T y))
    (fun _ => by unfold sqNorm; fun_prop) hi
  have hj : Integrable (joined U V) (volume.prod volume) := integrable_joined _ _
  rw [← split_entropy A hc hd, sub_le_iff_le_add, add_comm, ← he]
  change entropy U ≤ (∫ p, joined U V p ∂(volume.prod volume)) + _
  rw [integral_prod _ hj, ← integral_const_mul, ← integral_add hj.integral_prod_left
    (ht.const_mul _)]
  refine integral_mono (integrable_uncertainty U) (hj.integral_prod_left.add (ht.const_mul _))
    fun y => (observation_drop (p := weights U y) (fun _ => density_pos _ _) V
      (√(d - c) • T y)).trans_eq ?_
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [show V i = _ from rfl, ← smul_sub, sqNorm_smul, Real.sq_sqrt (sub_nonneg.mpr hd.le)]
  ring

private theorem code_mass (s : Vec n) {L : ℝ} (hL : 0 ≤ L) :
    ∑ x : Word n, exp (-L * sqNorm (s - symbols x)) ≤ (1 + exp (-L)) ^ n := by
  let f := fun i b => exp (-L * (s i - signVal b) ^ 2)
  have hi (i) : ∑ b, f i b ≤ 1 + exp (-L) := by
    have hl (x : ℝ) (h : 1 ≤ x ^ 2) : exp (-L * x ^ 2) ≤ exp (-L) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have ht (x : ℝ) : exp (-L * x ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
    simp only [Fintype.sum_bool, f, signVal, ↓reduceIte, Bool.false_eq_true]
    rcases le_total 0 (s i) with hs | hs
    · exact add_le_add (ht _) (hl _ (by nlinarith [sq_nonneg (s i)]))
    rw [add_comm]
    exact add_le_add (ht _) (hl _ (by nlinarith [sq_nonneg (s i)]))
  have h := prod_le_prod₀ (s := univ) (f := fun i => ∑ b, f i b) (fun _ _ =>
    sum_nonneg (fun b _ => (exp_pos _).le)) (fun i _ => hi i)
  rw [Fintype.prod_sum] at h
  simpa only [sqNorm, Pi.sub_apply, symbols, mul_sum, exp_sum, f, prod_const, card_univ,
    Fintype.card_fin] using h

theorem uncertainty_code {p : Word n → ℝ} (hp : ∀ x, 0 < p x) (s : Vec n)
    {L : ℝ} (hL : 0 ≤ L) :
    uncertainty p ≤ ∑ x, p x * ((n : ℝ) * exp (-L) + L * sqNorm (s - symbols x)) := by
  have hD : 0 < 1 + exp (-L) := by positivity
  let q := fun x => exp (-L * sqNorm (s - symbols x)) / (1 + exp (-L)) ^ n
  have hs : ∑ x, q x ≤ 1 := by
    rw [show q = _ from rfl, ← sum_div, div_le_one (by positivity)]
    exact code_mass s hL
  refine (uncertainty_upper hp (q := q) (fun _ => by unfold q; positivity) hs).trans
    (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hp x).le)
  rw [show q x = _ from rfl, log_div (exp_pos _).ne' (by positivity), log_exp, log_pow]
  linarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hD) (Nat.cast_nonneg n)]

end MimoAllSNR.BitFirst.Information
