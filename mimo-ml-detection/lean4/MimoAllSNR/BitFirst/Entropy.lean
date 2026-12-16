import MimoAllSNR.BitFirst.GaussianInformation

/-! Conditional entropy with an unnormalized finite prior. The entropy
drop under an additional Gaussian observation is at most its mean KL
divergence to any choice of Gaussian center. -/

noncomputable section

open Finset MeasureTheory Real

namespace MimoAllSNR.BitFirst.Information

variable {ι : Type} [Fintype ι] [Nonempty ι] {m n : ℕ}

def uncertainty (p : ι → ℝ) := ∑ i, p i * (log (∑ j, p j) - log (p i))

omit [Nonempty ι] in
theorem uncertainty_nonneg {p : ι → ℝ} (hp : ∀ i, 0 < p i) :
    0 ≤ uncertainty p :=
  sum_nonneg fun i _ => mul_nonneg (hp i).le (sub_nonneg.mpr
    (Real.log_le_log (hp i) (single_le_sum (fun j _ => (hp j).le) (mem_univ i))))

theorem uncertainty_scale {p : ι → ℝ} (hp : ∀ i, 0 < p i) {r : ℝ} (hr : 0 < r) :
    uncertainty (fun i => p i * r) = uncertainty p * r := by
  have hs := sum_pos (s := univ) (fun i _ => hp i) univ_nonempty
  rw [uncertainty, uncertainty, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_mul, log_mul hs.ne' hr.ne', log_mul (hp i).ne' hr.ne']
  ring

theorem uncertainty_upper {p q : ι → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hs : ∑ i, q i ≤ 1) :
    uncertainty p ≤ ∑ i, p i * (-log (q i)) := by
  let P := ∑ i, p i
  have hP : 0 < P := sum_pos (fun i _ => hp i) univ_nonempty
  have hi (i) : p i * (log P - log (p i)) ≤ p i * (-log (q i)) + (P * q i - p i) := by
    have hd := divergence_nonneg (hp i) (mul_pos hP (hq i))
    rw [divergence, Real.log_mul hP.ne' (hq i).ne'] at hd
    linarith only [hd]
  refine (sum_le_sum (s := univ) (fun i _ => hi i)).trans ?_
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  exact add_le_of_nonpos_right (sub_nonpos.mpr (mul_le_of_le_one_right hP.le hs))

theorem uncertainty_le {p : ι → ℝ} (hp : ∀ i, 0 < p i) :
    uncertainty p ≤ (∑ i, p i) * log (Fintype.card ι) := by
  have h := uncertainty_upper hp (q := fun _ => (Fintype.card ι : ℝ)⁻¹)
    (fun _ => by positivity) (by simp)
  simpa only [log_inv, neg_neg, ← sum_mul] using h

def weights (A : ι → Vec m) (y : Vec m) (i : ι) := density (A i) y

def entropy (A : ι → Vec m) := ∫ y, uncertainty (weights A y)

omit [Nonempty ι] in
theorem measurable_entropy : Measurable (entropy (ι := ι) (m := m)) := by
  have h : Measurable (fun z : (ι → Vec m) × Vec m => uncertainty (weights z.1 z.2)) := by
    unfold uncertainty weights density
    fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem integrable_uncertainty (A : ι → Vec m) :
    Integrable (fun y => uncertainty (weights A y)) := by
  have hi : Integrable (fun y => ∑ i, weights A y i) :=
    integrable_finsetSum _ fun i _ => integrable_density _
  refine (hi.mul_const (log (Fintype.card ι))).mono_nonneg ?_
    (ae_of_all _ fun _ => uncertainty_nonneg fun _ => density_pos _ _)
    (ae_of_all _ fun _ => uncertainty_le fun _ => density_pos _ _)
  apply Measurable.aestronglyMeasurable
  unfold uncertainty weights density
  fun_prop

theorem entropy_bounds (A : ι → Vec m) :
    0 ≤ entropy A ∧ entropy A ≤ Fintype.card ι * log (Fintype.card ι) := by
  have hi (i : ι) : Integrable (fun y => weights A y i) := integrable_density _
  refine ⟨integral_nonneg fun _ => uncertainty_nonneg fun _ => density_pos _ _,
    (integral_mono (integrable_uncertainty A)
      ((integrable_finsetSum _ fun i _ => hi i).mul_const (log (Fintype.card ι)))
      (fun _ => uncertainty_le fun _ => density_pos _ _)).trans_eq ?_⟩
  rw [integral_mul_const, integral_finsetSum _ fun i _ => hi i]
  simp [weights, density_integral]

theorem entropy_zero (m : ℕ) :
    entropy (fun _ : ι => (0 : Vec m)) = Fintype.card ι * log (Fintype.card ι) := by
  have he (y : Vec m) : uncertainty (weights (fun _ : ι => 0) y) =
      (Fintype.card ι * log (Fintype.card ι)) * density 0 y := by
    simp [uncertainty, weights, log_mul (by positivity : (Fintype.card ι : ℝ) ≠ 0)
      (density_pos 0 y).ne']
    ring
  simp_rw [entropy, he, integral_const_mul, density_integral, mul_one]

theorem weighted_integrable (a : Vec m) {f : Vec m → ℝ} (hm : Measurable f)
    (hi : Integrable (fun w => f (a + w)) (normalVec m)) :
    Integrable (fun y => density a y * f y) := by
  have h := (integrable_map_measure hm.aestronglyMeasurable
    (show Measurable (fun w => a + w) by fun_prop).aemeasurable).mpr hi
  rw [shifted_normal_density, integrable_withDensity_iff_integrable_smul'
    (by unfold density; fun_prop) (by simp)] at h
  simpa only [ENNReal.toReal_ofReal (density_pos _ _).le, smul_eq_mul] using h

omit [Nonempty ι] in
theorem weighted_sum (A : ι → Vec m) {f : ι → Vec m → ℝ} (hm : ∀ i, Measurable (f i))
    (hi : ∀ i, Integrable (fun w => f i (A i + w)) (normalVec m)) :
    Integrable (fun y => ∑ i, weights A y i * f i y) ∧
    (∫ y, ∑ i, weights A y i * f i y) = ∑ i, ∫ w, f i (A i + w) ∂normalVec m := by
  have h (i) : Integrable (fun y => weights A y i * f i y) :=
    weighted_integrable _ (hm i) (hi i)
  refine ⟨integrable_finsetSum _ fun i _ => h i, ?_⟩
  rw [integral_finsetSum _ fun i _ => h i]
  exact sum_congr rfl fun i _ => (integral_shifted_normal _ _ (hm i)).symm

private theorem after_observation {p : ι → ℝ} (hp : ∀ i, 0 < p i) (B : ι → Vec m)
    (b z : Vec m) :
    (∑ i, (p i * density (B i) z) * (log (∑ j, p j) - log (p i))) ≤
      uncertainty (fun i => p i * density (B i) z) +
      ∑ i, p i * divergence (density (B i) z) (density b z) := by
  let P := ∑ i, p i
  let q := fun i => p i * density (B i) z
  let Q := ∑ i, q i
  have hP : 0 < P := sum_pos (fun i _ => hp i) univ_nonempty
  have hQ : 0 < Q := sum_pos (fun i _ => mul_pos (hp i) (density_pos _ _)) univ_nonempty
  have hd := divergence_nonneg hQ (mul_pos hP (density_pos b z))
  rw [divergence, log_mul hP.ne' (density_pos b z).ne'] at hd
  have he (i) : q i * (log Q - log (q i)) +
      p i * divergence (density (B i) z) (density b z) =
      q i * (log P - log (p i)) +
      (q i * (log Q - (log P + log (density b z)) - 1) + p i * density b z) := by
    simp only [q, divergence, log_mul (hp i).ne' (density_pos _ _).ne']
    ring
  change (∑ i, q i * (log P - log (p i))) ≤ (∑ i, q i * (log Q - log (q i))) + _
  rw [← sum_add_distrib]
  simp_rw [he]
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul]
  exact le_add_of_nonneg_right (show 0 ≤ Q * (log Q - (log P + log (density b z)) - 1) +
    P * density b z by linarith only [hd])

theorem observation_drop {p : ι → ℝ} (hp : ∀ i, 0 < p i) (B : ι → Vec m) (b : Vec m) :
    uncertainty p ≤ (∫ z, uncertainty (fun i => p i * density (B i) z)) +
      ∑ i, p i * (sqNorm (B i - b) / 2) := by
  have hi (i) : Integrable (fun z => p i * density (B i) z) :=
    (integrable_density _).const_mul _
  have hu : Integrable (fun z => uncertainty (fun i => p i * density (B i) z)) := by
    refine ((integrable_finsetSum _ fun i _ => hi i).mul_const
      (log (Fintype.card ι))).mono_nonneg ?_
      (ae_of_all _ fun _ => uncertainty_nonneg fun i => mul_pos (hp i) (density_pos _ _))
      (ae_of_all _ fun _ => uncertainty_le fun i => mul_pos (hp i) (density_pos _ _))
    apply Measurable.aestronglyMeasurable
    unfold uncertainty density
    fun_prop
  have hj (i) := (hi i).mul_const (log (∑ j, p j) - log (p i))
  have hk (i) := (gaussian_divergence (B i) b).1.const_mul (p i)
  have h := integral_mono (integrable_finsetSum _ fun i _ => hj i)
    (hu.add (integrable_finsetSum _ fun i _ => hk i)) (after_observation hp B b)
  rw [integral_add' hu, integral_finsetSum _ fun i _ => hj i,
    integral_finsetSum _ fun i _ => hk i] at h
  · simpa only [integral_mul_const, integral_const_mul, density_integral, mul_one,
      (gaussian_divergence _ b).2, uncertainty] using h
  exact integrable_finsetSum _ fun i _ => hk i

end MimoAllSNR.BitFirst.Information
