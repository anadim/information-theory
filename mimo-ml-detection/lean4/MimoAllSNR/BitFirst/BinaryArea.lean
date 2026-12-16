import MimoAllSNR.BitFirst.Innovations

/-! The scalar information primitive with its absolute normalization.
The posterior formula and Gaussian integration by parts give slope
`mmse / 2`. The upper endpoint uses only the binary alphabet size. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace MimoAllSNR.BitFirst.Area

open Scalar AllSNR.AMP.Innovation

variable {s u : ℝ}

private def field (s z : ℝ) := s ^ 2 + s * z

private def logPartition (s : ℝ) := ∫ z, log (cosh (field s z)) ∂gaussianReal 0 1

def binary (u : ℝ) := u - logPartition (√u)

private theorem noise_integrable : Integrable (fun z : ℝ => z) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl

private theorem field_integrable (s : ℝ) : Integrable (field s) (gaussianReal 0 1) :=
  (integrable_const _).add (noise_integrable.const_mul s)

private theorem log_integrable (s : ℝ) :
    Integrable (fun z => log (cosh (field s z))) (gaussianReal 0 1) := by
  refine (field_integrable s).norm.mono' (by
    apply Measurable.aestronglyMeasurable; unfold field; fun_prop) (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (Real.log_nonneg (Real.one_le_cosh _)), Real.norm_eq_abs,
    Real.log_le_iff_le_exp (cosh_pos _), cosh_eq]
  linarith only [exp_le_exp.mpr (le_abs_self (field s z)), exp_le_exp.mpr (neg_le_abs (field s z))]

private theorem log_derivative (s : ℝ) :
    HasDerivAt logPartition
      (∫ z, tanh (field s z) * (2 * s + z) ∂gaussianReal 0 1) s := by
  let D := fun z : ℝ => 2 * (|s| + 1) + ‖z‖
  have hD : Integrable D (gaussianReal 0 1) :=
    (integrable_const _).add noise_integrable.norm
  have hs : Ioo (s - 1) (s + 1) ∈ 𝓝 s :=
    Ioo_mem_nhds (by linarith) (by linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun a z => log (cosh (field a z)))
    (F' := fun a z => tanh (field a z) * (2 * a + z)) (bound := D) hs
    (Eventually.of_forall fun a => (log_integrable a).aestronglyMeasurable)
    (log_integrable s) (by unfold field; simp_rw [tanh_eq]; fun_prop)
    (ae_of_all _ fun z a ha => ?_) hD (ae_of_all _ fun z a _ => ?_)).2
  · rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _)
      (show ‖tanh (field a z)‖ ≤ 1 from (abs_tanh_lt_one _).le)).trans
        ((norm_add_le _ _).trans (add_le_add_left ?_ _))
    rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr
      ⟨by linarith [ha.1, neg_le_abs s], by linarith [ha.2, le_abs_self s]⟩) (by norm_num)
  have h : HasDerivAt (fun t => field t z) (2 * a + z) a := by
    simpa [field] using! (hasDerivAt_pow 2 a).add ((hasDerivAt_id' a).mul_const z)
  convert! (((hasDerivAt_cosh _).comp a h).log (cosh_pos _).ne') using 1
  rw [tanh_eq_sinh_div_cosh]
  simp only [Function.comp_apply]
  ring

theorem binary_continuous : Continuous binary := by
  have h : Continuous logPartition := continuous_iff_continuousAt.mpr fun s =>
    (log_derivative s).continuousAt
  exact continuous_id.sub (h.comp continuous_sqrt)

theorem binary_zero : binary 0 = 0 := by simp [binary, logPartition, field]

theorem binary_upper (hu : 0 ≤ u) : binary u ≤ log 2 := by
  have h (z) : field (√u) z - log 2 ≤ log (cosh (field (√u) z)) := by
    rw [← Real.log_exp (field (√u) z), ← log_div (exp_pos _).ne' two_ne_zero, log_exp]
    apply Real.log_le_log (by positivity)
    rw [cosh_eq]
    linarith [exp_pos (-(field (√u) z))]
  have he : (∫ z, field (√u) z ∂gaussianReal 0 1) = u := by
    unfold field
    rw [integral_add (integrable_const _) (noise_integrable.const_mul _), integral_const_mul,
      integral_id_gaussianReal, mul_zero, add_zero, integral_const, probReal_univ, one_smul,
      Real.sq_sqrt hu]
  have hb := integral_mono ((field_integrable (√u)).sub (integrable_const (log 2)))
    (log_integrable _) h
  rw [integral_sub' (field_integrable _) (integrable_const _), he,
    integral_const, probReal_univ, one_smul] at hb
  unfold binary logPartition
  linarith only [hb]

private theorem tanh_mean (hu : 0 < u) :
    (∫ z, tanh (field (√u) z) ∂gaussianReal 0 1) = 1 - mmse u := by
  let p : Vec 1 := fun _ => √u⁻¹
  have hp : projection p p = u⁻¹ := by
    simp only [projection, p, Fin.sum_univ_one, Real.mul_self_sqrt (inv_pos.mpr hu).le]
  have h := err_mean (inv_pos.mpr hu) hp
  have hf := soft_integral (inv_pos.mpr hu) hp (f := fun x => 1 - x) (by fun_prop)
  rw [inv_inv] at h hf
  have hi : Integrable (fun z => tanh (u + √u * z)) (gaussianReal 0 1) := by
    refine (integrable_const (1 : ℝ)).mono' (by
      apply Measurable.aestronglyMeasurable; simp_rw [tanh_eq]; fun_prop)
      (ae_of_all _ fun _ => (abs_tanh_lt_one _).le)
  rw [integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul] at hf
  simp only [field, Real.sq_sqrt hu.le]
  linarith only [hf.symm.trans h]

private theorem tanh_noise (hu : 0 ≤ u) :
    (∫ z, tanh (field (√u) z) * z ∂gaussianReal 0 1) = mmse u * √u := by
  simp only [field, Real.sq_sqrt hu, mmse, Scalar.moment]
  rw [← integral_mul_const]
  refine normal_ibp (C := √u) ?_ (fun _ => (abs_tanh_lt_one _).le)
    (by unfold sech; fun_prop) ?_
  · intro z
    simpa using! (hasDerivAt_tanh (u + √u * z)).comp z
      (((hasDerivAt_id' z).const_mul (√u)).const_add u)
  intro z
  rw [norm_mul, Real.norm_of_nonneg (sqrt_nonneg _), norm_pow,
    Real.norm_of_nonneg (sech_pos _).le]
  exact mul_le_of_le_one_left (sqrt_nonneg _) (pow_le_one₀ (sech_pos _).le (sech_le_one _))

theorem binary_derivative (hu : 0 < u) : HasDerivAt binary (mmse u / 2) u := by
  have hi : Integrable (fun z => tanh (field (√u) z)) (gaussianReal 0 1) := by
    refine (integrable_const (1 : ℝ)).mono' (by
      apply Measurable.aestronglyMeasurable; unfold field; simp_rw [tanh_eq]; fun_prop)
      (ae_of_all _ fun _ => (abs_tanh_lt_one _).le)
  have hj : Integrable (fun z => tanh (field (√u) z) * z) (gaussianReal 0 1) := by
    refine noise_integrable.norm.mono' (by
      apply Measurable.aestronglyMeasurable; unfold field; simp_rw [tanh_eq]; fun_prop)
      (ae_of_all _ fun z => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_tanh_lt_one _).le
  have hd := log_derivative (√u)
  simp_rw [mul_add] at hd
  rw [integral_add (hi.mul_const _) hj, integral_mul_const, tanh_mean hu, tanh_noise hu.le] at hd
  convert! (hasDerivAt_id' u).sub (hd.comp u (Real.hasDerivAt_sqrt hu.ne')) using 1
  field_simp
  ring

theorem binary_nonneg (hu : 0 < u) : 0 ≤ binary u := by
  obtain ⟨t, _, h⟩ := exists_hasDerivAt_eq_slope binary (fun t => mmse t / 2)
    hu binary_continuous.continuousOn (fun _ ht => binary_derivative ht.1)
  rw [binary_zero, sub_zero, sub_zero] at h
  have ht : 0 ≤ mmse t := moment_nonneg _ _
  rw [eq_div_iff hu.ne'] at h
  rw [← h]
  positivity

end MimoAllSNR.BitFirst.Area
