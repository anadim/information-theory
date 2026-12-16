import MimoAllSNR.GenieBound
import MimoAllSNR.AuditLemmas

/-!
The symmetric binary scalar channel in `paper/paper.tex` §6. The MMSE
derivative is proved here by symmetrization and Gaussian integration by
parts. No high-dimensional state evolution is used in the scalar recursion.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter
open scoped Topology

namespace MimoAllSNR.BitFirst.Scalar

def sech (x : ℝ) := (cosh x)⁻¹

theorem sech_pos (x : ℝ) : 0 < sech x := inv_pos.mpr (cosh_pos x)

theorem sech_le_one (x : ℝ) : sech x ≤ 1 := inv_le_one_of_one_le₀ (one_le_cosh x)

theorem sech_sq (x : ℝ) : sech x ^ 2 = 1 - tanh x ^ 2 := by
  rw [sech, tanh_eq_sinh_div_cosh, div_pow, inv_pow]
  have h := cosh_pos x
  field_simp
  linarith only [cosh_sq_sub_sinh_sq x]

private def slope (x : ℝ) := -tanh x * sech x

private theorem hasDerivAt_sech (x : ℝ) : HasDerivAt sech (slope x) x := by
  convert! (Real.hasDerivAt_cosh x).inv (cosh_pos x).ne' using 1
  rw [slope, sech, tanh_eq_sinh_div_cosh]
  ring

theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt tanh (sech x ^ 2) x := by
  convert! (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (cosh_pos x).ne' using 1
  · exact funext tanh_eq_sinh_div_cosh
  · rw [← sq, ← sq, cosh_sq_sub_sinh_sq, sech, inv_pow, one_div]

private theorem hasDerivAt_slope (x : ℝ) :
    HasDerivAt slope (sech x - 2 * sech x ^ 3) x := by
  convert! (hasDerivAt_tanh x).neg.mul (hasDerivAt_sech x) using 1
  rw [Pi.neg_apply]
  unfold slope
  linear_combination -(sech x) * sech_sq x

private theorem norm_slope (x : ℝ) : ‖slope x‖ ≤ sech x := by
  rw [slope, norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_of_nonneg (sech_pos _).le]
  exact mul_le_of_le_one_left (sech_pos _).le (abs_tanh_lt_one _).le

private theorem integrable_sech : Integrable sech := by
  refine (integrable_inv_one_add_sq.const_mul 2).mono'
    (by apply Measurable.aestronglyMeasurable; unfold sech; fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (sech_pos _).le, sech, ← one_div, ← div_eq_mul_inv,
    div_le_div_iff₀ (cosh_pos _) (by positivity)]
  have hs := pow_le_pow_left₀ (abs_nonneg (x / 2))
    (self_le_sinh_iff.mpr (abs_nonneg (x / 2))) 2
  rw [← abs_sinh, sq_abs, sq_abs] at hs
  have h := cosh_two_mul (x / 2)
  rw [mul_div_cancel₀ _ two_ne_zero, Real.cosh_sq] at h
  linarith only [hs, h]

private theorem integrable_sech_cube : Integrable (fun x => sech x ^ 3) := by
  refine integrable_sech.mono' (by apply Measurable.aestronglyMeasurable; unfold sech; fun_prop)
    (ae_of_all _ fun x => ?_)
  have hx := sech_pos x
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_of_le_one hx.le (sech_le_one x) (by decide)

theorem integral_sech_cube : (∫ x, sech x ^ 3) = π / 2 := by
  have h₁ : (∫ x, sech x) = π := by
    have hd (x : ℝ) : HasDerivAt (fun x => arctan (sinh x)) (sech x) x := by
      convert! (Real.hasDerivAt_arctan' _).comp x (Real.hasDerivAt_sinh x) using 1
      rw [← Real.cosh_sq', sech]
      have := cosh_pos x
      field_simp
    have ht : Tendsto sinh atTop atTop := Real.sinhOrderIso.tendsto_atTop
    have hb : Tendsto sinh atBot atBot := Real.sinhOrderIso.tendsto_atBot
    rw [integral_of_hasDerivAt_of_tendsto hd integrable_sech
      ((tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atBot).comp hb)
      ((tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp ht)]
    ring
  have hs : Integrable slope :=
    integrable_sech.mono' (by apply Measurable.aestronglyMeasurable
                              unfold slope sech; simp_rw [tanh_eq]; fun_prop)
      (ae_of_all _ norm_slope)
  have h₂ := integral_eq_zero_of_hasDerivAt_of_integrable hasDerivAt_slope
    (integrable_sech.sub (integrable_sech_cube.const_mul 2)) hs
  rw [integral_sub integrable_sech (integrable_sech_cube.const_mul _),
    integral_const_mul, h₁] at h₂
  linarith

/-- Moments conditional on the transmitted sign `+1`. Even powers also
give the unconditional moments for the equiprobable binary channel. -/
def moment (u : ℝ) (k : ℕ) :=
  ∫ z, sech (u + √u * z) ^ k ∂gaussianReal 0 1

def mmse (u : ℝ) := moment u 2

theorem mmse_eq_variance (u : ℝ) :
    mmse u = ∫ z, 1 - tanh (u + √u * z) ^ 2 ∂gaussianReal 0 1 := by
  simp only [mmse, moment, sech_sq]

theorem moment_nonneg (u : ℝ) (k : ℕ) : 0 ≤ moment u k :=
  integral_nonneg fun _ => pow_nonneg (sech_pos _).le _

private theorem sech_pow_bound (x : ℝ) (k : ℕ) : ‖sech x ^ k‖ ≤ 1 := by
  rw [norm_pow, Real.norm_of_nonneg (sech_pos _).le]
  exact pow_le_one₀ (sech_pos _).le (sech_le_one _)

theorem mmse_le_one (u : ℝ) : mmse u ≤ 1 := by
  refine (Real.le_norm_self (mmse u)).trans ?_
  simpa only [mmse, moment, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := gaussianReal 0 1)
      (f := fun z => sech (u + √u * z) ^ 2) (ae_of_all _ fun _ => sech_pow_bound _ _)

private theorem shift (s : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ z, f (s + z) ∂gaussianReal 0 1) = ∫ y, gaussianPDFReal s 1 y * f y := by
  rw [← integral_map (φ := (s + ·)) (by fun_prop) hf.aestronglyMeasurable,
    gaussianReal_map_const_add, zero_add, integral_gaussianReal_eq_integral_smul one_ne_zero]
  rfl

private theorem tilt (s y : ℝ) :
    gaussianPDFReal s 1 y = gaussianPDFReal 0 1 y * exp (-(s ^ 2) / 2) * exp (s * y) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem posterior (s y : ℝ) :
    gaussianPDFReal s 1 y - gaussianPDFReal (-s) 1 y =
      (gaussianPDFReal s 1 y + gaussianPDFReal (-s) 1 y) * tanh (s * y) := by
  rw [tilt s, tilt (-s), neg_sq, neg_mul, ← mul_sub, ← mul_add, mul_assoc _ (_ + _),
    Real.tanh_eq, mul_div_cancel₀ _ (by positivity)]

private theorem symm_moment {u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
    (∫ y, (gaussianPDFReal (√u) 1 y + gaussianPDFReal (-√u) 1 y) * sech (√u * y) ^ k) =
      2 * moment u k := by
  let f (y : ℝ) := sech (√u * y) ^ k
  have hf : Measurable f := by unfold f sech; fun_prop
  have hi (a : ℝ) : Integrable (fun y => gaussianPDFReal a 1 y * f y) :=
    (integrable_gaussianPDFReal _ _).mul_bdd hf.aestronglyMeasurable
      (ae_of_all _ fun _ => sech_pow_bound _ _)
  have he : (∫ z, f (-√u + z) ∂gaussianReal 0 1) =
      ∫ z, f (√u + z) ∂gaussianReal 0 1 := by
    have hm : (gaussianReal 0 1).map (fun z => -z) = gaussianReal 0 1 := by
      simp [gaussianReal_map_neg]
    conv_lhs => rw [← hm, integral_map (φ := fun z : ℝ => -z) (f := fun z => f (-√u + z))
      (by fun_prop) (by apply Measurable.aestronglyMeasurable; fun_prop)]
    simp only [← neg_add, mul_neg, f, sech, cosh_neg]
  simp_rw [add_mul]
  rw [integral_add (hi _) (hi _), ← shift _ hf, ← shift _ hf, he, two_mul]
  simp only [f, moment, mul_add, Real.mul_self_sqrt hu]

/-- Remove the shift by averaging the two likelihoods, not by declaring
the effective scalar observation to be centered. -/
theorem moment_centered {u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
    moment u (k + 1) = exp (-u / 2) * ∫ z, sech (√u * z) ^ k ∂gaussianReal 0 1 := by
  rw [← mul_right_inj' (two_ne_zero : (2 : ℝ) ≠ 0), ← symm_moment hu,
    integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_const_mul,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [tilt (√u), tilt (-√u), neg_sq, Real.sq_sqrt hu, neg_mul, ← mul_add,
    show exp (√u * y) + exp (-(√u * y)) = 2 * cosh (√u * y) by rw [cosh_eq]; ring,
    pow_succ, smul_eq_mul]
  unfold sech
  have := cosh_pos (√u * y)
  field_simp

/-- Both signs are drawn before adding the independent unit noise. -/
def mse (u : ℝ) (f : ℝ → ℝ) :=
  ((∫ z, (f (√u + z) - 1) ^ 2 ∂gaussianReal 0 1) +
   (∫ z, (f (-√u + z) - -1) ^ 2 ∂gaussianReal 0 1)) / 2

theorem mse_projection {u : ℝ} (hu : 0 ≤ u) {f : ℝ → ℝ} (hf : Measurable f)
    (hb : ∀ y, |f y| ≤ 1) :
    mse u f = mmse u + (∫ y, (gaussianPDFReal (√u) 1 y + gaussianPDFReal (-√u) 1 y) *
      (f y - tanh (√u * y)) ^ 2) / 2 := by
  have hi {g v : ℝ → ℝ} (hg : Integrable g) (hv : Measurable v) (h : ∀ y, |v y| ≤ 1) :
      Integrable (fun y => g y * (f y - v y) ^ 2) := by
    refine hg.mul_bdd (c := 4) (by fun_prop) (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _)
      ((abs_sub _ _).trans (add_le_add (hb y) (h y))) 2).trans_eq (by norm_num)
  have hi₁ := hi (integrable_gaussianPDFReal (√u) 1)
    (measurable_const (a := (1 : ℝ))) (fun _ => by simp)
  have hi₂ := hi (integrable_gaussianPDFReal (-√u) 1)
    (measurable_const (a := (-1 : ℝ))) (fun _ => by simp)
  have hsum : Integrable (fun y => gaussianPDFReal (√u) 1 y + gaussianPDFReal (-√u) 1 y) :=
    (integrable_gaussianPDFReal (√u) 1).add (integrable_gaussianPDFReal (-√u) 1)
  have hi₃ := hi hsum (show Measurable fun y => tanh (√u * y) by simp_rw [tanh_eq]; fun_prop)
    (fun _ => (abs_tanh_lt_one _).le)
  have hi₄ := hsum.mul_bdd (g := fun y => sech (√u * y) ^ 2)
    (by apply Measurable.aestronglyMeasurable; unfold sech; fun_prop)
    (ae_of_all _ fun _ => sech_pow_bound _ _)
  rw [mse, shift (√u) (f := fun y => (f y - 1) ^ 2) (by fun_prop),
    shift (-√u) (f := fun y => (f y - -1) ^ 2) (by fun_prop), ← integral_add hi₁ hi₂,
    ← mul_right_inj' (two_ne_zero : (2 : ℝ) ≠ 0), mul_div_cancel₀ _ two_ne_zero,
    mul_add, mul_div_cancel₀ _ two_ne_zero, mmse, ← symm_moment hu, ← integral_add hi₄ hi₃]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [sech_sq]
  linear_combination -2 * f y * posterior (√u) y

theorem mse_tanh {u : ℝ} (hu : 0 ≤ u) : mse u (fun y => tanh (√u * y)) = mmse u := by
  rw [mse_projection hu (by simp_rw [tanh_eq]; fun_prop) (fun _ => (abs_tanh_lt_one _).le)]
  simp

theorem mmse_le_mse {u : ℝ} (hu : 0 ≤ u) {f : ℝ → ℝ} (hf : Measurable f)
    (hb : ∀ y, |f y| ≤ 1) : mmse u ≤ mse u f := by
  rw [mse_projection hu hf hb]
  exact le_add_of_nonneg_right (div_nonneg (integral_nonneg fun _ =>
    mul_nonneg (add_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _))
      (sq_nonneg _)) (by norm_num))

private theorem normal_ibp {f g : ℝ → ℝ} {C : ℝ} (hd : ∀ z, HasDerivAt f (g z) z)
    (hf : ∀ z, ‖f z‖ ≤ 1) (hg : Measurable g) (hb : ∀ z, ‖g z‖ ≤ C) :
    (∫ z, f z * z ∂gaussianReal 0 1) = ∫ z, g z ∂gaussianReal 0 1 := by
  let p := gaussianPDFReal 0 1
  have hp (z : ℝ) : HasDerivAt p (-(p z * z)) z := by
    simp only [p, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    convert! (((hasDerivAt_pow 2 z).neg.div_const 2).exp.const_mul (√(2 * π))⁻¹) using 1
    · funext y; simp [gaussianPDFReal]
    · rw [Pi.neg_apply]; ring
  have hm : Measurable f := (continuous_iff_continuousAt.mpr fun z => (hd z).continuousAt).measurable
  have hi : Integrable (fun z => -(p z * z)) := by
    refine ((integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
      (√(2 * π))⁻¹).neg.congr (ae_of_all _ fun z => ?_)
    simp only [p, gaussianPDFReal, Pi.neg_apply, NNReal.coe_one, mul_one, sub_zero,
      show -(1 / 2) * z ^ 2 = -(z ^ 2) / 2 by ring]
    ring
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := p) (u' := fun z => -(p z * z))
    (v := f) (v' := g) (fun z _ => hp z) (fun z _ => hd z)
    ((integrable_gaussianPDFReal 0 1).mul_bdd hg.aestronglyMeasurable (ae_of_all _ hb))
    (hi.mul_bdd hm.aestronglyMeasurable (ae_of_all _ hf))
    ((integrable_gaussianPDFReal 0 1).mul_bdd hm.aestronglyMeasurable (ae_of_all _ hf))
  simp only [integral_gaussianReal_eq_integral_smul one_ne_zero, smul_eq_mul]
  simp only [neg_mul, integral_neg, neg_neg] at h
  rw [h]
  exact integral_congr_ae (ae_of_all _ fun z => by dsimp only [p]; ring)

private theorem integrable_centered (s : ℝ) (k : ℕ) :
    Integrable (fun z => sech (s * z) ^ k) (gaussianReal 0 1) :=
  (integrable_const (1 : ℝ)).mono' (by apply Measurable.aestronglyMeasurable
                                       unfold sech; fun_prop)
    (ae_of_all _ fun _ => sech_pow_bound _ _)

private theorem centered_deriv (s : ℝ) :
    HasDerivAt (fun a => ∫ z, sech (a * z) ∂gaussianReal 0 1)
      (((∫ z, sech (s * z) ∂gaussianReal 0 1) -
        2 * ∫ z, sech (s * z) ^ 3 ∂gaussianReal 0 1) * s) s := by
  have hi : Integrable (fun z => sech (s * z)) (gaussianReal 0 1) := by
    simpa using integrable_centered s 1
  have hz : Integrable (fun z : ℝ => ‖z‖) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl).norm
  have hm : Measurable slope :=
    (continuous_iff_continuousAt.mpr fun z => (hasDerivAt_slope z).continuousAt).measurable
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun a z => sech (a * z)) (F' := fun a z => slope (a * z) * z)
    (x₀ := s) (bound := fun z => ‖z‖) univ_mem
    (Eventually.of_forall fun _ => by apply Measurable.aestronglyMeasurable; unfold sech; fun_prop)
    hi (by apply Measurable.aestronglyMeasurable; fun_prop)
    (ae_of_all _ fun z a _ => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) ((norm_slope _).trans (sech_le_one _)))
    hz (ae_of_all _ fun z a _ => by
      simpa using! (hasDerivAt_sech (a * z)).comp a ((hasDerivAt_id' a).mul_const z))).2
  have h := normal_ibp (f := fun z => slope (s * z))
    (g := fun z => (sech (s * z) - 2 * sech (s * z) ^ 3) * s) (C := 3 * ‖s‖)
    (fun z => by simpa using! (hasDerivAt_slope (s * z)).comp z ((hasDerivAt_id' z).const_mul s))
    (fun _ => (norm_slope _).trans (sech_le_one _))
    (by unfold sech; fun_prop) (fun z => by
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
      rw [norm_mul, Real.norm_of_nonneg (sech_pos _).le, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith only [sech_le_one (s * z), sech_pow_bound (s * z) 3])
  rw [integral_mul_const, integral_sub hi ((integrable_centered s 3).const_mul 2),
    integral_const_mul] at h
  rw [← h]
  exact hd

/-- The scalar I-MMSE derivative specialized to the binary input. -/
theorem hasDerivAt_mmse {u : ℝ} (hu : 0 < u) : HasDerivAt mmse (-moment u 4) u := by
  have he : mmse =ᶠ[𝓝 u] fun x => exp (-x / 2) * ∫ z, sech (√x * z) ∂gaussianReal 0 1 := by
    filter_upwards [le_mem_nhds hu] with x hx
    simpa only [pow_one] using! moment_centered hx 1
  have hd := ((((hasDerivAt_id' u).neg.div_const 2).exp).mul
    ((centered_deriv (√u)).comp u (Real.hasDerivAt_sqrt hu.ne'))).congr_of_eventuallyEq he
  convert! hd using 1
  rw [show moment u 4 = _ from moment_centered hu.le 3]
  simp only [Pi.neg_apply, Function.comp_apply]
  field_simp
  ring

private theorem centered_cube_upper {s : ℝ} (hs : 0 < s) :
    (∫ z, sech (s * z) ^ 3 ∂gaussianReal 0 1) ≤ (√(2 * π))⁻¹ * (s⁻¹ * (π / 2)) := by
  have h₁ := (integrable_gaussianPDFReal 0 1).mul_bdd (g := fun z => sech (s * z) ^ 3)
    (by apply Measurable.aestronglyMeasurable; unfold sech; fun_prop)
    (ae_of_all _ fun _ => sech_pow_bound _ _)
  have h₂ := (integrable_sech_cube.comp_mul_left' hs.ne').const_mul (√(2 * π))⁻¹
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  refine (integral_mono h₁ h₂ fun z => ?_).trans_eq ?_
  · refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (sech_pos _).le _)
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
        (by norm_num)))
  · rw [integral_const_mul, Measure.integral_comp_mul_left (fun z => sech z ^ 3),
      integral_sech_cube, abs_of_pos (inv_pos.mpr hs), smul_eq_mul]

theorem contraction_constant {u : ℝ} (hu : 0 < u) : u ^ 2 * moment u 4 < 0.73 := by
  rw [show moment u 4 = _ from moment_centered hu.le 3]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (centered_cube_upper (sqrt_pos.mpr hu)) (Real.exp_pos _).le) (sq_nonneg _)) ?_
  refine lt_of_eq_of_lt ?_ (MimoAllSNR.AuditLemmas.mmse_envelope u hu.le)
  rw [neg_div]
  field_simp
  rw [Real.sq_sqrt hu.le]

private theorem reciprocal_deriv {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun x : ℝ => mmse x⁻¹) ((v⁻¹) ^ 2 * moment v⁻¹ 4) v := by
  convert! (hasDerivAt_mmse (inv_pos.mpr hv)).comp v (hasDerivAt_inv hv.ne') using 1
  ring

theorem contraction {v w : ℝ} (hv : 0 < v) (hw : 0 < w) :
    |mmse v⁻¹ - mmse w⁻¹| ≤ 0.73 * |v - w| := by
  rw [← Real.norm_eq_abs, ← Real.norm_eq_abs]
  refine (convex_Ioi (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun x : ℝ => mmse x⁻¹) (f' := fun x => (x⁻¹) ^ 2 * moment x⁻¹ 4)
    (fun _ h => (reciprocal_deriv h).hasDerivWithinAt) ?_ hw hv
  intro x hx
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (moment_nonneg _ _))]
  exact (contraction_constant (inv_pos.mpr hx)).le

theorem fixed_distance {a b v w : ℝ} (hv : 0 < v) (hw : 0 < w)
    (he : v = a + mmse v⁻¹) (hf : w = b + mmse w⁻¹) :
    0.27 * |v - w| ≤ |a - b| := by
  have h := abs_add_le (a - b) (mmse v⁻¹ - mmse w⁻¹)
  rw [show a - b + (mmse v⁻¹ - mmse w⁻¹) = v - w by linarith] at h
  linarith only [h, contraction hv hw]

/-- Existence and uniqueness in (8), for every strictly positive SNR. -/
theorem fixedPoint {ρ : ℝ} (hρ : 0 < ρ) :
    ∃! v : ℝ, 0 < v ∧ v = ρ⁻¹ + mmse v⁻¹ := by
  let a := ρ⁻¹
  let f (v : ℝ) := v - (a + mmse v⁻¹)
  have ha : 0 < a := inv_pos.mpr hρ
  have hcont : ContinuousOn f (Set.Icc a (a + 1)) := by
    intro v hv
    exact (continuousAt_id.sub (continuousAt_const.add
      (reciprocal_deriv (ha.trans_le hv.1)).continuousAt)).continuousWithinAt
  have hz : 0 ∈ Set.Icc (f a) (f (a + 1)) := by
    unfold f
    constructor
    · have h : 0 ≤ mmse a⁻¹ := moment_nonneg _ _
      linarith
    · linarith [mmse_le_one (a + 1)⁻¹]
  obtain ⟨v, hv, h⟩ := intermediate_value_Icc (by linarith : a ≤ a + 1) hcont hz
  have hv' := ha.trans_le hv.1
  have he : v = a + mmse v⁻¹ := sub_eq_zero.mp h
  refine ⟨v, ⟨hv', he⟩, ?_⟩
  rintro w ⟨hw, hw'⟩
  have hd := fixed_distance hw hv' hw' he
  simp only [a, sub_self, abs_zero] at hd
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith))

def variance (ρ : ℝ) (t : ℕ) : ℝ :=
  (fun v : ℝ => ρ⁻¹ + mmse v⁻¹)^[t] (ρ⁻¹ + 1)

theorem variance_succ (ρ : ℝ) (t : ℕ) :
    variance ρ (t + 1) = ρ⁻¹ + mmse (variance ρ t)⁻¹ :=
  Function.iterate_succ_apply' _ _ _

theorem variance_pos {ρ : ℝ} (hρ : 0 < ρ) (t : ℕ) : 0 < variance ρ t := by
  cases t with
  | zero => exact add_pos (inv_pos.mpr hρ) zero_lt_one
  | succ t =>
    rw [variance_succ]
    exact add_pos_of_pos_of_nonneg (inv_pos.mpr hρ) (moment_nonneg _ _)

theorem variance_error {ρ v : ℝ} (hρ : 0 < ρ) (hv : 0 < v)
    (he : v = ρ⁻¹ + mmse v⁻¹) (t : ℕ) : |variance ρ t - v| ≤ 0.73 ^ t := by
  induction t with
  | zero =>
    have h : 0 ≤ mmse v⁻¹ := moment_nonneg _ _
    change |ρ⁻¹ + 1 - v| ≤ (0.73 : ℝ) ^ 0
    rw [pow_zero, abs_le]
    constructor <;> linarith [mmse_le_one v⁻¹]
  | succ t ih =>
    rw [variance_succ, show ρ⁻¹ + mmse (variance ρ t)⁻¹ - v =
      mmse (variance ρ t)⁻¹ - mmse v⁻¹ by linarith only [he], pow_succ']
    exact (contraction (variance_pos hρ _) hv).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

/-- The order of limits is essential: this is the deterministic variance
iteration, with no finite-dimensional estimate or growth of the AMP depth. -/
theorem variance_limit {ρ v : ℝ} (hρ : 0 < ρ) (hv : 0 < v) (he : v = ρ⁻¹ + mmse v⁻¹) :
    Tendsto (variance ρ) atTop (𝓝 v) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  exact squeeze_zero (fun _ => abs_nonneg _) (variance_error hρ hv he)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

theorem mmse_limit {ρ v : ℝ} (hρ : 0 < ρ) (hv : 0 < v) (he : v = ρ⁻¹ + mmse v⁻¹) :
    Tendsto (fun t => mmse (variance ρ t)⁻¹) atTop (𝓝 (mmse v⁻¹)) :=
  (reciprocal_deriv hv).continuousAt.tendsto.comp (variance_limit hρ hv he)

/-! ### Reduction to two high-dimensional estimates

`S n ρ t` is the soft output after `t + 1` undamped steps. The first
estimate concerns a fixed depth on the training rows. The second concerns
the Bayes estimator on all rows, at a *fixed* SNR, and only in one direction.
-/

abbrev SoftPath := ∀ n : ℕ, ℝ → ℕ → Observation n → Vec n

def StateEvolution (S : SoftPath) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ t : ℕ,
    Tendsto (fun z : ℕ × ℝ => MSE z.2 (S z.1 z.2 t)) (atTop ×ˢ 𝓝 c)
      (𝓝 (mmse (variance c t)⁻¹))

def BayesLower : Prop :=
  ∀ c : ℝ, 0 < c → ∀ v : ℝ, 0 < v → v = c⁻¹ + mmse v⁻¹ →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, mmse v⁻¹ - ε ≤ MSE c (posteriorMean (n := n) c)

theorem BayesLower.moving (hb : BayesLower) {c v ε : ℝ} (hc : 0 < c) (hv : 0 < v)
    (he : v = c⁻¹ + mmse v⁻¹) (hε : 0 < ε) :
    ∀ᶠ z : ℕ × ℝ in atTop ×ˢ 𝓝 c, mmse v⁻¹ - ε ≤ MSE z.2 (posteriorMean (n := z.1) z.2) := by
  have ht : Tendsto (fun d : ℝ => |c⁻¹ - d⁻¹|) (𝓝 c) (𝓝 0) := by
    simpa using ((tendsto_id.inv₀ hc.ne').const_sub c⁻¹).abs
  obtain ⟨d, hcd, hd⟩ := (ht.eventually (eventually_lt_nhds
    (by positivity : 0 < ε / 10))).exists_gt
  have hd' := hc.trans hcd
  obtain ⟨w, ⟨hw, hw'⟩, _⟩ := fixedPoint hd'
  have hnear : mmse v⁻¹ - mmse w⁻¹ ≤ ε / 2 := by
    linarith only [le_abs_self (mmse v⁻¹ - mmse w⁻¹), contraction hv hw,
      fixed_distance hv hw he hw', hd, hε]
  filter_upwards [(hb d hd' w hw hw' _ (half_pos hε)).prod_inl (𝓝 c),
    (eventually_gt_nhds hc).prod_inr (atTop : Filter ℕ),
    (eventually_lt_nhds hcd).prod_inr (atTop : Filter ℕ)] with z hz hz₀ hzd
  exact le_trans (by linarith only [hz, hnear])
    (posteriorMSE_antitoneOn z.1 hz₀.le hd'.le hzd.le)

variable {S : SoftPath}

theorem posteriorMSE_limit (hs : StateEvolution S) (hb : BayesLower)
    (hm : ∀ n ρ t, Measurable (S n ρ t)) (hbound : ∀ n ρ t z i, |S n ρ t z i| ≤ 1)
    {c v : ℝ} (hc : 0 < c) (hv : 0 < v) (he : v = c⁻¹ + mmse v⁻¹) :
    Tendsto (fun z : ℕ × ℝ => MSE z.2 (posteriorMean (n := z.1) z.2)) (atTop ×ˢ 𝓝 c)
      (𝓝 (mmse v⁻¹)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb' => ?_⟩
  · filter_upwards [hb.moving hc hv he (half_pos (sub_pos.mpr ha))] with z hz
    linarith only [hz, ha]
  · obtain ⟨t, ht⟩ := ((mmse_limit hc hv he).eventually (eventually_lt_nhds hb')).exists
    filter_upwards [(hs c hc t).eventually (eventually_lt_nhds ht),
      (eventually_gt_atTop (0 : ℕ)).prod_inl (𝓝 c)] with z hz hn
    have h := bit_excess_sq_le_MSE hn z.2 (hm z.1 z.2 t) (hbound z.1 z.2 t)
    exact lt_of_le_of_lt (sub_nonneg.mp ((sq_nonneg _).trans h)) hz

/-- This is the quantifier order of `AllSNR.FixedAMP`. The depth is
chosen before the dimension, the SNR perturbation and the sample. -/
theorem fixedAMP_of (hs : StateEvolution S) (hb : BayesLower) :
    ∀ c : ℝ, 0 < c → ∀ η : ℝ, 0 < η → ∃ t : ℕ, ∀ᶠ z : ℕ × ℝ in atTop ×ˢ 𝓝 c,
      MSE z.2 (S z.1 z.2 t) - MSE z.2 (posteriorMean (n := z.1) z.2) ≤ η ^ 2 := by
  intro c hc η hη
  obtain ⟨v, ⟨hv, he⟩, _⟩ := fixedPoint hc
  have hη' : 0 < η ^ 2 / 2 := by positivity
  obtain ⟨t, ht⟩ := ((mmse_limit hc hv he).eventually
    (eventually_lt_nhds (lt_add_of_pos_right _ hη'))).exists
  refine ⟨t, ?_⟩
  filter_upwards [(hs c hc t).eventually (eventually_lt_nhds ht),
    hb.moving hc hv he hη'] with z hz hz'
  linarith only [hz, hz']

end MimoAllSNR.BitFirst.Scalar
