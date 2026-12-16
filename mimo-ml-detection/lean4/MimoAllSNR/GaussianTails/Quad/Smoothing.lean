import MimoAllSNR.GaussianTails.Quad.Transform

/-! Gaussian Fourier smoothing instead of a compactly supported frequency
cutoff. The majorant is integrable at both zero and infinity. -/

noncomputable section

open MeasureTheory ProbabilityTheory Real

namespace MimoAllSNR.GaussianTails.RowCover.Quad

variable {m : ℕ} {w τ D : ℝ}

private theorem gaussian (y : ℝ) :
    (∫ x, wave (x * y) ∂g) = (↑(exp (-(y ^ 2 / 2))) : ℂ) := by
  have h := charFun_gaussianReal (μ := 0) (v := 1) y
  rw [charFun_apply_real] at h
  simpa [wave, g, mul_comm y, mul_comm (y : ℂ), Complex.ofReal_exp] using h

theorem smooth (a b : X m) (c : ℝ) (hw : 0 < w) :
    prob a b c w ≤ 3 * ∫ t, ‖fourier a b c (t / w)‖ ∂g := by
  let U := fun x => (poly a b x - c) / w
  let f := fun x t => wave (t * U x)
  have hI : Integrable (Function.uncurry f) ((normalVec m).prod g) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun z => ?_)
    · unfold Function.uncurry f U wave
      fun_prop
    simp [Function.uncurry, f]
  have he : (↑(∫ x, exp (-(U x ^ 2 / 2)) ∂normalVec m) : ℂ) =
      ∫ t, fourier a b c (t / w) ∂g := by
    rw [← integral_complex_ofReal]
    simp_rw [← gaussian]
    rw [integral_integral_swap hI]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    exact integral_congr_ae (ae_of_all _ fun x => congrArg wave
      (show t * U x = t / w * (poly a b x - c) by unfold U; ring))
  have hint : Integrable (fun x => exp (-(U x ^ 2 / 2))) (normalVec m) := by
    refine (integrable_const (1 : ℝ)).mono' (by unfold U; fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by linarith [sq_nonneg (U x)])
  have h₁ : prob a b c w ≤ 3 * ∫ x, exp (-(U x ^ 2 / 2)) ∂normalVec m := by
    rw [prob, ← integral_indicator_one (measurable_band _ _ _ _), ← integral_const_mul]
    refine integral_mono ((integrable_const _).indicator (measurable_band _ _ _ _))
      (hint.const_mul _) fun x => ?_
    by_cases hx : x ∈ band a b c w
    · have hh : |U x| ≤ 1 := by
        rw [show U x = _ from rfl, abs_div, abs_of_pos hw, div_le_one hw]
        exact hx
      rw [Set.indicator_of_mem hx, Pi.one_apply, Real.exp_neg, ← div_eq_mul_inv,
        le_div_iff₀ (exp_pos _), one_mul]
      exact (exp_le_exp.mpr (by nlinarith [sq_abs (U x), abs_nonneg (U x)] :
        U x ^ 2 / 2 ≤ 1)).trans exp_one_lt_three.le
    rw [Set.indicator_of_notMem hx]
    positivity
  refine h₁.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  have h₂ := norm_integral_le_integral_norm (fun t => fourier a b c (t / w)) (μ := g)
  rw [← he, Complex.norm_real] at h₂
  exact (Real.le_norm_self _).trans h₂

def kernel (t : ℝ) := if |t| ≤ 1 then (√|t|)⁻¹ else (t ^ 2)⁻¹

theorem kernel_nonneg (t : ℝ) : 0 ≤ kernel t := by unfold kernel; split <;> positivity

theorem kernel_integrable : Integrable kernel := by
  have h₀ : IntegrableOn kernel (Set.Ioc 0 1) := by
    have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2)))
    refine h.congr_fun (fun t ht => ?_) measurableSet_Ioc
    simp [kernel, abs_of_pos ht.1, ht.2, Real.rpow_neg ht.1.le, Real.sqrt_eq_rpow]
  have h₁ : IntegrableOn kernel (Set.Ioi 1) := by
    refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) one_pos).congr_fun
      (fun t ht => ?_) measurableSet_Ioi
    have ht' : 0 < t := one_pos.trans ht
    simp [kernel, abs_of_pos ht', not_le.mpr (show 1 < t from ht), Real.rpow_neg ht'.le]
  have hh := h₀.union h₁
  rw [Set.Ioc_union_Ioi_eq_Ioi zero_le_one] at hh
  have h := (integrableOn_Ici_iff_integrableOn_Ioi).mpr hh
  have h' := h.comp_neg
  simp only [Set.neg_Ici, neg_zero, kernel, abs_neg, neg_sq] at h'
  have hu := h'.union h
  rwa [Set.Iic_union_Ici, integrableOn_univ] at hu

def kernelCost := 3 * ∫ t, kernel t

theorem kernelCost_nonneg : 0 ≤ kernelCost :=
  mul_nonneg (by norm_num) (integral_nonneg kernel_nonneg)

theorem smoothed_bound (a b : X m) (c : ℝ) (hw : 0 < w) (hτ : 0 < τ)
    (h : ∀ t : ℝ, t ≠ 0 → ‖fourier a b c t‖ ≤ D * kernel (τ * t)) :
    prob a b c w ≤ kernelCost * D * w / τ := by
  have hi := (integrable_comp_mul_left_iff kernel (div_pos hτ hw).ne').mpr kernel_integrable
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
    rw [ae_iff]
    simp
  have hu : (∫ t, ‖fourier a b c (t / w)‖ ∂g) ≤ ∫ t : ℝ, D * kernel (τ / w * t) := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    refine integral_mono_of_nonneg (ae_of_all _ fun t => ?_) (hi.const_mul D) ?_
    · exact mul_nonneg (gaussianPDFReal_nonneg _ _ _) (norm_nonneg _)
    filter_upwards [hne] with t ht
    have h₁ := h (t / w) (div_ne_zero ht hw.ne')
    rw [show τ * (t / w) = τ / w * t by ring] at h₁
    exact (mul_le_of_le_one_left (norm_nonneg _) (pdf_bounds t).1).trans h₁
  refine (smooth a b c hw).trans ((mul_le_mul_of_nonneg_left hu (by norm_num :
    (0 : ℝ) ≤ 3)).trans_eq ?_)
  rw [integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (by positivity),
    smul_eq_mul, kernelCost, inv_div]
  ring

end MimoAllSNR.GaussianTails.RowCover.Quad
