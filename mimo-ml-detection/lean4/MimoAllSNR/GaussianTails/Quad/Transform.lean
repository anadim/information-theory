import MimoAllSNR.GaussianTails.Quad.Coordinates

/-! The Fourier modulus of a signed Gaussian quadratic. Keeping the
fourth power avoids complex square-root branches in the product bound. -/

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real
open Complex (I)

namespace MimoAllSNR.GaussianTails.RowCover.Quad

variable {m : ℕ}

def wave (x : ℝ) := Complex.exp (x * I)

@[simp] theorem norm_wave (x : ℝ) : ‖wave x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

theorem wave_add (x y : ℝ) : wave (x + y) = wave x * wave y := by
  simp only [wave, Complex.ofReal_add, add_mul, Complex.exp_add]

def scalar (a b t : ℝ) := ∫ x, wave (t * term a b x) ∂g

private theorem scalar_formula (a b t : ℝ) :
    scalar a b t =
      (↑(√(2 * π))⁻¹ : ℂ) * (((π : ℂ) / (1 / 2 - ↑(t * a) * I)) ^ (1 / 2 : ℂ) *
        Complex.exp (-((↑(-(t * b)) : ℂ) ^ 2) / (4 * (1 / 2 - ↑(t * a) * I)))) := by
  let z : ℂ := 1 / 2 - ↑(t * a) * I
  have hz : 0 < z.re := by simp [z]
  rw [scalar, integral_gaussianReal_eq_integral_smul one_ne_zero,
    ← fourierIntegral_gaussian hz, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [Complex.real_smul, gaussianPDFReal, wave]
  simp only [NNReal.coe_one, mul_one, sub_zero, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_pow,
    Complex.ofReal_ofNat, mul_assoc]
  congr 1
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  unfold term z
  push_cast
  ring

private theorem exp_modulus (x y : ℝ) :
    ‖Complex.exp (-((y : ℂ) ^ 2) / (4 * (1 / 2 - ↑x * I)))‖ ≤ 1 := by
  rw [Complex.norm_exp, exp_le_one_iff, Complex.div_re]
  have hn := Complex.normSq_nonneg (4 * (1 / 2 - ↑x * I))
  simp only [← Complex.ofReal_pow, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, neg_zero, zero_mul, zero_div, add_zero]
  refine div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg _)) ?_) hn
  norm_num [Complex.mul_re]

private theorem root_modulus (x : ℝ) :
    (√(2 * π))⁻¹ ^ 4 * ‖((π : ℂ) / (1 / 2 - ↑x * I)) ^ (1 / 2 : ℂ)‖ ^ 4 *
      (1 + 4 * x ^ 2) = 1 := by
  let z : ℂ := 1 / 2 - ↑x * I
  have hz : ‖z‖ ^ 2 = (1 + 4 * x ^ 2) / 4 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [z, Complex.mul_re, Complex.mul_im]
    ring
  have hp := Real.pi_pos
  rw [show (1 / 2 : ℂ) = ↑(1 / 2 : ℝ) by norm_num, Complex.norm_cpow_real,
    ← Real.sqrt_eq_rpow, norm_div, Complex.norm_real, Real.norm_of_nonneg hp.le,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  change (√(2 * π))⁻¹ ^ 4 * (√(π / ‖z‖)) ^ 4 * (1 + 4 * x ^ 2) = 1
  rw [inv_pow, show 4 = 2 * 2 from rfl, pow_mul, pow_mul, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), div_pow, hz]
  field_simp
  ring

theorem scalar_bound (a b t : ℝ) :
    ‖scalar a b t‖ ^ 4 * (1 + 4 * (t * a) ^ 2) ≤ 1 := by
  rw [scalar_formula, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _)
      (exp_modulus _ _)) (by positivity)) 4) (by positivity)) ?_
  rw [mul_pow, root_modulus]

def fourier (a b : X m) (c t : ℝ) :=
  ∫ x, wave (t * (poly a b x - c)) ∂normalVec m

theorem fourier_norm (a b : X m) (c t : ℝ) :
    ‖fourier a b c t‖ = ∏ i, ‖scalar (a i) (b i) t‖ := by
  have he (x : X m) : wave (t * (poly a b x - c)) =
      wave (-(t * c)) * ∏ i, wave (t * term (a i) (b i) (x i)) := by
    rw [mul_sub, sub_eq_neg_add, wave_add, poly, Finset.mul_sum]
    simp only [wave, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simp_rw [fourier, he, integral_const_mul, norm_mul, norm_wave, one_mul, normalVec]
  rw [integral_fintype_prod_eq_prod (fun i x => wave (t * term (a i) (b i) x)), norm_prod]
  rfl

theorem fourier_bound (a b : X m) (c t : ℝ) :
    ‖fourier a b c t‖ ^ 4 * ∏ i, (1 + 4 * (t * a i) ^ 2) ≤ 1 := by
  rw [fourier_norm, ← prod_pow, ← prod_mul_distrib]
  exact prod_le_one₀ (fun _ _ => by positivity) (fun i _ => scalar_bound _ _ _)

end MimoAllSNR.GaussianTails.RowCover.Quad
