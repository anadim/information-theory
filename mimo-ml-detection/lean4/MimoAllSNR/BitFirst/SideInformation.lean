import MimoAllSNR.BitFirst.GaussianInformation
import MimoAllSNR.BitFirst

/-! A one-sided alternative to an MMSE limit theorem. Add a Gaussian
observation of the signs at SNR `r`, independent given the truth. Its
conditional information per sign is bounded by a finite-dimensional
secant inequality, with no exchange of limits or derivatives. -/

noncomputable section

open Finset MeasureTheory Real

namespace MimoAllSNR.BitFirst.Information

variable {n : ℕ} {c r : ℝ} {S : Observation n → Vec n}

def means (r : ℝ) (x : Word n) := √r • symbols x

def conditional (c r : ℝ) (z : Observation n) :=
  (n : ℝ)⁻¹ * gain (posterior c z) (means r)

def increment (n : ℕ) (c r : ℝ) :=
  risk c (fun _ : Word n => conditional c r)

theorem measurable_conditional (n : ℕ) (c r : ℝ) :
    Measurable (conditional (n := n) c r) := by
  let F (z : Observation n) (y : Vec n) := contribution (posterior c z) (means r) y
  have h : Measurable (Function.uncurry F) := by
    unfold Function.uncurry F contribution divergence mixture density posterior evidence
    fun_prop
  exact measurable_const.mul (h.stronglyMeasurable.integral_prod_right.measurable)

private def penalty (r : ℝ) (S : Observation n → Vec n) (x : Word n) (z : Observation n) :=
  r / 2 * ((n : ℝ)⁻¹ * sqNorm (S z - symbols x))

private theorem penalty_loss (hr : 0 ≤ r) (hr' : r ≤ 1 / 2)
    (hm : Measurable S) (hb : ∀ z i, |S z i| ≤ 1) : IsLoss (penalty r S) := by
  refine ⟨fun x => by unfold penalty; fun_prop, fun x z => ?_⟩
  have hu : sqNorm (S z - symbols x) ≤ n * (4 : ℝ) := by
    have h (i : Fin n) : (S z i - symbols x i) ^ 2 ≤ 4 := by
      have hs : |symbols x i| = 1 := by cases hi : x i <;> simp [symbols, hi, signVal]
      have h₁ := pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub (S z i) (symbols x i)).trans (add_le_add (hb z i) hs.le)) 2
      rw [sq_abs] at h₁
      exact h₁.trans_eq (by norm_num)
    exact (sum_le_sum fun i _ => h i).trans_eq (by simp)
  have h₀ := sqNorm_nonneg (S z - symbols x)
  unfold penalty
  rw [Real.norm_of_nonneg (by positivity)]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hu' : (n : ℝ)⁻¹ * sqNorm (S z - symbols x) ≤ 4 :=
    (inv_mul_le_iff₀ (by positivity : (0 : ℝ) < n)).mpr hu
  exact (mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ r / 2)).trans (by linarith)

private theorem conditional_bounds (hr : 0 ≤ r) (S : Observation n → Vec n) (z : Observation n) :
    0 ≤ conditional c r z ∧ conditional c r z ≤ ∑ x, posterior c z x * penalty r S x z := by
  obtain ⟨h, hu⟩ := gain_bounds (posterior_pos c z) (posterior_sum c z) (means r) (√r • S z)
  refine ⟨mul_nonneg (by positivity) h, (mul_le_mul_of_nonneg_left hu
    (by positivity : 0 ≤ (n : ℝ)⁻¹)).trans_eq ?_⟩
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have he : sqNorm (symbols x - S z) = sqNorm (S z - symbols x) := by
    exact sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
  rw [means, ← smul_sub, sqNorm_smul, Real.sq_sqrt hr, he, penalty]
  ring

private theorem penalty_risk (c : ℝ) (hm : Measurable S) (hb : ∀ z i, |S z i| ≤ 1)
    (hp : IsLoss (penalty r S)) : risk c (penalty r S) = r / 2 * MSE c S := by
  let f (i : Fin n) (x : Word n) (z : Observation n) := (S z i - signVal (x i)) ^ 2 / 4
  have hf (i) : IsLoss (f i) := isLoss_sq (fun _ => (measurable_pi_apply i).comp hm)
    (fun _ => measurable_const) (fun _ z => hb z i) (fun x _ => by cases x i <;> simp [signVal])
  let K := r / 2 * (n : ℝ)⁻¹ * 4
  have he (x : Word n) (z : Observation n) : penalty r S x z = K * ∑ i, f i x z := by
    simp only [K, penalty, sqNorm, Pi.sub_apply, symbols, f, ← sum_div]
    ring
  have hv : MSE c S = (n : ℝ)⁻¹ * (4 * ∑ i, risk c (f i)) := by
    simp_rw [MSE, risk_sq]
    rw [← mul_sum]
  rw [hv, risk_eq_word_average c hp]
  simp_rw [fun i => risk_eq_word_average c (hf i)]
  rw [← mul_sum, sum_comm]
  let μ := (channelLaw n).prod (normalVec n)
  let z (x : Word n) (s : Channel n × Vec n) := (s.1, observe c s.1 x s.2)
  have h (x) : (∫ s, penalty r S x (z x s) ∂μ) = K * ∑ i, ∫ s, f i x (z x s) ∂μ := by
    simp_rw [he]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => (hf i).integrable_sample c x]
  change _ * (∑ x, ∫ s, penalty r S x (z x s) ∂μ) = _
  simp_rw [h]
  rw [← mul_sum]
  unfold K μ z
  ring

/-- Conditional side information is at most `r/2` times the risk of
any bounded soft estimator, in particular of the full posterior mean. -/
theorem increment_le (c : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1 / 2)
    (hm : Measurable S) (hb : ∀ z i, |S z i| ≤ 1) :
    increment n c r ≤ r / 2 * MSE c S := by
  have hp := penalty_loss hr hr' hm hb
  have hu (z : Observation n) := conditional_bounds (c := c) hr S z
  have hf : IsLoss (fun _ : Word n => conditional c r) := by
    refine ⟨fun _ => measurable_conditional _ _ _, fun _ z => ?_⟩
    rw [Real.norm_of_nonneg (hu z).1]
    refine (hu z).2.trans ?_
    rw [← posterior_sum c z]
    exact sum_le_sum fun x _ => mul_le_of_le_one_right (posterior_pos c z x).le
      ((Real.le_norm_self _).trans (hp.2 x z))
  rw [← penalty_risk c hm hb hp]
  refine risk_le_of_weighted c hf hp fun z => ?_
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_left (hu z).2 (evidence_pos c z).le).trans_eq ?_
  rw [mul_sum]
  exact sum_congr rfl fun x _ => by
    rw [posterior, ← mul_assoc, mul_div_cancel₀ _ (evidence_pos _ _).ne']

theorem posterior_secant (n : ℕ) (c : ℝ) (hr : 0 < r) (hr' : r ≤ 1 / 2) :
    2 * increment n c r / r ≤ MSE c (posteriorMean (n := n) c) := by
  rw [div_le_iff₀ hr]
  linarith only [increment_le c hr.le hr' (measurable_posteriorMean n c)
    (fun _ _ => abs_posteriorMean_le_one _ _ _)]

end MimoAllSNR.BitFirst.Information
