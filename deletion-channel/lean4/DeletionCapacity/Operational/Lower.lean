import DeletionCapacity.Operational.Markov

namespace DeletionCapacity
open BDCFormal RandomCode

private theorem quartic_rows (q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    let p := q^2/4
    let t := q/2
    let z := 1 + p*t/(1-t)
    let r := 1-q*(1-q)*(2+q)/4
    let μ := 1-q^4/8
    (1-q)*z*(1-p*(1-r)) + q*(1-2*p*(1-p)*t) ≤ μ ∧
    (1-q)*z*(1-(1-p)*(1-r)) + q*(1-(1-2*p*(1-p))*t) ≤ μ*r := by
  have den : 0 < 1-q/2 := by linarith
  have hden : 0 < 2-q := by linarith
  have h2 := pow_le_one₀ hq hq1 (n := 2)
  have h5 := pow_le_one₀ hq hq1 (n := 5)
  dsimp only
  constructor
  · have h : 0 ≤ 4+2*q-3*q^2+q^4 := by linarith [pow_nonneg hq 4]
    apply le_of_sub_nonneg
    apply nonneg_of_mul_nonneg_right _ den
    convert! mul_nonneg (pow_nonneg hq 5) (div_nonneg h (by norm_num : (0 : ℝ) ≤ 128)) using 1
    field_simp
    ring
  · have h : 0 ≤ 24-8*q-10*q^2+5*q^3+2*q^4-q^5 := by
      linarith [pow_nonneg hq 3, pow_nonneg hq 4]
    apply le_of_sub_nonneg
    apply nonneg_of_mul_nonneg_right _ den
    convert! mul_nonneg (pow_nonneg hq 4) (div_nonneg h (by norm_num : (0 : ℝ) ≤ 128)) using 1
    field_simp
    ring

/-- Positive for every nonzero survival probability, not a linear-in-survival
claim. The Markov flip probability is one quarter of the squared survival. -/
theorem capacity_quartic_lower (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    -Real.log (1-(1-d)^4/8) / Real.log 2 ≤ operationalCapacity d hd hd1 := by
  let q := 1-d
  have hq : 0 ≤ q := sub_nonneg.mpr hd1
  have hq1 : q ≤ 1 := sub_le_self _ hd
  let T : Tilt := ⟨q^2/4, by positivity, by linarith [pow_le_one₀ hq hq1 (n := 2)],
    q/2, by positivity, by linarith⟩
  have h := quartic_rows q hq hq1
  dsimp only at h
  have prod : 0 ≤ q * (1-q) * (2+q) :=
    mul_nonneg (mul_nonneg hq (sub_nonneg.mpr hq1)) (by positivity)
  have small : q * (1-q) * (2+q) ≤ 1 * 1 * (2+1) := by
    have hq' : 0 ≤ 1-q := sub_nonneg.mpr hq1
    gcongr
    linarith
  rw [show 1-q = d by unfold q; ring] at h prod small
  exact T.lower d hd hd1 (r := 1-q*d*(2+q)/4) (μ := 1-q^4/8)
    (by linarith) (by linarith) (by linarith [pow_le_one₀ hq hq1 (n := 4)]) h.1 h.2

theorem capacity_pos (d : ℝ) (hd : 0 ≤ d) (hd1 : d < 1) :
    0 < operationalCapacity d hd hd1.le := by
  have hq := sub_pos.mpr hd1
  have h : 0 < 1-(1-d)^4/8 := by
    linarith [pow_le_one₀ hq.le (sub_le_self 1 hd) (n := 4)]
  have lt : 1-(1-d)^4/8 < 1 := sub_lt_self _ (by positivity)
  exact (div_pos (neg_pos.mpr (Real.log_neg h lt)) (Real.log_pos (by norm_num))).trans_le
    (capacity_quartic_lower d hd hd1.le)

set_option exponentiation.threshold 1024 in
theorem capacity_half_lower :
    23/1000 < operationalCapacity (1/2) (by norm_num) (by norm_num) := by
  let T : Tilt := ⟨2/15, by norm_num, by norm_num, 1/3, by norm_num, by norm_num⟩
  have h := T.lower (1/2) (by norm_num) (by norm_num) (r := 17/20) (μ := 19683/20000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [T, Tilt.base])
    (by norm_num [T, Tilt.base])
  refine lt_of_lt_of_le ?_ h
  have pow : (19683/20000:ℝ)^1000 * 2^23 < 1 := by norm_num
  have e := Real.log_neg (by positivity) pow
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at e
  rw [lt_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  norm_num at e
  linarith

end DeletionCapacity
