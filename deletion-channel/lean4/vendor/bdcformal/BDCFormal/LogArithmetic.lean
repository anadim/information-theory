import BDCFormal.ExponentialBounds

namespace BDCFormal

/-- Rational Taylor inequalities are converted to a real logarithm enclosure. -/
theorem log_enclosure_of_exp (x l u : ℚ) (n : ℕ) (hx : 0 < x) (hn : 0 < n)
    (hlabs : |(l : ℝ)| ≤ 1) (huabs : |(u : ℝ)| ≤ 1)
    (hl : expUpper l n ≤ x) (hu : x ≤ expLower u n) :
    (l : ℝ) ≤ Real.log x ∧ Real.log x ≤ (u : ℝ) := by
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx
  have hlR : (expUpper l n : ℝ) ≤ x := by exact_mod_cast hl
  have huR : (x : ℝ) ≤ expLower u n := by exact_mod_cast hu
  constructor
  · apply Real.exp_le_exp.mp
    rw [Real.exp_log hxR]
    exact (exp_enclosure l n hlabs hn).2.trans hlR
  · apply Real.exp_le_exp.mp
    rw [Real.exp_log hxR]
    exact huR.trans (exp_enclosure u n huabs hn).1

/-- Elementary rational bounds around any positive center. No series remainder
or floating-point operation is needed at runtime. -/
theorem log_near_center (x c l u : ℝ) (hx : 0 < x) (hc : 0 < c)
    (hl : l ≤ Real.log c) (hu : Real.log c ≤ u) :
    l + (x-c)/x ≤ Real.log x ∧ Real.log x ≤ u + (x-c)/c := by
  have hu' := Real.log_le_sub_one_of_pos (div_pos hx hc)
  have hl' := Real.log_le_sub_one_of_pos (div_pos hc hx)
  rw [Real.log_div (ne_of_gt hx) (ne_of_gt hc)] at hu'
  rw [Real.log_div (ne_of_gt hc) (ne_of_gt hx)] at hl'
  have he₀ : (x-c)/x = 1-c/x := by field_simp
  have he₁ : (x-c)/c = x/c-1 := by field_simp
  rw [he₀, he₁]
  constructor <;> linarith

def rationalLogLower (N k : ℕ) (c l : ℚ) : ℚ :=
  k*logTwoLower + l + ((N:ℚ)/2^k-c)/((N:ℚ)/2^k)

def rationalLogUpper (N k : ℕ) (c u : ℚ) : ℚ :=
  k*logTwoUpper + u + ((N:ℚ)/2^k-c)/c

/-- Every choice of exponent and positive center is sound. Their numerical
selection affects tightness only, so the selector itself needs no approximation
assumption. -/
theorem log_nat_enclosure (N k : ℕ) (c l u : ℚ) (hN : 0 < N) (hc : 0 < c)
    (hl : (l : ℝ) ≤ Real.log c) (hu : Real.log c ≤ (u : ℝ)) :
    (rationalLogLower N k c l : ℝ) ≤ Real.log N ∧
      Real.log N ≤ (rationalLogUpper N k c u : ℝ) := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hpow : (0 : ℝ) < 2^k := pow_pos (by norm_num) _
  have h := log_near_center ((N:ℝ)/2^k) c l u (div_pos hn hpow) hcR hl hu
  rw [Real.log_div (ne_of_gt hn) (ne_of_gt hpow), Real.log_pow] at h
  have hlow := mul_le_mul_of_nonneg_left log_two_enclosure.1 (Nat.cast_nonneg k : (0:ℝ) ≤ k)
  have hupp := mul_le_mul_of_nonneg_left log_two_enclosure.2 (Nat.cast_nonneg k : (0:ℝ) ≤ k)
  simp only [rationalLogLower, rationalLogUpper]
  push_cast
  constructor <;> linarith [h.1, h.2]

end BDCFormal
