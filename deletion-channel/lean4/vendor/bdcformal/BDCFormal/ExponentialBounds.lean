import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace BDCFormal
open Finset

/-- Exact rational Taylor polynomial; this is evaluated with proof-producing arithmetic. -/
def expTaylor (x : ℚ) (n : ℕ) : ℚ := ∑ i ∈ range n, x ^ i / (i.factorial : ℚ)

def expError (x : ℚ) (n : ℕ) : ℚ :=
  |x| ^ n * ((n + 1 : ℚ) / ((n.factorial : ℚ) * n))

def expUpper (x : ℚ) (n : ℕ) : ℚ := expTaylor x n + expError x n
def expLower (x : ℚ) (n : ℕ) : ℚ := expTaylor x n - expError x n

theorem exp_enclosure (x : ℚ) (n : ℕ) (hx : |(x : ℝ)| ≤ 1) (hn : 0 < n) :
    (expLower x n : ℝ) ≤ Real.exp x ∧ Real.exp x ≤ (expUpper x n : ℝ) := by
  have h := Real.exp_bound hx hn
  rw [abs_sub_le_iff] at h
  have hl := h.2
  have hu := h.1
  simp only [expLower, expUpper, expTaylor, expError]
  push_cast
  push_cast at hl hu
  constructor <;> linarith

def logTwoLower : ℚ := 693147180559945309417232121458 / 10^30
def logTwoUpper : ℚ := 693147180559945309417232121459 / 10^30

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem log_two_enclosure : (logTwoLower : ℝ) ≤ Real.log 2 ∧
    Real.log 2 ≤ (logTwoUpper : ℝ) := by
  have hlo := (exp_enclosure logTwoLower 32 (by norm_num [logTwoLower]) (by decide)).2
  have hup := (exp_enclosure logTwoUpper 32 (by norm_num [logTwoUpper]) (by decide)).1
  have hlrat : expUpper logTwoLower 32 ≤ 2 := by
    norm_num [expUpper, expTaylor, expError, logTwoLower, sum_range_succ]
  have hurat : 2 ≤ expLower logTwoUpper 32 := by
    norm_num [expLower, expTaylor, expError, logTwoUpper, sum_range_succ]
  have hlr : (expUpper logTwoLower 32 : ℝ) ≤ 2 := by exact_mod_cast hlrat
  have hur : (2 : ℝ) ≤ (expLower logTwoUpper 32 : ℝ) := by exact_mod_cast hurat
  constructor
  · apply (Real.exp_le_exp).mp
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact hlo.trans hlr
  · apply (Real.exp_le_exp).mp
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact hur.trans hup

/-- A rational exponential upper bound gives a Kraft summand bound for an exact
dyadic code length. The logarithm enclosure is proved, not imported from Python. -/
theorem code_factor_upper (w u : ℚ) (hw : 0 ≤ w) (hw3 : w ≤ 3)
    (hu : expUpper (-w * logTwoLower / 4) 32 ≤ u) :
    Real.exp (-(w : ℝ) * Real.log 2) ≤ (u : ℝ)^4 := by
  have hwR : (0 : ℝ) ≤ w := by exact_mod_cast hw
  have hwR3 : (w : ℝ) ≤ 3 := by exact_mod_cast hw3
  have hx : |(((-w * logTwoLower / 4 : ℚ) : ℝ))| ≤ 1 := by
    push_cast
    norm_num [logTwoLower, abs_le]
    constructor <;> linarith
  have he := (exp_enclosure (-w * logTwoLower / 4) 32 hx (by decide)).2
  have hur : (expUpper (-w * logTwoLower / 4) 32 : ℝ) ≤ u := by exact_mod_cast hu
  have h := he.trans hur
  have hpow := pow_le_pow_left₀ (Real.exp_pos _).le h 4
  calc
    Real.exp (-(w : ℝ) * Real.log 2)
        ≤ Real.exp (-(w : ℝ) * (logTwoLower : ℝ)) := by
          apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonpos_left log_two_enclosure.1 (neg_nonpos.mpr hwR)
    _ = (Real.exp (((-w * logTwoLower / 4 : ℚ) : ℝ)))^4 := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    _ ≤ (u : ℝ)^4 := hpow

theorem exp_scaled_enclosure (x l u : ℚ) (k : ℕ)
    (hx : |(x : ℝ)| ≤ 1) (hl0 : 0 ≤ l)
    (hl : l ≤ expLower x 32) (hu : expUpper x 32 ≤ u) :
    (l : ℝ)^k ≤ Real.exp ((k : ℝ)*(x : ℝ)) ∧
    Real.exp ((k : ℝ)*(x : ℝ)) ≤ (u : ℝ)^k := by
  have he := exp_enclosure x 32 hx (by decide)
  have hlr : (l : ℝ) ≤ expLower x 32 := by exact_mod_cast hl
  have hur : (expUpper x 32 : ℝ) ≤ u := by exact_mod_cast hu
  have hlr0 : (0 : ℝ) ≤ l := by exact_mod_cast hl0
  rw [Real.exp_nat_mul]
  exact ⟨pow_le_pow_left₀ hlr0 (hlr.trans he.1) k,
    pow_le_pow_left₀ (Real.exp_pos _).le (he.2.trans hur) k⟩

end BDCFormal
