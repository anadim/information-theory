import BDCFormal.FiniteEntropy

namespace BDCFormal
open Finset

namespace Law
variable {α : Type*} [Fintype α]

noncomputable def blend (P Q : Law α) (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) : Law α where
  mass i := d*P.mass i + (1-d)*Q.mass i
  nonneg i := add_nonneg (mul_nonneg hd (P.nonneg i))
    (mul_nonneg (by linarith) (Q.nonneg i))
  total := by simp only [sum_add_distrib, ← mul_sum, P.total, Q.total]; ring

/-- Entropy concavity includes the boundary of the probability simplex. -/
theorem entropy_blend (P Q : Law α) (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    d*P.entropy + (1-d)*Q.entropy ≤ (P.blend Q d hd hd1).entropy := by
  simp only [entropy_eq_negMulLog, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  exact Real.concaveOn_negMulLog.2 (P.nonneg i) (Q.nonneg i) hd
    (by linarith) (by ring)

end Law

def shift (c : Bool) (i : Fin 64) : Fin 64 :=
  ⟨(2*i.val + if c then 1 else 0) % 64, Nat.mod_lt _ (by decide)⟩

/-- Backward context filter, including the actual many-to-one context shift. -/
noncomputable def contextFilter (μ : Law (Fin 64)) (c : Bool)
    (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) : Law (Fin 64) :=
  μ.blend (μ.map (shift c)) d hd hd1

/-- Adjoint identity. In particular the shift direction and weights are fixed. -/
theorem filter_adjoint (μ : Law (Fin 64)) (c : Bool)
    (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) (v : Fin 64 → ℝ) :
    ∑ i, (contextFilter μ c d hd hd1).mass i*v i =
    ∑ i, μ.mass i*(d*v i + (1-d)*v (shift c i)) := by
  simp only [contextFilter, Law.blend, add_mul, sum_add_distrib]
  simp_rw [mul_assoc, ← mul_sum]
  rw [Law.map_expectation]
  simp_rw [mul_add, sum_add_distrib]
  congr 1 <;> { rw [mul_sum]; apply sum_congr rfl; intro i _; ring }

/-- The Jensen--Shannon subtraction is nonnegative, with no positivity assumption. -/
theorem filter_entropy_gap_nonneg (μ : Law (Fin 64)) (c : Bool)
    (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) :
    0 ≤ (contextFilter μ c d hd hd1).entropy -
      (d*μ.entropy + (1-d)*(μ.map (shift c)).entropy) :=
  sub_nonneg.mpr (μ.entropy_blend (μ.map (shift c)) d hd hd1)

/-- Strict interior lower bound propagates from the deletion branch alone. -/
theorem filter_mass_lower (μ : Law (Fin 64)) (c : Bool)
    (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1) (ε : ℝ) (hμ : ∀ i, ε ≤ μ.mass i) (i : Fin 64) :
    d*ε ≤ (contextFilter μ c d hd hd1).mass i := by
  have h := mul_le_mul_of_nonneg_left (hμ i) hd
  have hnn := mul_nonneg (show 0 ≤ 1-d by linarith) ((μ.map (shift c)).nonneg i)
  change d*ε ≤ d*μ.mass i + (1-d)*(μ.map (shift c)).mass i
  linarith

end BDCFormal
