import BDCFormal.FiniteProbability

namespace BDCFormal
open Finset
namespace Law
variable {α β : Type*} [Fintype α] [Fintype β]

noncomputable def joint (P : Law α) (K : α → Law β) : Law (α × β) where
  mass ab := P.mass ab.1 * (K ab.1).mass ab.2
  nonneg ab := mul_nonneg (P.nonneg ab.1) ((K ab.1).nonneg ab.2)
  total := by
    rw [Fintype.sum_prod_type]
    simp_rw [← mul_sum, (K _).total, mul_one]
    exact P.total

theorem entropy_eq_negMulLog (P : Law α) : P.entropy = ∑ a, Real.negMulLog (P.mass a) := by
  simp only [entropy, Real.negMulLog, neg_mul, sum_neg_distrib]

/-- Exact finite entropy chain rule, valid even when some masses vanish. -/
theorem entropy_joint (P : Law α) (K : α → Law β) :
    (P.joint K).entropy = P.entropy + ∑ a, P.mass a * (K a).entropy := by
  simp only [entropy_eq_negMulLog, joint, Fintype.sum_prod_type, Real.negMulLog_mul,
    sum_add_distrib, ← sum_mul, ← mul_sum, (K _).total, one_mul]

theorem map_mass_ge [DecidableEq β] (P : Law α) (f : α → β) (a : α) :
    P.mass a ≤ (P.map f).mass (f a) := by
  have h := Finset.single_le_sum
    (s := (univ : Finset α)) (f := fun b => if f b = f a then P.mass b else 0)
    (fun b _ => by split; exact P.nonneg b; exact le_rfl) (mem_univ a)
  simpa [map] using h

/-- A deterministic statistic cannot have more entropy than its underlying variable. -/
theorem entropy_map_le [DecidableEq β] (P : Law α) (f : α → β) :
    (P.map f).entropy ≤ P.entropy := by
  have h := map_expectation P f (fun b => Real.log ((P.map f).mass b))
  unfold entropy
  rw [h]
  apply neg_le_neg
  apply sum_le_sum
  intro a _
  by_cases ha : P.mass a = 0
  · simp [ha]
  have hp : 0 < P.mass a := lt_of_le_of_ne (P.nonneg a) (Ne.symm ha)
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hp (map_mass_ge P f a)) (P.nonneg a)

/-- Unconditional entropy decomposition for a deterministic finite observation. -/
theorem information_deterministic_decomposition [DecidableEq β]
    (P : Law α) (f : α → β) :
    P.entropy = (P.map f).entropy + (P.entropy - (P.map f).entropy) := by ring

theorem deterministic_conditional_entropy_nonneg [DecidableEq β]
    (P : Law α) (f : α → β) : 0 ≤ P.entropy - (P.map f).entropy :=
  sub_nonneg.mpr (entropy_map_le P f)

end Law
end BDCFormal
