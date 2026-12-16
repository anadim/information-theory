import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
Finite probability laws with real masses. Entropy and divergence are in nats;
division by `Real.log 2` converts to bits. No numerical or channel premise is an axiom.
-/
namespace BDCFormal

open Finset

structure Law (α : Type*) [Fintype α] where
  mass : α → ℝ
  nonneg : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1

namespace Law
variable {α β : Type*} [Fintype α] [Fintype β]

noncomputable def point [DecidableEq α] (a : α) : Law α where
  mass b := if b = a then 1 else 0
  nonneg b := by split <;> norm_num
  total := by simp

theorem mass_le_one (P : Law α) (a : α) : P.mass a ≤ 1 := by
  rw [← P.total]
  exact single_le_sum (fun b _ => P.nonneg b) (mem_univ a)

noncomputable def map [DecidableEq β] (f : α → β) (P : Law α) : Law β where
  mass b := ∑ a, if f a = b then P.mass a else 0
  nonneg b := sum_nonneg fun a _ => by split; exact P.nonneg a; exact le_rfl
  total := by
    rw [sum_comm]
    simpa using P.total

theorem map_expectation [DecidableEq β] (P : Law α) (f : α → β) (g : β → ℝ) :
    ∑ b, (P.map f).mass b * g b = ∑ a, P.mass a * g (f a) := by
  simp only [map, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp [ite_mul]

noncomputable def mix (P : Law α) (K : α → Law β) : Law β where
  mass b := ∑ a, P.mass a * (K a).mass b
  nonneg b := sum_nonneg fun a _ => mul_nonneg (P.nonneg a) ((K a).nonneg b)
  total := by
    rw [sum_comm]
    simp_rw [← mul_sum, (K _).total, mul_one]
    exact P.total

noncomputable def entropy (P : Law α) : ℝ := -∑ a, P.mass a * Real.log (P.mass a)

noncomputable def crossEntropy (P Q : Law α) : ℝ :=
  -∑ a, P.mass a * Real.log (Q.mass a)

/-- This real-valued definition is used only when the comparison law is positive.
Without that hypothesis it is not an extended-real KL divergence. -/
noncomputable def divergence (P Q : Law α) : ℝ :=
  ∑ a, P.mass a * (Real.log (P.mass a) - Real.log (Q.mass a))

theorem divergence_eq (P Q : Law α) :
    P.divergence Q = P.crossEntropy Q - P.entropy := by
  simp only [divergence, crossEntropy, entropy, mul_sub, sum_sub_distrib]
  ring

/-- The pointwise Gibbs inequality, including zero mass in the first law. -/
theorem gibbs_term (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) :
    x - y ≤ x * (Real.log x - Real.log y) := by
  by_cases hx0 : x = 0
  · subst x; simp; linarith
  have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hy hxp)
  rw [Real.log_div (ne_of_gt hy) hx0] at hlog
  have hm := mul_le_mul_of_nonneg_left hlog hx
  have heq : x * (y / x - 1) = y - x := by field_simp
  rw [heq] at hm
  nlinarith

theorem divergence_nonneg (P Q : Law α) (hQ : ∀ a, 0 < Q.mass a) :
    0 ≤ P.divergence Q := by
  have h := sum_le_sum fun a (_ : a ∈ univ) => gibbs_term _ _ (P.nonneg a) (hQ a)
  simpa only [sum_sub_distrib, P.total, Q.total, sub_self, divergence] using h

theorem entropy_le_crossEntropy (P Q : Law α) (hQ : ∀ a, 0 < Q.mass a) :
    P.entropy ≤ P.crossEntropy Q := by
  have h := divergence_nonneg P Q hQ
  rw [divergence_eq] at h
  linarith

theorem entropy_nonneg (P : Law α) : 0 ≤ P.entropy := by
  apply neg_nonneg.mpr
  apply sum_nonpos
  intro a _
  exact mul_nonpos_of_nonneg_of_nonpos (P.nonneg a)
    (Real.log_nonpos (P.nonneg a) (P.mass_le_one a))

end Law

/-- Finite mutual information, defined by output entropy minus conditional entropy. -/
noncomputable def mutualInformation {α β : Type*} [Fintype α] [Fintype β]
    (P : Law α) (K : α → Law β) : ℝ :=
  (P.mix K).entropy - ∑ a, P.mass a * (K a).entropy

/-- Exact dual identity for an arbitrary finite channel; no capacity reduction is assumed. -/
theorem dual_identity {α β : Type*} [Fintype α] [Fintype β]
    (P : Law α) (K : α → Law β) (Q : Law β) :
    ∑ a, P.mass a * (K a).divergence Q =
      mutualInformation P K + (P.mix K).divergence Q := by
  have hcross : ∑ a, P.mass a * (K a).crossEntropy Q = (P.mix K).crossEntropy Q := by
    simp only [Law.crossEntropy, mul_neg, sum_neg_distrib]
    congr 1
    simp only [Law.mix, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    apply sum_congr rfl
    intro a _
    ring
  simp only [Law.divergence_eq, mul_sub, sum_sub_distrib, hcross, mutualInformation]
  ring

/-- Finite-channel dual bound for every input law. The positive test law is the only
support hypothesis; no convergence or optimizer premise appears. -/
theorem finite_dual_bound {α β : Type*} [Fintype α] [Fintype β]
    (P : Law α) (K : α → Law β) (Q : Law β) (hQ : ∀ b, 0 < Q.mass b)
    (v : ℝ) (hv : ∀ a, (K a).divergence Q ≤ v) : mutualInformation P K ≤ v := by
  have hnonneg := Law.divergence_nonneg (P.mix K) Q hQ
  have hsum := sum_le_sum fun a (_ : a ∈ univ) =>
    mul_le_mul_of_nonneg_left (hv a) (P.nonneg a)
  rw [← sum_mul, P.total, one_mul, dual_identity] at hsum
  linarith

end BDCFormal
