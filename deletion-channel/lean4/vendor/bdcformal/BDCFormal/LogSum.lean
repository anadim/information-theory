import BDCFormal.LawFunctor

namespace BDCFormal
open Finset

theorem gibbs_term_supported (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hsupport : y = 0 → x = 0) :
    x - y ≤ x * (Real.log x - Real.log y) := by
  by_cases h : y = 0
  · simp [h, hsupport h]
  · exact Law.gibbs_term x y hx (lt_of_le_of_ne hy (Ne.symm h))

/-- Finite log-sum inequality, explicitly including zero fibers. -/
theorem log_sum {ι : Type*} [Fintype ι] (x y : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hsupport : ∀ i, y i = 0 → x i = 0) :
    (∑ i, x i) * (Real.log (∑ i, x i) - Real.log (∑ i, y i)) ≤
      ∑ i, x i * (Real.log (x i) - Real.log (y i)) := by
  let A := ∑ i, x i
  let B := ∑ i, y i
  have ha : 0 ≤ A := sum_nonneg fun i _ => hx i
  have hb : 0 ≤ B := sum_nonneg fun i _ => hy i
  by_cases ha0 : A = 0
  · have hzero (i : ι) : x i = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun j _ => hx j)).mp ha0 i (mem_univ i)
    simp [hzero]
  have hap : 0 < A := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb0 : B ≠ 0 := by
    intro hb0
    have hzero (i : ι) : y i = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun j _ => hy j)).mp hb0 i (mem_univ i)
    apply ha0
    exact sum_eq_zero fun i _ => hsupport i (hzero i)
  have hbp : 0 < B := lt_of_le_of_ne hb (Ne.symm hb0)
  have hscale : 0 < A / B := div_pos hap hbp
  have hterm (i : ι) :
      x i * (Real.log (x i) - Real.log (A / B * y i)) =
      x i * (Real.log (x i) - Real.log (y i)) - x i * Real.log (A / B) := by
    by_cases hxi : x i = 0
    · simp [hxi]
    have hyi : y i ≠ 0 := fun hyi => hxi (hsupport i hyi)
    rw [Real.log_mul (ne_of_gt hscale) hyi]
    ring
  have h := sum_le_sum fun i (_ : i ∈ (univ : Finset ι)) =>
    gibbs_term_supported (x i) (A/B*y i) (hx i) (mul_nonneg hscale.le (hy i))
      (fun hz => hsupport i ((mul_eq_zero.mp hz).resolve_left (ne_of_gt hscale)))
  simp_rw [hterm, sum_sub_distrib, ← mul_sum, ← sum_mul] at h
  change A - (A/B)*B ≤ _ - A*Real.log (A/B) at h
  rw [div_mul_cancel₀ _ hb0, sub_self, Real.log_div ha0 hb0] at h
  change A * (Real.log A - Real.log B) ≤ _
  linarith

namespace Law
variable {α β : Type*} [Fintype α] [Fintype β]

/-- Data processing for KL under its explicit finite support condition. -/
theorem divergence_map_le [DecidableEq β] (P Q : Law α) (f : α → β)
    (hsupport : ∀ a, Q.mass a = 0 → P.mass a = 0) :
    (P.map f).divergence (Q.map f) ≤ P.divergence Q := by
  have hb (b : β) := log_sum
    (fun a => if f a = b then P.mass a else 0)
    (fun a => if f a = b then Q.mass a else 0)
    (fun a => by split; exact P.nonneg a; exact le_rfl)
    (fun a => by split; exact Q.nonneg a; exact le_rfl)
    (fun a => by
      by_cases h : f a = b
      · simpa only [h, ite_true] using hsupport a
      · simp [h])
  have ht (a : α) (b : β) :
      (if f a = b then P.mass a else 0) *
        (Real.log (if f a = b then P.mass a else 0) -
         Real.log (if f a = b then Q.mass a else 0)) =
      if f a = b then P.mass a * (Real.log (P.mass a) - Real.log (Q.mass a)) else 0 := by
    by_cases h : f a = b <;> simp [h]
  have h := sum_le_sum fun b (_ : b ∈ (univ : Finset β)) => hb b
  simp_rw [ht] at h
  rw [sum_comm] at h
  simpa [divergence, map] using h

end Law
end BDCFormal
