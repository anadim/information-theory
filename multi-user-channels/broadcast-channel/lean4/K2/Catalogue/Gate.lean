module

public import Mathlib

@[expose] public section

/-! Scalar gates. Summing Gram matrices over all targets replaces the Walsh
calculation: nonzero targets have equal Grams and the omitted Gram is positive. -/

open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator RealInnerProductSpace
noncomputable section

namespace K2.Catalogue

variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Fintype V]

abbrev Target (K : Type) [Zero K] := {t : K // t ≠ 0}

structure Pairing (K V : Type) [Field K] [AddCommGroup V] [Module K V] where
  form : V →ₗ[K] V →ₗ[K] K
  symm : ∀ x y, form x y = form y x
  full : ∀ y, y ≠ 0 → ∃ x, form x y ≠ 0

namespace Pairing

variable (B : Pairing K V)

def hit (H : Equiv.Perm V) (t : K) (x y : V) : ℝ :=
  if B.form (H x) (H y) = t then 1 else 0

def gate (H : Equiv.Perm V) (t : K) : Matrix V V ℝ :=
  Matrix.of fun x y =>
    (B.hit H t x y - (Fintype.card K : ℝ)⁻¹) / Real.sqrt (Fintype.card V)

theorem hermitian (H : Equiv.Perm V) (t : K) : (B.gate H t).IsHermitian := by
  ext x y
  simp [gate, hit, B.symm (H y) (H x)]

/-- A nonzero second argument makes each field value equally frequent. -/
theorem balanced (y : V) (hy : y ≠ 0) (t : K) :
    (∑ x, if B.form x y = t then (1:ℝ) else 0) =
      (Fintype.card V : ℝ) / Fintype.card K := by
  obtain ⟨v,hv⟩ := B.full y hy
  have ht (u : K) :
      (∑ x, if B.form x y = t then (1:ℝ) else 0) =
      ∑ x, if B.form x y = u then (1:ℝ) else 0 := by
    apply Fintype.sum_equiv (Equiv.addRight (((u-t) / B.form v y) • v))
    intro x
    have he : B.form (x + ((u-t) / B.form v y) • v) y = B.form x y + (u-t) := by
      simp [div_mul_cancel₀ _ hv]
    have hf : B.form (x + ((u-t) / B.form v y) • v) y = u ↔ B.form x y = t := by
      rw [he]; constructor <;> intro h <;> linear_combination h
    simp only [Equiv.coe_addRight, hf]
  rw [eq_div_iff (by positivity), mul_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  calc
    _ = ∑ u : K, ∑ x, if B.form x y = u then (1:ℝ) else 0 :=
      sum_congr rfl (fun u _ => ht u)
    _ = _ := by rw [sum_comm]; simp

theorem hit_sum (H : Equiv.Perm V) (t : Target K) :
    (∑ y, ∑ x, B.hit H t.val x y) =
      ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) / Fintype.card K) := by
  have hw (y : V) : (∑ x, B.hit H t.val x y) =
      if H y = 0 then 0 else (Fintype.card V : ℝ) / Fintype.card K := by
    by_cases h : H y = 0
    · simp [hit,h,Ne.symm t.prop]
    · rw [ite_eq_right h, ← B.balanced _ h]
      exact Equiv.sum_comp H (fun x => if B.form x (H y) = t.val then (1:ℝ) else 0)
  simp_rw [hw]
  rw [Equiv.sum_comp H (fun y => if y = 0 then 0 else (Fintype.card V : ℝ) / Fintype.card K)]
  have h (y : V) : (if y = 0 then 0 else (Fintype.card V : ℝ) / Fintype.card K) =
      (Fintype.card V : ℝ) / Fintype.card K -
        (if y = 0 then (Fintype.card V : ℝ) / Fintype.card K else 0) := by split <;> simp
  simp_rw [h]
  rw [sum_sub_distrib]
  simp
  ring

theorem gate_sum (H : Equiv.Perm V) : ∑ t, B.gate H t = 0 := by
  ext x y
  simp only [Matrix.sum_apply, gate, Matrix.of_apply, hit, ← sum_div, sum_sub_distrib]
  simp [Fintype.card_ne_zero]

private theorem delta_dot (u v : K) (q : ℝ) :
    (∑ t : K, (((if u = t then 1 else 0) - (Fintype.card K : ℝ)⁻¹) / q) *
      (((if v = t then 1 else 0) - (Fintype.card K : ℝ)⁻¹) / q)) =
      ((if u = v then 1 else 0) - (Fintype.card K : ℝ)⁻¹) / q^2 := by
  simp only [div_mul_div_comm, ← sum_div, mul_sub, sub_mul, sum_sub_distrib, ← sum_mul,
    ← mul_sum, sq]
  congr 1
  simp [Fintype.card_ne_zero]

variable [DecidableEq V]

theorem gram_sum (H : Equiv.Perm V) :
    ∑ t, (B.gate H t)ᴴ * B.gate H t =
      (1 - (Fintype.card K : ℝ)⁻¹) • (1 : Matrix V V ℝ) := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, star_trivial, gate, hit,
    Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  rw [sum_comm]
  simp_rw [delta_dot]
  rw [← sum_div, Real.sq_sqrt (by positivity), sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  by_cases h : x = y
  · subst y
    simp
    field_simp
  · have hn : H x - H y ≠ 0 := sub_ne_zero.mpr (fun e => h (H.injective e))
    have hb := (Equiv.sum_comp H
      (fun z => if B.form z (H x - H y) = 0 then (1:ℝ) else 0)).trans (B.balanced _ hn 0)
    simp only [map_sub, sub_eq_zero] at hb
    rw [hb, ite_eq_right h, div_eq_mul_inv (Fintype.card V : ℝ), sub_self, zero_div, mul_zero]

omit [DecidableEq V] in
theorem gram_eq (H : Equiv.Perm V) (t u : Target K) :
    (B.gate H t.val)ᴴ * B.gate H t.val = (B.gate H u.val)ᴴ * B.gate H u.val := by
  let e := H.trans ((LinearEquiv.smulOfNeZero K V (u.val/t.val)
    (div_ne_zero u.prop t.prop)).toEquiv.trans H.symm)
  have hm (x : V) : H (e x) = (u.val/t.val) • H x :=
    H.apply_symm_apply _
  have hc (r : K) : u.val / t.val * r = u.val ↔ r = t.val := by
    rw [div_mul_eq_mul_div, div_eq_iff t.prop]
    exact mul_right_inj' u.prop
  have he (x y : V) : B.gate H u.val (e x) y = B.gate H t.val x y := by
    simp [gate,hit,hm,hc]
  ext x y
  rw [Matrix.mul_apply, Matrix.mul_apply]
  apply Fintype.sum_equiv e
  intro i
  simp only [conjTranspose_apply, he]

end Pairing

theorem target_card (K : Type) [Field K] [Fintype K] :
    (Fintype.card (Target K) : ℝ) = Fintype.card K - (1:ℝ) := by
  have h : Fintype.card (Target K) + 1 = Fintype.card K := by
    simp [Target, Nat.sub_add_cancel Fintype.card_pos]
  exact eq_sub_of_add_eq (by exact_mod_cast h)

theorem split_targets {A : Type} [AddCommMonoid A] (f : K → A) :
    ∑ t : K, f t = (∑ t : Target K, f t.val) + f 0 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun t => t ≠ 0)]
  congr 1
  let a : {t : K // ¬t ≠ 0} := ⟨0, by simp⟩
  rw [sum_eq_single a]
  · intro i _ hi
    exact (hi (Subtype.ext (not_not.mp i.prop))).elim
  · simp

namespace Pairing

variable [DecidableEq V] (B : Pairing K V)

theorem gram_split (H : Equiv.Perm V) (t : Target K) :
    (Fintype.card K - (1:ℝ)) • ((B.gate H t.val)ᴴ * B.gate H t.val) +
      (B.gate H 0)ᴴ * B.gate H 0 = (1 - (Fintype.card K : ℝ)⁻¹) • (1 : Matrix V V ℝ) := by
  rw [← B.gram_sum, split_targets]
  have h (s : Target K) := B.gram_eq H s t
  congr 1
  simp_rw [h]
  rw [sum_const, card_univ, ← target_card, Nat.cast_smul_eq_nsmul]

theorem gram_energy (H : Equiv.Perm V) (t : Target K) (x : EuclideanSpace ℝ V) :
    (Fintype.card K - (1:ℝ)) * ‖toEuclideanCLM (𝕜 := ℝ) (B.gate H t.val) x‖^2 +
      ‖toEuclideanCLM (𝕜 := ℝ) (B.gate H 0) x‖^2 =
      (1 - (Fintype.card K : ℝ)⁻¹) * ‖x‖^2 := by
  have h := congrArg (fun A => ⟪toEuclideanCLM (𝕜 := ℝ) A x, x⟫) (B.gram_split H t)
  simp only [← star_eq_conjTranspose, map_add, map_smul, map_mul, map_star, map_one,
    _root_.add_apply, _root_.smul_apply, mul_apply_eq_comp,
    one_apply_eq_self, inner_add_left, real_inner_smul_left,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq] at h
  exact h

theorem individual_norm (H : Equiv.Perm V) (t : Target K) :
    ‖B.gate H t.val‖ ≤ (Real.sqrt (Fintype.card K))⁻¹ := by
  have hp : 1 < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hp' : 0 < (Fintype.card K : ℝ) - 1 := sub_pos.mpr hp
  rw [Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
  apply (mul_le_mul_iff_right₀ hp').mp
  exact ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq (B.gram_energy H t x)).trans_eq
    (by field_simp)

theorem zero_norm (H : Equiv.Perm V) : ‖B.gate H 0‖ ≤ 1 := by
  have hp : 1 < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.one_lt_card
  rw [Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact ((le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hp.le) (sq_nonneg _))).trans_eq
    (B.gram_energy H ⟨1,one_ne_zero⟩ x)).trans
    (mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ (by positivity)))

end Pairing

#print axioms Pairing.individual_norm
#print axioms Pairing.hit_sum

end K2.Catalogue
