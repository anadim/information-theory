module

public import K2.Catalogue.Gate
public import K2.Catalogue.Moment

@[expose] public section

/-! Choosing all nonzero targets, after fixing all the chart permutations. -/

open Finset Matrix
open scoped Classical Matrix.Norms.L2Operator
noncomputable section

namespace K2.Catalogue

def price (K J : Type) [Fintype K] [Fintype J] : ℝ :=
  (Real.sqrt (Fintype.card K) * Real.sqrt (Fintype.card J))⁻¹

variable {K V J : Type} [Fintype K] [Fintype J]

theorem price_sq (K J : Type) [Fintype K] [Fintype J] :
    price K J ^ 2 = ((Fintype.card K : ℝ) * Fintype.card J)⁻¹ := by
  rw [price, inv_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]

theorem price_cube (hp : Fintype.card K = Fintype.card J ^ 3) :
    price K J = ((Fintype.card J : ℝ)^2)⁻¹ := by
  rw [price, hp, Nat.cast_pow, ← Real.sqrt_mul (by positivity),
      show (Fintype.card J : ℝ)^3 * Fintype.card J = ((Fintype.card J : ℝ)^2)^2 by ring,
      Real.sqrt_sq (by positivity)]

theorem price_mean (hp : Fintype.card K = Fintype.card J ^ 3) (ht : 2 ≤ Fintype.card J) :
    ((Fintype.card K : ℝ) - 1)⁻¹ ≤ price K J := by
  have ht' : 2 ≤ (Fintype.card J : ℝ) := by exact_mod_cast ht
  rw [price_cube hp, hp, Nat.cast_pow, ← one_div, ← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [mul_nonneg (show 0 ≤ (Fintype.card J : ℝ) - 2 by linarith)
    (sq_nonneg (Fintype.card J : ℝ))]

theorem price_scale [Nonempty K] [Nonempty J] :
    Real.sqrt (Fintype.card J) * price K J = (Real.sqrt (Fintype.card K))⁻¹ := by
  unfold price
  field_simp

namespace Pairing

variable [Field K] [AddCommGroup V] [Module K V] [Fintype V] [DecidableEq V]
  (B : Pairing K V)

def mean (H : Equiv.Perm V) : Matrix V V ℝ :=
  (-((Fintype.card K : ℝ) - 1)⁻¹) • B.gate H 0

def centered (H : Equiv.Perm V) (t : Target K) := B.gate H t.val - B.mean H

omit [DecidableEq V] in
theorem centered_sum (H : Equiv.Perm V) : ∑ t, B.centered H t = 0 := by
  have h := B.gate_sum H
  rw [split_targets] at h
  have hp : 1 < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.one_lt_card
  unfold centered
  rw [sum_sub_distrib, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, target_card, mean,
    smul_smul, mul_neg, mul_inv_cancel₀ (sub_pos.mpr hp).ne', neg_smul, one_smul, sub_neg_eq_add]
  exact h

theorem mean_le (H : Equiv.Perm V) (hp : Fintype.card K = Fintype.card J^3)
    (ht : 2 ≤ Fintype.card J) : ‖B.mean H‖ ≤ price K J := by
  have hp' : 1 < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.one_lt_card
  rw [mean, norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hp'.le))]
  exact (mul_le_of_le_one_right (inv_nonneg.mpr (sub_nonneg.mpr hp'.le)) (B.zero_norm H)).trans
    (price_mean hp ht)

theorem choose_targets_sharp [Nonempty J] (H : J → Equiv.Perm V)
    (hp : Fintype.card K = Fintype.card J^3) (ht : 2 ≤ Fintype.card J)
    {d : ℕ} (hd : 0 < d) (hV : Fintype.card V = 2^(4*d)) :
    ∃ θ : J → Target K,
      ‖(Fintype.card J : ℝ)⁻¹ • (∑ j, B.gate (H j) (θ j).val)‖ ≤ (8 * d + 1 : ℝ) * price K J := by
  let _ : Nonempty (Target K) := ⟨⟨1,one_ne_zero⟩⟩
  have hc : 0 < price K J := by unfold price; positivity
  have hscale := price_scale (K := K) (J := J)
  have h₁ : price K J ≤ (Real.sqrt (Fintype.card K))⁻¹ := by
    rw [← hscale]
    exact le_mul_of_one_le_left hc.le (Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos))
  have hh (j : J) (t : Target K) : (B.centered (H j) t).IsHermitian :=
    (B.hermitian _ _).sub ((B.hermitian _ _).smul (by simp [IsSelfAdjoint]))
  have hb (j : J) (t : Target K) :
      ‖B.centered (H j) t‖ ≤ 2 * (Real.sqrt (Fintype.card K))⁻¹ := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans
      (add_le_add (B.individual_norm _ _) ((B.mean_le _ hp ht).trans h₁))
  obtain ⟨θ,hθ⟩ := exists_small_sum (fun j => B.centered (H j))
    (fun j => B.centered_sum _) hh (by positivity) hb hd hV
  have hmean : ‖∑ j, B.mean (H j)‖ ≤ Fintype.card J * price K J := by
    apply (norm_sum_le _ _).trans
    simpa using sum_le_sum (s := univ) (fun j _ => B.mean_le (H j) hp ht)
  have hsum : (∑ j, B.gate (H j) (θ j).val) =
      (∑ j, B.centered (H j) (θ j)) + ∑ j, B.mean (H j) := by
    rw [← sum_add_distrib]
    simp [centered]
  refine ⟨θ, ?_⟩
  rw [hsum, norm_smul, Real.norm_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add hθ hmean)) (by positivity : 0 ≤ (Fintype.card J : ℝ)⁻¹)).trans
  rw [← hscale]
  rw [show 4 * (d:ℝ) * Real.sqrt (Fintype.card J) *
      (2 * (Real.sqrt (Fintype.card J) * price K J)) =
      8 * d * Real.sqrt (Fintype.card J)^2 * price K J by ring,
    Real.sq_sqrt (by positivity)]
  apply le_of_eq
  field_simp

theorem choose_targets [Nonempty J] (H : J → Equiv.Perm V)
    (hp : Fintype.card K = Fintype.card J^3) (ht : 2 ≤ Fintype.card J)
    {d : ℕ} (hd : 0 < d) (hV : Fintype.card V = 2^(4*d)) :
    ∃ θ : J → Target K,
      ‖(Fintype.card J : ℝ)⁻¹ • (∑ j, B.gate (H j) (θ j).val)‖ ≤ 100 * (d:ℝ)^2 * price K J := by
  obtain ⟨θ,hθ⟩ := B.choose_targets_sharp H hp ht hd hV
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  exact ⟨θ,hθ.trans (mul_le_mul_of_nonneg_right (by nlinarith) (by unfold price; positivity))⟩

theorem norm_catalogue {L : Type} [Nonempty J] (H : L → J → Equiv.Perm V)
    (hp : Fintype.card K = Fintype.card J^3) (ht : 2 ≤ Fintype.card J)
    {d : ℕ} (hd : 0 < d) (hV : Fintype.card V = 2^(4*d)) :
    ∃ θ : L → J → Target K, ∀ l,
      (∀ j, ‖B.gate (H l j) (θ l j).val‖ ≤ (Real.sqrt (Fintype.card K))⁻¹) ∧
      ‖(Fintype.card J : ℝ)⁻¹ • (∑ j, B.gate (H l j) (θ l j).val)‖ ≤ 100 * (d:ℝ)^2 * price K J := by
  choose θ h using fun l => B.choose_targets (H l) hp ht hd hV
  exact ⟨θ, fun l => ⟨fun j => B.individual_norm _ _, h l⟩⟩

end Pairing

#print axioms Pairing.norm_catalogue

end K2.Catalogue
