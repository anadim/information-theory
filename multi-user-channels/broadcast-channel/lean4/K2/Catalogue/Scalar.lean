module

public import K2.Catalogue.Ports
public import K2.Catalogue.Norm

@[expose] public section

/-! Private coins are averaged in the rational one-use table. On an honest
edge the two fractions are equal, but the coins are still independent. -/

open Finset Matrix
open scoped Classical
noncomputable section

namespace K2.Catalogue

set_option synthInstance.maxSize 512

def benchmark (c : ℝ) (g : ℕ) : ℝ := c ^ (2*g) / 2 ^ (g+1)

theorem benchmark_le {N : ℕ} (hN : 2 ≤ N) (c : ℝ) (g n : ℕ) :
    benchmark c g ^ n ≤
      (2:ℝ)⁻¹ ^ n * ((1 - (N:ℝ)⁻¹) * c^2) ^ (g*n) := by
  have h : (2:ℝ)⁻¹ ≤ 1 - (N:ℝ)⁻¹ := by
    have hh : 2 ≤ (N:ℝ) := by exact_mod_cast hN
    have hi := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) hh
    rw [one_div, one_div] at hi
    linarith
  calc
    _ = (2:ℝ)⁻¹ ^ n * ((2:ℝ)⁻¹ * c^2) ^ (g*n) := by
      rw [pow_mul ((2:ℝ)⁻¹ * c^2), ← mul_pow, mul_pow _ _ g, ← pow_mul, benchmark,
        pow_succ, inv_pow, div_eq_mul_inv]
      simp only [mul_inv]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right h (sq_nonneg _)) _) (by positivity)

namespace Pairing

variable {K H J L : Type} [Field K] [Fintype K] [AddCommGroup H] [Module K H]
    [Fintype J] [Nonempty J] (B : Pairing K (H × H))
    (U : L → J → Equiv.Perm (H × H)) (θ : L → J → Target K)

def successes (l : L) (x y : H × H) : Finset J :=
  univ.filter fun j => B.form (U l j x) (U l j y) = (θ l j).val

def scalar : PortTest L H where
  pay l x y := ((B.successes U θ l x y).card : ℚ) / Fintype.card J
  nonneg _ _ _ := by positivity
  le_one l x y := (div_le_one (by positivity)).mpr (by
    exact_mod_cast card_le_univ (B.successes U θ l x y))

omit [Nonempty J] [Fintype K] in
theorem total_hits (l : L) (x y : H × H) :
    (∑ j, B.hit (U l j) (θ l j).val x y) = ((B.successes U θ l x y).card : ℝ) := by
  unfold hit successes
  rw [sum_boole]

omit [Fintype K] in
theorem scalar_pay (l : L) (x y : H × H) :
    ((B.scalar U θ).pay l x y : ℝ) =
      (∑ j, B.hit (U l j) (θ l j).val x y) / Fintype.card J := by
  rw [B.total_hits]
  simp [scalar]

variable [Fintype H]

theorem scalar_entry (l : L) (x y : H × H) :
    ((B.scalar U θ).pay l x y : ℝ) = (Fintype.card K : ℝ)⁻¹ +
      Real.sqrt (Fintype.card (H × H)) *
        (((Fintype.card J : ℝ)⁻¹ • (∑ j, B.gate (U l j) (θ l j).val)) x y) := by
  rw [scalar_pay, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  simp only [gate, Matrix.of_apply, ← sum_div, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  field_simp
  ring

omit [Fintype K] [Fintype H] in
/-- Keep only the diagonal of the two independent private-index choices. -/
theorem coin_diagonal (l : L) (x y : H × H) :
    (∑ j, B.hit (U l j) (θ l j).val x y) / (Fintype.card J : ℝ)^2 ≤
      ((B.scalar U θ).pay l x y : ℝ)^2 := by
  rw [scalar_pay, div_pow, total_hits]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  generalize (B.successes U θ l x y).card = k
  exact_mod_cast (show k ≤ k^2 by nlinarith [Nat.le_mul_self k])

theorem edge_mean (l : L) :
    (1 - (Fintype.card (H × H) : ℝ)⁻¹) * price K J ^ 2 ≤
      avg (fun t : Trial H => ((B.scalar U θ).pay l t.1 t.2 : ℝ)^2) := by
  refine le_trans ?_ (avg_mono fun t : Trial H => B.coin_diagonal U θ l t.1 t.2)
  have hs (j : J) : (∑ t : Trial H, B.hit (U l j) (θ l j).val t.1 t.2) =
      ((Fintype.card (H × H) : ℝ) - 1) * ((Fintype.card (H × H) : ℝ) / Fintype.card K) := by
    rw [Fintype.sum_prod_type_right]
    exact B.hit_sum _ _
  rw [avg, ← sum_div, sum_comm]
  simp_rw [hs]
  rw [sum_const, card_univ, nsmul_eq_mul, price_sq,
    show Fintype.card (Trial H) = Fintype.card (H × H) * Fintype.card (H × H)
      from Fintype.card_prod _ _, Nat.cast_mul]
  apply le_of_eq
  field_simp

end Pairing

variable {K H J G C V : Type} [Field K] [Fintype K] [AddCommGroup H] [Module K H]
    [Fintype J] [Nonempty J] [Fintype H] [Fintype G] [Fintype C] [Nonempty C] [Fintype V]
    {D : ℕ}

theorem honest_benchmark (B : Pairing K (H × H)) (U : Label G C D → J → Equiv.Perm (H × H))
    (θ : Label G C D → J → Target K) (P : G → Equiv.Perm V)
    (test : (↥(words G D) → Prop) → Prop)
    (hy : ∀ i, test (fun w => path P w.val i = i))
    (hc : 4 * (words G D).card ≤ Fintype.card C) (hH : 2 ≤ Fintype.card (H × H)) :
    benchmark (price K J) (Fintype.card G) ^ Fintype.card V ≤
      avg ((B.scalar U θ).honestPay P test) := by
  have hH' : 1 ≤ (Fintype.card (H × H) : ℝ) := by exact_mod_cast Fintype.card_pos
  exact (benchmark_le hH _ _ _).trans ((B.scalar U θ).honest_score P test hy hc
    (mul_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hH')) (sq_nonneg _)) (B.edge_mean U θ))

#print axioms Pairing.scalar_entry
#print axioms Pairing.edge_mean
#print axioms honest_benchmark

end K2.Catalogue
