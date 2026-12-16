import MimoAllSNR.GaussianTails.Net.Sketch
import MimoAllSNR.GaussianTails.Net.Grid

/-! Finite covers of symmetrized products. Each sign sketch is a mean
of outer products. Its vectors can be rounded on a polynomial grid since
only the retained rows are charged for their coordinates. -/

noncomputable section

open Finset Matrix Real
open scoped Matrix.Norms.Frobenius

namespace MimoAllSNR.GaussianTails.RowCover.Net

open Tail (euclid)

variable {m p n l : ℕ} {G : Fin p → Vec m} {J : Finset (Fin m)}
  {a b : ℝ} {X Y : Sq m}

theorem pair_card {α β γ : Type} [DecidableEq γ] (f : α → β → γ)
    {S : Finset α} {T : Finset β} (hS : (S.card : ℝ) ≤ exp a)
    (hT : (T.card : ℝ) ≤ exp b) :
    ((image₂ f S T).card : ℝ) ≤ exp (a + b) := by
  rw [exp_add]
  refine (Nat.cast_le.mpr (card_image₂_le _ _ _)).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul hS hT (by positivity) (by positivity)

theorem expense_step (G : Fin p → Vec m) (A B C : Sq m) :
    expense G (A - C) ≤ expense G (A - B) + expense G (B - C) := by
  simpa only [sub_add_sub_cancel] using expense_add G (A - B) (B - C)

theorem outer_error (hp : 0 < p) (hG : Bounded G) (x y u v : Col m) :
    expense G (vecMulVec x y - vecMulVec u v) ≤
      3 * (‖euclid (x - u)‖ * ‖euclid y‖) + 3 * (‖euclid u‖ * ‖euclid (y - v)‖) := by
  refine (expense_step G _ (vecMulVec u y) _).trans ?_
  rw [← sub_vecMulVec, ← vecMulVec_sub]
  exact add_le_add (expense_outer hp hG _ _) (expense_outer hp hG _ _)

def sym (M : Sq m) := (2 : ℝ)⁻¹ • mirror M

theorem sym_hermitian (M : Sq m) : (sym M).IsHermitian :=
  (mirror_symm M).smul (star_trivial _)

theorem sym_expense (G : Fin p → Vec m) (A B : Sq m) :
    expense G (sym A - sym B) ≤ expense G (A - B) := by
  rw [sym, sym, ← smul_sub, ← mirror_sub, expense_smul, abs_of_pos (by norm_num)]
  linarith only [expense_mirror G (A - B)]

def supported (J : Finset (Fin m)) (X : Sq m) := ∀ i ∉ J, ∀ j, X i j = 0

def boxes (J : Finset (Fin m)) (n : ℕ) (a : ℝ) :=
  Grid.vectors J (fun _ => (n : ℝ) ^ 4) (a / (n : ℝ) ^ 3)

def bits (n : ℕ) := log (4 * (n : ℝ) ^ 4)

theorem bits_nonneg (hn : 1 ≤ (n : ℝ)) : 0 ≤ bits n :=
  log_nonneg (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hn))

private theorem boxes_card (hn : 1 ≤ (n : ℝ)) (J : Finset (Fin m)) (a : ℝ) :
    ((boxes J n a).card : ℝ) ≤ exp (J.card * bits n) := by
  refine (Grid.vectors_card (fun _ _ => one_le_pow₀ hn) _).trans_eq ?_
  have := zero_lt_one.trans_le hn
  rw [prod_const, exp_nat_mul, bits, exp_log (by positivity)]

private theorem rounded_spin (hn : 1 ≤ (n : ℝ)) (hm : m ≤ n) (ha : 0 < a)
    (hX : supported J X) (hx : ‖X‖ ≤ a) (z : Signs m) :
    ‖euclid (X *ᵥ spin z)‖ ≤ n * a ∧
    ∃ v ∈ boxes J n a, ‖euclid (X *ᵥ spin z - v)‖ ≤ a / (n : ℝ) ^ 2 ∧
      ‖euclid v‖ ≤ n * a := by
  have hn₀ := zero_lt_one.trans_le hn
  have hm' : (m : ℝ) ≤ n := Nat.cast_le.mpr hm
  have ht : ‖euclid (X *ᵥ spin z)‖ ≤ n * a := by
    rw [euclid, ← frobenius_norm_replicateCol (ι := Unit), replicateCol_mulVec]
    refine (frobenius_norm_mul _ _).trans ?_
    rw [frobenius_norm_replicateCol, ← euclid, spin_norm, mul_comm (n : ℝ)]
    exact mul_le_mul hx (Real.sqrt_le_iff.mpr ⟨hn₀.le, hm'.trans
      (le_self_pow₀ hn (by decide))⟩) (by positivity) ha.le
  have hs (i) (hi : i ∉ J) : (X *ᵥ spin z) i = 0 := by
    simp [mulVec, dotProduct, hX i hi]
  have hu (i) (_ : i ∈ J) : |(X *ᵥ spin z) i| ≤ a / (n : ℝ) ^ 3 * (n : ℝ) ^ 4 := by
    exact ((PiLp.norm_apply_le (euclid (X *ᵥ spin z)) i).trans ht).trans_eq (by field_simp)
  obtain ⟨v, hv, he, hb⟩ := Grid.vector_mem (by positivity) hs hu
  exact ⟨ht, v, hv, he.trans ((mul_le_mul_of_nonneg_right hm' (by positivity)).trans_eq
    (by field_simp)), hb.trans ht⟩

def products (J : Finset (Fin m)) (n l : ℕ) (a b : ℝ) :=
  (Fintype.piFinset fun _ : Fin l => boxes J n a ×ˢ boxes J n b).image fun z =>
    sym ((l : ℝ)⁻¹ • ∑ i, vecMulVec (z i).1 (z i).2)

theorem products_card (hn : 1 ≤ (n : ℝ)) (l : ℕ) (J : Finset (Fin m)) (a b : ℝ) :
    ((products J n l a b).card : ℝ) ≤ exp (l * (J.card * bits n + J.card * bits n)) := by
  refine (Nat.cast_le.mpr card_image_le).trans ?_
  rw [Fintype.card_piFinset_const, Nat.cast_pow, card_product, Nat.cast_mul,
    exp_nat_mul, exp_add]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul (boxes_card hn J a) (boxes_card hn J b)
    (by positivity) (by positivity)) _

theorem products_cover (hp : 0 < p) (hG : Bounded G) (hl : 0 < l)
    (hn : 1 ≤ (n : ℝ)) (hm : m ≤ n) (ha : 0 < a) (hb : 0 < b)
    (hX : supported J X) (hY : supported J Y) (hx : ‖X‖ ≤ a) (hy : ‖Y‖ ≤ b) :
    ∃ M ∈ products J n l a b, M.IsHermitian ∧
      expense G (sym (X * Yᵀ) - M) ≤ 6 * (a * b) / √l + 6 * (a * b) / n := by
  have hn₀ := zero_lt_one.trans_le hn
  obtain ⟨z, hz⟩ := sketch_exists hp hG hl X Y
  let S := boxes J n a ×ˢ boxes J n b
  have h (i : Fin l) : ∃ v ∈ S, expense G
      (vecMulVec (X *ᵥ spin (z i)) (Y *ᵥ spin (z i)) - vecMulVec v.1 v.2) ≤ 6 * (a * b) / n := by
    obtain ⟨_, u, hu, hu', h₁⟩ := rounded_spin hn hm ha hX hx (z i)
    obtain ⟨h₂, v, hv, hv', _⟩ := rounded_spin hn hm hb hY hy (z i)
    refine ⟨(u, v), mem_product.mpr ⟨hu, hv⟩, (outer_error hp hG _ _ u v).trans ?_⟩
    refine (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul hu' h₂ (by positivity)
      (by positivity)) (by norm_num : (0 : ℝ) ≤ 3))
      (mul_le_mul_of_nonneg_left (mul_le_mul h₁ hv' (by positivity)
      (by positivity)) (by norm_num : (0 : ℝ) ≤ 3))).trans_eq ?_
    field_simp
    ring
  choose v hv he using h
  refine ⟨_, mem_image_of_mem _ (Fintype.mem_piFinset.mpr hv), sym_hermitian _,
    (sym_expense G _ _).trans ((expense_step G _ (sketch X Y z) _).trans (add_le_add
      (hz.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul hx hy (norm_nonneg _) ha.le) (by norm_num)) (by positivity))) ?_))⟩
  rw [sketch, ← smul_sub, ← sum_sub_distrib, expense_smul, abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((expense_sum G _ _).trans (sum_le_sum fun i _ => he i))
    (by positivity : 0 ≤ (l : ℝ)⁻¹)).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity)]

end MimoAllSNR.GaussianTails.RowCover.Net
