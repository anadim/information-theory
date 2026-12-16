import MimoAllSNR.GaussianTails.Net.Grid

/-! The low residual is rounded only once, after subtraction of the
negative part. Its lower triangle starts at the second coordinate. -/

noncomputable section

open Finset Matrix Real
open scoped Matrix.Norms.Frobenius

namespace MimoAllSNR.GaussianTails.RowCover.Net

open Tail (euclid frobenius_sq)

variable {m p : ℕ} {G : Fin p → Vec m} {I : Finset (Fin m)} {s : Col m} {A : Sq m}
  {d e B : ℝ}

def weighted (s : Col m) (X : Sq m) := ∑ i, ∑ j, (s i * X i j) ^ 2

def mask (I : Finset (Fin m)) : Sq m := diagonal (fun i => if i ∈ I then 1 else 0)

theorem mask_action (I : Finset (Fin m)) (x : Col m) :
    action (mask I) x ^ 2 = ∑ i ∈ I, x i ^ 2 := by
  rw [action, vec_sq, ← Fintype.sum_ite_mem I]
  refine sum_congr rfl fun i _ => ?_
  rw [mask, vecMul_diagonal]
  split <;> simp

theorem mask_norm (I : Finset (Fin m)) : ‖mask I‖ ^ 2 = I.card := by
  rw [← axes]
  simp_rw [mask_action]
  rw [sum_comm]
  simp [Pi.single_apply]

private def matrix (d : ℝ) (z : Fin m × Fin m → Grid.Digit) : Sq m :=
  Matrix.of fun i j => d * Grid.decode (z (i, j))

private def rounded (A : Sq m) (d : ℝ) (b : Fin m × Fin m → Bool) :=
  matrix d (fun j => Grid.digit (A j.1 j.2 / d) (b j))

private theorem rounded_exists (hp : 0 < p) (hG : Bounded G) (hd : 0 < d)
    (hs : ∀ i j, (i, j) ∉ I ×ˢ I → A i j = 0) :
    ∃ b, expense G (A - rounded A d b) ≤ 3 * (d * I.card) := by
  let f := fun j : Fin m × Fin m => A j.1 j.2 / d
  let ν := fun j => Grid.coin (f j)
  have h (x y : Col m) : (Law.independent ν).avg
      (fun b => (x ⬝ᵥ (A - rounded A d b) *ᵥ y) ^ 2) ≤
        (d * (action (mask I) x * action (mask I) y)) ^ 2 := by
    let X := fun j : Fin m × Fin m => fun b => (d * (x j.1 * y j.2)) * Grid.err (f j) b
    have hz (j) : (ν j).avg (X j) = 0 := by
      unfold X ν
      rw [Law.mul, Grid.unbiased, mul_zero]
    have he (b) : x ⬝ᵥ (A - rounded A d b) *ᵥ y = ∑ j, X j (b j) := by
      simp only [dotProduct, mulVec, Finset.mul_sum, Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      simp only [X, Grid.err, f, Matrix.sub_apply, rounded, matrix, of_apply]
      linear_combination -x i * y j * mul_div_cancel₀ (A i j) hd.ne'
    simp_rw [he]
    rw [Law.variance_sum ν X hz, mul_pow, mul_pow, mask_action, mask_action, sum_mul_sum,
      ← sum_product', Finset.mul_sum]
    have hout (i : Fin m × Fin m) (hi : i ∉ I ×ˢ I) :
        (ν i).avg (fun b => X i b ^ 2) = 0 := by
      simp [X, f, hs i.1 i.2 hi, Grid.err, Grid.digit, Grid.decode, Law.const]
    rw [← sum_subset (subset_univ (I ×ˢ I)) (fun i _ hi => hout i hi)]
    refine sum_le_sum fun i _ => (ν i).le_const fun b => ?_
    unfold X
    rw [mul_pow, mul_pow, mul_pow]
    apply mul_le_of_le_one_right (by positivity)
    simpa only [sq_abs, one_pow] using
      pow_le_pow_left₀ (abs_nonneg _) (Grid.err_bound (f i) b) 2
  obtain ⟨b, hb⟩ := sample_exists (Law.independent ν) hp hG (fun b => A - rounded A d b)
    (mask I) (mask I) hd.le h
  exact ⟨b, by rwa [← sq, mask_norm] at hb⟩

def triangle (I : Finset (Fin m)) :=
  (I ×ˢ I).filter fun j => 0 < j.2.val ∧ j.2 ≤ j.1

def lower (I : Finset (Fin m)) (A : Sq m) : Sq m :=
  Matrix.of fun i j => if (i, j) ∈ triangle I then
    (if i = j then A i j / 2 else A i j) else 0

theorem lower_weight (I : Finset (Fin m)) (s : Col m) (A : Sq m) :
    weighted s (lower I A) ≤ weighted s A := by
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [lower, of_apply]
  split
  · split
    · rw [← mul_div_assoc, div_pow]
      linarith only [sq_nonneg (s i * A i j)]
    exact le_rfl
  rw [mul_zero, zero_pow (by decide : 2 ≠ 0)]
  exact sq_nonneg _

private theorem product (I : Finset (Fin m)) (a : Col m) (ha : ∀ i ∈ I, 1 ≤ a i) :
    ∏ j ∈ triangle I, a j.1 ≤ ∏ i ∈ I, a i ^ i.val := by
  rw [triangle, prod_filter, prod_product]
  apply prod_le_prod₀
  · intro i hi
    refine prod_nonneg fun j _ => ?_
    split <;> linarith [ha i hi]
  intro i hi
  dsimp only
  rw [← prod_filter, prod_const]
  apply pow_le_pow_right₀ (ha i hi)
  rw [← card_range i.val]
  refine card_le_card_of_injOn (fun j : Fin m => j.val - 1) ?_ ?_
  · intro j hj
    obtain ⟨_, hj₁, hj₂⟩ := mem_filter.mp hj
    exact mem_range.mpr (show j.val - 1 < i.val by omega)
  intro j hj k hk he
  have hj₀ := (mem_filter.mp hj).2.1
  have hk₀ := (mem_filter.mp hk).2.1
  dsimp only at he
  omega

def triangles (I : Finset (Fin m)) (s : Col m) (B e : ℝ) : Finset (Sq m) :=
  (Grid.lattice (triangle I) (fun j => B / s j.1) (I.card + 1)).image fun z =>
    mirror (matrix (e / (I.card + 1)) z)

theorem triangles_card (h : ∀ i ∈ I, 1 ≤ B / s i) (e : ℝ) :
    ((triangles I s B e).card : ℝ) ≤ exp (3 * (I.card + 1 : ℝ) ^ 2) *
      ∏ i ∈ I, (4 * (B / s i)) ^ i.val := by
  refine (Nat.cast_le.mpr card_image_le).trans ((Grid.lattice_card
    (a := fun j : Fin m × Fin m => B / s j.1) (I := triangle I)
    (fun j hj => h _ (mem_product.mp (mem_filter.mp hj).1).1) _).trans ?_)
  exact mul_le_mul_of_nonneg_left (product I (fun i => 4 * (B / s i))
    (fun i hi => by linarith only [h i hi])) (exp_pos _).le

theorem triangles_cover (hp : 0 < p) (hG : Bounded G) (he : 0 < e) (hB : 0 < B)
    (hs : ∀ i, 0 < s i) (h : ∀ i ∈ I, 1 ≤ B / s i)
    (hw : weighted s A ≤ (B * e) ^ 2) :
    ∃ M ∈ triangles I s B e, M.IsHermitian ∧ expense G (mirror (lower I A) - M) ≤ 6 * e := by
  let R : ℝ := I.card + 1
  have hR : 0 < R := by unfold R; positivity
  let d := e / R
  have hd : 0 < d := div_pos he hR
  have hz (i j) (hij : (i, j) ∉ triangle I) : lower I A i j = 0 := by
    simp [lower, hij]
  obtain ⟨b, hb⟩ := rounded_exists hp hG hd (I := I) (A := lower I A)
    (fun i j hij => hz _ _ fun hh => hij (mem_filter.mp hh).1)
  let z := fun j : Fin m × Fin m => Grid.digit (lower I A j.1 j.2 / d) (b j)
  have ht : ((triangle I).card : ℝ) ≤ R ^ 2 := by
    refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ?_
    rw [card_product, Nat.cast_mul]
    unfold R
    nlinarith [Nat.cast_nonneg (α := ℝ) I.card]
  have hm : z ∈ Grid.lattice (triangle I) (fun j => B / s j.1) R := by
    refine Grid.digit_mem (x := fun j => lower I A j.1 j.2 / d)
      (fun j hj => h _ (mem_product.mp (mem_filter.mp hj).1).1) hR ht
      (fun j hj => by rw [hz j.1 j.2 hj, zero_div]) ?_ b
    have hx (i j) : lower I A i j / d / (B / s i) = (s i * lower I A i j) / (B * d) := by
      have := hs i
      field_simp
    rw [Fintype.sum_prod_type]
    simp_rw [hx, div_pow, ← sum_div]
    rw [div_le_iff₀ (by positivity)]
    exact ((lower_weight I s A).trans hw).trans_eq (by unfold d; field_simp)
  refine ⟨_, mem_image_of_mem _ hm, mirror_symm _, ?_⟩
  change expense G (mirror (lower I A) - mirror (rounded (lower I A) d b)) ≤ _
  rw [← mirror_sub]
  have heq : e = d * R := (div_mul_cancel₀ _ hR.ne').symm
  unfold R at heq
  exact (expense_mirror G _).trans (by linarith only [hb, heq, hd])

end MimoAllSNR.GaussianTails.RowCover.Net
