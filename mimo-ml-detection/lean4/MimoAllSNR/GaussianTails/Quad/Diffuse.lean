import MimoAllSNR.GaussianTails.Quad.Smoothing

/-! The diffuse tail supplies four Fourier factors. Fractional powers
give the same product bound as grouping the small eigenvalues, without
choosing a partition. -/

noncomputable section

open Finset Real

namespace MimoAllSNR.GaussianTails.RowCover.Quad

variable {m : ℕ} {a A : X m} {i : Fin m} {s r w : ℝ}

def rest (i : Fin m) := (univ : Finset (Fin m)).erase i

theorem split (f : X m) (i : Fin m) : ∑ j, f j = f i + ∑ j ∈ rest i, f j :=
  (add_sum_erase _ _ (mem_univ i)).symm

structure Dominates (a A : X m) : Prop where
  size : ∀ j, |a j| ≤ 2 * |A j|
  sign : ∀ j, 0 < a j → 0 < A j

private theorem factor (h : Dominates a A) (j : Fin m) (t : ℝ) :
    (t * a j) ^ 2 ≤ 4 * (t * A j) ^ 2 := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) (h.size j) 2
  rw [sq_abs, mul_pow, sq_abs] at hh
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg t)]

private theorem tail_product (hs : 0 < s) (he : ∑ j ∈ rest i, a j ^ 2 = s ^ 2)
    (hd : ∀ j ∈ rest i, |a j| ≤ s / 2) (h : Dominates a A) (t : ℝ) :
    (1 + (s * t / 2) ^ 2) ^ 4 ≤ ∏ j ∈ rest i, (1 + 4 * (t * A j) ^ 2) := by
  let p := fun j => a j ^ 2 / (s / 2) ^ 2
  have hp : ∑ j ∈ rest i, p j = ((4 : ℕ) : ℝ) := by
    unfold p
    rw [← sum_div, he]
    norm_num
    field_simp
    ring
  rw [← Real.rpow_natCast, ← hp, Real.rpow_sum_of_pos (by positivity)]
  refine prod_le_prod₀ (fun _ _ => by positivity) ?_
  intro j hj
  have hp' : p j ≤ 1 := by
    rw [show p j = _ from rfl, div_le_one (by positivity)]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hd j hj) 2
  refine (rpow_one_add_le_one_add_mul_self (by linarith [sq_nonneg (s * t / 2)])
    (by unfold p; positivity) hp').trans (add_le_add le_rfl ?_)
  exact (le_of_eq (by unfold p; field_simp :
    p j * (s * t / 2) ^ 2 = (t * a j) ^ 2)).trans (factor h j t)

private theorem product_bound (hs : 0 < s) (hr : r = max s |a i|)
    (he : ∑ j ∈ rest i, a j ^ 2 = s ^ 2)
    (hd : ∀ j ∈ rest i, |a j| ≤ s / 2) (h : Dominates a A) (t : ℝ) :
    (r * t / 2) ^ 2 * (1 + (s * t / 2) ^ 2) ^ 3 ≤ ∏ j, (1 + 4 * (t * A j) ^ 2) := by
  rw [← mul_prod_erase _ _ (mem_univ i)]
  let u := 1 + (s * t / 2) ^ 2
  have hu : 1 ≤ u := le_add_of_nonneg_right (sq_nonneg _)
  have hu₀ := one_pos.trans_le hu
  have hv : (r * t / 2) ^ 2 ≤ (1 + 4 * (t * A i) ^ 2) * u := by
    rw [hr]
    rcases le_total |a i| s with hh | hh
    · rw [max_eq_left hh]
      exact (le_add_of_nonneg_left one_pos.le).trans
        (le_mul_of_one_le_left hu₀.le (by linarith [sq_nonneg (t * A i)]))
    rw [max_eq_right hh, div_pow, mul_pow, sq_abs]
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hu)
    linarith only [factor h i t, sq_nonneg (t * A i)]
  refine (mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ u ^ 3)).trans ?_
  rw [mul_assoc, ← pow_succ']
  exact mul_le_mul_of_nonneg_left (tail_product hs he hd h t) (by positivity)

private theorem decay {x t : ℝ} (hs : 0 < s) (hr : 0 < r)
    (ht : t ≠ 0) (h : x ^ 4 * ((r * t / 2) ^ 2 * (1 + (s * t / 2) ^ 2) ^ 3) ≤ 1) :
    x ≤ 4 * √s / √r * kernel (s * t) := by
  have hn : 0 < |s * t| := abs_pos.mpr (mul_ne_zero hs.ne' ht)
  have h₁ : 1 ≤ 1 + (s * t / 2) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide)
    (mul_nonneg (by positivity) (kernel_nonneg _))
  rw [mul_pow, div_pow, mul_pow, show 4 = 2 * 2 from rfl, pow_mul (√s), pow_mul (√r),
    Real.sq_sqrt hs.le, Real.sq_sqrt hr.le, kernel]
  split
  · have hh' : x ^ 4 * (r * t / 2) ^ 2 ≤ 1 :=
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h₁ (n := 3))).trans
        (by rw [mul_assoc]; exact h)
    rw [inv_pow, pow_mul (√|s * t|), Real.sq_sqrt hn.le, ← div_eq_mul_inv,
      le_div_iff₀ (by positivity), le_div_iff₀ (by positivity), sq_abs]
    norm_num
    linarith only [mul_le_mul_of_nonneg_right hh' (sq_nonneg s), sq_nonneg s]
  · have hh := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sq_nonneg _) (le_add_of_nonneg_left zero_le_one) 3)
      (sq_nonneg (r * t / 2))) (by positivity : 0 ≤ x ^ 4)).trans h
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
    norm_num
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg s)]

theorem diffuse (hs : 0 < s) (hr : r = max s |a i|) (hw : 0 < w)
    (he : ∑ j ∈ rest i, a j ^ 2 = s ^ 2)
    (hd : ∀ j ∈ rest i, |a j| ≤ s / 2) (h : Dominates a A) (b : X m) (c : ℝ) :
    prob A b c w * (√r * √s) ≤ 4 * kernelCost * w := by
  have hr₀ : 0 < r := hr ▸ by positivity
  have hu := smoothed_bound (D := 4 * √s / √r) A b c hw hs fun t ht =>
    decay hs hr₀ ht ((mul_le_mul_of_nonneg_left
      (product_bound hs hr he hd h t) (by positivity)).trans (fourier_bound _ _ _ _))
  refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ √r * √s)).trans_eq ?_
  field_simp
  rw [Real.sq_sqrt hs.le]

end MimoAllSNR.GaussianTails.RowCover.Quad
