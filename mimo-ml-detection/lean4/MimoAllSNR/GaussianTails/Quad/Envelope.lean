import MimoAllSNR.GaussianTails.Quad.Diffuse
import MimoAllSNR.GaussianTails.Quad.Pair

/-! Arbitrary-center bounds, uniform over the diagonal covariance changes
used below. The polynomial price of opposite signs is paid only on the
exceptional scale `n * s ≤ 65536`. -/

noncomputable section

open Finset Real

namespace MimoAllSNR.GaussianTails.RowCover.Quad

variable {n m : ℕ} {a A : X m} {i : Fin m} {s r w B : ℝ}

/-- `s` is the maximum of the width and the off-leading Frobenius norm;
`r` also includes the leading eigenvalue. -/
structure Scales (n : ℕ) (a : X m) (i : Fin m) (w s r : ℝ) : Prop where
  dim : m ≤ n
  floor : exp (-(n : ℝ) ^ 6) ≤ w
  width : w ≤ s
  tail : ∑ j ∈ rest i, a j ^ 2 ≤ s ^ 2
  exactTail : w < s → ∑ j ∈ rest i, a j ^ 2 = s ^ 2
  first : ∀ j, |a j| ≤ |a i|
  radius : r = max s |a i|
  bound : r ≤ 8192
  shift : ∀ j, -(4096 * (w + (n : ℝ)⁻¹)) ≤ a j

structure Cap (a : X m) (w B : ℝ) : Prop where
  nonneg : 0 ≤ B
  estimate : ∀ A, Dominates a A → ∀ b c, prob A b c w ≤ B

def price := 10 ^ 40 + 4 * kernelCost

theorem price_ge : 10 ^ 40 ≤ price := le_add_of_nonneg_right
  (mul_nonneg (by norm_num) kernelCost_nonneg)

theorem price_pos : 0 < price := lt_of_lt_of_le (by norm_num) price_ge

namespace Scales

variable (H : Scales n a i w s r)

include H

theorem wpos : 0 < w := (exp_pos _).trans_le H.floor
theorem spos : 0 < s := H.wpos.trans_le H.width
theorem sr : s ≤ r := H.radius ▸ le_max_left _ _
theorem rpos : 0 < r := H.spos.trans_le H.sr
theorem sb : s ≤ 8192 := H.sr.trans H.bound
theorem entry (j : Fin m) : |a j| ≤ r := (H.first j).trans (H.radius ▸ le_max_right _ _)

theorem off (j : Fin m) (hj : j ∈ rest i) : |a j| ≤ s := by
  apply abs_le_of_sq_le_sq _ H.spos.le
  exact (single_le_sum (f := fun k => a k ^ 2) (fun _ _ => sq_nonneg _) hj).trans H.tail

private theorem narrow (hw : s ≤ 65536 * w) (h : Dominates a A) (b : X m) (c : ℝ) :
    prob A b c w * (√r * √s) ≤ price * w := by
  have hw₀ := H.wpos
  have hs := H.spos
  have hr := H.rpos
  have hh : √s ≤ 256 * √w := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hs.le, Real.sq_sqrt hw₀.le]
    linarith only [hw]
  have ht : prob A b c w * √r ≤ 256 * √w := by
    rcases le_or_gt |a i| s with hi | hi
    · rw [H.radius, max_eq_left hi]
      exact (mul_le_of_le_one_left (by positivity) (prob_le_one _ _ _ _)).trans hh
    have hi' : 0 < |A i| := by linarith only [h.size i, hs, hi]
    have h₁ : √r ≤ 2 * √|A i| := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, Real.sq_sqrt hr.le, Real.sq_sqrt hi'.le, H.radius, max_eq_right hi.le]
      linarith only [h.size i, hi']
    have h₂ : prob A b c w ≤ 10 * √w / √|A i| :=
      single_section i (fun d => single_bound hi' hw₀ _ d)
    rw [le_div_iff₀ (by positivity)] at h₂
    linarith only [mul_le_mul_of_nonneg_left h₁ (prob_nonneg A b c w), h₂, sqrt_nonneg w]
  rw [← mul_assoc]
  refine (mul_le_mul ht hh (by positivity) (by positivity)).trans ?_
  rw [← sq, mul_pow, Real.sq_sqrt hw₀.le]
  exact mul_le_mul_of_nonneg_right ((by norm_num : (256 : ℝ) ^ 2 ≤ 10 ^ 40).trans price_ge) hw₀.le

private theorem leading_pair {j : Fin m} (hb : s / 2 < |a j|)
    (h : Dominates a A) :
    s / 4 ≤ |A i| ∧ s / 4 ≤ |A j| ∧ r ≤ 4 * |A i| := by
  have h₁ := h.size i
  have h₂ := h.size j
  have h₃ := H.first j
  rw [H.radius, max_le_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [h₁, h₂, h₃, hb, abs_nonneg (A i)]

private theorem elliptic (hw : 65536 * w < s) (hn : 65536 < n * s)
    {j : Fin m} (hj : j ∈ rest i) (hb : s / 2 < |a j|) (h : Dominates a A)
    (b : X m) (c : ℝ) : prob A b c w * (√r * √s) ≤ price * w := by
  have hs := H.spos
  have hw₀ := H.wpos
  have hn₀ : (0 : ℝ) < n := lt_of_le_of_ne (Nat.cast_nonneg _) fun e => by
    rw [← e, zero_mul] at hn; norm_num at hn
  have hi : 65536 * (n : ℝ)⁻¹ < s := by
    rw [← div_eq_mul_inv, div_lt_iff₀' hn₀]; exact hn
  have hpos (k) (hk : s / 2 < |a k|) : 0 < A k := by
    apply h.sign
    rcases lt_abs.mp hk with h₁ | h₁ <;> linarith only [H.shift k, h₁, hi, hw, hs]
  have hu := hpos i (hb.trans_le (H.first _))
  have hv := hpos j hb
  have hp : prob A b c w ≤ 128 * w / (√|A i| * √|A j|) :=
    pair_section (mem_erase.mp hj).1.symm (fun d => positive_pair hu hv hw₀ _ _ d)
  rw [le_div_iff₀ (by positivity)] at hp
  obtain ⟨_, hv', hu'⟩ := H.leading_pair hb h
  have hroot {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ 4 * y) : √x ≤ 2 * √y := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hy]
    linarith only [h]
  have hh := mul_le_mul (hroot H.rpos.le (abs_nonneg _) hu')
    (hroot hs.le (abs_nonneg (A j)) (by linarith only [hv'])) (sqrt_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_left hh (prob_nonneg _ _ _ _)).trans ?_
  linarith only [hp, mul_le_mul_of_nonneg_right price_ge hw₀.le, hw₀]

private theorem signed (hn : n * s ≤ 65536) {j : Fin m} (hj : j ∈ rest i)
    (hb : s / 2 < |a j|) (h : Dominates a A) (b : X m) (c : ℝ) :
    prob A b c w * s ^ 7 ≤ price * w := by
  have hs := H.spos
  have hw := H.wpos
  obtain ⟨hi, hj', _⟩ := H.leading_pair hb h
  have hh : prob A b c w ≤ (2 + 96 * ↑(n ^ 6 : ℕ)) * w / (s / 4) + 16 * w :=
    pair_section (mem_erase.mp hj).1.symm (fun d => arbitrary_pair hi hj' (by positivity)
      _ _ d _ (by push_cast; exact H.floor))
  push_cast at hh
  refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ s ^ 7)).trans ?_
  rw [show ((2 + 96 * (n : ℝ) ^ 6) * w / (s / 4) + 16 * w) * s ^ 7 =
      (8 * s ^ 6 + 384 * (n * s) ^ 6 + 16 * s ^ 7) * w by field_simp; ring]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ price_ge) hw.le
  linarith only [pow_le_pow_left₀ hs.le H.sb 6, pow_le_pow_left₀ hs.le H.sb 7,
    pow_le_pow_left₀ (by positivity) hn 6]

theorem envelope :
    ∃ B, Cap a w B ∧ B * s ^ 7 ≤ 10 ^ 24 * price * w ∧
      (B * (√r * √s) ≤ price * w ∨ n * s ≤ 65536) := by
  have hs := H.spos
  have hw := H.wpos
  have hr := H.rpos
  have hp := price_pos
  have regular (h : ∀ A, Dominates a A → ∀ b c, prob A b c w * (√r * √s) ≤ price * w) :
      ∃ B, Cap a w B ∧ B * s ^ 7 ≤ 10 ^ 24 * price * w ∧
        (B * (√r * √s) ≤ price * w ∨ n * s ≤ 65536) := by
    let B := price * w / (√r * √s)
    have hB : 0 ≤ B := by unfold B; positivity
    have he : B * (√r * √s) = price * w := div_mul_cancel₀ _ (by positivity)
    refine ⟨B, ⟨hB, fun A hA b c => (le_div_iff₀ (by positivity)).mpr (h A hA b c)⟩,
      ?_, Or.inl he.le⟩
    have hh : s ≤ √r * √s := by
      simpa only [Real.mul_self_sqrt hs.le] using
        mul_le_mul_of_nonneg_right (sqrt_le_sqrt H.sr) (sqrt_nonneg s)
    rw [pow_succ', ← mul_assoc]
    refine (mul_le_mul ((mul_le_mul_of_nonneg_left hh hB).trans_eq he)
      (pow_le_pow_left₀ hs.le H.sb 6) (by positivity) (by positivity)).trans ?_
    linarith only [mul_pos hp hw]
  rcases le_or_gt s (65536 * w) with h | h
  · exact regular (fun _ hA => H.narrow h hA)
  by_cases hd : ∀ j ∈ rest i, |a j| ≤ s / 2
  · apply regular
    intro A hA b c
    exact (diffuse hs H.radius hw (H.exactTail (by linarith only [hw, h])) hd hA b c).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) hw.le)
  push Not at hd
  obtain ⟨j, hj, hb⟩ := hd
  rcases le_or_gt (n * s) 65536 with hn | hn
  · refine ⟨price * w / s ^ 7, ⟨by positivity, fun A hA b c =>
      (le_div_iff₀ (by positivity)).mpr (H.signed hn hj hb hA b c)⟩, ?_, Or.inr hn⟩
    rw [div_mul_cancel₀ _ (by positivity)]
    linarith only [mul_pos hp hw]
  exact regular (fun _ hA => H.elliptic h hn hj hb hA)

end Scales

end MimoAllSNR.GaussianTails.RowCover.Quad
