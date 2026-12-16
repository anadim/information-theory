import MimoAllSNR.GaussianTails.Net.Charges
import MimoAllSNR.GaussianTails.Net.Parameters

/-! Polynomial margins for the two cutoffs. Write `r = n^(1/100)`.
Use `r^32` sketch columns and retain axes up to `r^16 / √n`. The
first `r^67` axes can be charged `r^33` each; beyond them a retained
axis already has a large singular penalty. -/

noncomputable section

open Filter Real

namespace MimoAllSNR.GaussianTails.RowCover.Net

open Penalty (gamma gamma_pos)
open Scale (floorT)

variable {n l : ℕ} {r κ L δ T a c u : ℝ}

structure Schedule (n l : ℕ) (r κ L δ : ℝ) : Prop where
  one : 1 ≤ (n : ℝ)
  base : 1 ≤ r
  total : r ^ 100 = n
  root : r ^ 50 = √n
  floor : (r ^ 30)⁻¹ = floorT n
  columns : r ^ 16 ≤ √l
  order : κ ≤ r ^ 16
  size : (2 + 4 * (l : ℝ)) * bits n ≤ r ^ 33
  penalty : exp 10 ≤ gamma * r
  accuracy : 60000 + 240000 / κ ≤ δ * r
  axis : L ≤ δ * n * gamma

theorem schedule (κ L : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ (l : ℕ) (r : ℝ), Schedule n l r κ L δ := by
  have hγ := gamma_pos
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, ht.eventually (eventually_ge_atTop κ),
    ht.eventually (eventually_ge_atTop (exp 10 / gamma)),
    ht.eventually (eventually_ge_atTop ((60000 + 240000 / κ) / δ)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (L / (δ * gamma))),
    ht.eventually (eventually_ge_atTop (20 * log 4)),
    tendsto_natCast_atTop_atTop.eventually
      ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).bound
        (by norm_num : (0 : ℝ) < 1 / 100))] with n hn hk hp ha hc hb hlog
  let r := (n : ℝ) ^ (1 / 100 : ℝ)
  let l := ⌈r ^ 32⌉₊
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hr : 1 ≤ r := Real.one_le_rpow hn' (by norm_num)
  have hr₀ := zero_lt_one.trans_le hr
  change κ ≤ r at hk
  change exp 10 / gamma ≤ r at hp
  change (60000 + 240000 / κ) / δ ≤ r at ha
  change 20 * log 4 ≤ r at hb
  change ‖log (n : ℝ)‖ ≤ 1 / 100 * ‖r‖ at hlog
  rw [Real.norm_of_nonneg (log_nonneg hn'), Real.norm_of_nonneg hr₀.le] at hlog
  refine ⟨l, r, hn', hr, ?_, ?_, ?_, ?_, hk.trans (le_self_pow₀ hr (by decide)), ?_,
    (div_le_iff₀' hγ).mp hp, (div_le_iff₀' hδ).mp ha, ?_⟩
  · unfold r
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  · unfold r
    rw [← Real.rpow_mul_natCast (by positivity), Real.sqrt_eq_rpow]
    norm_num
  · unfold r floorT
    rw [← Real.rpow_mul_natCast (by positivity), Real.rpow_neg (by positivity)]
    norm_num
  · rw [Real.le_sqrt (by positivity) (by positivity), ← pow_mul]
    exact Nat.le_ceil _
  · have hl : (l : ℝ) < r ^ 32 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h₁ : 2 + 4 * (l : ℝ) ≤ 10 * r ^ 32 := by
      linarith only [hl, one_le_pow₀ hr (n := 32)]
    have h₂ : bits n ≤ r / 10 := by
      have hn₀ := zero_lt_one.trans_le hn'
      rw [bits, log_mul (by norm_num) (by positivity), log_pow]
      norm_num
      linarith only [hb, hlog, hr₀]
    exact (mul_le_mul h₁ h₂ (bits_nonneg hn') (by positivity)).trans_eq (by ring)
  rw [div_le_iff₀' (by positivity)] at hc
  linarith only [hc]

namespace Schedule

variable (h : Schedule n l r κ L δ)
include h

theorem positive : 0 < l := by
  have hr := zero_lt_one.trans_le h.base
  exact Nat.cast_pos (α := ℝ) |>.mp (sqrt_pos.mp ((by positivity : 0 < r ^ 16).trans_le h.columns))

theorem scale (hT : floorT n ≤ T) :
    (n : ℝ)⁻¹ ≤ T ∧ 1 ≤ r ^ 15 * √T := by
  have hr := zero_lt_one.trans_le h.base
  rw [← h.floor] at hT
  have hT₀ : 0 < T := (by positivity : 0 < (r ^ 30)⁻¹).trans_le hT
  refine ⟨(inv_anti₀ (by positivity) ((pow_le_pow_right₀ h.base
    (by decide : 30 ≤ 100)).trans_eq h.total)).trans hT, ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [one_pow, mul_pow, ← pow_mul, Real.sq_sqrt hT₀.le, mul_comm]
  exact (inv_le_iff_one_le_mul₀ (by positivity : 0 < r ^ 30)).mp hT

theorem direction_price (hδ : 0 < δ) (hu : 0 < u) (hT : floorT n ≤ T)
    {s R : ℝ} (hg : gamma ≤ (n : ℝ) * s * R) :
    L * u ≤ meshWidth δ u T / n * ((n : ℝ) ^ 4 * R) * s := by
  have hn := zero_lt_one.trans_le h.one
  have ht : (n : ℝ)⁻¹ ≤ √T := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [Real.sq_sqrt ((by positivity : 0 ≤ (n : ℝ)⁻¹).trans (h.scale hT).1), sq]
    exact (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ h.one)).trans
      (h.scale hT).1
  have h₁ := h.axis.trans (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ δ * n))
  refine (mul_le_mul_of_nonneg_right h₁ hu.le).trans ?_
  have h₂ := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ δ * n * ((n : ℝ) * s * R) * u * n from mul_nonneg
      (mul_nonneg (mul_nonneg (by positivity) (gamma_pos.le.trans hg)) hu.le) hn.le)
  unfold meshWidth
  field_simp at h₂ ⊢
  linarith only [h₂]

theorem costly {i s R : ℝ} (hr : 1 ≤ R) (hs : s ≤ r ^ 16 / √n)
    (hg : gamma * (i + 1) ≤ (√n) ^ 2 * s * R) (hi : r ^ 67 < i + 1) : 10 ≤ log R := by
  have hn := zero_lt_one.trans_le h.one
  have hr₀ := zero_lt_one.trans_le h.base
  have ht : gamma * r ^ 67 ≤ r ^ 66 * R := by
    refine (mul_le_mul_of_nonneg_left hi.le gamma_pos.le).trans (hg.trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (sq_nonneg _))
        (zero_le_one.trans hr)).trans_eq ?_))
    rw [← h.root]
    field_simp
  have hle : exp 10 ≤ R := by
    apply h.penalty.trans
    apply le_of_mul_le_mul_right _ (by positivity : 0 < r ^ 66)
    linarith only [ht]
  exact (Real.log_exp 10).symm.trans_le (Real.log_le_log (exp_pos _) hle)

theorem error (hκ : 0 < κ) (hδ : 0 < δ) (hu : 0 < u) (hT : floorT n ≤ T)
    (ha : 0 < a) (hc : 0 < c) (hprod : a * c * √n ≤ 10000 * u) :
    highError n l a c (κ / √n) (r ^ 16 / √n) ≤ meshWidth δ u T := by
  have hn := zero_lt_one.trans_le h.one
  have hr := zero_lt_one.trans_le h.base
  have h₁ : 3 * (2 * a * (c / (r ^ 16 / √n))) ≤ 60000 * u / r ^ 16 := by
    field_simp
    linarith only [hprod]
  have h₂ : 6 * (2 * a * (c / (κ / √n))) ≤ 120000 * u / κ := by
    field_simp
    linarith only [hprod]
  have h₃ (x : ℝ) (hx : r ^ 16 ≤ x) :
      6 * (2 * a * (c / (κ / √n))) / x ≤ 120000 * u / κ / r ^ 16 :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hx).trans
      (div_le_div_of_nonneg_right h₂ (by positivity))
  refine (add_le_add h₁ (add_le_add (h₃ _ h.columns)
    (h₃ _ ((pow_le_pow_right₀ h.base (by decide : 16 ≤ 100)).trans_eq h.total)))).trans ?_
  rw [← add_div, ← add_div, div_le_iff₀ (by positivity)]
  have hb := mul_le_mul_of_nonneg_right h.accuracy hu.le
  have hs := mul_le_mul_of_nonneg_left (h.scale hT).2 (by positivity : 0 ≤ δ * r * u)
  unfold meshWidth
  simp only [div_eq_mul_inv] at hb ⊢
  linarith only [hb, hs]

end Schedule

end MimoAllSNR.GaussianTails.RowCover.Net
