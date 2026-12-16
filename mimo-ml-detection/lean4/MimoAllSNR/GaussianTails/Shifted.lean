import MimoAllSNR.GaussianTails.MatrixNets
import MimoAllSNR.Reduction
import MimoAllSNR.BitFirst.AreaComparison

/-! Closing the Haar fibers from the two local estimates. The constants
are chosen before the dimension, the noise radius and the channel. -/

noncomputable section

open Filter Finset MeasureTheory Real

namespace MimoAllSNR.GaussianTails.RowCover

open Scale Penalty

variable {n p k : ℕ} {c q η u T D : ℝ}

private theorem budget_grows :
    ∀ A : ℝ, ∀ᶠ n : ℕ in atTop, ∀ k, Tail.smallBucketCount n / 4 < k → A ≤ √k := by
  intro A
  filter_upwards [(AllSNR.depth_tendsto.comp AllSNR.depth_tendsto).eventually
    (eventually_ge_atTop (4 * ⌈A ^ 2⌉₊))] with n hn
  change 4 * ⌈A ^ 2⌉₊ ≤ Nat.clog 2 (Nat.clog 2 n) at hn
  intro k hk
  unfold Tail.smallBucketCount at hk
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity)]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))

private theorem enough_eventually (hq : 0 < q) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ p, p + 3 = n → ∀ k, Tail.smallBucketCount n / 4 < k →
      ∀ T ∈ scales n, T = 1 ∨ large q p k → enough k η T := by
  let b := min 1 gamma * η
  have hb : 0 < b := mul_pos (lt_min one_pos gamma_pos) hη
  filter_upwards [eventually_ge_atTop 6, budget_grows (256 / b),
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 20)).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (512 / (b * q)))]
    with n hn hg hr
  intro p hd k hk T hT h
  have hn₀ : (0 : ℝ) < n := by positivity
  change 256 ≤ b * (√k * √T)
  rcases h with rfl | h
  · rw [Real.sqrt_one, mul_one]
    exact (div_le_iff₀' hb).mp (hg k hk)
  have h₁ : √n ≤ 2 * √p := by
    rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (by positivity)]
    exact ⟨by positivity, by norm_num; exact_mod_cast (show n ≤ 4 * p by omega)⟩
  have h₂ : (n : ℝ) ^ (7 / 20 : ℝ) = √n * √(floorT n) := by
    rw [floorT, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hn₀.le,
      ← Real.rpow_add hn₀]
    norm_num
  change 512 / (b * q) ≤ (n : ℝ) ^ (7 / 20 : ℝ) at hr
  rw [h₂, div_le_iff₀' (by positivity)] at hr
  have h₃ : q * √n ≤ 2 * √k := by
    unfold large at h
    linarith only [mul_le_mul_of_nonneg_left h₁ hq.le, h]
  have h₄ := mul_le_mul h₃ (sqrt_le_sqrt (scale_bounds (by omega) hT).2.2.1)
    (sqrt_nonneg _) (by positivity)
  linarith only [hr, mul_le_mul_of_nonneg_left h₄ hb.le]

private theorem width_floor (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ u : ℝ, exp (-(n : ℝ) ^ 3) < u → ∀ D : ℝ, 1 ≤ D →
      ∀ T ∈ scales n, exp (-(n : ℝ) ^ 6) ≤ width D η u T := by
  filter_upwards [eventually_ge_atTop 2,
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds hη)] with n hn hη'
  intro u hu D hD T hT
  have hn₂ : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  have hu₀ := (exp_pos _).trans hu
  have h₁ : (n : ℝ)⁻¹ ≤ √T := by
    obtain ⟨ht, ht', _, hinv⟩ := scale_bounds (by omega) hT
    refine hinv.trans (le_of_sq_le_sq ?_ (sqrt_nonneg _))
    rw [Real.sq_sqrt ht.le, sq]
    exact mul_le_of_le_one_right ht.le ht'
  have h₂ : (n : ℝ) ^ 2 ≤ exp ((n : ℝ) ^ 6 - (n : ℝ) ^ 3) := by
    have h₃ : 2 * (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right hn₂ (by positivity) |>.trans_eq (mul_comm _ _)
    have h₄ : 2 ≤ (n : ℝ) ^ 3 := hn₂.trans (le_self_pow₀ (by linarith) (by decide))
    refine le_trans ?_ (Real.add_one_le_exp _)
    linarith only [h₃, mul_le_mul_of_nonneg_right h₄ (by positivity : 0 ≤ (n : ℝ) ^ 3),
      sq_nonneg (n : ℝ)]
  have h₅ : exp (-(n : ℝ) ^ 6) ≤ (n : ℝ)⁻¹ * exp (-(n : ℝ) ^ 3) * (n : ℝ)⁻¹ := by
    rw [mul_right_comm, ← sq, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left h₂ (exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]; congr 1; ring
  change (n : ℝ)⁻¹ < η at hη'
  exact h₅.trans ((mul_le_mul (mul_le_mul hη'.le hu.le (exp_pos _).le hη.le)
    h₁ (by positivity) (by positivity)).trans
      (le_mul_of_one_le_left (by positivity) (by linarith only [hD])))

private theorem absorb (hp : 4 ≤ p) (hd : p + 3 = n) (H : Fin n → Vec p) {A : ℝ}
    (hA : 0 < A) (hη : 0 < η) (hη' : η ≤ Regular.price / (exp 4 * A))
    (hu : 0 < u) (hD : 1 ≤ D) :
    2 * ((n + 1 : ℝ) * ((A * η * u * D) ^ p * weight beta H)) ≤
      (Regular.price * u * D) ^ p * weight beta H := by
  have hD₀ := zero_lt_one.trans_le hD
  have h₁ : 2 * (n + 1 : ℝ) ≤ exp 4 ^ p := by
    rw [← Real.exp_nat_mul]
    have hn : (n : ℝ) = p + 3 := by exact_mod_cast hd.symm
    have hp' : (4 : ℝ) ≤ p := by exact_mod_cast hp
    refine le_trans ?_ (Real.add_one_le_exp _)
    linarith only [hn, hp']
  have h₂ := (le_div_iff₀' (by positivity : 0 < exp 4 * A)).mp hη'
  rw [← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right h₁
    (by positivity : 0 ≤ (A * η * u * D) ^ p)).trans ?_) (weight_nonneg _ _)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by
    linarith only [mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ u * D)]) _

theorem fibers (hi : QuadraticIntervals) (hm : MatrixNets) : AllSNR.FiberEstimate := by
  obtain ⟨c, L, hc, hc', hL, hi⟩ := hi
  let q := c / 65536
  have hq : 0 < q := by unfold q; positivity
  have hcost := coverCost_pos hc hL
  have hprice := Regular.price_pos
  let η := min (min (1 / 256) (c / 2)) (Regular.price / (exp 4 * coverCost c L))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨a, ha, hm⟩ := hm q η hq hη
  refine ⟨min a 1, clusterCost q c, lt_min ha one_pos, clusterCost_pos hq hc, ?_⟩
  filter_upwards [eventually_ge_atTop 103, hi, hm, enough_eventually hq hη, width_floor hη,
    budget_grows (128 / Regular.price)] with n hn hI hM hen hw hbudget
  intro p hd x k hl hkp u hfloor ha' H hg _ hs hsmall
  have hn₀ : 0 < n := by omega
  have hk : 0 < k := by omega
  have hp : 4 ≤ p := by omega
  have hd' : p + 3 = n := by omega
  have hu := (exp_pos _).trans hfloor
  obtain ⟨hua, hu'⟩ := le_min_iff.mp ha'
  have hD := discard_ge_one H
  have haux : 128 * discard H * u ≤ √k := by
    refine le_trans ?_ (hbudget k hl)
    rw [le_div_iff₀ hprice]
    linarith only [hsmall]
  have hrot := Tail.Shifted.rotation_le H x (by omega : 0 < p / 100) (by omega)
    hk hkp hu.le hD (Regular.discard_spec hn₀ hg) haux
  refine hrot.trans ((mul_le_mul_of_nonneg_left (rows_bound hc hc' hL hI (by omega) hd'
    (by omega : p / 100 ≤ p) H hg hk hkp hu hu' hD hs hη (min_le_left _ _)
    (hw u hfloor _ hD) ?_) (by norm_num : (0 : ℝ) ≤ 2)).trans
      (absorb hp hd' H hcost hη (min_le_right _ _) hu hD))
  intro T hT hlarge
  obtain ⟨_, ht, hf, _⟩ := scale_bounds hn₀ hT
  exact ⟨hen p hd' k hl T hT hlarge, hM p hd' H hg k hk hkp u hu hua T hf ht hlarge⟩

theorem regular (hi : QuadraticIntervals) (hm : MatrixNets) : AllSNR.RegularRadiusEstimate :=
  (fibers hi hm).regular

theorem channel_estimates (hi : QuadraticIntervals) (hm : MatrixNets) : AllSNR.ChannelEstimates :=
  (regular hi hm).fixed.shifted.channel

theorem regular_of_intervals (hi : QuadraticIntervals) : AllSNR.RegularRadiusEstimate :=
  regular hi matrixNets

theorem shifted_of_intervals (hi : QuadraticIntervals) : AllSNR.ShiftedEstimate :=
  (regular_of_intervals hi).fixed.shifted

end MimoAllSNR.GaussianTails.RowCover

namespace MimoAllSNR.AllSNR

theorem all_snr_of_intervals (hi : GaussianTails.RowCover.QuadraticIntervals) :
    UniformRelativeRisk bounded :=
  all_snr_of_radius (GaussianTails.RowCover.regular_of_intervals hi)

end MimoAllSNR.AllSNR
