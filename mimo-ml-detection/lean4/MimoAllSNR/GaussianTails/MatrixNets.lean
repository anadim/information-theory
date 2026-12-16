import MimoAllSNR.GaussianTails.Net.Schedule

/-! The deterministic matrix cover of the signed row witness. The
singular values fix the set before the Gaussian rows are presented. -/

noncomputable section

open Filter Finset Matrix Real
open scoped Matrix.Norms.Frobenius

namespace MimoAllSNR.GaussianTails.RowCover

open Scale Penalty Net

namespace Net

variable {m p n l : ℕ} {I J : Finset (Fin m)} {t : Fin m} {s R : Col m}
  {B a c v w e F : ℝ}

def ensemble (I J : Finset (Fin m)) (t : Fin m) (s R : Col m) (B e a c v : ℝ) (n l : ℕ) :=
  let S := products J n l (2 * a) (c / v)
  image₂ (· + ·) (low I t s (axesGrid n R) B e n) (image₂ (· - ·) S S)

theorem ensemble_card (hn : 1 ≤ (n : ℝ)) (hr : ∀ i, 1 ≤ R i)
    (hB : ∀ i ∈ I, 1 ≤ B / s i) (J : Finset (Fin m)) (t : Fin m) (e a c v : ℝ) (l : ℕ) :
    ((ensemble I J t s R B e a c v n l).card : ℝ) ≤ exp (netCost I J s R B n l) := by
  have h₁ := low_card (r := axesGrid n R)
    (fun i => one_le_mul_of_one_le_of_one_le (one_le_pow₀ hn) (hr i)) hB t e n
  have h₂ := products_card hn l J (2 * a) (c / v)
  exact pair_card _ h₁ (pair_card _ h₂ h₂)

theorem ensemble_cover {G : Fin p → Vec m} {P N : Sq m}
    (hp : 0 < p) (hG : Bounded G) (hn : 1 ≤ (n : ℝ)) (hm : m ≤ n)
    (ht : t.val = 0) (hl : 0 < l) (hIJ : I ⊆ J)
    (ha : 0 < a) (hc : 0 < c) (hv : 0 < v) (hw : 0 < w)
    (hs : ∀ i, 0 < s i) (hi : ∀ i ∉ I, v ≤ s i) (hj : ∀ i ∉ J, w ≤ s i)
    (he : 0 < e) (hB : 0 < B) (hb : ∀ i ∈ I, 1 ≤ B / s i)
    (hF : 0 < F) (hr : ∀ i, F ≤ e / n * axesGrid n R i * s i)
    (hh : highError n l a c v w ≤ e) (hP : Shape s a c P) (hN : Shape s a c N)
    (hA : LowData s (P - N) F B e) :
    ∃ M ∈ ensemble I J t s R B e a c v n l, M.IsHermitian ∧
      expense G (P - N - M) ≤ 614 * e := by
  obtain ⟨U, hu, hu', hu₁⟩ := high_cover hp hG hl hn hm ha hc hv hw hIJ hi hj hP
  obtain ⟨V, hv, hv', hv₁⟩ := high_cover hp hG hl hn hm ha hc hv hw hIJ hi hj hN
  obtain ⟨M, hM, hM', hM₁⟩ := low_cover hp hG hn hm he hB hs hb hF hr ht hA
  refine ⟨_, mem_image₂_of_mem hM (mem_image₂_of_mem hu hv), hM'.add (hu'.sub hv'), ?_⟩
  rw [show P - N - (M + (U - V)) = block I (P - N) - M +
    ((P - block I P - U) - (N - block I N - V)) by rw [block_sub]; abel]
  refine (expense_add G _ _).trans ((add_le_add hM₁ ((expense_sub G _ _).trans
    (add_le_add (hu₁.trans hh) (hv₁.trans hh)))).trans_eq ?_)
  ring

private theorem budget (hp : 12 ≤ p) (hd : p + 3 = n) (hm : m ≤ p) (H : Fin n → Vec p) :
    exp (3 + 3 * (n : ℝ) + ∑ i : Fin m, (beta i - 1) * log (factor H i)) ≤ matrixBudget H := by
  rw [exp_add, exp_sum, matrixBudget, ← exp_nat_mul]
  refine mul_le_mul (exp_le_exp.mpr ?_) ?_ (prod_nonneg fun _ _ => (exp_pos _).le)
    (exp_pos _).le
  · exact_mod_cast (show 3 + 3 * n ≤ p * 4 by omega)
  have h (i : ℕ) : 1 ≤ factor H i ^ (beta i - 1) := by
    refine Real.one_le_rpow (factor_one_le H i) ?_
    unfold beta
    split <;> linarith only [Nat.cast_nonneg (α := ℝ) i]
  have he (i : ℕ) : exp ((beta i - 1) * log (factor H i)) = factor H i ^ (beta i - 1) := by
    rw [mul_comm, ← Real.rpow_def_of_pos (zero_lt_one.trans_le (factor_one_le H i))]
  simp_rw [he]
  rw [Fin.prod_univ_eq_prod_range (fun i => factor H i ^ (beta i - 1))]
  exact prod_mono_set_of_one_le₀ h (range_mono hm)

theorem covers {q η u T B r : ℝ} {k : ℕ} (hp : 100 ≤ p) (hd : p + 3 = n)
    (hq : 0 < q) (hη : 0 < η) (hB : gamma ≤ B) (hL : allowance q ≤ B * (η / 1000000))
    (h : Schedule n l r (cutoff B) (allowance q) (η / 1000000))
    (H : Fin n → Vec p) (hg : 0 < gain H 0) (hk : 0 < k) (hk' : k ≤ p)
    (hu : 0 < u) (hT : floorT n ≤ T) (hl : T = 1 ∨ large q p k) :
    ∃ S : Finset (Sq (p / 100)), Covers H k η u T S := by
  let m := p / 100
  have hm : m ≤ n := by unfold m; omega
  have hp₀ : 0 < p := by omega
  have hn : 0 < n := by omega
  have hn₀ := zero_lt_one.trans_le h.one
  have hr₀ := zero_lt_one.trans_le h.base
  have hκ := cutoff_pos B
  have hB₀ := gamma_pos.trans_le hB
  have hT₀ : 0 < T := (by positivity : 0 < (n : ℝ)⁻¹).trans_le (h.scale hT).1
  let t : Fin m := ⟨0, by unfold m; omega⟩
  let s : Col m := fun i => spectrum H i
  let R : Col m := fun i => factor H i
  let I := univ.filter fun i => s i ≤ cutoff B / √n
  let J := univ.filter fun i => s i ≤ r ^ 16 / √n
  let e := meshWidth (η / 1000000) u T
  have he : 0 < e := by unfold e meshWidth; positivity
  have hIJ : I ⊆ J := fun i hi => mem_filter.mpr ⟨mem_univ _,
    (mem_filter.mp hi).2.trans (div_le_div_of_nonneg_right h.order (sqrt_nonneg _))⟩
  have hgain (i : Fin m) : 0 < gain H i := hg.trans_le (gain_mono H (Nat.zero_le _))
  have hs (i) : 0 < s i := by
    have h₁ := hgain i
    rw [spectrum_eq hn] at h₁
    exact pos_of_mul_pos_right h₁ hn₀.le
  have h₁ (i) : gamma * (i.val + 1 : ℝ) ≤ (√n) ^ 2 * s i * R i := by
    rw [Real.sq_sqrt hn₀.le, show (n : ℝ) * s i = gain H i from (spectrum_eq hn H i).symm]
    exact (div_le_iff₀' (hgain i)).mp (le_max_right _ _)
  have h₂ (i) : gamma ≤ n * s i * R i := by
    have ht := h₁ i
    rw [Real.sq_sqrt hn₀.le] at ht
    exact (le_mul_of_one_le_right gamma_pos.le (by simp)).trans ht
  have hr (i) : 1 ≤ R i := factor_one_le H _
  have hb (i) (hi : i ∈ I) : 1 ≤ B / √n / s i :=
    (one_le_div (hs i)).mpr ((mem_filter.mp hi).2.trans (div_le_div_of_nonneg_right
      ((cutoff_le hB).trans hB) (sqrt_nonneg _)))
  refine ⟨ensemble I J t s R (B / √n) e (mass p k) (energy p k u) (cutoff B / √n) n l,
    (ensemble_card h.one hr hb J t _ _ _ _ l).trans ?_, ?_⟩
  · refine le_trans (exp_le_exp.mpr (charge h.one (by positivity) (Real.sq_sqrt hn₀.le) hB hIJ hs
      (fun _ hi => (mem_filter.mp hi).2) hr h₁ (by positivity : 0 ≤ r ^ 67) (by positivity)
      (pow_le_pow_right₀ h.base (by decide)) (by rw [← pow_add]; exact h.total) h.size
      (fun i hi hj => h.costly (hr i) (mem_filter.mp hi).2 (h₁ i) hj)))
      (budget (by omega) hd (by unfold m; omega : m ≤ p) H)
  intro G hG P N hparts hclose
  obtain ⟨hP, hN, hA⟩ := parameters (by omega) hd hk hk' hq hu (h.scale hT).1 hL hl hparts hclose
  have ha := mass_pos hp₀ hk
  have hc := energy_pos hp₀ hk hu
  obtain ⟨M, hM, hsym, hcost⟩ := ensemble_cover hp₀ hG h.one hm (t := t) rfl h.positive hIJ
    ha hc (by positivity : 0 < cutoff B / √n) (by positivity : 0 < r ^ 16 / √n) hs
    (fun i hi => le_of_not_ge fun he => hi (mem_filter.mpr ⟨mem_univ _, he⟩))
    (fun i hi => le_of_not_ge fun he => hi (mem_filter.mpr ⟨mem_univ _, he⟩))
    he (by positivity) hb (mul_pos (allowance_pos q) hu)
    (fun i => h.direction_price (by positivity) hu hT (h₂ i))
    (h.error hκ (by positivity) hu hT ha hc (product_size (by omega) hd hk hu)) hP hN hA
  obtain ⟨h₃, h₄, h₅⟩ := expense_spec hp₀ hcost
  have heq : meshWidth η u T = 1000000 * e := by unfold e meshWidth; ring
  refine ⟨M, hM, hsym, ?_⟩
  rw [heq]
  exact ⟨by linarith only [he, h₃], by linarith only [he, h₄],
    by linarith only [h₅, show 0 ≤ (p : ℝ) * e by positivity]⟩

end Net

/-- No auxiliary probability bound or channel regularity is needed for the
matrix cover. All constants and cutoffs precede the choice of rows. -/
theorem matrixNets : MatrixNets := by
  intro q η hq hη
  let δ := η / 1000000
  let B := gamma + allowance q / δ
  have hδ : 0 < δ := by unfold δ; positivity
  have hB : gamma ≤ B := le_add_of_nonneg_right (div_nonneg (allowance_pos q).le hδ.le)
  have hL : allowance q ≤ B * δ :=
    (div_le_iff₀ hδ).mp (le_add_of_nonneg_left gamma_pos.le)
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [eventually_ge_atTop 103, schedule (cutoff B) (allowance q) hδ]
    with n hn hs
  obtain ⟨l, r, h⟩ := hs
  intro p hd H hg k hk hk' u hu _ T hT _ hl
  exact Net.covers (by omega) hd hq hη hB hL h H hg hk hk' hu hT hl

end MimoAllSNR.GaussianTails.RowCover
