import MimoAllSNR.GaussianTails.Net.Low

/-! Accounting in natural logarithms. The lattice overhead is distributed
among its rows. Shrinking the cutoff lets one tenth of each rank pay for
all but `2n+3` of this overhead. A second tenth pays for sketches and
the polynomial grid factors outside a deterministic prefix. -/

noncomputable section

open Finset Real

namespace MimoAllSNR.GaussianTails.RowCover.Net

open Penalty (gamma gamma_pos beta)

variable {m n l : ℕ} {I J : Finset (Fin m)} {s R : Col m}
  {d B κ x y : ℝ}

private theorem prefix_charge (I : Finset (Fin m)) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∑ i ∈ I, if (i.val + 1 : ℝ) ≤ x then y else 0) ≤ x * y := by
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (Nat.floor_le hx)) hy
  rw [Nat.cast_le, ← card_range ⌊x⌋₊]
  refine card_le_card_of_injOn Fin.val ?_ (fun _ _ _ _ he => Fin.ext he)
  intro i hi
  exact mem_range.mpr (Nat.le_floor (by simpa using (mem_filter.mp hi).2))

private theorem overhead (I : Finset (Fin m)) :
    3 * (I.card + 1 : ℝ) ^ 2 ≤ 3 + ∑ i ∈ I, 12 * (i.val + 1 : ℝ) := by
  let f := fun i j : Fin m => if j ≤ i then (1 : ℝ) else 0
  have ha (i : Fin m) : ∑ j ∈ I, f i j ≤ (i.val + 1 : ℝ) := by
    rw [show (∑ j ∈ I, f i j) = _ from sum_boole (· ≤ i) I, ← Nat.cast_add_one,
      Nat.cast_le, ← Fin.card_Iic i]
    exact card_le_card (fun j hj => mem_Iic.mpr (mem_filter.mp hj).2)
  have h : ∑ _i ∈ I, ∑ _j ∈ I, (1 : ℝ) ≤ ∑ i ∈ I, ∑ j ∈ I, (f i j + f j i) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    unfold f
    split_ifs <;> norm_num
    omega
  simp only [sum_const, nsmul_eq_mul, mul_one, sum_add_distrib] at h
  rw [sum_comm (f := fun i j => f j i)] at h
  have h₁ : ∑ _i ∈ I, (1 : ℝ) ≤ ∑ i ∈ I, (i.val + 1 : ℝ) :=
    sum_le_sum fun i _ => le_add_of_nonneg_left (Nat.cast_nonneg _)
  rw [sum_const, nsmul_eq_mul] at h₁
  rw [← Finset.mul_sum]
  linarith only [h, h₁, sum_le_sum (s := I) (fun i _ => ha i)]

def cutoff (B : ℝ) := gamma / exp (10 * (12 + log (4 * B / gamma)))

theorem cutoff_pos (B : ℝ) : 0 < cutoff B := div_pos gamma_pos (exp_pos _)

theorem cutoff_le (hB : gamma ≤ B) : cutoff B ≤ gamma := by
  have hc : 1 ≤ 4 * B / gamma := (one_le_div gamma_pos).mpr (by linarith [gamma_pos])
  exact div_le_self gamma_pos.le (one_le_exp (by linarith [log_nonneg hc]))

private theorem axis_charge {i s R : ℝ} (hd : 0 < d) (hB : gamma ≤ B)
    (hi : 0 ≤ i) (hs : 0 < s) (hv : s ≤ cutoff B / d) (hr : 1 ≤ R)
    (hg : gamma * (i + 1) ≤ d ^ 2 * s * R) :
    12 * (i + 1) + i * log (4 * (B / d / s)) ≤
      (i + (i + 1) / 10) * log R + if i + 1 ≤ d then 2 * d else 0 := by
  let C := 4 * B / gamma
  let u := d / (i + 1)
  have hγ := gamma_pos
  have hB₀ := hγ.trans_le hB
  have hr₀ := zero_lt_one.trans_le hr
  have hu : 0 < u := by unfold u; positivity
  have hC : 1 ≤ C := (one_le_div hγ).mpr (by linarith only [hB, hγ])
  have hC₀ := zero_lt_one.trans_le hC
  have ht : 4 * (B / d / s) ≤ C * u * R := by
    unfold C u
    field_simp
    linarith only [hg]
  have ht' := log_le_log (by positivity) ht
  rw [log_mul (by positivity) hr₀.ne', log_mul hC₀.ne' hu.ne'] at ht'
  have ha : exp (10 * (12 + log C)) ≤ u * R := by
    have hh := hg.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv (sq_nonneg d)) hr₀.le)
    change gamma * (i + 1) ≤ d ^ 2 * (gamma / exp (10 * (12 + log C)) / d) * R at hh
    unfold u
    field_simp at hh ⊢
    linarith only [hh]
  have ha' := log_le_log (exp_pos _) ha
  rw [log_exp, log_mul hu.ne' hr₀.ne'] at ha'
  have hc := log_nonneg hC
  split
  next hj =>
    have hmul : (i + 1) * log u ≤ d := (mul_le_mul_of_nonneg_left
      (log_le_self hu.le) (by positivity : 0 ≤ i + 1)).trans_eq
        (mul_div_cancel₀ _ (by positivity))
    have hlog := log_nonneg ((one_le_div (by positivity : 0 < i + 1)).mpr hj)
    linarith only [hmul, hlog, hc, hd, mul_le_mul_of_nonneg_left ht' hi,
      mul_le_mul_of_nonneg_left ha' (by positivity : 0 ≤ i + 1)]
  next hj =>
    have hlog := log_nonpos hu.le ((div_le_one (by positivity)).mpr (le_of_not_ge hj))
    linarith only [hc, mul_le_mul_of_nonneg_left (ht'.trans (by
        linarith only [hlog] : _ ≤ log C + log R)) hi,
      mul_le_mul_of_nonneg_left (ha'.trans (by
        linarith only [hlog] : _ ≤ log R)) (by positivity : 0 ≤ i + 1)]

private theorem lattice_charge (hd : 0 < d) (hB : gamma ≤ B)
    (hs : ∀ i, 0 < s i) (hv : ∀ i ∈ I, s i ≤ cutoff B / d) (hr : ∀ i, 1 ≤ R i)
    (hg : ∀ i, gamma * (i.val + 1 : ℝ) ≤ d ^ 2 * s i * R i) :
    latticeCost I s (B / d) ≤ 3 + 2 * d ^ 2 +
      ∑ i ∈ I, ((i.val : ℝ) + (i.val + 1 : ℝ) / 10) * log (R i) := by
  have h := sum_le_sum (s := I) fun i hi =>
    axis_charge hd hB (Nat.cast_nonneg i.val) (hs i) (hv i hi) (hr i) (hg i)
  rw [sum_add_distrib, sum_add_distrib] at h
  unfold latticeCost
  linarith only [h, overhead I, prefix_charge I hd.le (by positivity : 0 ≤ 2 * d)]

def axesGrid (n : ℕ) (R : Col m) : Col m := fun i => (n : ℝ) ^ 4 * R i

private def multiplicity (i : ℕ) : ℝ := if i = 0 then 1 else 2

private theorem vector_charge (hn : 1 ≤ (n : ℝ)) (hr : ∀ i, 1 ≤ R i) (hIJ : I ⊆ J) :
    vectorCost I (axesGrid n R) + vectorCost (rest I) (axesGrid n R) ≤
      2 * (J.card * bits n) + ∑ i ∈ I, multiplicity i * log (R i) := by
  have hn₀ := zero_lt_one.trans_le hn
  have h (i) : log (4 * axesGrid n R i) = bits n + log (R i) := by
    have := zero_lt_one.trans_le (hr i)
    rw [axesGrid, ← mul_assoc, log_mul (by positivity) (by positivity)]
    rfl
  have hc : (I.card : ℝ) * bits n ≤ J.card * bits n :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hIJ)) (bits_nonneg hn)
  unfold vectorCost rest
  simp_rw [h]
  rw [sum_filter, ← sum_add_distrib]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 2))
    (le_refl _))
  rw [← mul_assoc, mul_comm (2 : ℝ), mul_assoc, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i.val = 0
  · simp [multiplicity, hi]
    linarith only [bits_nonneg hn]
  simp only [multiplicity, hi, Nat.pos_of_ne_zero hi, ↓reduceIte]
  linarith

private theorem sketch_charge (J : Finset (Fin m)) (hx : 0 ≤ x) (hy : 0 ≤ y) (hyx : y ≤ x)
    (hb : (2 + 4 * (l : ℝ)) * bits n ≤ y) (hr : ∀ i, 1 ≤ R i)
    (hR : ∀ i ∈ J, x < (i.val + 1 : ℝ) → 10 ≤ log (R i)) :
    2 * (J.card * bits n) + 2 * (l * (J.card * bits n + J.card * bits n)) ≤
      x * y + ∑ i ∈ J, (i.val + 1 : ℝ) / 10 * log (R i) := by
  have h (i) (hi : i ∈ J) : (2 + 4 * (l : ℝ)) * bits n ≤
      (if (i.val + 1 : ℝ) ≤ x then y else 0) + (i.val + 1 : ℝ) / 10 * log (R i) := by
    split
    · exact hb.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (log_nonneg (hr i))))
    next h =>
      have ht := lt_of_not_ge h
      linarith only [hb, hyx, ht, mul_le_mul_of_nonneg_left (hR i hi ht)
        (by positivity : 0 ≤ (i.val + 1 : ℝ))]
  have hs := sum_le_sum h
  rw [sum_const, nsmul_eq_mul, sum_add_distrib] at hs
  linarith only [hs, prefix_charge J hx hy]

def netCost (I J : Finset (Fin m)) (s R : Col m) (B : ℝ) (n l : ℕ) :=
  vectorCost I (axesGrid n R) + vectorCost (rest I) (axesGrid n R) + latticeCost I s B +
    (l * (J.card * bits n + J.card * bits n) + l * (J.card * bits n + J.card * bits n))

theorem charge (hn : 1 ≤ (n : ℝ)) (hd : 0 < d) (hd' : d ^ 2 = n) (hB : gamma ≤ B)
    (hIJ : I ⊆ J) (hs : ∀ i, 0 < s i) (hv : ∀ i ∈ I, s i ≤ cutoff B / d)
    (hr : ∀ i, 1 ≤ R i) (hg : ∀ i, gamma * (i.val + 1 : ℝ) ≤ d ^ 2 * s i * R i)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hyx : y ≤ x) (hxy : x * y = n)
    (hb : (2 + 4 * (l : ℝ)) * bits n ≤ y)
    (hR : ∀ i ∈ J, x < (i.val + 1 : ℝ) → 10 ≤ log (R i)) :
    netCost I J s R (B / d) n l ≤ 3 + 3 * n +
      ∑ i : Fin m, (beta i - 1) * log (R i) := by
  have h₁ := lattice_charge hd hB hs hv hr hg
  have h₂ := vector_charge hn hr hIJ
  have h₃ := sketch_charge J hx hy hyx hb hr hR
  rw [hd'] at h₁
  rw [hxy] at h₃
  have h₄ : (∑ i ∈ I, multiplicity i * log (R i)) +
      (∑ i ∈ I, ((i.val : ℝ) + (i.val + 1 : ℝ) / 10) * log (R i)) +
      (∑ i ∈ J, (i.val + 1 : ℝ) / 10 * log (R i)) ≤
      ∑ i : Fin m, (beta i - 1) * log (R i) := by
    refine le_trans (add_le_add (add_le_add (sum_le_univ_sum_of_nonneg
      (fun i => mul_nonneg (by unfold multiplicity; split <;> norm_num) (log_nonneg (hr i))))
      (sum_le_univ_sum_of_nonneg (fun i => mul_nonneg (by positivity) (log_nonneg (hr i)))))
      (sum_le_univ_sum_of_nonneg (fun i => mul_nonneg (by positivity) (log_nonneg (hr i))))) ?_
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : i.val = 0 <;> simp [beta, multiplicity, hi] <;> linarith
  unfold netCost
  linarith only [h₁, h₂, h₃, h₄]

end MimoAllSNR.GaussianTails.RowCover.Net
