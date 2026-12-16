import MimoAllSNR.GaussianTails.Quad.Slices

/-! Completing two squares confines the two normalized gradients to
one annulus for like signs. With unrestricted signs, sum gradient
annuli from the width to one. This latter loss is used only when the
non-leading spectrum is very small. -/

noncomputable section

open MeasureTheory Real

namespace MimoAllSNR.GaussianTails.RowCover.Quad

variable {a b A B c d w t : ℝ}

private def shell (a b A B c w d : ℝ) :=
  strip a b A B c w ∩ window a b d ×ˢ window A B d

private theorem shell_le (ha : t ≤ |a|) (hA : t ≤ |A|) (ht : 0 < t)
    (hw : 0 < w) (b B c : ℝ) (N : ℕ) :
    pair.real (shell a b A B c w (exp N * w)) ≤ (2 + 96 * N) * w / t := by
  have ha₀ := ht.trans_le ha
  have hA₀ := ht.trans_le hA
  induction N with
  | zero =>
    rw [Nat.cast_zero, exp_zero, one_mul]
    refine (measureReal_mono (s₂ := window a b w ×ˢ (Set.univ : Set ℝ))
      (fun z h => ⟨h.2.1, trivial⟩)).trans ?_
    rw [measureReal_prod_prod, probReal_univ, mul_one]
    refine (window_le ha₀ hw.le b).trans ?_
    rw [mul_zero, add_zero, ← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) ht ha
  | succ N ih =>
    let d := exp N * w
    have hd : 0 < d := by unfold d; positivity
    have h : exp (↑(N + 1) : ℝ) * w ≤ 3 * d := by
      rw [Nat.cast_succ, exp_add]
      unfold d
      linarith only [mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le
        (by positivity : 0 ≤ exp N * w)]
    have hs : shell a b A B c w (exp (↑(N + 1) : ℝ) * w) ⊆
        shell a b A B c w d ∪ (cross a b A B c w d (3 * d) ∪
          Prod.swap ⁻¹' cross A B a b c w d (3 * d)) := by
      rintro z ⟨hz, hx, hy⟩
      rcases le_total d |grad a b z.1| with h₁ | h₁
      · exact Or.inr (Or.inl ⟨⟨hz, h₁⟩, trivial, le_trans hy h⟩)
      rcases le_total d |grad A B z.2| with h₂ | h₂
      · exact Or.inr (Or.inr ⟨⟨strip_swap hz, h₂⟩, trivial, le_trans hx h⟩)
      exact Or.inl ⟨hz, h₁, h₂⟩
    have hc (x : ℝ) (hx : t ≤ x) : 2 * (3 * d / x) * (8 * w / d) ≤ 48 * w / t := by
      have := ht.trans_le hx
      exact (le_of_eq (by field_simp; ring : 2 * (3 * d / x) * (8 * w / d) = 48 * w / x)).trans
        (div_le_div_of_nonneg_left (by positivity) ht hx)
    refine (measureReal_mono hs).trans ((measureReal_union_le _ _).trans ((add_le_add ih
      ((measureReal_union_le _ _).trans (add_le_add
        ((cross_le _ _ _ _ hA₀ hw.le hd (by positivity)).trans (hc _ hA))
        (swap_le ((cross_le _ _ _ _ ha₀ hw.le hd (by positivity)).trans (hc _ ha)))))).trans_eq ?_))
    rw [Nat.cast_succ]
    ring

theorem arbitrary_pair (ha : t ≤ |a|) (hA : t ≤ |A|) (ht : 0 < t)
    (b B c : ℝ) (N : ℕ) (hw : exp (-(N : ℝ)) ≤ w) :
    pair.real (strip a b A B c w) ≤ (2 + 96 * N) * w / t + 16 * w := by
  have hw₀ := (exp_pos _).trans_le hw
  have h : 1 ≤ exp N * w := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _), mul_comm] at hw
    exact hw
  have hi : strip a b A B c w ⊆ shell a b A B c w (exp N * w) ∪
      (steep a b A B c w 1 ∪ Prod.swap ⁻¹' steep A B a b c w 1) := by
    intro z hz
    rcases le_total 1 |grad a b z.1| with hx | hx
    · exact Or.inr (Or.inl ⟨hz, hx⟩)
    rcases le_total 1 |grad A B z.2| with hy | hy
    · exact Or.inr (Or.inr ⟨strip_swap hz, hy⟩)
    exact Or.inl ⟨hz, hx.trans h, hy.trans h⟩
  have hb (a b A B : ℝ) : pair.real (steep a b A B c w 1) ≤ 8 * w := by
    simpa using steep_le a b A B c hw₀.le one_pos Set.univ
  exact (measureReal_mono hi).trans ((measureReal_union_le _ _).trans ((add_le_add
    (shell_le ha hA ht hw₀ _ _ _ N) ((measureReal_union_le _ _).trans
      (add_le_add (hb _ _ _ _) (swap_le (hb _ _ _ _))))).trans_eq (by ring)))

private def speed (a b x : ℝ) := grad a b x ^ 2 / |a|

private theorem speed_le {x r : ℝ} (ha : 0 < |a|) (hr : 0 ≤ r)
    (h : speed a b x ≤ r ^ 2) : |grad a b x| ≤ √|a| * r := by
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt ha.le, mul_comm]
  exact (div_le_iff₀ ha).mp h

private theorem speed_ge {x r : ℝ} (ha : 0 < |a|) (h : r ^ 2 ≤ speed a b x) :
    √|a| * r ≤ |grad a b x| := by
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs, mul_pow, Real.sq_sqrt ha.le, mul_comm]
  exact (le_div_iff₀ ha).mp h

private theorem energy_band (ha : 0 < a) (hA : 0 < A) {z : ℝ × ℝ}
    (hz : z ∈ strip a b A B c w) :
    |speed a b z.1 + speed A B z.2 - (4 * c + b ^ 2 / a + B ^ 2 / A)| ≤ 4 * w := by
  rw [show speed a b z.1 + speed A B z.2 - (4 * c + b ^ 2 / a + B ^ 2 / A) =
      4 * (term a b z.1 + term A B z.2 - c) by
        unfold speed grad term
        rw [abs_of_pos ha, abs_of_pos hA]
        field_simp
        ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  exact mul_le_mul_of_nonneg_left hz (by norm_num)

private theorem cross_cost (ha : 0 < |a|) (hA : 0 < |A|) (hw : 0 ≤ w) (hd : 0 < d)
    (b B c : ℝ) : pair.real (cross a b A B c w (√|a| * (d / 2)) (√|A| * (2 * d))) ≤
      64 * w / (√|a| * √|A|) := by
  refine (cross_le _ _ _ _ hA hw (by positivity) (by positivity)).trans_eq ?_
  field_simp
  rw [Real.sq_sqrt hA.le]
  ring

theorem positive_pair (ha : 0 < a) (hA : 0 < A) (hw : 0 < w) (b B c : ℝ) :
    pair.real (strip a b A B c w) ≤ 128 * w / (√|a| * √|A|) := by
  let R := 4 * c + b ^ 2 / a + B ^ 2 / A
  have ha₀ : 0 < |a| := by positivity
  have hA₀ : 0 < |A| := by positivity
  have hh (z) (hz : z ∈ strip a b A B c w) :
      -(4 * w) ≤ speed a b z.1 + speed A B z.2 - R ∧
        speed a b z.1 + speed A B z.2 - R ≤ 4 * w := abs_le.mp (energy_band ha hA hz)
  have hn (a b x : ℝ) : 0 ≤ speed a b x := by unfold speed; positivity
  rcases le_or_gt R (8 * w) with hr | hr
  · let d := √(12 * w)
    have hd : d ^ 2 = 12 * w := Real.sq_sqrt (by positivity)
    have hs : strip a b A B c w ⊆ window a b (√|a| * d) ×ˢ window A B (√|A| * d) := by
      intro z hz
      exact ⟨speed_le ha₀ (sqrt_nonneg _) (by linarith only [(hh z hz).2, hn A B z.2, hr, hd]),
        speed_le hA₀ (sqrt_nonneg _) (by linarith only [(hh z hz).2, hn a b z.1, hr, hd])⟩
    have hd₀ : 0 < d := by unfold d; positivity
    refine (measureReal_mono hs).trans ?_
    rw [measureReal_prod_prod]
    refine (mul_le_mul (window_le ha₀ (by positivity) b) (window_le hA₀ (by positivity) B)
      measureReal_nonneg (by positivity)).trans ?_
    field_simp
    simp only [Real.sq_sqrt ha₀.le, Real.sq_sqrt hA₀.le, hd]
    linarith only [show 0 ≤ |a| * |A| * w by positivity]
  have hr₀ : 0 < R := by linarith only [hw, hr]
  let d := √R
  have hd : 0 < d := sqrt_pos.mpr hr₀
  have hd' : d ^ 2 = R := Real.sq_sqrt hr₀.le
  have hs : strip a b A B c w ⊆ cross a b A B c w (√|a| * (d / 2)) (√|A| * (2 * d)) ∪
      Prod.swap ⁻¹' cross A B a b c w (√|A| * (d / 2)) (√|a| * (2 * d)) := by
    intro z hz
    have h := hh z hz
    rcases le_or_gt ((d / 2) ^ 2) (speed a b z.1) with h₁ | h₁
    · exact Or.inl ⟨⟨hz, speed_ge ha₀ h₁⟩, trivial, speed_le hA₀ (by positivity)
        (by linarith only [h.2, hr, hd', hn a b z.1, hr₀])⟩
    exact Or.inr ⟨⟨strip_swap hz, speed_ge (x := z.2) hA₀
      (by linarith only [h.1, hr, hd', h₁])⟩, trivial,
      speed_le (x := z.1) ha₀ (by positivity) (by linarith only [h₁, hd', hr₀])⟩
  exact (measureReal_mono hs).trans ((measureReal_union_le _ _).trans
    ((add_le_add (cross_cost ha₀ hA₀ hw.le hd _ _ _)
      (swap_le (cross_cost hA₀ ha₀ hw.le hd _ _ _))).trans_eq (by ring)))

end MimoAllSNR.GaussianTails.RowCover.Quad
