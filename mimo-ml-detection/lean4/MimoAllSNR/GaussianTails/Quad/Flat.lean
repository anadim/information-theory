import MimoAllSNR.GaussianTails.Quad.Root

/-! The zero-centered flat estimate. Tilt separately on the centered
tail quadratic and on two linear projections; this avoids a second
derivative test under a nonstandard Gaussian law. -/

noncomputable section

open Finset MeasureTheory Real

namespace MimoAllSNR.GaussianTails.RowCover.Quad

variable {n m : ℕ} {i : Fin m} {a b e q v : X m} {w s r h B : ℝ}

private def headSlab (a b : X m) (i : Fin m) (w : ℝ) :=
  band a b 0 w ∩ {x | edge ≤ |grad (a i) (b i) (x i)|}

private theorem head_bound (a b : X m) (i : Fin m) (hw : 0 < w) :
    (normalVec m).real (headSlab a b i w) ≤ 8 * w / edge := by
  let e : X m := Pi.single i 1
  have hn : sqNorm e = 1 := by simp [sqNorm, e, Pi.single_apply]
  refine le_trans (measureReal_mono ?_) ((slab_le a b hn hw.le edge_pos zero_le_one).trans_eq
    (mul_one _))
  rintro x ⟨hx, hd⟩
  refine ⟨hx, ?_, (pdf_bounds _).1⟩
  have hp : projection (a * e) x = a i * x i := by simp [projection, e, Pi.single_apply]
  have hb : projection b e = b i := by simp [projection, e, Pi.single_apply]
  rw [hp, hb, ← mul_assoc]
  exact hd

private theorem cover (H : Scales n a i w s r) (U : Perp b i h e)
    (hb : (1 / 256) ^ 2 ≤ sqNorm b) (ht : |∑ j ∈ rest i, a j| ≤ edge)
    (hw : w ≤ edge) :
    band a b 0 w ⊆ (headSlab a b i w ∪ perpSlab a b e w h) ∪
      (rare a b w (cut i a) 0 ∪
        (rare a b w 0 (√s • e) ∪ rare a b w 0 ((√s)⁻¹ • (a * e)))) := by
  intro x hx
  rcases le_total edge |grad (a i) (b i) (x i)| with hd | hd
  · exact Or.inl (Or.inl ⟨hx, hd⟩)
  rcases le_total edge |score (cut i a) 0 x| with hq | hq
  · exact Or.inr (Or.inl ⟨hx, hq⟩)
  rcases le_total edge |score 0 (√s • e) x| with hy | hy
  · exact Or.inr (Or.inr (Or.inl ⟨hx, hy⟩))
  rcases le_total edge |score 0 ((√s)⁻¹ • (a * e)) x| with hu | hu
  · exact Or.inr (Or.inr (Or.inr ⟨hx, hu⟩))
  exact Or.inl (Or.inr (U.remote_slab H hx (U.forced_linear H hb ht hw hx hd hq) hy hu))

def rareCost := boost 14 * 128 ^ 14 * (10 ^ 24 * price)

theorem rareCost_pos : 0 < rareCost := by
  have := price_pos
  have := boost_pos 14
  unfold rareCost
  positivity

private theorem rare_bound (hs : 0 < s) (hB : Cap a w B)
    (hc : B * s ^ 7 ≤ 10 ^ 24 * price * w) (b : X m)
    (hq : sqNorm q + sqNorm v ≤ 128 ^ 2 * s) :
    (normalVec m).real (rare a b w q v) ≤ rareCost * w := by
  have hh : ∑ j, (q j ^ 2 + v j ^ 2) ≤ (128 * √s) ^ 2 := by
    rw [sum_add_distrib, mul_pow, Real.sq_sqrt hs.le]
    exact hq
  refine (hB.deviation b (by positivity) hh 14).trans ?_
  rw [mul_pow, show (√s) ^ 14 = s ^ 7 by
    rw [show 14 = 2 * 7 from rfl, pow_mul, Real.sq_sqrt hs.le]]
  exact (le_of_eq (by ring :
    boost 14 * (128 ^ 14 * s ^ 7) * B = boost 14 * 128 ^ 14 * (B * s ^ 7))).trans
    ((mul_le_mul_of_nonneg_left hc (mul_nonneg (boost_pos _).le (by positivity))).trans_eq
      (by unfold rareCost; ring))

private theorem small_projections (H : Scales n a i w s r) (U : Perp b i h e) :
    sqNorm (cut i a) ≤ 128 ^ 2 * s ∧ sqNorm (√s • e) ≤ 128 ^ 2 * s ∧
      sqNorm ((√s)⁻¹ • (a * e)) ≤ 128 ^ 2 * s := by
  have hs := H.spos
  have hs' : s ≤ 128 ^ 2 * s := by linarith only [hs]
  have hv : sqNorm (a * e) ≤ s ^ 2 := by
    refine weighted_length a e U.norm fun j hj => H.off j (mem_erase.mpr ⟨?_, mem_univ _⟩)
    rintro rfl
    exact hj U.orth
  rw [cut_sq, sqNorm_smul, sqNorm_smul, inv_pow, Real.sq_sqrt hs.le, inv_mul_eq_div]
  refine ⟨H.tail.trans ?_, (mul_le_of_le_one_right hs.le U.norm).trans hs',
    le_trans ((div_le_iff₀ hs).mpr (by rw [← sq]; exact hv) : sqNorm (a * e) / s ≤ s) hs'⟩
  rw [sq]
  exact mul_le_mul_of_nonneg_right (by linarith only [H.sb]) hs.le

def flatCost := 40 / edge + 3 * rareCost

theorem flatCost_pos : 0 < flatCost := by
  have := edge_pos
  have := rareCost_pos
  unfold flatCost
  positivity

theorem Scales.flat (H : Scales n a i w s r) (hb : (1 / 256) ^ 2 ≤ sqNorm b)
    (hB : Cap a w B) (hc : B * s ^ 7 ≤ 10 ^ 24 * price * w)
    (ht : |∑ j ∈ rest i, a j| ≤ edge) :
    prob a b 0 w ≤ flatCost * w := by
  have hw := H.wpos
  have hd := edge_pos
  rcases le_or_gt w edge with hw' | hw'
  · obtain ⟨h, e, U⟩ := perp_exists b i
    obtain ⟨h₁, h₂, h₃⟩ := small_projections H U
    have hz : sqNorm (0 : X m) = 0 := by simp [sqNorm]
    have hr₁ := rare_bound (q := cut i a) (v := 0) H.spos hB hc b (by rwa [hz, add_zero])
    have hr₂ := rare_bound (q := 0) (v := √s • e) H.spos hB hc b (by rwa [hz, zero_add])
    have hr₃ := rare_bound (q := 0) (v := (√s)⁻¹ • (a * e)) H.spos hB hc b
      (by rwa [hz, zero_add])
    refine (measureReal_mono (cover H U hb ht hw')).trans ((measureReal_union_le _ _).trans
      ((add_le_add ((measureReal_union_le _ _).trans
        (add_le_add (head_bound a b i hw) (U.slab_le a hw)))
        ((measureReal_union_le _ _).trans (add_le_add hr₁
          ((measureReal_union_le _ _).trans (add_le_add hr₂ hr₃))))).trans_eq ?_))
    unfold flatCost
    ring
  have hu : 1 ≤ w / edge := (one_le_div hd).mpr hw'.le
  refine (prob_le_one _ _ _ _).trans ?_
  unfold flatCost
  rw [div_eq_mul_inv] at hu ⊢
  linarith only [hu, mul_pos rareCost_pos hw]

end MimoAllSNR.GaussianTails.RowCover.Quad
