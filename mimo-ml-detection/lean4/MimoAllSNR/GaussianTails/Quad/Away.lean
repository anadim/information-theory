import MimoAllSNR.GaussianTails.Quad.Deviation
import MimoAllSNR.GaussianTails.Quad.Direction

/-! Away from the exceptional signed pair, a derivative in the linear
direction removes the square-root loss from the leading eigenvalue. -/

noncomputable section

open Finset MeasureTheory Real

namespace MimoAllSNR.GaussianTails.RowCover.Quad

variable {m n : ℕ} {i : Fin m} {a b : X m} {w s r B : ℝ}

theorem score_linear (v x : X m) : score 0 v x = projection v x := by
  simp [score, projection]

theorem score_smul (u : ℝ) (v x : X m) : score 0 (u • v) x = u * projection v x := by
  simp only [score_linear, projection, Pi.smul_apply, smul_eq_mul, mul_sum, mul_assoc]

theorem root_le {x : ℝ} (hx : x ≤ 8192) : √x ≤ 128 := by
  rw [Real.sqrt_le_iff]
  constructor <;> linarith

def awayCost := 1024 / edge + 128 * boost 1 * price

theorem awayCost_pos : 0 < awayCost := by
  have := price_pos
  have := edge_pos
  have := boost_pos 1
  unfold awayCost
  positivity

theorem Scales.away (H : Scales n a i w s r) (hb : (1 / 256) ^ 2 ≤ sqNorm b)
    (hB : Cap a w B) (hc : B * (√r * √s) ≤ price * w) :
    prob a b 0 w * √s ≤ awayCost * w := by
  obtain ⟨h, e, hh, hs, _, _, hu, hu', he⟩ := length_direction b
  have hl : 1 / 256 ≤ h := le_of_sq_le_sq (hb.trans_eq hs) hh
  have hh₀ : 0 < h := by linarith only [hl]
  have hd := edge_pos
  have hw := H.wpos
  have hr := H.rpos
  have hx : band a b 0 w ⊆ slab a b e w edge 1 ∪ rare a b w 0 (a * e) := by
    intro x hx
    rcases le_or_gt edge |score 0 (a * e) x| with h₁ | h₁
    · exact Or.inr ⟨hx, h₁⟩
    rw [score_linear] at h₁
    refine Or.inl ⟨hx, ?_, (pdf_bounds _).1⟩
    rw [he]
    refine le_trans ?_ (neg_le_abs _)
    unfold edge at *
    linarith only [hl, (abs_lt.mp h₁).2]
  have hdv := hB.deviation (q := 0) (v := a * e) b hr
    (by simpa only [sqNorm, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), zero_add] using
      (weighted_length a e hu fun j _ => H.entry j)) 1
  have hprob : prob a b 0 w ≤ 8 * w / edge + boost 1 * r * B := by
    refine (measureReal_mono hx).trans ((measureReal_union_le _ _).trans ?_)
    simpa only [mul_one, pow_one] using add_le_add (slab_le a b (hu' hh₀) hw.le hd zero_le_one) hdv
  refine (mul_le_mul_of_nonneg_right hprob (sqrt_nonneg _)).trans ?_
  rw [add_mul, awayCost, add_mul]
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left (root_le H.sb) (by positivity :
      0 ≤ 8 * w / edge)).trans_eq (by ring)
  have hp := boost_pos 1
  have hb₀ := hB.nonneg
  calc
    _ = boost 1 * √r * (B * (√r * √s)) := by
      rw [show boost 1 * √r * (B * (√r * √s)) = boost 1 * √r ^ 2 * B * √s by ring,
        Real.sq_sqrt hr.le]
    _ ≤ boost 1 * 128 * (price * w) := mul_le_mul
      (mul_le_mul_of_nonneg_left (root_le H.bound) hp.le) hc (by positivity) (by positivity)
    _ = _ := by ring

end MimoAllSNR.GaussianTails.RowCover.Quad
