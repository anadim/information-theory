import MimoAllSNR.GaussianTails.Quad.Away

/-! Near a double root. After removing the leading coordinate, a small
trace and a typical centered quadratic force either a large leading
derivative or a significant perpendicular linear term. -/

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real

namespace MimoAllSNR.GaussianTails.RowCover.Quad

variable {n m : ℕ} {i : Fin m} {a b e x : X m} {w s r h : ℝ}

structure Perp (b : X m) (i : Fin m) (h : ℝ) (e : X m) : Prop where
  nonneg : 0 ≤ h
  length : sqNorm b = b i ^ 2 + h ^ 2
  coeff : ∀ j, cut i b j = h * e j
  orth : e i = 0
  norm : sqNorm e ≤ 1
  unit : 0 < h → sqNorm e = 1
  proj : projection b e = h

theorem perp_exists (b : X m) (i : Fin m) : ∃ h e, Perp b i h e := by
  obtain ⟨h, e, hh, hs, hc, hz, hu, hu', he⟩ := length_direction (cut i b)
  have hi := hz i (cut_same _ _)
  exact ⟨h, e, hh, by rw [split_sq i, hs], hc, hi, hu, hu', (projection_cut b hi).trans he⟩

theorem Perp.expand (U : Perp b i h e) (a x : X m) :
    poly a b x = term (a i) (b i) (x i) + score (cut i a) 0 x +
      (∑ j ∈ rest i, a j) - h * projection e x := by
  rw [poly, split _ i, score, split _ i, projection, split _ i]
  simp only [cut_same, U.orth, Pi.zero_apply, zero_mul, zero_add, add_zero, mul_sum]
  rw [add_assoc, add_sub_assoc, ← sum_add_distrib, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hj' := (mem_erase.mp hj).1
  have hc := U.coeff j
  rw [cut_other hj'] at hc
  rw [cut_other hj', term, hc]
  ring

private theorem forced {A b₀ z l τ Q : ℝ}
    (hA : |A| ≤ 8192) (hb : (1 / 256) ^ 2 ≤ b₀ ^ 2 + h ^ 2)
    (hh : 0 ≤ h) (hf : |term A b₀ z + Q + τ - h * l| ≤ edge)
    (hq : |Q| ≤ edge) (ht : |τ| ≤ edge) (hd : |grad A b₀ z| ≤ edge) :
    1024 * edge ≤ h * (1 + |l|) := by
  by_contra! hsmall
  have hx : h ≤ 1024 * edge := by linarith only [hsmall, mul_nonneg hh (abs_nonneg l)]
  have hl : |h * l| ≤ 1024 * edge := by
    rw [abs_mul, abs_of_nonneg hh]
    linarith only [hsmall, hh]
  have hu : |term A b₀ z| ≤ 1027 * edge := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hf, abs_le.mp hq, abs_le.mp ht, abs_le.mp hl]
  have he : b₀ ^ 2 = grad A b₀ z ^ 2 - 4 * (A * term A b₀ z) := by unfold grad term; ring
  have h₁ := mul_le_mul hA hu (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h₁
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at h₂
  have h₃ := pow_le_pow_left₀ hh hx 2
  unfold edge at h₁ h₂ h₃
  linarith only [hb, he, (abs_le.mp h₁).1, h₂, h₃]

theorem Perp.forced_linear (U : Perp b i h e) (H : Scales n a i w s r)
    (hb : (1 / 256) ^ 2 ≤ sqNorm b) (ht : |∑ j ∈ rest i, a j| ≤ edge)
    (hw : w ≤ edge) (hx : x ∈ band a b 0 w) (hd : |grad (a i) (b i) (x i)| ≤ edge)
    (hq : |score (cut i a) 0 x| ≤ edge) :
    1024 * edge ≤ h * (1 + |projection e x|) := by
  have hh : |poly a b x| ≤ w := by simpa only [sub_zero] using
    (show |poly a b x - 0| ≤ w from hx)
  rw [U.expand] at hh
  exact forced ((H.entry _).trans H.bound) (hb.trans_eq U.length) U.nonneg
    (hh.trans hw) hq ht hd

def perpSlab (a b e : X m) (w h : ℝ) :=
  slab a b e w (h / 2) (2 * h / edge) ∩ {_x | 0 < h}

theorem Perp.slab_le (U : Perp b i h e) (a : X m) (hw : 0 < w) :
    (normalVec m).real (perpSlab a b e w h) ≤ 32 * w / edge := by
  have hd := edge_pos
  by_cases hh : 0 < h
  · refine (measureReal_mono Set.inter_subset_left).trans
      ((Quad.slab_le a b (U.unit hh) hw.le (by positivity : 0 < h / 2)
        (by positivity : 0 ≤ 2 * h / edge)).trans_eq ?_)
    field_simp
    ring
  simp only [perpSlab, hh, Set.ofPred_false, Set.inter_empty, measureReal_empty]
  positivity

private theorem remote {y u t : ℝ} (hh : 0 ≤ h) (ht : 0 < t) (ht' : t ≤ 128)
    (hf : 1024 * edge ≤ h * (1 + |y|)) (hy : |t * y| ≤ edge)
    (hu : |t⁻¹ * u| ≤ edge) :
    0 < h ∧ h / 2 ≤ |2 * u - h| ∧ pdf y ≤ 2 * h / edge := by
  have hd := edge_pos
  rw [abs_mul, abs_of_pos ht] at hy
  rw [abs_mul, abs_of_pos (inv_pos.mpr ht), inv_mul_eq_div, div_le_iff₀ ht] at hu
  have hlow : 4 * (edge * t) < h := by
    by_contra! hbad
    have hb := mul_le_mul_of_nonneg_right hbad (show 0 ≤ 1 + |y| by positivity)
    have he : edge ≤ 1 := by unfold edge; norm_num
    linarith only [hb, hf, mul_le_mul_of_nonneg_left hy hd.le,
      mul_le_mul_of_nonneg_left ht' hd.le, mul_le_mul_of_nonneg_left he hd.le, hd]
  refine ⟨lt_trans (by positivity) hlow, le_trans ?_ (neg_le_abs _), ?_⟩
  · linarith only [(abs_le.mp hu).2, hlow]
  rw [le_div_iff₀ hd]
  have hp := pdf_bounds y
  have hp₀ : 0 ≤ pdf y := gaussianPDFReal_nonneg _ _ _
  linarith only [mul_le_mul_of_nonneg_right hf hp₀, mul_le_mul_of_nonneg_left hp.1 hh,
    mul_le_mul_of_nonneg_left hp.2 hh, mul_nonneg hd.le hp₀]

theorem Perp.remote_slab (U : Perp b i h e) (H : Scales n a i w s r)
    (hx : x ∈ band a b 0 w) (hf : 1024 * edge ≤ h * (1 + |projection e x|))
    (hy : |score 0 (√s • e) x| ≤ edge)
    (hu : |score 0 ((√s)⁻¹ • (a * e)) x| ≤ edge) :
    x ∈ perpSlab a b e w h := by
  rw [score_smul] at hy hu
  obtain ⟨hh, hd, hp⟩ := remote U.nonneg (sqrt_pos.mpr H.spos) (root_le H.sb) hf hy hu
  exact ⟨⟨hx, by rw [U.proj]; exact hd, hp⟩, hh⟩

end MimoAllSNR.GaussianTails.RowCover.Quad
