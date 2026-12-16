import MimoAllSNR.GaussianTails.Quad.Coordinates

/-! Arbitrary centers: a single quadratic costs a square root. With two
quadratics, a derivative slice on one axis and a short interval on the
other give a scale-independent bound on each gradient annulus. -/

noncomputable section

open MeasureTheory ProbabilityTheory Real

namespace MimoAllSNR.GaussianTails.RowCover.Quad

variable {a b A B c d w t : ℝ}

def window (a b d : ℝ) := {x | |grad a b x| ≤ d}

theorem window_le (ha : 0 < |a|) (hd : 0 ≤ d) (b : ℝ) :
    g.real (window a b d) ≤ 2 * (d / |a|) := by
  have hm : MeasurableSet (window a b d) := by
    unfold window grad
    exact measurableSet_le (by fun_prop) measurable_const
  refine le_trans (diameter_bound hm zero_le_one (by positivity : 0 ≤ d / |a|)
    (fun x _ => (pdf_bounds x).1) ?_) (by rw [mul_one])
  intro x hx y hy
  have h := (abs_sub _ _).trans (add_le_add (show |grad a b x| ≤ d from hx)
    (show |grad a b y| ≤ d from hy))
  rw [show grad a b x - grad a b y = 2 * a * (x - y) by unfold grad; ring,
    abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  rw [le_div_iff₀ ha]
  linarith only [h]

private theorem branch {S : Set ℝ} (hm : MeasurableSet S) (hw : 0 ≤ w) (hd : 0 < d)
    (ht : ∀ x ∈ S, |term a b x - c| ≤ w)
    (hs : ∀ x ∈ S, ∀ y ∈ S, 2 * d ≤ |grad a b x + grad a b y|) :
    g.real S ≤ 4 * w / d := by
  refine le_trans (diameter_bound hm zero_le_one (by positivity : 0 ≤ 2 * w / d)
    (fun x _ => (pdf_bounds x).1) ?_) (le_of_eq (by ring))
  intro x hx y hy
  have hh := mul_le_mul_of_nonneg_left (hs x hx y hy) (abs_nonneg (x - y))
  rw [← abs_mul, show (x - y) * (grad a b x + grad a b y) =
      2 * ((term a b x - c) - (term a b y - c)) by unfold grad term; ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hh
  rw [le_div_iff₀ hd]
  linarith only [hh, (abs_sub _ _).trans (add_le_add (ht _ hx) (ht _ hy))]

theorem slope_section (a b c : ℝ) (hw : 0 ≤ w) (hd : 0 < d) :
    g.real {x | |term a b x - c| ≤ w ∧ d ≤ |grad a b x|} ≤ 8 * w / d := by
  let P := {x | |term a b x - c| ≤ w ∧ d ≤ grad a b x}
  let N := {x | |term a b x - c| ≤ w ∧ grad a b x ≤ -d}
  have h₁ : Measurable (fun x => |term a b x - c|) := by unfold term; fun_prop
  have h₂ : Measurable (grad a b) := by unfold grad; fun_prop
  have hp : g.real P ≤ 4 * w / d := by
    refine branch ((measurableSet_le h₁ measurable_const).inter
      (measurableSet_le measurable_const h₂)) hw hd (fun _ h => h.1) ?_
    intro x hx y hy
    rw [two_mul]
    exact (add_le_add hx.2 hy.2).trans (le_abs_self _)
  have hn : g.real N ≤ 4 * w / d := by
    refine branch ((measurableSet_le h₁ measurable_const).inter
      (measurableSet_le h₂ measurable_const)) hw hd (fun _ h => h.1) ?_
    intro x hx y hy
    refine le_trans ?_ (neg_le_abs _)
    linarith only [show grad a b x ≤ -d from hx.2, show grad a b y ≤ -d from hy.2]
  have hu : {x | |term a b x - c| ≤ w ∧ d ≤ |grad a b x|} ⊆ P ∪ N := by
    rintro x ⟨hx, hx'⟩
    rcases le_abs.mp hx' with h | h
    · exact Or.inl ⟨hx, h⟩
    exact Or.inr ⟨hx, by linarith only [h]⟩
  exact (measureReal_mono hu).trans ((measureReal_union_le _ _).trans
    ((add_le_add hp hn).trans_eq (by ring)))

theorem single_bound (ha : 0 < |a|) (hw : 0 < w) (b c : ℝ) :
    g.real {x | |term a b x - c| ≤ w} ≤ 10 * √w / √|a| := by
  let d := √|a| * √w
  have hd : 0 < d := by unfold d; positivity
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    ((add_le_add (window_le ha hd.le b) (slope_section a b c hw.le hd)).trans_eq ?_))
  · intro x hx
    exact (le_total |grad a b x| d).imp id (fun h => ⟨hx, h⟩)
  unfold d
  have ha' := Real.sq_sqrt ha.le
  have hw' := Real.sq_sqrt hw.le
  field_simp
  rw [ha', hw']
  ring

def steep (a b A B c w d : ℝ) :=
  strip a b A B c w ∩ {z | d ≤ |grad a b z.1|}

theorem steep_le (a b A B c : ℝ) (hw : 0 ≤ w) (hd : 0 < d) (F : Set ℝ) :
    pair.real (steep a b A B c w d ∩ Set.univ ×ˢ F) ≤ g.real F * (8 * w / d) := by
  have hm : MeasurableSet (steep a b A B c w d) := by
    exact (measurable_strip _ _ _ _ _ _).inter
      (measurableSet_le measurable_const (by unfold grad; fun_prop))
  refine tube_inter hm F fun y => le_trans (measureReal_mono ?_)
    (slope_section a b (c - term A B y) hw hd)
  rintro x ⟨hx, hx'⟩
  exact ⟨by rw [sub_sub_eq_add_sub]; exact hx, hx'⟩

def cross (a b A B c w d t : ℝ) := steep a b A B c w d ∩ Set.univ ×ˢ window A B t

theorem cross_le (a b B c : ℝ) (hA : 0 < |A|) (hw : 0 ≤ w) (hd : 0 < d) (ht : 0 ≤ t) :
    pair.real (cross a b A B c w d t) ≤ 2 * (t / |A|) * (8 * w / d) :=
  (steep_le a b A B c hw hd _).trans
    (mul_le_mul_of_nonneg_right (window_le hA ht B) (by positivity))

theorem strip_swap {z : ℝ × ℝ} (hz : z ∈ strip a b A B c w) :
    z.swap ∈ strip A B a b c w := by
  change |term A B z.2 + term a b z.1 - c| ≤ w
  rw [add_comm]
  exact hz

theorem swap_le {S : Set (ℝ × ℝ)} {K : ℝ} (h : pair.real S ≤ K) :
    pair.real (Prod.swap ⁻¹' S) ≤ K := by
  rw [measureReal_def, Measure.measurePreserving_swap.measure_preimage_emb
    MeasurableEquiv.prodComm.measurableEmbedding]
  exact h

end MimoAllSNR.GaussianTails.RowCover.Quad
