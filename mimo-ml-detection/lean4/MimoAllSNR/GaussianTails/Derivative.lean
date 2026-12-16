import MimoAllSNR.GaussianTails.RowCover

/-! One-dimensional slicing for the quadratic test. The derivative
bound works for either sign of the leading coefficient, and retains
the Gaussian density on the event (useful near a remote double root). -/

noncomputable section

open Finset Matrix MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace MimoAllSNR.GaussianTails.RowCover

open Tail (Mat)
open Tail.Shifted (form)

variable {m : ℕ} {e b : Vec m} {M : Mat m m} {d w D : ℝ}

def pdf (x : ℝ) := gaussianPDFReal 0 1 x

theorem pdf_bounds (x : ℝ) : pdf x ≤ 1 ∧ |x| * pdf x ≤ 1 := by
  have h : pdf x ≤ exp (-(x ^ 2 / 2)) := by
    simp only [pdf, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, neg_div]
    exact mul_le_of_le_one_left (exp_pos _).le
      (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])))
  refine ⟨h.trans (exp_le_one_iff.mpr (by linarith [sq_nonneg x])),
    (mul_le_mul_of_nonneg_left h (abs_nonneg x)).trans ?_⟩
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
  exact le_trans (by nlinarith [sq_nonneg (|x| - 1), sq_abs x]) (Real.add_one_le_exp _)

theorem diameter_bound {S : Set ℝ} (hS : MeasurableSet S) (hD : 0 ≤ D)
    (hd : 0 ≤ d) (h : ∀ x ∈ S, pdf x ≤ D)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, |x - y| ≤ d) :
    (gaussianReal 0 1).real S ≤ 2 * d * D := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · rw [measureReal_empty]; positivity
  have hs : S ⊆ Set.Icc (y - d) (y + d) := by
    intro x hx
    have hx' := abs_le.mp (hdiam x hx y hy)
    constructor <;> linarith
  have ht := measure_mono (μ := volume) hs |>.trans_lt measure_Icc_lt_top
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  refine (setIntegral_mono_on (integrable_gaussianPDFReal _ _).integrableOn
    (integrableOn_const ht.ne) hS h).trans ?_
  rw [setIntegral_const, smul_eq_mul]
  refine mul_le_mul_of_nonneg_right ((measureReal_mono hs measure_Icc_lt_top.ne).trans_eq ?_) hD
  rw [Real.volume_real_Icc_of_le (by linarith)]
  ring

private def axis (e : Vec m) : Box.Lin m m :=
  { toFun := fun x => ⟪e, x⟫ • e
    map_add' := by intros; rw [inner_add_right, add_smul]
    map_smul' := by intros; rw [real_inner_smul_right, mul_smul]; rfl }

private theorem axis_adjoint (e : Vec m) (x : Vec m) : (axis e).adjoint x = axis e x := by
  apply ext_inner_right ℝ
  intro y
  rw [LinearMap.adjoint_inner_left]
  change ⟪x, ⟪e, y⟫ • e⟫ = ⟪⟪e, x⟫ • e, y⟫
  rw [real_inner_smul_right, real_inner_smul_left, real_inner_comm x, mul_comm]

private theorem separate (he : ‖e‖ = 1) :
    MeasurePreserving (fun z : Vec m × Vec m => ⟪e, z.1⟫ • e + (z.2 - ⟪e, z.2⟫ • e))
      ((stdGaussian (Vec m)).prod (stdGaussian (Vec m))) (stdGaussian (Vec m)) := by
  let R := LinearMap.id - axis e
  have hr (x : Vec m) : R.adjoint x = x - axis e x := by
    apply ext_inner_right ℝ
    intro y
    rw [LinearMap.adjoint_inner_left, inner_sub_left, ← axis_adjoint e x,
      LinearMap.adjoint_inner_left]
    exact inner_sub_right _ _ _
  have h : Box.Completes (axis e) R := by
    intro x
    change ‖⟪e, x⟫ • e‖ ^ 2 + ‖x - ⟪e, x⟫ • e‖ ^ 2 = _
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm x, norm_smul, Real.norm_eq_abs,
      he, mul_one, sq_abs]
    ring
  have hl := h.law
  simp_rw [hr, axis_adjoint] at hl
  exact hl

private theorem scalar_law (he : ‖e‖ = 1) :
    MeasurePreserving (fun z => ⟪e, z⟫) (stdGaussian (Vec m)) (gaussianReal 0 1) := by
  let L : StrongDual ℝ (Vec m) := innerSL ℝ e
  refine ⟨by fun_prop, ?_⟩
  change (stdGaussian (Vec m)).map L = _
  rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
  simp [L, innerSL_apply_norm, he]

theorem slice_bound_of_diameter (he : ‖e‖ = 1) {S : Set (Vec m)} (hS : MeasurableSet S)
    (hD : 0 ≤ D) (hd : 0 ≤ d) (h : ∀ z ∈ S, pdf ⟪e, z⟫ ≤ D)
    (hdiam : ∀ z : Vec m, ∀ t u : ℝ, t • e + z ∈ S → u • e + z ∈ S → |t - u| ≤ d) :
    (stdGaussian (Vec m)).real S ≤ 2 * d * D := by
  have hr := separate he
  rw [← hr.measureReal_preimage hS.nullMeasurableSet]
  have hsec (y : Vec m) : (stdGaussian (Vec m)).real
      {x | ⟪e, x⟫ • e + (y - ⟪e, y⟫ • e) ∈ S} ≤ 2 * d * D := by
    let z := y - ⟪e, y⟫ • e
    let T := {t : ℝ | t • e + z ∈ S}
    have ht : MeasurableSet T := hS.preimage (by fun_prop)
    refine ((scalar_law he).measureReal_preimage ht.nullMeasurableSet).trans_le
      (diameter_bound ht hD hd ?_ (fun t h₁ u h₂ => hdiam z t u h₁ h₂))
    intro t ht
    have hz := h (t • e + z) ht
    simpa only [z, inner_add_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he, one_pow, mul_one, sub_self, add_zero] using hz
  have hb := tube_inter (ν := stdGaussian (Vec m)) (hS.preimage hr.measurable) Set.univ hsec
  rwa [Set.univ_prod_univ, Set.inter_univ, probReal_univ, one_mul] at hb

def bilinear (M : Mat m m) (x y : Vec m) := x.ofLp ⬝ᵥ M *ᵥ y.ofLp

def slope (b : Vec m) (M : Mat m m) (e z : Vec m) :=
  bilinear M e z + bilinear M z e - ⟪b, e⟫

private theorem expand_left (M : Mat m m) (e x y : Vec m) (t : ℝ) :
    bilinear M (t • e + x) y = t * bilinear M e y + bilinear M x y := by
  simp only [bilinear, WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, smul_dotProduct,
    smul_eq_mul]

private theorem expand_right (M : Mat m m) (e x y : Vec m) (t : ℝ) :
    bilinear M x (t • e + y) = t * bilinear M x e + bilinear M x y := by
  simp only [bilinear, WithLp.ofLp_add, WithLp.ofLp_smul, mulVec_add, mulVec_smul,
    dotProduct_add, dotProduct_smul, smul_eq_mul]

theorem chord (b : Vec m) (M : Mat m m) (e z : Vec m) (t u : ℝ) :
    2 * (test b M (t • e + z) - test b M (u • e + z)) =
      (t - u) * (slope b M e (t • e + z) + slope b M e (u • e + z)) := by
  have hf (x : Vec m) : form M x = bilinear M x x := rfl
  simp only [test, hf, slope, expand_left, expand_right, inner_add_right, real_inner_smul_right]
  ring

private theorem one_branch (he : ‖e‖ = 1) (hd : 0 < d) (hw : 0 ≤ w) (hD : 0 ≤ D)
    {S : Set (Vec m)} (hS : MeasurableSet S) (h : ∀ z ∈ S, pdf ⟪e, z⟫ ≤ D)
    (hf : ∀ z ∈ S, |test b M z| ≤ w)
    (hs : ∀ x ∈ S, ∀ y ∈ S, 2 * d ≤ |slope b M e x + slope b M e y|) :
    (stdGaussian (Vec m)).real S ≤ 2 * (2 * w / d) * D := by
  refine slice_bound_of_diameter he hS hD (by positivity) h fun z t u ht hu => ?_
  have h₁ := mul_le_mul_of_nonneg_left (hs _ ht _ hu) (abs_nonneg (t - u))
  rw [← abs_mul, ← chord, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h₁
  rw [le_div_iff₀ hd]
  linarith only [h₁, (abs_sub _ _).trans (add_le_add (hf _ ht) (hf _ hu))]

/-- Conditional derivative test, with the two monotone branches treated
separately. No measurability is needed for an implicitly selected center. -/
theorem good_slope (he : ‖e‖ = 1) (hd : 0 < d) (hw : 0 ≤ w) (hD : 0 ≤ D)
    {S : Set (Vec m)} (hS : MeasurableSet S) (h : ∀ z ∈ S, pdf ⟪e, z⟫ ≤ D)
    (hf : ∀ z ∈ S, |test b M z| ≤ w) (hs : ∀ z ∈ S, d ≤ |slope b M e z|) :
    (stdGaussian (Vec m)).real S ≤ 8 * w / d * D := by
  let P := S ∩ {z | d ≤ slope b M e z}
  let N := S ∩ {z | slope b M e z ≤ -d}
  have hm : Measurable (slope b M e) := by unfold slope bilinear; fun_prop
  have hsub : S ⊆ P ∪ N := by
    intro z hz
    rcases le_abs.mp (hs z hz) with h | h
    · exact Or.inl ⟨hz, h⟩
    exact Or.inr ⟨hz, show slope b M e z ≤ -d by linarith only [h]⟩
  have hp : (stdGaussian (Vec m)).real P ≤ 2 * (2 * w / d) * D := by
    refine one_branch he hd hw hD (hS.inter (measurableSet_le measurable_const hm))
      (fun z hz => h z hz.1) (fun z hz => hf z hz.1) ?_
    intro x hx y hy
    rw [two_mul]
    exact le_trans (add_le_add hx.2 hy.2) (le_abs_self _)
  have hn : (stdGaussian (Vec m)).real N ≤ 2 * (2 * w / d) * D := by
    refine one_branch he hd hw hD (hS.inter (measurableSet_le hm measurable_const))
      (fun z hz => h z hz.1) (fun z hz => hf z hz.1) ?_
    intro x hx y hy
    rw [two_mul]
    refine le_trans ?_ (neg_le_abs _)
    rw [neg_add]
    have hx' : slope b M e x ≤ -d := hx.2
    have hy' : slope b M e y ≤ -d := hy.2
    linarith only [hx', hy']
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add hp hn).trans_eq (by ring)))

end MimoAllSNR.GaussianTails.RowCover
