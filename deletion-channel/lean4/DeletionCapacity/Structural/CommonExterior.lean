module

public import DeletionCapacity.Structural.FiniteRankBridge
public import Mathlib.MeasureTheory.Measure.MeasuredSets
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.SubFinite
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# A single common submeasure on the two exteriors

The generating cylinders, with the past witness already fixed, live on one
space for every slot word. Measure subtraction is the positive part of the
signed difference, not pointwise subtraction on individual cylinders.
-/

@[expose] public section

namespace DeletionCapacity.Structural

open MeasureTheory MeasurableSpace
open scoped ENNReal NNReal symmDiff Matrix.Norms.Operator

set_option autoImplicit false

variable {Ω : Type*} [m : MeasurableSpace Ω]

private theorem real_le_iff {A B : Measure Ω} [IsFiniteMeasure A] [IsFiniteMeasure B] (s : Set Ω) :
    A.real s ≤ B.real s ↔ A s ≤ B s :=
  ENNReal.toReal_le_toReal (measure_ne_top A s) (measure_ne_top B s)

private theorem real_scale (A : Measure Ω) {u : ℝ} (hu : 0 ≤ u) (s : Set Ω) :
    (u.toNNReal • A).real s = u * A.real s := by
  rw [measureReal_nnreal_smul_apply, Real.coe_toNNReal _ hu]

theorem le_of_generating_semiring {C : Set (Set Ω)} (hC : IsSetSemiring C)
    (hu : Set.univ ∈ C) (hg : m = generateFrom C)
    {A B : Measure Ω} [IsFiniteMeasure A] [IsFiniteMeasure B]
    (hle : ∀ s ∈ C, A.real s ≤ B.real s) : A ≤ B := by
  have hm : ∀ s ∈ C, MeasurableSet s := by
    rw [hg]
    exact fun _ hs => measurableSet_generateFrom hs
  have hu' : ∃ D : Set (Set Ω), D.Countable ∧ D ⊆ C ∧ (A+B) (⋃₀ D)ᶜ = 0 :=
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr hu, by simp⟩
  apply Measure.le_iff.mpr
  intro s hs
  apply (real_le_iff s).mp
  by_contra! h
  obtain ⟨t, ht, hsmall⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetSemiring hC hu' hg hs
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr h))
  have ht' : MeasurableSet t := by
    rw [hg]
    exact measurableSet_generateFrom_of_mem_supClosure ht
  have htest : A.real t ≤ B.real t := by
    apply (real_le_iff t).mpr
    obtain ⟨P, hP⟩ := hC.mem_supClosure_iff.mp ht
    rw [← P.sup_parts, Finset.sup_set_eq_biUnion,
      measure_biUnion_finset P.disjoint (fun _ hb => hm _ (hP hb)),
      measure_biUnion_finset P.disjoint (fun _ hb => hm _ (hP hb))]
    exact Finset.sum_le_sum fun b hb => (real_le_iff _).mp (hle b (hP hb))
  have hd : (A+B).real (t ∆ s) < A.real s - B.real s :=
    ENNReal.toReal_lt_of_lt_ofReal hsmall
  rw [measureReal_add_apply] at hd
  have ha := abs_measureReal_sub_le_measureReal_symmDiff (μ := A)
    ht'.nullMeasurableSet hs.nullMeasurableSet
  have hb := abs_measureReal_sub_le_measureReal_symmDiff (μ := B)
    ht'.nullMeasurableSet hs.nullMeasurableSet
  linarith [(abs_le.mp ha).1, (abs_le.mp hb).2]

/-- Interface to any realization of the exterior cylinders. `rect x y`
specifies `x` immediately before the left marker and `y` at the fresh
right origin. Only these cylinder values, not any density, are inputs. -/
structure ExteriorModel (μ : StationaryLaw) (z : Word) (Ω : Type*) [m : MeasurableSpace Ω] where
  rect : Word → Word → Set Ω
  full : rect [] [] = Set.univ
  semiring : IsSetSemiring {s | s = ∅ ∨ ∃ x y, s = rect x y}
  generates : m = generateFrom {s | s = ∅ ∨ ∃ x y, s = rect x y}
  base : Measure Ω
  slot : Word → Measure Ω
  finite_base : IsFiniteMeasure base
  finite_slot : ∀ w, IsFiniteMeasure (slot w)
  base_apply : ∀ x y, base.real (rect x y) = reference μ z x y
  slot_apply : ∀ w x y, (slot w).real (rect x y) = exterior μ z w x y

attribute [instance] ExteriorModel.finite_base ExteriorModel.finite_slot

namespace ExteriorModel

variable {μ : StationaryLaw} {z : Word} {n : ℕ}
variable (E : ExteriorModel μ z Ω) (F : MarkerFrame μ z n)

include E in
theorem le {A B : Measure Ω} [IsFiniteMeasure A] [IsFiniteMeasure B]
    (h : ∀ x y, A.real (E.rect x y) ≤ B.real (E.rect x y)) : A ≤ B := by
  apply le_of_generating_semiring E.semiring (.inr ⟨[], [], E.full.symm⟩) E.generates
  rintro _ (rfl | ⟨x, y, rfl⟩)
  · simp
  · exact h x y

theorem base_total (hz : 0 < μ z) : E.base.real Set.univ = 1 := by
  rw [← E.full, E.base_apply]
  simp [reference, hz.ne', μ.empty]

theorem slot_total (v : Word) : (E.slot v).real Set.univ = arcProb μ z v := by
  rw [← E.full, E.slot_apply]
  simp [exterior, arcProb]

theorem upper {v : Word} (hv : Arc z v) {u : ℝ} (hu : 0 ≤ u) :
    u.toNNReal • E.slot v ≤ (F.K * ‖u • F.T v‖).toNNReal • E.base := by
  apply E.le
  intro x y
  rw [real_scale _ hu, real_scale _ (mul_nonneg F.K_pos.le (norm_nonneg _)),
    E.base_apply, E.slot_apply]
  exact (le_abs_self _).trans (F.exterior_bound hv u x y)

theorem compare {v w : Word} (hv : Arc z v) (hw : Arc z w)
    {u t δ : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) (hδ : F.K * ‖u • F.T v - t • F.T w‖ ≤ δ) :
    u.toNNReal • E.slot v ≤ t.toNNReal • E.slot w + δ.toNNReal • E.base := by
  have hd := (mul_nonneg F.K_pos.le (norm_nonneg _)).trans hδ
  apply E.le
  intro x y
  rw [measureReal_add_apply, real_scale _ hu, real_scale _ ht, real_scale _ hd,
    E.slot_apply, E.slot_apply, E.base_apply, add_comm, ← sub_le_iff_le_add]
  exact (le_abs_self _).trans ((F.exterior_diff hv hw u t x y).trans
    (mul_le_mul_of_nonneg_right hδ (mul_nonneg (div_nonneg (μ.nonneg _) F.pos.le) (μ.nonneg _))))

theorem abs_compare {v w : Word} (hv : Arc z v) (hw : Arc z w)
    {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) (s : Set Ω) :
    |u * (E.slot v).real s - t * (E.slot w).real s| ≤
      F.K * ‖u • F.T v - t • F.T w‖ * E.base.real s := by
  have side {a b : Word} (ha : Arc z a) (hb : Arc z b) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
      p * (E.slot a).real s - q * (E.slot b).real s ≤
        F.K * ‖p • F.T a - q • F.T b‖ * E.base.real s := by
    have h := (real_le_iff s).mpr (E.compare F ha hb hp hq le_rfl s)
    rw [measureReal_add_apply, real_scale _ hp, real_scale _ hq,
      real_scale _ (mul_nonneg F.K_pos.le (norm_nonneg _))] at h
    linarith
  have h := side hw hv ht hu
  rw [norm_sub_rev] at h
  exact abs_le.mpr ⟨by linarith, side hv hw hu ht⟩

noncomputable def common (v : Word) (u γ : ℝ) : Measure Ω :=
  u.toNNReal • E.slot v - (γ/2).toNNReal • E.base

include F in
theorem common_density {v : Word} (hv : Arc z v) {u : ℝ} (hu : 0 ≤ u) (γ : ℝ) :
    E.common v u γ = E.base.withDensity
      ((u.toNNReal • E.slot v).rnDeriv E.base - fun _ => ENNReal.ofReal (γ/2)) := by
  let A := u.toNNReal • E.slot v
  have ha : A ≪ E.base := Measure.absolutelyContinuous_of_le_smul
    (c := ((F.K * ‖u • F.T v‖).toNNReal : ℝ≥0∞)) (E.upper F hv hu)
  have : IsFiniteMeasure (E.base.withDensity (fun _ => ENNReal.ofReal (γ/2))) := by
    rw [withDensity_const]
    exact E.base.smul_finite ENNReal.ofReal_ne_top
  rw [Measure.withDensity_sub (Measure.measurable_rnDeriv _ _) measurable_const,
    withDensity_const, Measure.withDensity_rnDeriv_eq _ _ ha]
  rfl

/-- One measure works for every close arc and every positive rescaling.
There is no loss depending on the number of arcs in the family. -/
theorem common_submeasure {v : Word} (hv : Arc z v) {u γ : ℝ} (hu : 0 ≤ u)
    (hγ : 0 < γ) (hm : γ ≤ u * arcProb μ z v) :
    γ/2 ≤ (E.common v u γ).real Set.univ ∧
    E.common v u γ ≤ (F.K * ‖u • F.T v‖).toNNReal • E.base ∧
    ∀ w, Arc z w → ∀ t : ℝ, 0 ≤ t → F.K * ‖u • F.T v - t • F.T w‖ ≤ γ/2 →
      E.common v u γ ≤ t.toNNReal • E.slot w := by
  refine ⟨?_, Measure.sub_le.trans (E.upper F hv hu), fun w hw t ht hd =>
    Measure.sub_le_of_le_add (E.compare F hv hw hu ht hd)⟩
  have h : u.toNNReal • E.slot v ≤ E.common v u γ + (γ/2).toNNReal • E.base :=
    Measure.sub_le_iff_le_add.mp le_rfl
  unfold common at h ⊢
  have h' := (real_le_iff Set.univ).mpr (h Set.univ)
  rw [real_scale _ hu, E.slot_total, measureReal_add_apply, real_scale _ (half_pos hγ).le,
    E.base_total F.pos] at h'
  linarith

end ExteriorModel

end DeletionCapacity.Structural
