import MimoAllSNR.GaussianTails.Derivative

/-! Diagonal quadratic tests and conditioning on one or two chosen
coordinates. The other coordinates only change the interval center. -/

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real

namespace MimoAllSNR.GaussianTails.RowCover.Quad

abbrev X (m : ℕ) := Fin m → ℝ
abbrev g := gaussianReal 0 1
abbrev pair := g.prod g

variable {m : ℕ} {a b : X m} {w c K : ℝ} {i j : Fin m}

def term (a b x : ℝ) := a * x ^ 2 - b * x
def grad (a b x : ℝ) := 2 * a * x - b

def poly (a b : X m) (x : X m) := ∑ i, term (a i) (b i) (x i)

def band (a b : X m) (c w : ℝ) := {x | |poly a b x - c| ≤ w}

@[fun_prop] theorem measurable_poly (a b : X m) : Measurable (poly a b) := by
  unfold poly term
  fun_prop

theorem measurable_band (a b : X m) (c w : ℝ) : MeasurableSet (band a b c w) :=
  measurableSet_le ((measurable_poly a b).sub measurable_const).abs measurable_const

def prob (a b : X m) (c w : ℝ) := (normalVec m).real (band a b c w)

theorem prob_nonneg (a b : X m) (c w : ℝ) : 0 ≤ prob a b c w := measureReal_nonneg

theorem prob_le_one (a b : X m) (c w : ℝ) : prob a b c w ≤ 1 := measureReal_le_one

private theorem refresh (i : Fin m) :
    MeasurePreserving (fun z : ℝ × X m => Function.update z.2 i z.1)
      (g.prod (normalVec m)) (normalVec m) := by
  let f := fun z : ℝ × X m => Function.update z.2 i z.1
  let h := fun j : Fin m => fun z : ℝ × ℝ => if j = i then z.1 else z.2
  have hh (j) : MeasurePreserving (h j) pair g := by
    by_cases hj : j = i
    · simpa [h, hj] using (measurePreserving_fst (μ := g) (ν := g))
    simpa [h, hj] using (measurePreserving_snd (μ := g) (ν := g))
  have h₁ := (measurePreserving_pi _ _ hh).comp
    (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin m) (fun _ => g) (fun _ => g)).symm
  have h₂ := (measurePreserving_eval (fun _ : Fin m => g) i).prod
    (MeasurePreserving.id (normalVec m))
  have hm : Measurable f := by
    refine Measurable.of_eval fun j => ?_
    by_cases hj : j = i
    · subst j; simpa [f] using (measurable_fst : Measurable (@Prod.fst ℝ (X m)))
    simp only [f, Function.update_of_ne hj]
    fun_prop
  refine ⟨hm, ?_⟩
  change ((g.prod (normalVec m)).map f) = _
  rw [← h₂.map_eq, Measure.map_map hm h₂.measurable]
  refine Eq.trans (congrArg (fun k => Measure.map k _) ?_) h₁.map_eq
  funext z j
  change Function.update z.2 i (z.1 i) j = if j = i then z.1 j else z.2 j
  by_cases hj : j = i <;> simp [hj]

theorem section_le {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {μ : Measure α} {ν : Measure β} {ξ : Measure γ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : α × β → γ}
    (hf : MeasurePreserving f (μ.prod ν) ξ) {S : Set γ} (hm : MeasurableSet S)
    (h : ∀ y, μ.real {x | f (x, y) ∈ S} ≤ K) : ξ.real S ≤ K := by
  rw [← hf.measureReal_preimage hm.nullMeasurableSet]
  have ht := tube_inter (ν := ν) (hm.preimage hf.measurable) Set.univ h
  rwa [Set.univ_prod_univ, Set.inter_univ, probReal_univ, one_mul] at ht

private theorem update (a b z : X m) (i : Fin m) (x : ℝ) :
    poly a b (Function.update z i x) =
      term (a i) (b i) x + (poly a b z - term (a i) (b i) (z i)) := by
  unfold poly
  rw [← add_sum_erase _ _ (mem_univ i), ← sum_erase_eq_sub (mem_univ i), Function.update_self]
  congr 1
  exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

theorem single_section (i : Fin m)
    (h : ∀ d : ℝ, g.real {x | |term (a i) (b i) x - d| ≤ w} ≤ K) :
    prob a b c w ≤ K := by
  refine section_le (refresh i) (measurable_band a b c w) fun z => ?_
  refine (measureReal_mono ?_).trans (h (c - (poly a b z - term (a i) (b i) (z i))))
  intro x hx
  change |poly a b (Function.update z i x) - c| ≤ w at hx
  rw [update] at hx
  change |term (a i) (b i) x - (c - _)| ≤ w
  rw [sub_sub_eq_add_sub]
  exact hx

def strip (a b A B d w : ℝ) :=
  {z : ℝ × ℝ | |term a b z.1 + term A B z.2 - d| ≤ w}

theorem measurable_strip (a b A B d w : ℝ) : MeasurableSet (strip a b A B d w) := by
  unfold strip term
  exact measurableSet_le (by fun_prop) measurable_const

theorem pair_section (hij : i ≠ j)
    (h : ∀ d, pair.real (strip (a i) (b i) (a j) (b j) d w) ≤ K) :
    prob a b c w ≤ K := by
  have hr := (refresh i).comp (((MeasurePreserving.id g).prod (refresh j)).comp
    (measurePreserving_prodAssoc g g (normalVec m)))
  refine section_le hr (measurable_band a b c w) fun z => ?_
  refine (measureReal_mono ?_).trans (h
    (c - (poly a b z - term (a i) (b i) (z i) - term (a j) (b j) (z j))))
  rintro ⟨x,y⟩ hx
  change |poly a b (Function.update (Function.update z j y) i x) - c| ≤ w at hx
  rw [update, update, Function.update_of_ne hij] at hx
  change |term (a i) (b i) x + term (a j) (b j) y - _| ≤ w
  convert hx using 2
  ring

end MimoAllSNR.GaussianTails.RowCover.Quad
