import MimoAllSNR.BitFirst.Empirical

/-! A finite Gaussian conditioning construction. Replace the projection of
each row onto a prescribed direction by a fresh scalar normal. Two such
updates, column first and row second, plant an AMP innovation pair. The
order is essential: the column update direction may use the new row draw. -/

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace MimoAllSNR.AllSNR.AMP.Innovation

open BitFirst BitFirst.Stability

variable {m n L : ℕ}

abbrev gaussian (m n : ℕ) : Measure (Design m n) := Measure.pi fun _ => normalVec n

def tr (H : Design m n) : Design n m := fun i j => H j i

@[fun_prop] theorem measurable_tr (m n : ℕ) : Measurable (tr (m := m) (n := n)) := by
  unfold tr
  fun_prop

private theorem flatten (m n : ℕ) :
    (gaussian m n).map (fun H (p : Fin m × Fin n) => H p.1 p.2) =
      Measure.pi (fun _ => gaussianReal 0 1) := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  let R := fun (H : Design m n) (p : Fin m × Fin n) => H p.1 p.2
  have he : R ⁻¹' Set.univ.pi s = Set.univ.pi fun i => Set.univ.pi fun j => s (i, j) := by
    ext H; simp [R, Set.mem_pi]
  rw [Measure.map_apply (show Measurable R by unfold R; fun_prop) (.univ_pi hs), he,
    Fintype.prod_prod_type]
  simp only [gaussian, normalVec, Measure.pi_pi]

theorem tr_law (m n : ℕ) : MeasurePreserving tr (gaussian m n) (gaussian n m) := by
  let C := fun (H : Design m n) (p : Fin n × Fin m) => H p.2 p.1
  let U := fun (f : Fin n × Fin m → ℝ) (i j) => f (i, j)
  have hc : Measurable C := by unfold C; fun_prop
  have hu : Measurable U := by unfold U; fun_prop
  have h : (Measure.pi fun _ : Fin n × Fin m => gaussianReal 0 1) = (gaussian m n).map C := by
    refine Measure.pi_eq fun s hs => ?_
    have he : C ⁻¹' Set.univ.pi s = Set.univ.pi fun j => Set.univ.pi fun i => s (i, j) := by
      ext H; simp [C, Set.mem_pi]; exact forall_comm
    rw [Measure.map_apply hc (.univ_pi hs), he, Fintype.prod_prod_type_right]
    simp only [gaussian, normalVec, Measure.pi_pi]
  have he := congrArg (Measure.map U) (h.symm.trans (flatten n m).symm)
  rw [Measure.map_map hu hc, Measure.map_map hu (by fun_prop),
    show U ∘ (fun H : Design n m => fun p : Fin n × Fin m => H p.1 p.2) = id from rfl,
    Measure.map_id] at he
  exact ⟨measurable_tr _ _, he⟩

def replaceRow (v : Vec n) (z : ℝ) (x : Vec n) :=
  x + ((length₂ v * z - projection x v) / sqNorm v) • v

theorem replaceRow_law (v : Vec n) :
    MeasurePreserving (fun z : ℝ × Vec n => replaceRow v z.1 z.2)
      ((gaussianReal 0 1).prod (normalVec n)) (normalVec n) := by
  let u : EuclideanSpace ℝ (Fin (n + 1)) :=
    WithLp.toLp 2 (Fin.cons (-length₂ v) v : Vec (n + 1))
  let R := (ℝ ∙ u)ᗮ.reflection
  let S := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hS : MeasurePreserving S (normalVec (n + 1)) ((gaussianReal 0 1).prod (normalVec n)) :=
    measurePreserving_piFinSuccAbove _ _
  have hR : MeasurePreserving R (stdGaussian _) (stdGaussian _) :=
    ⟨R.continuous.measurable, stdGaussian_map _⟩
  have hB : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin (n + 1)) → Vec (n + 1))
      (stdGaussian _) (normalVec (n + 1)) := by
    refine ⟨by fun_prop, ?_⟩
    rw [← (noise_law _).map_eq, Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_id
  have h := (measurePreserving_snd.comp
    (hS.comp (hB.comp (hR.comp (noise_law _))))).comp hS.symm
  have hu : ‖u‖ ^ 2 = 2 * sqNorm v := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    simp [u, length₂_sq, sqNorm, two_mul]
  refine h.congr (by unfold replaceRow length₂ projection; fun_prop)
    (Filter.Eventually.of_forall fun z => ?_)
  let y := S.symm z
  have hz : S y = z := S.apply_symm_apply _
  have hy : ⟪u, WithLp.toLp 2 y⟫ = projection z.2 v - length₂ v * z.1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_succ]
    conv_rhs => rw [← hz]
    change y 0 * (-length₂ v) + ∑ i : Fin n, y i.succ * v i =
      (∑ i : Fin n, y i.succ * v i) - length₂ v * y 0
    ring
  funext i
  change (R (WithLp.toLp 2 y)) i.succ = replaceRow v z.1 z.2 i
  rw [show R = _ from rfl, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply, two_smul, RCLike.ofReal_real_eq_id, id_eq, hy, hu]
  have hzi : y i.succ = z.2 i := congrArg (fun w => w.2 i) hz
  simp only [PiLp.neg_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    u, Fin.cons_succ, hzi, replaceRow, Pi.add_apply, Pi.smul_apply,
    div_eq_mul_inv, mul_inv_rev]
  ring

def refresh (v : Vec n) (x : Vec m) (H : Design m n) : Design m n :=
  fun i => replaceRow v (x i) (H i)

theorem refresh_law (v : Vec n) (m : ℕ) :
    MeasurePreserving (fun z => refresh v z.1 z.2)
      ((normalVec m).prod (gaussian m n)) (gaussian m n) :=
  (measurePreserving_pi _ (fun _ : Fin m => normalVec n)
    (f := fun _ (z : ℝ × Vec n) => replaceRow v z.1 z.2)
    (fun _ => replaceRow_law v)).comp
      (measurePreserving_arrowProdEquivProdArrow ℝ (Vec n) (Fin m)
        (fun _ => gaussianReal 0 1) (fun _ => normalVec n)).symm

def both (v : Vec n) (r : ℝ) (z : Vec m × Vec n) (H : Design m n) :=
  refresh v z.1 (tr (refresh (r • z.1) z.2 (tr H)))

theorem both_law (v : Vec n) (r : ℝ) (m : ℕ) :
    MeasurePreserving (fun z => both v r z.1 z.2)
      (((normalVec m).prod (normalVec n)).prod (gaussian m n)) (gaussian m n) := by
  let g := fun x : Vec m => fun z : Vec n × Design m n =>
    tr (refresh (r • x) z.1 (tr z.2))
  have hg (x) : MeasurePreserving (g x) ((normalVec n).prod (gaussian m n)) (gaussian m n) :=
    (tr_law _ _).comp ((refresh_law _ _).comp
      ((MeasurePreserving.id _).prod (tr_law _ _)))
  have hm : Measurable (Function.uncurry g) := by
    unfold Function.uncurry g tr refresh replaceRow length₂ projection sqNorm
    fun_prop
  exact (refresh_law v m).comp (((MeasurePreserving.id _).skew_product hm
    (Filter.Eventually.of_forall fun x => (hg x).map_eq)).comp (measurePreserving_prodAssoc _ _ _))

abbrev Tape (L m n : ℕ) := Fin L → Vec m × Vec n
abbrev tapes (L m n : ℕ) : Measure (Tape L m n) :=
  Measure.pi fun _ => (normalVec m).prod (normalVec n)

def replaceAt (i : Fin L) (z w : Tape L m n) := fun j => if i = j then w j else z j

private theorem replaceAt_law (i : Fin L) (m n : ℕ) :
    MeasurePreserving (fun z => replaceAt i z.1 z.2)
      ((tapes L m n).prod (tapes L m n)) (tapes L m n) := by
  let ν := (normalVec m).prod (normalVec n)
  have h (j : Fin L) : MeasurePreserving (fun p => if i = j then p.2 else p.1) (ν.prod ν) ν := by
    by_cases hij : i = j
    · simpa only [hij, ↓reduceIte] using (measurePreserving_snd (μ := ν) (ν := ν))
    simpa only [hij, ↓reduceIte] using (measurePreserving_fst (μ := ν) (ν := ν))
  exact (measurePreserving_pi _ _ h).comp
    (measurePreserving_arrowProdEquivProdArrow _ _ (Fin L) (fun _ => ν) (fun _ => ν)).symm

/-- Extend a backwards composition by one stage. Neither its direction
nor the already constructed prefix sees the pair at index `i`. -/
theorem adaptive (i : Fin L) (r : ℝ) (v : Tape L m n → Vec n)
    (hv : Measurable v) (hp : ∀ z w, v (replaceAt i z w) = v z)
    (F : Tape L m n → Design m n → Design m n)
    (hf : MeasurePreserving (Function.uncurry F) ((tapes L m n).prod (gaussian m n)) (gaussian m n))
    (hs : ∀ z w, F (replaceAt i z w) = F z)
    (hm : Measurable (fun z : Tape L m n × Design m n => F z.1 (both (v z.1) r (z.1 i) z.2))) :
    MeasurePreserving (fun z => F z.1 (both (v z.1) r (z.1 i) z.2))
      ((tapes L m n).prod (gaussian m n)) (gaussian m n) := by
  let μ := tapes L m n
  let ν := gaussian m n
  let g := fun x : Tape L m n => fun z : Tape L m n × Design m n => both (v x) r (z.1 i) z.2
  have hg (x) : MeasurePreserving (g x) (μ.prod ν) ν :=
    (both_law (v x) r m).comp ((measurePreserving_eval
      (fun _ : Fin L => (normalVec m).prod (normalVec n)) i).prod (MeasurePreserving.id ν))
  have hgm : Measurable (Function.uncurry g) := by
    unfold Function.uncurry g both tr refresh replaceRow projection length₂ sqNorm
    fun_prop
  have h₁ := hf.comp ((MeasurePreserving.id μ).skew_product hgm
    (Filter.Eventually.of_forall fun x => (hg x).map_eq))
  have h₂ := ((replaceAt_law i m n).prod (MeasurePreserving.id ν)).comp
    (measurePreserving_prodAssoc μ μ ν).symm
  refine ⟨hm, ?_⟩
  refine Eq.trans ?_ h₁.map_eq
  conv_lhs => rw [← h₂.map_eq, Measure.map_map hm h₂.measurable]
  refine congrArg (fun f : Tape L m n × Tape L m n × Design m n → Design m n =>
    (μ.prod (μ.prod ν)).map f) (funext fun z => ?_)
  change F (replaceAt i z.1 z.2.1) (both (v (replaceAt i z.1 z.2.1)) r
    (replaceAt i z.1 z.2.1 i) z.2.2) = F z.1 (both (v z.1) r (z.2.1 i) z.2.2)
  rw [hs, hp, show replaceAt i z.1 z.2.1 i = z.2.1 i by simp [replaceAt]]

end MimoAllSNR.AllSNR.AMP.Innovation
