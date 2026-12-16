import MimoAllSNR.BitFirst.Empirical

/-! Exact finite-sample law of the initial AMP field at the all-plus
word. Reflect each augmented row so that the response points along its
noise coordinate. Conditional on that coordinate the remaining column
projections are iid. The common correction is retained, not dropped. -/

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace MimoAllSNR.AllSNR.AMP.First

open BitFirst BitFirst.Stability

variable {m n : ℕ} {a σ τ : ℝ}

private def direction (n : ℕ) (a b : ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.cons (-b) (fun _ : Fin n => a) : Vec (n + 1))

private def rotate (a b : ℝ) (u : Vec (n + 1)) : Vec (n + 1) :=
  ((ℝ ∙ direction n a b)ᗮ.reflection (WithLp.toLp 2 u)).ofLp

private theorem rotate_law (n : ℕ) (a b : ℝ) :
    MeasurePreserving (rotate a b) (normalVec (n + 1)) (normalVec (n + 1)) := by
  let R := (ℝ ∙ direction n a b)ᗮ.reflection
  have hR : MeasurePreserving R (stdGaussian _) (stdGaussian _) :=
    ⟨R.continuous.measurable, stdGaussian_map _⟩
  have h : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin (n + 1)) → Vec (n + 1))
      (stdGaussian _) (normalVec (n + 1)) := by
    refine ⟨by fun_prop, ?_⟩
    rw [← (noise_law (n + 1)).map_eq, Measure.map_map (by fun_prop) (by fun_prop)]
    exact Measure.map_id
  exact h.comp (hR.comp (noise_law _))

private def sumRow (a : ℝ) (u : Vec (n + 1)) := ∑ i : Fin n, a * u i.succ

private def factor (a σ τ : ℝ) (u : Vec (n + 1)) :=
  (sumRow a u - (τ - σ) * u 0) / (τ * (τ - σ))

private theorem rotate_apply (ht : 0 < τ) (hb : 0 < τ - σ)
    (hs : (n : ℝ) * a ^ 2 = (τ - σ) * (τ + σ)) (u : Vec (n + 1)) (i : Fin (n + 1)) :
    rotate a (τ - σ) u i = u i - factor a σ τ u * direction n a (τ - σ) i := by
  let v := direction n a (τ - σ)
  have hv : ‖v‖ ^ 2 = 2 * (τ * (τ - σ)) := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
    simp only [v, direction, WithLp.ofLp_toLp, Fin.cons_zero, Fin.cons_succ, neg_sq,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith only [hs]
  have hu : ⟪v, WithLp.toLp 2 u⟫ = sumRow a u - (τ - σ) * u 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_succ]
    simp only [v, direction, WithLp.ofLp_toLp, Fin.cons_zero, Fin.cons_succ, sumRow,
      neg_mul, mul_comm (u _), sub_eq_add_neg, add_comm]
  change ((ℝ ∙ v)ᗮ.reflection (WithLp.toLp 2 u)) i = u i - factor a σ τ u * v i
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    two_smul, RCLike.ofReal_real_eq_id, id_eq, hu, hv]
  simp only [PiLp.neg_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, factor]
  field_simp
  ring

private theorem rotated_response (ht : 0 < τ) (hb : 0 < τ - σ)
    (hs : (n : ℝ) * a ^ 2 = (τ - σ) * (τ + σ)) (u : Vec (n + 1)) :
    sumRow a (rotate a (τ - σ) u) + σ * rotate a (τ - σ) u 0 = τ * u 0 := by
  have hx : sumRow a (rotate a (τ - σ) u) =
      sumRow a u - (n : ℝ) * a ^ 2 * factor a σ τ u := by
    simp only [sumRow, rotate_apply ht hb hs, direction, WithLp.ofLp_toLp, Fin.cons_succ,
      mul_sub, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hx, hs, rotate_apply ht hb hs]
  simp only [direction, WithLp.ofLp_toLp, Fin.cons_zero, factor]
  field_simp
  ring

private theorem row_identity (hn : 0 < n) (ht : 0 < τ) (hb : 0 < τ - σ)
    (hs : (n : ℝ) * a ^ 2 = (τ - σ) * (τ + σ)) (u : Vec (n + 1)) (i : Fin n) :
    let v := rotate a (τ - σ) u
    a * v i.succ * (sumRow a v + σ * v 0) =
      a ^ 2 * u 0 ^ 2 + τ * (a * u i.succ * u 0) -
        (τ + σ) * ((∑ j : Fin n, a * u j.succ * u 0) / n) := by
  dsimp only
  rw [rotated_response ht hb hs, rotate_apply ht hb hs, ← sum_mul]
  change a * (u i.succ - factor a σ τ u * a) * (τ * u 0) =
    a ^ 2 * u 0 ^ 2 + τ * (a * u i.succ * u 0) - (τ + σ) * (sumRow a u * u 0 / n)
  have he : (τ + σ) / n = a ^ 2 / (τ - σ) := by
    rw [div_eq_div_iff (by positivity) hb.ne']
    linarith only [hs]
  rw [show (τ + σ) * (sumRow a u * u 0 / n) = (τ + σ) / n * (sumRow a u * u 0) by ring, he]
  unfold factor
  field_simp
  ring

def field (hm : m ≤ n) (a σ : ℝ) (s : Sample n) : Vec n :=
  applyAT (a • cut hm s.1) (predict (a • cut hm s.1) (plus n) + σ • cut hm s.2)

def cross (hm : m ≤ n) (a : ℝ) (w : Vec n) (H : Channel n) : Vec n :=
  fun i => a * projection (cut hm w) (cut hm (column i H))

def combine (q τ σ : ℝ) (x : Vec n) : Vec n :=
  fun i => q + τ * x i - (τ + σ) * avg id x

private theorem rotated_field (hm : m ≤ n) (hn : 0 < n) (ht : 0 < τ) (hb : 0 < τ - σ)
    (hs : (n : ℝ) * a ^ 2 = (τ - σ) * (τ + σ)) (u : Validation.Rows n) :
    field hm a σ (Validation.unpack (fun r => rotate a (τ - σ) (u r))) =
      let s := Validation.unpack u
      combine (a ^ 2 * sqNorm (cut hm s.2)) τ σ (cross hm a s.2 s.1) := by
  let w := cut hm u
  have he (i : Fin n) : cross hm a (Validation.unpack u).2 (Validation.unpack u).1 i =
      ∑ r, a * w r i.succ * w r 0 := by
    simp only [cross, projection, mul_sum, cut, column, Validation.unpack, w]
    exact sum_congr rfl fun _ _ => by ring
  funext i
  change (∑ r, a * (rotate a (τ - σ) (w r)) i.succ *
    (predict (a • cut hm (Validation.unpack (fun r => rotate a (τ - σ) (u r))).1)
      (plus n) r + σ * rotate a (τ - σ) (w r) 0)) = _
  have hp (r : Fin m) : predict
      (a • cut hm (Validation.unpack (fun r => rotate a (τ - σ) (u r))).1)
      (plus n) r = sumRow a (rotate a (τ - σ) (w r)) := by
    simp [predict, applyA, plus, signVal, sumRow, cut, Validation.unpack, w]
  simp only [hp, row_identity hn ht hb hs, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    ← sum_div, combine, avg, id_eq, he]
  rw [sum_comm]
  rfl

private theorem cross_map (hm : m ≤ n) (a : ℝ) (w : Vec n) :
    (channelLaw n).map (cross hm a w) =
      (channelLaw n).map (fun H => (a * √(sqNorm (cut hm w))) • iid H) := by
  let F := fun x : Vec n => a * projection (cut hm w) (cut hm x)
  let G := fun z : ℝ => a * √(sqNorm (cut hm w)) * z
  have hF : Measurable F := by unfold F cut; fun_prop
  have hG : Measurable G := by unfold G; fun_prop
  have he : (normalVec n).map F = (gaussianReal 0 1).map G := by
    have h := congrArg (Measure.map (fun z : ℝ => a * z)) (projection_law (cut hm w))
    rw [← (cut_law hm).map_eq, Measure.map_map (measurable_projection _) (cut_law hm).measurable,
      Measure.map_map (by fun_prop) ((measurable_projection _).comp (cut_law hm).measurable),
      Measure.map_map (by fun_prop) (by fun_prop)] at h
    simpa only [F, G, Function.comp_def, mul_assoc] using h
  have h₁ := Measure.pi_map_pi (μ := fun _ : Fin n => normalVec n)
    (f := fun _ => F) (fun _ => hF.aemeasurable)
  have h₂ := Measure.pi_map_pi (μ := fun _ : Fin n => gaussianReal 0 1)
    (f := fun _ => G) (fun _ => hG.aemeasurable)
  simp_rw [he] at h₁
  change (channelLaw n).map (fun H i => F (H i)) = _ at h₁
  change (normalVec n).map (fun x i => G (x i)) = _ at h₂
  rw [← (columns_law n).map_eq, Measure.map_map (by fun_prop) (columns_law n).measurable] at h₁
  rw [← (iid_law n).map_eq, Measure.map_map (by fun_prop) (iid_law n).measurable] at h₂
  exact h₁.trans h₂.symm

def replica (hm : m ≤ n) (a τ σ : ℝ) (s : Sample n) :=
  combine (a ^ 2 * sqNorm (cut hm s.2)) τ σ ((a * √(sqNorm (cut hm s.2))) • iid s.1)

@[fun_prop] theorem measurable_field (hm : m ≤ n) (a σ : ℝ) : Measurable (field hm a σ) := by
  unfold field applyAT predict applyA cut
  fun_prop

@[fun_prop] theorem measurable_replica (hm : m ≤ n) (a τ σ : ℝ) :
    Measurable (replica hm a τ σ) := by
  unfold replica combine avg cut iid
  fun_prop

/-- The equality includes the common chi-square and sample-mean terms.
There is no replacement of a finite vector by independent marginals. -/
theorem field_law (hm : m ≤ n) (hn : 0 < n) (ht : 0 < τ) (hb : 0 < τ - σ)
    (hs : (n : ℝ) * a ^ 2 = (τ - σ) * (τ + σ)) :
    (law n).map (field hm a σ) = (law n).map (replica hm a τ σ) := by
  let g := fun s : Sample n => combine (a ^ 2 * sqNorm (cut hm s.2)) τ σ (cross hm a s.2 s.1)
  have hg : Measurable g := by unfold g combine cross avg cut projection column; fun_prop
  have h₁ : (law n).map (field hm a σ) = (law n).map g := by
    have h : MeasurePreserving Validation.unpack (Validation.law n) (law n) :=
      Validation.unpack_law n
    have hr := measurePreserving_pi (fun _ : Fin n => normalVec (n + 1))
      (fun _ => normalVec (n + 1)) (f := fun _ => rotate a (τ - σ)) (fun _ => rotate_law n _ _)
    conv_lhs => rw [← (h.comp hr).map_eq, Measure.map_map (measurable_field _ _ _) (h.comp hr).measurable]
    rw [← h.map_eq, Measure.map_map hg h.measurable]
    exact congrArg (Measure.map · _) (funext (rotated_field hm hn ht hb hs))
  rw [h₁]
  ext E hE
  have hr := measurable_replica hm a τ σ
  rw [Measure.map_apply hg hE, Measure.map_apply hr hE,
    Measure.prod_apply_symm (hE.preimage hg), Measure.prod_apply_symm (hE.preimage hr)]
  refine lintegral_congr fun w => ?_
  let T := combine (n := n) (a ^ 2 * sqNorm (cut hm w)) τ σ ⁻¹' E
  have hT : MeasurableSet T := hE.preimage (by unfold combine avg; fun_prop)
  have hh := congrArg (fun μ : Measure (Vec n) => μ T) (cross_map hm a w)
  rw [Measure.map_apply (by unfold cross cut projection column; fun_prop) hT,
    Measure.map_apply (by unfold iid; fun_prop) hT] at hh
  exact hh

end MimoAllSNR.AllSNR.AMP.First
