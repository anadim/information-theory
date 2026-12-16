import MimoAllSNR.GaussianTails.Quad.Envelope

/-! Change of Gaussian law for an exceptional part of a band. The tilt
can be either a linear projection or a centered diagonal quadratic.
The Jacobian and likelihood ratio are compared before integration. -/

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real

namespace MimoAllSNR.GaussianTails.RowCover.Quad

variable {m : ℕ} {a b d z q v : X m} {w B L : ℝ}

private def affine (z d x : X m) : X m := z + d * x

private theorem substitution (z : X m) (hd : ∀ j, 0 < d j) {F : X m → ℝ} (hF : Measurable F) :
    (∫ x, F x) = ∫ y, (∏ j, d j) * F (affine z d y) := by
  let T := Matrix.toLin' (Matrix.diagonal d)
  have ht (y : X m) : affine z d y = z + T y := by
    ext j
    simp [affine, T, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
  have hp : 0 < ∏ j, d j := prod_pos fun j _ => hd j
  have hm : Measure.map T volume = ENNReal.ofReal (∏ j, d j)⁻¹ • volume := by
    rw [show T = _ from rfl, Real.map_matrix_volume_pi_eq_smul_volume_pi
      (by rw [Matrix.det_diagonal]; exact hp.ne'), Matrix.det_diagonal,
      abs_of_pos (inv_pos.mpr hp)]
  simp_rw [ht]
  rw [integral_const_mul, ← integral_map (φ := T) (f := fun x => F (z + x))
    T.continuous_of_finiteDimensional.measurable.aemeasurable
    (hF.comp (measurable_const.add measurable_id)).aestronglyMeasurable, hm,
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    mul_inv_cancel_left₀ hp.ne', integral_add_left_eq_self]

private theorem normal_set {S : Set (X m)} (hS : MeasurableSet S) :
    (normalVec m).real S = ∫ x, S.indicator (density 0) x := by
  rw [← integral_indicator_one hS]
  have h := integral_shifted_normal (0 : X m) (S.indicator 1) (measurable_one.indicator hS)
  simpa only [zero_add, ← Set.indicator_mul_right, Pi.one_apply, mul_one] using h

def score (q v x : X m) :=
  ∑ j, (q j * (x j ^ 2 - 1) + v j * x j)

@[fun_prop] theorem measurable_score (q v : X m) : Measurable (score q v) := by
  unfold score
  fun_prop

private def stretch (u : ℝ) := (√(1 - 2 * u))⁻¹

private theorem stretch_spec {u : ℝ} (hu : |u| ≤ 1 / 4) :
    0 < stretch u ∧ 1 / 2 ≤ stretch u ^ 2 ∧ stretch u ^ 2 ≤ 2 ∧
      stretch u ^ 2 * (1 - 2 * u) = 1 := by
  have h := abs_le.mp hu
  have hp : 0 < 1 - 2 * u := by linarith
  unfold stretch
  rw [inv_pow, Real.sq_sqrt hp.le]
  exact ⟨by positivity, by rw [← one_div, le_div_iff₀ hp]; linarith,
    (inv_le_iff_one_le_mul₀ hp).mpr (by linarith), inv_mul_cancel₀ hp.ne'⟩

private theorem one_ratio {u d : ℝ} (hd : 0 < d) (hb : d ^ 2 ≤ 2)
    (he : d ^ 2 * (1 - 2 * u) = 1) (v y : ℝ) :
    let x := d ^ 2 * v + d * y
    log d - x ^ 2 / 2 ≤ -(y ^ 2) / 2 + 4 * (u ^ 2 + v ^ 2) -
      (u * (x ^ 2 - 1) + v * x) := by
  intro x
  have hl := Real.log_le_sub_one_of_pos (pow_pos hd 2)
  rw [Real.log_pow] at hl
  push_cast at hl
  have h₁ : d ^ 2 - 1 = 2 * u + 4 * u ^ 2 * d ^ 2 := by
    linear_combination (1 + 2 * u) * he
  have h₂ : y ^ 2 = (1 - 2 * u) * x ^ 2 - 2 * v * x + d ^ 2 * v ^ 2 := by
    unfold x
    linear_combination -(d * v + y) ^ 2 * he
  linarith only [h₁, h₂, hl, mul_le_mul_of_nonneg_right hb (sq_nonneg u),
    mul_le_mul_of_nonneg_right hb (sq_nonneg v), sq_nonneg v]

private theorem log_density (x : X m) :
    log (density 0 x) = log ((√(2 * π))⁻¹ ^ m) - (∑ j, x j ^ 2) / 2 := by
  have he : density 0 x = (√(2 * π))⁻¹ ^ m * exp (-(∑ j, x j ^ 2) / 2) := by
    simp [density, gaussianPDFReal, prod_mul_distrib, ← Real.exp_sum, ← sum_div,
      sum_neg_distrib]
  rw [he, Real.log_mul (by positivity) (exp_pos _).ne', Real.log_exp]
  ring

private theorem ratio (hd : ∀ j, 0 < d j) (hb : ∀ j, d j ^ 2 ≤ 2)
    (he : ∀ j, d j ^ 2 * (1 - 2 * q j) = 1) (hz : ∀ j, z j = d j ^ 2 * v j)
    (h : ∑ j, (q j ^ 2 + v j ^ 2) ≤ 1 / 16) (y : X m)
    (hy : L ≤ score q v (affine z d y)) :
    (∏ j, d j) * density 0 (affine z d y) ≤ exp (1 - L) * density 0 y := by
  have hp := prod_pos (s := univ) (f := d) fun j _ => hd j
  rw [← Real.log_le_log_iff (mul_pos hp (density_pos _ _)) (mul_pos (exp_pos _) (density_pos _ _)),
    Real.log_mul hp.ne' (density_pos _ _).ne', Real.log_prod (fun j _ => (hd j).ne'),
    Real.log_mul (exp_pos _).ne' (density_pos _ _).ne', Real.log_exp, log_density, log_density]
  have hx (j) : affine z d y j = d j ^ 2 * v j + d j * y j := by simp [affine, hz]
  have hh := sum_le_sum (s := univ) fun j _ => one_ratio (hd j) (hb j) (he j) (v j) (y j)
  simp only [← hx, sum_sub_distrib, sum_add_distrib, ← sum_div, sum_neg_distrib, ← mul_sum] at hh
  unfold score at hy
  rw [sum_add_distrib] at hy h
  linarith only [hh, hy, h]

private theorem pull_band (a b z : X m) (hd : ∀ j, 0 < d j) (hl : ∀ j, 1 / 2 ≤ d j ^ 2)
    (w : ℝ) : ∃ A, Dominates a A ∧ ∃ b' c,
      ∀ y, affine z d y ∈ band a b 0 w → y ∈ band A b' c w := by
  let A := fun j => a j * d j ^ 2
  let b' := fun j => (b j - 2 * a j * z j) * d j
  have hA : Dominates a A := by
    constructor
    · intro j
      rw [show A j = _ from rfl, abs_mul, abs_of_nonneg (sq_nonneg (d j))]
      linarith only [mul_le_mul_of_nonneg_left (hl j) (abs_nonneg (a j))]
    exact fun j hj => mul_pos hj (pow_pos (hd j) _)
  refine ⟨A, hA, b', -poly a b z, fun y hy => ?_⟩
  have he : poly a b (affine z d y) = poly A b' y + poly a b z := by
    unfold poly
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [term, affine, Pi.add_apply, Pi.mul_apply, A, b']
    ring
  change |poly a b (affine z d y) - 0| ≤ w at hy
  rw [he, sub_zero] at hy
  change |poly A b' y - -poly a b z| ≤ w
  rwa [sub_neg_eq_add]

/-- An event with large score costs an exponential factor times the
arbitrary-center bound. This includes both signs of the perturbation. -/
theorem Cap.tilt (hB : Cap a w B) (b : X m) (L : ℝ)
    (h : ∑ j, (q j ^ 2 + v j ^ 2) ≤ 1 / 16) :
    (normalVec m).real (band a b 0 w ∩ {x | L ≤ score q v x}) ≤ exp (1 - L) * B := by
  let d := fun j => stretch (q j)
  let z := fun j => d j ^ 2 * v j
  have hs (j) := stretch_spec (u := q j) (by
    apply abs_le_of_sq_le_sq _ (by norm_num)
    have ht := single_le_sum (f := fun k => q k ^ 2 + v k ^ 2)
      (fun _ _ => by positivity) (mem_univ j)
    linarith only [ht.trans h, sq_nonneg (v j)])
  have hd (j) : 0 < d j := (hs j).1
  obtain ⟨A, hA, b', c, hsub⟩ := pull_band a b z hd (fun j => (hs j).2.1) w
  let S := band a b 0 w ∩ {x | L ≤ score q v x}
  have hS : MeasurableSet S := (measurable_band _ _ _ _).inter
    (measurableSet_le measurable_const (measurable_score _ _))
  have hm : Measurable (density (0 : X m)) := by unfold density; fun_prop
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hB.estimate _ hA b' c) (exp_pos (1 - L)).le)
  rw [normal_set hS, substitution z hd (hm.indicator hS), prob, normal_set (measurable_band _ _ _ _),
    ← integral_const_mul]
  have hp : 0 ≤ ∏ j, d j := (prod_pos fun j _ => hd j).le
  refine integral_mono_of_nonneg (ae_of_all _ fun y => mul_nonneg hp
    (Set.indicator_nonneg (fun _ _ => (density_pos _ _).le) _))
    (((integrable_density _).indicator (measurable_band _ _ _ _)).const_mul _)
    (ae_of_all _ fun y => ?_)
  dsimp only
  by_cases hy : affine z d y ∈ S
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hsub y hy.1)]
    exact ratio hd (fun j => (hs j).2.2.1) (fun j => (hs j).2.2.2) (fun _ => rfl) h y hy.2
  rw [Set.indicator_of_notMem hy, mul_zero]
  exact mul_nonneg (exp_pos _).le (Set.indicator_nonneg (fun _ _ => (density_pos _ _).le) _)

end MimoAllSNR.GaussianTails.RowCover.Quad
