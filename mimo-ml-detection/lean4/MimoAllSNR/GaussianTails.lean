import Mathlib

/-! Gaussian bounds for the unnormalised channel `H`. The input law below is a
product of standard Gaussian rows. Divide the gains by `√n` for `A`. -/

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace MimoAllSNR.GaussianTails

abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem gaussian_sq_mgf {t : ℝ} (ht : 2 * t < 1) :
    mgf (fun x : ℝ => x ^ 2) (gaussianReal 0 1) t = (√(1 - 2 * t))⁻¹ := by
  have hp : 0 < 1 - 2 * t := by linarith
  rw [mgf, integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul, gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one,
    mul_assoc, ← Real.exp_add]
  have he (x : ℝ) : -(x ^ 2) / 2 + t * x ^ 2 = -((1 - 2 * t) / 2) * x ^ 2 := by
    ring
  simp_rw [he]
  rw [integral_const_mul, integral_gaussian, ← Real.sqrt_inv,
    ← Real.sqrt_mul (by positivity), ← Real.sqrt_inv]
  congr 1
  field_simp

variable {n p : ℕ}

theorem norm_sq_mgf (n : ℕ) {t : ℝ} (ht : 2 * t < 1) :
    mgf (fun x => ‖x‖ ^ 2) (stdGaussian (Vec n)) t = (√(1 - 2 * t))⁻¹ ^ n := by
  rw [← map_pi_eq_stdGaussian, mgf, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Real.exp_sum]
  rw [integral_fintype_prod_eq_pow (fun x : ℝ => exp (t * x ^ 2)), Fintype.card_fin]
  exact congrArg (· ^ n) (gaussian_sq_mgf ht)

/-- The noise cutoff used in the moderate and the extreme SNR branches. -/
theorem norm_sq_upper (n : ℕ) (a : ℝ) :
    (stdGaussian (Vec n)).real {x | a ≤ ‖x‖ ^ 2} ≤ exp (-a / 4) * √2 ^ n := by
  have h := norm_sq_mgf n (t := 1 / 4) (by norm_num)
  have h' : 0 < mgf (fun x => ‖x‖ ^ 2) (stdGaussian (Vec n)) (1 / 4) := by
    rw [h]; norm_num
  refine (measure_ge_le_exp_mul_mgf a (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (mgf_pos_iff.mp h')).trans_eq ?_
  rw [h, ← Real.sqrt_inv, show ((1 : ℝ) - 2 * (1 / 4))⁻¹ = 2 by norm_num,
    show -(1 / 4 : ℝ) * a = -a / 4 by ring]

/-- No absolute error term: the small-ball bound retains a full power per row. -/
theorem norm_sq_lower (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (stdGaussian (Vec n)).real {x | ‖x‖ ^ 2 ≤ n * δ ^ 2} ≤ exp (n / 2) * δ ^ n := by
  let t := -(2 * δ ^ 2)⁻¹
  have ht : t ≤ 0 := neg_nonpos.mpr (by positivity)
  have ht' : 0 < 1 - 2 * t := by linarith
  have h := norm_sq_mgf n (t := t) (by linarith)
  have h' : 0 < mgf (fun x => ‖x‖ ^ 2) (stdGaussian (Vec n)) t := by
    rw [h]; positivity
  refine (measure_le_le_exp_mul_mgf _ ht (mgf_pos_iff.mp h')).trans ?_
  rw [h, show -t * (n * δ ^ 2) = n / 2 by dsimp [t]; field_simp, ← Real.sqrt_inv]
  gcongr
  apply Real.sqrt_le_iff.mpr
  refine ⟨hδ.le, (inv_le_iff_one_le_mul₀ ht').mpr ?_⟩
  dsimp [t]
  field_simp
  nlinarith [sq_nonneg δ]

/-! ### Independent Gaussian displacement and noise -/

def dilated (n : ℕ) (σ : ℝ) := (stdGaussian (Vec n)).map (fun y => σ • y)

instance (σ : ℝ) : IsProbabilityMeasure (dilated n σ) :=
  (Measure.isProbabilityMeasure_map_iff (Measurable.aemeasurable (by fun_prop))).mpr inferInstance

abbrev pair (n : ℕ) (σ : ℝ) := (dilated n σ).prod (stdGaussian (Vec n))

theorem inner_mgf (a : Vec n) (r : ℝ) :
    mgf (fun w => ⟪a, w⟫) (stdGaussian (Vec n)) r = exp (‖a‖ ^ 2 * r ^ 2 / 2) := by
  let L : StrongDual ℝ (Vec n) := innerSL ℝ a
  change mgf (id ∘ L) _ _ = _
  rw [← mgf_map L.continuous.aemeasurable (by fun_prop),
    IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian,
    mgf_id_gaussianReal]
  simp [L, innerSL_apply_norm]

theorem dilated_integral (n : ℕ) (σ : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (∫ a, exp (-(c / 2) * ‖a‖ ^ 2) ∂dilated n σ) = (√(1 + c * σ ^ 2))⁻¹ ^ n := by
  rw [dilated, integral_map (by fun_prop) (by fun_prop)]
  have he (a : Vec n) : -(c / 2) * ‖σ • a‖ ^ 2 = -(c * σ ^ 2 / 2) * ‖a‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
  simp_rw [he]
  have hs := norm_sq_mgf n (t := -(c * σ ^ 2 / 2))
    (by linarith [mul_nonneg hc (sq_nonneg σ)])
  rw [show 1 - 2 * -(c * σ ^ 2 / 2) = 1 + c * σ ^ 2 by ring] at hs
  exact hs

/-- Condition on the displacement, apply the scalar Chernoff inequality, and
then integrate its exact Gaussian law. The zero displacement is allowed. -/
theorem projection_bound (n : ℕ) (σ A B : ℝ) {r : ℝ} (hr : 0 ≤ r)
    (hc : 0 ≤ 2 * r * A - r ^ 2) :
    (pair n σ).real {z | A * ‖z.1‖ ^ 2 - B ≤ ⟪z.1, z.2⟫} ≤
      exp (r * B) * (√(1 + (2 * r * A - r ^ 2) * σ ^ 2))⁻¹ ^ n := by
  let U := {z : Vec n × Vec n | A * ‖z.1‖ ^ 2 - B ≤ ⟪z.1, z.2⟫}
  have hm : MeasurableSet U := measurableSet_le (by fun_prop) (by fun_prop)
  have hi : Integrable (U.indicator (1 : Vec n × Vec n → ℝ)) (pair n σ) :=
    (integrable_const (1 : ℝ)).indicator hm
  have he := dilated_integral n σ hc
  have hne := mgf_pos_iff.mp (show 0 < mgf (fun a => ‖a‖ ^ 2) (dilated n σ)
    (-((2 * r * A - r ^ 2) / 2)) by rw [mgf, he]; positivity)
  rw [← integral_indicator_one hm,
    integral_prod _ hi, ← he, ← integral_const_mul]
  refine integral_mono hi.integral_prod_left (hne.const_mul _) fun a => ?_
  let V := {w : Vec n | A * ‖a‖ ^ 2 - B ≤ ⟪a, w⟫}
  have hv : MeasurableSet V := measurableSet_le measurable_const (by fun_prop)
  change (∫ w, V.indicator (fun _ => (1 : ℝ)) w ∂stdGaussian (Vec n)) ≤ _
  have hp : 0 < mgf (fun w => ⟪a, w⟫) (stdGaussian (Vec n)) r := by
    rw [inner_mgf]; positivity
  rw [integral_indicator_const _ hv, smul_eq_mul, mul_one]
  refine (measure_ge_le_exp_mul_mgf _ hr (mgf_pos_iff.mp hp)).trans_eq ?_
  rw [inner_mgf, ← exp_add, ← exp_add]
  congr 1
  ring

theorem residual_law (n : ℕ) (σ : ℝ) :
    (pair n σ).map (fun z => z.2 - (2 : ℝ) • z.1) = dilated n (√(1 + 4 * σ ^ 2)) := by
  let f : Vec n → Vec n := fun x => (-2 : ℝ) • x
  have hf : Measurable f := by unfold f; fun_prop
  have he : (pair n σ).map (fun z => z.2 - (2 : ℝ) • z.1) =
      (((dilated n σ).map f).prod (stdGaussian (Vec n))).map (fun z => z.1 + z.2) := by
    conv_rhs => arg 2; arg 2; rw [← Measure.map_id (μ := stdGaussian (Vec n))]
    rw [Measure.map_prod_map _ _ hf measurable_id, Measure.map_map (by fun_prop)
      (hf.prodMap measurable_id)]
    congr 1
    funext z
    simp [f, sub_eq_add_neg, add_comm]
  have _ : IsProbabilityMeasure ((dilated n σ).map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  rw [he]
  apply Measure.ext_of_charFun
  rw [charFun_map_add_prod_eq_mul]
  funext t
  simp only [Pi.mul_apply, f, dilated, charFun_map_smul, charFun_stdGaussian, norm_smul,
    Real.norm_eq_abs, ← Complex.exp_add, ← Complex.ofReal_pow, mul_pow, sq_abs,
    Real.sq_sqrt (by positivity : 0 ≤ 1 + 4 * σ ^ 2)]
  push_cast
  congr 1
  ring

theorem residual_smallBall (n : ℕ) (σ : ℝ) {a : ℝ} (ha : 0 < a) :
    (pair n σ).real {z | ‖z.2 - (2 : ℝ) • z.1‖ ^ 2 ≤ n * a} ≤
      (exp (1 / 2) * √(a / (1 + 4 * σ ^ 2))) ^ n := by
  have hp : 0 < 1 + 4 * σ ^ 2 := by positivity
  have h := norm_sq_lower n (δ := √(a / (1 + 4 * σ ^ 2))) (by positivity)
  rw [Real.sq_sqrt (by positivity), ← mul_div_assoc] at h
  have hm : MeasurableSet {y : Vec n | ‖y‖ ^ 2 ≤ n * a} :=
    measurableSet_le (by fun_prop) measurable_const
  rw [mul_pow, ← Real.exp_nat_mul, show (n : ℝ) * (1 / 2) = n / 2 by ring]
  change (pair n σ).real ((fun z => z.2 - (2 : ℝ) • z.1) ⁻¹'
    {y : Vec n | ‖y‖ ^ 2 ≤ n * a}) ≤ _
  rw [measureReal_def, ← Measure.map_apply (by fun_prop) hm, residual_law, dilated,
    Measure.map_apply (by fun_prop) hm]
  refine (measureReal_mono (μ := stdGaussian (Vec n)) ?_).trans h
  intro y hy
  change ‖√(1 + 4 * σ ^ 2) • y‖ ^ 2 ≤ _ at hy
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hp.le, mul_comm] at hy
  exact (le_div_iff₀ hp).mpr hy

/-- Integrating over a short interval keeps the leading `exp (-t²/2)`
rather than losing a fixed fraction of the exponent. -/
theorem normal_tail_lower {t w : ℝ} (ht : 0 ≤ t) (hw : 0 < w) (hw' : w ≤ 1) :
    w * ((√(2 * π))⁻¹ * exp (-1)) * exp (-((1 + w ^ 2) / 2) * t ^ 2) ≤
      (gaussianReal 0 1).real (Set.Ioi t) := by
  refine le_trans ?_ (measureReal_mono (show Set.Ioc t (t + w) ⊆ Set.Ioi t from
    Set.Ioc_subset_Ioi_self))
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc
      (fun x _ => gaussianPDFReal_nonneg _ _ x))]
  let c := ((√(2 * π))⁻¹ * exp (-1)) * exp (-((1 + w ^ 2) / 2) * t ^ 2)
  have hl : ∀ x ∈ Set.Ioc t (t + w), c ≤ gaussianPDFReal 0 1 x := by
    intro x hx
    simp only [c, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, mul_assoc, ← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
    nlinarith only [pow_le_pow_left₀ (ht.trans hx.1.le) hx.2 2, sq_nonneg (w * t - 1),
      pow_le_pow_left₀ hw.le hw' 2]
  have h := setIntegral_ge_of_const_le measurableSet_Ioc measure_Ioc_lt_top.ne hl
    (integrable_gaussianPDFReal 0 1).integrableOn
  rw [Real.volume_real_Ioc_of_le (by linarith), add_sub_cancel_left, smul_eq_mul] at h
  rw [mul_assoc w]
  exact h

def rows (n p : ℕ) : Measure (Fin n → Vec p) :=
  Measure.pi (fun _ => stdGaussian (Vec p))

instance : IsProbabilityMeasure (rows n p) := by unfold rows; infer_instance

def channel (H : Fin n → Vec p) : Vec p →L[ℝ] Vec n :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => WithLp.toLp 2 (fun i => ⟪x, H i⟫)
    map_add' := by intros; ext i; simp [inner_add_left]
    map_smul' := by intros; ext i; simp [real_inner_smul_left] }

theorem channel_eq_matrix (H : Fin n → Vec p) :
    (channel H).toLinearMap = (Matrix.of fun i j => H i j).toEuclideanLin := by
  ext x i
  change ⟪x, H i⟫ = ∑ j, H i j * x j
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]

@[fun_prop] theorem continuous_channel : Continuous (channel (n := n) (p := p)) := by
  let L : (Fin n → Vec p) →ₗ[ℝ] (Vec p →L[ℝ] Vec n) :=
    { toFun := channel
      map_add' := by intro H G; ext x i; exact inner_add_right x (H i) (G i)
      map_smul' := by intro r H; ext x i; exact real_inner_smul_right x (H i) r }
  exact L.continuous_of_finiteDimensional

@[fun_prop] theorem measurable_channel_apply (x : Vec p) :
    Measurable (fun H : Fin n → Vec p => channel H x) := by
  change Measurable (fun H : Fin n → Vec p => WithLp.toLp 2 (fun i => ⟪x, H i⟫))
  fun_prop

/-- The fixed direction may be arbitrary, but must be chosen before sampling `H`. -/
theorem map_channel_unit (n : ℕ) {x : Vec p} (hx : ‖x‖ = 1) :
    (rows n p).map (fun H => channel H x) = stdGaussian (Vec n) := by
  let L : StrongDual ℝ (Vec p) := innerSL ℝ x
  have hL : (stdGaussian (Vec p)).map L = gaussianReal 0 1 := by
    rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, show ‖L‖ = 1 by rw [show L = innerSL ℝ x from rfl,
        innerSL_apply_norm, hx]]
    simp
  change ((Measure.pi fun _ : Fin n => stdGaussian (Vec p)).map
    (WithLp.toLp 2 ∘ (fun H i => L (H i)))) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop),
    Measure.pi_map_pi (f := fun _ => L) (fun _ => L.continuous.aemeasurable)]
  simp_rw [hL, map_pi_eq_stdGaussian]

theorem map_channel (n : ℕ) (x : Vec p) :
    (rows n p).map (fun H => channel H x) =
      (stdGaussian (Vec n)).map (fun y => ‖x‖ • y) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [← map_channel_unit n (NormedSpace.norm_normalize_eq_one_iff.mpr hx),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext H
  simp only [Function.comp_apply, ← map_smul, NormedSpace.norm_smul_normalize]

theorem unit_smallBall (n : ℕ) {x : Vec p} (hx : ‖x‖ = 1) {δ : ℝ} (hδ : 0 < δ) :
    (rows n p).real {H | ‖channel H x‖ ≤ √n * δ} ≤ exp (n / 2) * δ ^ n := by
  have h := norm_sq_lower n hδ
  rw [← map_channel_unit n hx, measureReal_def,
    Measure.map_apply _ (measurableSet_le (by fun_prop) (by fun_prop))] at h
  · refine le_trans (measureReal_mono ?_) h
    intro H hH
    change ‖channel H x‖ ^ 2 ≤ _
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hH 2
  · exact measurable_channel_apply _

theorem unit_upper (n : ℕ) {x : Vec p} (hx : ‖x‖ = 1) {a : ℝ} (ha : 0 ≤ a) :
    (rows n p).real {H | a ≤ ‖channel H x‖} ≤ exp (-(a ^ 2) / 4) * √2 ^ n := by
  have h := norm_sq_upper n (a ^ 2)
  rw [← map_channel_unit n hx, measureReal_def,
    Measure.map_apply _ (measurableSet_le (by fun_prop) (by fun_prop))] at h
  · refine le_trans (measureReal_mono ?_) h
    exact fun H hH => pow_le_pow_left₀ ha hH 2
  · exact measurable_channel_apply _

/-- Uniform discrete gain, including adaptive selection among ternary differences.
For the ternary alphabet take `ι = Fin p → Fin 3`. -/
theorem finite_gain (n : ℕ) {ι : Type*} [Fintype ι] (v : ι → Vec p) {δ : ℝ} (hδ : 0 < δ) :
    (rows n p).real {H | ∃ i, ‖channel H (v i)‖ < √n * δ * ‖v i‖} ≤
      Fintype.card ι * (exp (n / 2) * δ ^ n) := by
  let E := fun i => {H : Fin n → Vec p | ‖channel H (v i)‖ < √n * δ * ‖v i‖}
  have he (i : ι) : (rows n p).real (E i) ≤ exp (n / 2) * δ ^ n := by
    by_cases hi : v i = 0
    · simp [E, hi]; positivity
    have hv := norm_pos_iff.mpr hi
    have hu : ‖‖v i‖⁻¹ • v i‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hv.ne']
    refine le_trans (measureReal_mono ?_) (unit_smallBall n hu hδ)
    intro H hH
    change ‖channel H (‖v i‖⁻¹ • v i)‖ ≤ _
    rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hv,
      mul_comm ‖v i‖]
    exact le_of_lt hH
  calc
    _ = (rows n p).real (⋃ i, E i) := by simp [E, Set.ofPred_exists]
    _ ≤ ∑ i, (rows n p).real (E i) := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : ι, exp (n / 2) * δ ^ n := Finset.sum_le_sum fun i _ => he i
    _ = _ := by simp

open Metric
open scoped NNReal

/-- Volumetric net on the unit sphere, with centers on the sphere. -/
theorem sphere_net (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (Vec p), (S.card : ℝ) ≤ (1 + 2 / ε) ^ p ∧
      (∀ x ∈ S, ‖x‖ = 1) ∧ (∀ x : Vec p, ‖x‖ = 1 → ∃ y ∈ S, ‖x - y‖ ≤ ε) := by
  let a : ℝ≥0 := ⟨ε, hε.le⟩
  let A := sphere (0 : Vec p) 1
  have ha : a ≠ 0 := by exact ne_of_gt (show 0 < a from hε)
  have hpack : packingNumber a A ≠ ⊤ := by
    obtain ⟨N, _, hfin, hcov⟩ := exists_finite_isCover_of_isCompact
      (show a / 2 ≠ 0 by positivity) (isCompact_sphere (0 : Vec p) 1)
    have h := (packingNumber_two_mul_le_externalCoveringNumber (a / 2) A).trans
      hcov.externalCoveringNumber_le_encard
    rw [show 2 * (a / 2) = a by ring] at h
    exact (lt_of_le_of_lt h hfin.encard_lt_top).ne
  let C := maximalSeparatedSet a A
  have hC : C.Finite :=
    Set.encard_ne_top_iff.mp ((encard_maximalSeparatedSet hpack).trans_ne hpack)
  let S := hC.toFinset
  have hmem (x) : x ∈ S ↔ x ∈ C := hC.mem_toFinset
  have hunit (x) (hx : x ∈ S) : ‖x‖ = 1 := by
    have : x ∈ A := maximalSeparatedSet_subset ((hmem x).mp hx)
    simpa [A, mem_sphere] using this
  refine ⟨S, ?_, hunit, ?_⟩
  · have hd : Set.PairwiseDisjoint (↑S : Set (Vec p)) (fun x => ball x (ε / 2)) := by
      intro x hx y hy hxy
      have hs : (a : ENNReal) < edist x y :=
        isSeparated_maximalSeparatedSet ((hmem x).mp hx) ((hmem y).mp hy) hxy
      have hdist : ε < dist x y := by
        rw [edist_nndist, ENNReal.coe_lt_coe] at hs
        exact hs
      exact ball_disjoint_ball (by linarith)
    have hs : (⋃ x ∈ S, ball x (ε / 2)) ⊆ ball (0 : Vec p) (1 + ε / 2) := by
      intro y hy
      obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.mp hy
      have := dist_triangle y x 0
      rw [dist_zero_right, dist_zero_right, hunit x hx] at this
      rw [mem_ball, dist_zero_right]
      linarith [mem_ball.mp hy]
    have vol (x : Vec p) {r : ℝ} (hr : 0 < r) :
        volume.real (ball x r) = r ^ p * volume.real (ball (0 : Vec p) 1) := by
      rw [measureReal_def, Measure.addHaar_ball_of_pos volume x hr, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity)]
      simp [Vec, measureReal_def]
    have vp : 0 < volume.real (ball (0 : Vec p) 1) :=
      ENNReal.toReal_pos (measure_ball_pos volume _ (by norm_num)).ne' measure_ball_lt_top.ne
    have h := measureReal_mono (μ := volume) hs measure_ball_lt_top.ne
    rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_ball)
      (fun _ _ => measure_ball_lt_top.ne), vol _ (by positivity)] at h
    simp_rw [vol _ (show 0 < ε / 2 by positivity), Finset.sum_const, nsmul_eq_mul,
      ← mul_assoc] at h
    rw [show 1 + 2 / ε = (1 + ε / 2) / (ε / 2) by field_simp; ring, div_pow,
      le_div_iff₀ (by positivity)]
    exact (mul_le_mul_iff_left₀ vp).mp h
  · intro x hx
    have h : x ∈ A := by simpa [A, mem_sphere]
    obtain ⟨y, hy, hxy⟩ := isCover_maximalSeparatedSet hpack h
    refine ⟨y, (hmem y).mpr hy, ?_⟩
    rw [← dist_eq_norm]
    exact edist_le_coe.mp hxy

/-- A half-net suffices for the largest singular value, even for a square matrix. -/
theorem operator_upper (n p : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    (rows n p).real {H | 2 * a < ‖channel H‖} ≤
      5 ^ p * (exp (-(a ^ 2) / 4) * √2 ^ n) := by
  obtain ⟨S, hc, hu, hn⟩ := sphere_net p (ε := 1 / 2) (by norm_num)
  norm_num at hc
  let E := fun x => {H : Fin n → Vec p | a ≤ ‖channel H x‖}
  have hsub : {H : Fin n → Vec p | 2 * a < ‖channel H‖} ⊆ ⋃ x ∈ S, E x := by
    intro H hH
    by_contra h
    have hb : ‖channel H‖ ≤ a + ‖channel H‖ * (1 / 2) := by
      refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) ?_
      intro x hx
      obtain ⟨y, hy, hxy⟩ := hn x hx
      have hy' : ‖channel H y‖ < a :=
        not_le.mp fun hh => h (Set.mem_iUnion₂.mpr ⟨y, hy, hh⟩)
      calc
        _ ≤ ‖channel H y‖ + ‖channel H (x - y)‖ := by
          simpa [map_sub, add_sub_cancel] using
            norm_add_le (channel H y) (channel H x - channel H y)
        _ ≤ _ := add_le_add hy'.le ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left hxy (norm_nonneg _)))
    exact (not_lt.mpr (by linarith : ‖channel H‖ ≤ 2 * a)) hH
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le S E).trans ?_)
  refine (Finset.sum_le_sum (s := S) (fun x hx => unit_upper n (hu x hx) ha)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem singular_direction (T : Vec p →ₗ[ℝ] Vec n) {i : ℕ} (hi : i < p) :
    ∃ x : Vec p, ‖x‖ = 1 ∧ ‖T x‖ = T.singularValues i := by
  have hd : Module.finrank ℝ (Vec p) = p := by simp [Vec]
  let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hd
  let x := b ⟨i, hi⟩
  have hx : ‖x‖ = 1 := b.orthonormal.1 _
  have he : LinearMap.adjoint T (T x) = T.singularValues i ^ 2 • x := by
    rw [T.sq_singularValues_of_lt hd hi]
    exact T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis hd ⟨i, hi⟩
  refine ⟨x, hx, ?_⟩
  have hsq : ‖T x‖ ^ 2 = T.singularValues i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_left T, he,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hx, one_pow, mul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (T.singularValues_nonneg i)).mp hsq

/-- A rectangular lower-tail estimate. The norm cutoff is free; this is a net
bound, not the stronger joint Wishart density estimate for near-square matrices. -/
theorem singular_lower (n : ℕ) {i : ℕ} (hi : i < p)
    {δ ε a : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (ha : 0 ≤ a)
    (hscale : 2 * a * ε ≤ √n * δ) :
    (rows n p).real {H | (channel H).toLinearMap.singularValues i ≤ √n * δ} ≤
      5 ^ p * (exp (-(a ^ 2) / 4) * √2 ^ n) +
      (1 + 2 / ε) ^ p * (exp (n / 2) * (2 * δ) ^ n) := by
  obtain ⟨S, hc, hu, hn⟩ := sphere_net p hε
  let E := fun x => {H : Fin n → Vec p | ‖channel H x‖ ≤ √n * (2 * δ)}
  refine le_trans (measureReal_mono (s₂ := {H | 2 * a < ‖channel H‖} ∪ ⋃ x ∈ S, E x) ?_)
    ((measureReal_union_le _ _).trans (add_le_add (operator_upper n p ha) ?_))
  · intro H hH
    rcases lt_or_ge (2 * a) ‖channel H‖ with h | h
    · exact Or.inl h
    obtain ⟨x, hx, hTx⟩ := singular_direction (channel H).toLinearMap hi
    obtain ⟨y, hy, hxy⟩ := hn x hx
    refine Or.inr (Set.mem_iUnion₂.mpr ⟨y, hy, ?_⟩)
    have hx' : ‖channel H x‖ ≤ √n * δ := hTx.le.trans hH
    have hd := ((channel H).le_opNorm (x - y)).trans
      (mul_le_mul h hxy (norm_nonneg _) (by positivity))
    rw [map_sub] at hd
    change ‖channel H y‖ ≤ _
    linarith [norm_sub_norm_le (channel H y) (channel H x), norm_sub_rev (channel H x) (channel H y)]
  · refine (measureReal_biUnion_finset_le S E).trans
      ((Finset.sum_le_sum (s := S) (fun x hx =>
        unit_smallBall n (hu x hx) (show 0 < 2 * δ by positivity))).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc (by positivity)

/-! ### Restricted gains on a fixed collection of low-dimensional planes -/

theorem subspace_net (U : Submodule ℝ (Vec p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (Vec p), (S.card : ℝ) ≤ (1 + 2 / ε) ^ Module.finrank ℝ U ∧
      (∀ x ∈ S, ‖x‖ = 1) ∧ (∀ x ∈ U, ‖x‖ = 1 → ∃ y ∈ S, ‖x - y‖ ≤ ε) := by
  classical
  let e := (stdOrthonormalBasis ℝ U).repr
  obtain ⟨S, hc, hu, hn⟩ := sphere_net (Module.finrank ℝ U) hε
  refine ⟨S.image fun y => (e.symm y : Vec p),
    (Nat.cast_le.mpr Finset.card_image_le).trans hc, ?_, ?_⟩
  · intro _ hy
    obtain ⟨y, hy', rfl⟩ := Finset.mem_image.mp hy
    exact (e.symm.norm_map y).trans (hu y hy')
  · intro x hx h
    let u : U := ⟨x, hx⟩
    obtain ⟨y, hy, hd⟩ := hn (e u) ((e.norm_map u).trans h)
    refine ⟨_, Finset.mem_image.mpr ⟨y, hy, rfl⟩, ?_⟩
    change ‖u - e.symm y‖ ≤ ε
    rwa [← e.norm_map, map_sub, e.apply_symm_apply]

theorem subspace_smallBall (n : ℕ) (U : Submodule ℝ (Vec p)) {R d ε : ℝ}
    (hR : 0 ≤ R) (hd : 0 < d) (hε : 0 < ε) :
    (rows n p).real {H | ‖channel H‖ ≤ √n * R ∧
      ∃ v ∈ U, ‖channel H v‖ < √n * d * ‖v‖} ≤
      (1 + 2 / ε) ^ Module.finrank ℝ U * (exp (n / 2) * (d + R * ε) ^ n) := by
  obtain ⟨S, hc, hu, hn⟩ := subspace_net U hε
  let E := fun x => {H : Fin n → Vec p | ‖channel H x‖ ≤ √n * (d + R * ε)}
  refine le_trans (measureReal_mono (s₂ := ⋃ y ∈ S, E y) ?_ (measure_ne_top _ _))
    ((measureReal_biUnion_finset_le S E).trans ?_)
  · rintro H ⟨hH, v, hv, h⟩
    have hv0 : v ≠ 0 := by rintro rfl; simp at h
    let u := NormedSpace.normalize v
    obtain ⟨y, hy, hy'⟩ := hn u (U.smul_mem _ hv) (NormedSpace.norm_normalize hv0)
    refine Set.mem_iUnion₂.mpr ⟨y, hy, ?_⟩
    have hx : ‖channel H u‖ ≤ √n * d := by
      rw [show u = ‖v‖⁻¹ • v from rfl, map_smul, norm_smul,
        Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (norm_pos_iff.mpr hv0), mul_comm ‖v‖]
      exact h.le
    have hs := ((channel H).le_opNorm (u - y)).trans
      (mul_le_mul hH hy' (norm_nonneg _) (by positivity))
    rw [map_sub, norm_sub_rev] at hs
    change ‖channel H y‖ ≤ _
    linarith only [hx, hs, norm_sub_norm_le (channel H y) (channel H u)]
  · refine (Finset.sum_le_sum (s := S) (fun x hx => unit_smallBall n (hu x hx)
      (show 0 < d + R * ε by positivity))).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem large_norm_factor (n : ℕ) {R : ℝ} (hr : 1024 ≤ R) :
    5 ^ n * (exp (-(n : ℝ) * R ^ 2 / 16) * √2 ^ n) ≤ ((R ^ 4)⁻¹) ^ n := by
  have hr0 : 0 < R := by linarith
  rw [show -(n : ℝ) * R ^ 2 / 16 = n * (-(R ^ 2) / 16) by ring, exp_nat_mul,
    ← mul_pow, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
    log_mul (by positivity) (by positivity), log_exp, log_sqrt (by norm_num), log_inv, log_pow]
  push_cast
  nlinarith only [hr, mul_le_mul_of_nonneg_right hr hr0.le, log_le_sub_one_of_pos hr0,
    log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5),
    log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem large_noise (n : ℕ) {R J : ℝ} (hr : 1024 ≤ R) (hJ : R ^ 2 ≤ J) :
    (stdGaussian (Vec n)).real {w | n * J ≤ ‖w‖ ^ 2} ≤ ((R ^ 4)⁻¹) ^ n := by
  refine (norm_sq_upper n _).trans (le_trans ?_ (large_norm_factor n hr))
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
  refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hJ (Nat.cast_nonneg n),
    mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (sq_nonneg R)]

theorem plane_net_factor {m : ℕ} (hm : 4 * m ≤ n) {R δ : ℝ} (hr : 1024 ≤ R)
    (hd : 0 < δ) (hδ : δ * R ^ 8 = 1) :
    (1 + 2 / δ) ^ m * (exp (n / 2) * (8 * R * δ + R * δ) ^ n) ≤
      (3 * R ^ 2) ^ n * (exp (n / 2) * (9 * R * δ) ^ n) := by
  have hr1 : 1 ≤ R := by linarith
  have hr0 : 0 < R := by linarith
  have he : 1 + 2 / δ ≤ (3 * R ^ 2) ^ 4 := by
    rw [show 2 / δ = 2 * R ^ 8 by rw [div_eq_iff hd.ne']; linear_combination -2 * hδ]
    linarith only [one_le_pow₀ hr1 (n := 8)]
  rw [show 8 * R * δ + R * δ = 9 * R * δ by ring]
  refine mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) he m).trans ?_) (by positivity)
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by nlinarith) hm

/-- No conditioning on the weak singular space. The plane family must be
fixed in advance; the witness plane and its direction can be data-dependent. -/
theorem plane_failure (F : Finset (Submodule ℝ (Vec n))) (hc : F.card ≤ 8 ^ n)
    (hm : ∀ U ∈ F, 4 * Module.finrank ℝ U ≤ n) {R δ : ℝ}
    (hr : 1024 ≤ R) (hd : 0 < δ) (hδ : δ * R ^ 8 = 1) :
    (rows n n).real {H | √n * R < ‖channel H‖ ∨
      ∃ U ∈ F, ∃ v ∈ U, ‖channel H v‖ < √n * (8 * R * δ) * ‖v‖} ≤
      2 * ((R ^ 4)⁻¹) ^ n := by
  have hr0 : 0 < R := by linarith
  let E := fun U : Submodule ℝ (Vec n) => {H : Fin n → Vec n | ‖channel H‖ ≤ √n * R ∧
    ∃ v ∈ U, ‖channel H v‖ < √n * (8 * R * δ) * ‖v‖}
  rw [two_mul]
  refine le_trans (measureReal_mono (s₂ := {H | √n * R < ‖channel H‖} ∪ ⋃ U ∈ F, E U) ?_)
    ((measureReal_union_le _ _).trans (add_le_add ?_ ?_))
  · intro H hH
    by_cases ht : √n * R < ‖channel H‖
    · exact Or.inl ht
    obtain ⟨U, hU, hv⟩ := Or.resolve_left hH ht
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨U, hU, le_of_not_gt ht, hv⟩)
  · have h := operator_upper n n (a := √n * R / 2) (by positivity)
    rw [show 2 * (√n * R / 2) = √n * R by ring, div_pow, mul_pow,
      Real.sq_sqrt (by positivity), show -(n * R ^ 2 / 2 ^ 2) / 4 = -(n : ℝ) * R ^ 2 / 16
        by ring] at h
    exact h.trans (large_norm_factor n hr)
  · refine (measureReal_biUnion_finset_le F E).trans ((Finset.sum_le_sum fun U hU =>
      (subspace_smallBall n U hr0.le (by positivity : 0 < 8 * R * δ) hd).trans
        (plane_net_factor (hm U hU) hr hd hδ)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_right (show (F.card : ℝ) ≤ 8 ^ n by exact_mod_cast hc)
      (by positivity)) ?_
    rw [show (n : ℝ) / 2 = n * (1 / 2) by ring, exp_nat_mul, ← mul_pow, ← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
    have he : exp (1 / 2) ≤ 3 := (exp_le_exp.mpr (by norm_num : (1 : ℝ) / 2 ≤ 1)).trans
      (by linarith [Real.exp_one_lt_d9])
    have hbase : 216 * exp (1 / 2) ≤ R := by linarith
    linarith only [hδ, mul_le_mul_of_nonneg_right hbase (show 0 ≤ δ * R ^ 7 by positivity)]

/-! ### Many small singular values

Delete some rows in advance. If the original weak space was large,
the remaining matrix has a large space of short row combinations, even
after several further deletions. At each step one coefficient has high
leverage. Expose that row last and pay a Gaussian small ball in the
orthogonal complement of the other rows. Union over the possible indices,
not over a net of singular bases. -/

open scoped InnerProductSpace

theorem projected_law (V : Submodule ℝ (Vec n)) :
    MeasurePreserving (fun x => (stdOrthonormalBasis ℝ V).repr (V.orthogonalProjectionOnto x))
      (stdGaussian (Vec n)) (stdGaussian (Vec (Module.finrank ℝ V))) := by
  let e := (stdOrthonormalBasis ℝ V).repr
  refine ⟨by fun_prop, ?_⟩
  apply Measure.ext_of_charFun
  funext t
  have he (x : Vec n) : ⟪e (V.orthogonalProjectionOnto x), t⟫ = ⟪x, (e.symm t : Vec n)⟫ := by
    rw [← e.symm.inner_map_map, e.symm_apply_apply,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  calc
    _ = charFun (stdGaussian (Vec n)) (e.symm t : Vec n) := by
      rw [charFun_apply, integral_map (by fun_prop) (by fun_prop), charFun_apply]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [he x]
    _ = _ := by rw [charFun_stdGaussian, charFun_stdGaussian,
      show ‖(e.symm t : Vec n)‖ = ‖t‖ from e.symm.norm_map t]

theorem projected_smallBall (V : Submodule ℝ (Vec n)) {m : ℕ}
    (hm : m ≤ Module.finrank ℝ V) {d : ℝ} (hd : 0 < d) (hd' : exp (1 / 2) * d ≤ 1) :
    (stdGaussian (Vec n)).real {x | ‖V.starProjection x‖ < √m * d} ≤ (exp (1 / 2) * d) ^ m := by
  let p := Module.finrank ℝ V
  have h := norm_sq_lower p hd
  rw [show (p : ℝ) / 2 = p * (1 / 2) by ring, exp_nat_mul, ← mul_pow] at h
  refine le_trans ?_ (h.trans (pow_le_pow_of_le_one (by positivity) hd' hm))
  rw [← (projected_law V).map_eq, measureReal_def, measureReal_def,
    Measure.map_apply (by fun_prop) (measurableSet_le (by fun_prop) measurable_const)]
  refine measureReal_mono ?_
  intro x hx
  change ‖(stdOrthonormalBasis ℝ V).repr (V.orthogonalProjectionOnto x)‖ ^ 2 ≤ _
  rw [LinearIsometryEquiv.norm_map]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hx) 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
  exact hsq.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (sq_nonneg _))

theorem row_tube (H : Fin p → Vec n) {m : ℕ} (hm : p + m ≤ n)
    {d : ℝ} (hd : 0 < d) (hd' : exp (1 / 2) * d ≤ 1) :
    (stdGaussian (Vec n)).real {x | ∃ c : Fin p → ℝ, ‖x - ∑ i, c i • H i‖ < √m * d} ≤
      (exp (1 / 2) * d) ^ m := by
  let V := Submodule.span ℝ (Set.range H)
  have hv : Module.finrank ℝ V ≤ p :=
    (finrank_range_le_card (R := ℝ) H).trans_eq (Fintype.card_fin _)
  have hdim := V.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at hdim
  refine le_trans (measureReal_mono ?_) (projected_smallBall Vᗮ (by omega : m ≤ _) hd hd')
  rintro x ⟨c, hc⟩
  let y := ∑ i, c i • H i
  have hy : y ∈ V := Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  have hs := Vᗮ.norm_starProjection_apply_le (x - y)
  rw [map_sub, Submodule.starProjection_orthogonal_val y, V.starProjection_eq_self_iff.mpr hy,
    sub_self, sub_zero] at hs
  exact hs.trans_lt hc

theorem projection_trace (V : Submodule ℝ (Vec p)) :
    ∑ i, ‖V.starProjection (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 =
      (Module.finrank ℝ V : ℝ) := by
  let b := stdOrthonormalBasis ℝ V
  have he (i : Fin p) :
      ‖V.starProjection (EuclideanSpace.single i (1 : ℝ))‖ ^ 2 =
        ∑ j, (b j : Vec p) i ^ 2 := by
    change ‖V.orthogonalProjectionOnto _‖ ^ 2 = _
    rw [← b.sum_sq_inner_left]
    simp_rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
      EuclideanSpace.inner_single_left, map_one, one_mul]
  simp_rw [he]
  rw [Finset.sum_comm]
  have h (j) : ∑ i, (b j : Vec p) i ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, show ‖(b j : Vec p)‖ = 1 from b.norm_eq_one _, one_pow]
  simp [h]

theorem high_leverage (V : Submodule ℝ (Vec p)) {m : ℕ} (hm : 0 < m)
    (hv : m ≤ Module.finrank ℝ V) (hp : p ≤ n) :
    ∃ i : Fin p, ∃ v ∈ V, v i = ‖v‖ ^ 2 ∧ 0 < ‖v‖ ∧ √m ≤ √n * ‖v‖ := by
  let e := fun i : Fin p => EuclideanSpace.single i (1 : ℝ)
  have hvp := V.finrank_le
  rw [finrank_euclideanSpace_fin] at hvp
  have hp0 : 0 < p := by omega
  have hn0 : 0 < n := by omega
  obtain ⟨i, hi⟩ : ∃ i, (m : ℝ) ≤ n * ‖V.starProjection (e i)‖ ^ 2 := by
    by_contra! h
    have hs : ∑ i, n * ‖V.starProjection (e i)‖ ^ 2 < ∑ _ : Fin p, (m : ℝ) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hp0⟩, Finset.mem_univ _⟩ fun i _ => h i
    rw [← Finset.mul_sum, projection_trace V, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hs
    exact hs.not_ge (by exact_mod_cast Nat.mul_le_mul hp hv)
  let v := V.starProjection (e i)
  have hv0 : 0 < ‖v‖ := by
    by_contra! h
    have he : ‖V.starProjection (e i)‖ = 0 := le_antisymm h (norm_nonneg _)
    rw [he, zero_pow (by decide : 2 ≠ 0), mul_zero] at hi
    exact (Nat.cast_pos.mpr hm).not_ge hi
  refine ⟨i, v, V.starProjection_apply_mem _, ?_, hv0, ?_⟩
  · have he := V.starProjection_inner_eq_zero (e i) v (V.starProjection_apply_mem _)
    rw [inner_sub_left, show V.starProjection (e i) = v from rfl, real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_single_left, map_one, one_mul] at he
    exact sub_eq_zero.mp he
  · apply le_of_sq_le_sq _ (by positivity)
    rwa [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]

def manySmall (p n r : ℕ) (a : ℝ) : Set (Fin p → Vec n) :=
  {H | ∃ W : Submodule ℝ (Vec n), r ≤ Module.finrank ℝ W ∧
    ∀ x ∈ W, ‖channel H x‖ ≤ a * ‖x‖}

theorem manySmall_restrict {r q : ℕ} {a : ℝ} {H : Fin p → Vec n}
    (h : H ∈ manySmall p n r a) {f : Fin q → Fin p} (hf : Function.Injective f) :
    H ∘ f ∈ manySmall q n r a := by
  obtain ⟨W, hr, hw⟩ := h
  refine ⟨W, hr, fun x hx => le_trans ?_ (hw x hx)⟩
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  have hu := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun i => (channel H x i) ^ 2) (Finset.subset_univ (Finset.univ.image f))
    (fun _ _ _ => sq_nonneg _)
  rw [Finset.sum_image hf.injOn] at hu
  exact hu

theorem short_combination (H : Fin p → Vec n) {m r : ℕ} {a : ℝ}
    (h : H ∈ manySmall p n r a) (hp : p ≤ n) (hm : 0 < m) (hr : n + m ≤ p + r) :
    ∃ i : Fin p, ∃ v : Vec p, v i = ‖v‖ ^ 2 ∧ 0 < ‖v‖ ∧ √m ≤ √n * ‖v‖ ∧
      ‖∑ j, v j • H j‖ ≤ a * ‖v‖ := by
  obtain ⟨W, hw, he⟩ := h
  let U := Wᗮ.map (channel H).toLinearMap
  have hv : m ≤ Module.finrank ℝ Uᗮ := by
    have h₁ := W.finrank_add_finrank_orthogonal
    have h₂ := U.finrank_add_finrank_orthogonal
    have h₃ : Module.finrank ℝ U ≤ Module.finrank ℝ Wᗮ := Submodule.finrank_map_le _ _
    rw [finrank_euclideanSpace_fin] at h₁ h₂
    omega
  obtain ⟨i, v, hmem, hi, hv0, hsize⟩ := high_leverage Uᗮ hm hv hp
  refine ⟨i, v, hi, hv0, hsize, ?_⟩
  let w := ∑ j, v j • H j
  have hin (x : Vec n) : ⟪x, w⟫ = ⟪channel H x, v⟫ := by
    unfold w
    rw [inner_sum]
    simp only [real_inner_smul_right]
    rw [PiLp.inner_apply]
    simp [channel, PiLp.inner_apply]
  have hmem' : w ∈ W := by
    rw [← W.orthogonal_orthogonal, Submodule.mem_orthogonal]
    intro x hx
    rw [hin]
    exact (U.mem_orthogonal v).mp hmem _ (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)
  have ha : 0 ≤ a := by
    have hdim : 0 < Module.finrank ℝ W := by omega
    let b := stdOrthonormalBasis ℝ W
    let j : Fin (Module.finrank ℝ W) := ⟨0, hdim⟩
    have h := (norm_nonneg _).trans (he (b j) (b j).property)
    rwa [show ‖(b j : Vec n)‖ = 1 from b.norm_eq_one j, mul_one] at h
  change ‖w‖ ≤ _
  rcases (norm_nonneg w).eq_or_lt with hzero | hw0
  · rw [← hzero]; positivity
  have hu := (real_inner_le_norm (channel H w) v).trans
    (mul_le_mul_of_nonneg_right (he w hmem') hv0.le)
  rw [← hin, real_inner_self_eq_norm_sq, sq, mul_right_comm a] at hu
  exact (mul_le_mul_iff_left₀ hw0).mp hu

theorem short_row (H : Fin (p + 1) → Vec n) {m r : ℕ} {a d : ℝ}
    (h : H ∈ manySmall (p + 1) n r a) (hp : p + 1 ≤ n) (hm : 0 < m)
    (hr : n + m ≤ p + 1 + r) (hd : 0 < d) (ha : √n * a < m * d) :
    ∃ i : Fin (p + 1), ∃ c : Fin p → ℝ, ‖H i - ∑ j, c j • H (i.succAbove j)‖ < √m * d := by
  obtain ⟨i, v, hi, hv, hs, hw⟩ := short_combination H h hp hm hr
  have hn : 0 < n := by omega
  have hi0 : 0 < v i := hi.symm ▸ sq_pos_of_pos hv
  have hsize : a < ‖v‖ * (√m * d) := by
    apply (mul_lt_mul_iff_right₀ (by positivity : 0 < √n)).mp
    have h₁ := mul_le_mul_of_nonneg_right hs (show 0 ≤ √m * d by positivity)
    rw [← mul_assoc, Real.mul_self_sqrt (by positivity)] at h₁
    exact ha.trans_le (h₁.trans_eq (mul_assoc _ _ _))
  refine ⟨i, fun j => -(v i)⁻¹ * v (i.succAbove j), ?_⟩
  have he : H i - ∑ j, (-(v i)⁻¹ * v (i.succAbove j)) • H (i.succAbove j) =
      (v i)⁻¹ • ∑ j, v j • H j := by
    rw [Fin.sum_univ_succAbove _ i, smul_add, inv_smul_smul₀ hi0.ne', Finset.smul_sum]
    simp [smul_smul]
  rw [he, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ hi0, hi]
  exact hw.trans_lt (by linarith only [mul_lt_mul_of_pos_right hsize hv])

/-- The base event may have only an outer probability bound. The tube
itself is open, so replacing the base by its measurable hull suffices. -/
theorem tube_inter {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Set (α × β)} (he : MeasurableSet E) (F : Set β) {b : ℝ}
    (h : ∀ y, μ.real {x | (x, y) ∈ E} ≤ b) :
    (μ.prod ν).real (E ∩ (Set.univ ×ˢ F)) ≤ ν.real F * b := by
  let T := toMeasurable ν F
  have ht : MeasurableSet T := measurableSet_toMeasurable _ _
  let S := E ∩ (Set.univ ×ˢ T)
  have hs : MeasurableSet S := he.inter (MeasurableSet.univ.prod ht)
  have hi : Integrable (S.indicator (1 : α × β → ℝ)) (μ.prod ν) :=
    (integrable_const (1 : ℝ)).indicator hs
  refine le_trans (measureReal_mono (s₂ := S) (fun z hz =>
    ⟨hz.1, trivial, subset_toMeasurable _ F hz.2.2⟩)) ?_
  rw [← integral_indicator_one hs, integral_prod_symm _ hi]
  refine (integral_mono hi.integral_prod_right ((integrable_const b).indicator ht) ?_).trans_eq ?_
  · intro y
    change (∫ x, {x | (x, y) ∈ S}.indicator (fun _ => (1 : ℝ)) x ∂μ) ≤ _
    have hm : MeasurableSet {x | (x, y) ∈ S} := hs.preimage measurable_prodMk_right
    rw [integral_indicator_const _ hm, smul_eq_mul, mul_one]
    by_cases hy : y ∈ T
    · rw [Set.indicator_of_mem hy]
      exact (measureReal_mono (fun _ hx => hx.1)).trans (h y)
    · simp [S, hy]
  · rw [integral_indicator_const _ ht, smul_eq_mul, measureReal_def, measure_toMeasurable]
    rfl

theorem manySmall_peel {m r k : ℕ} {a d : ℝ} (hm : 0 < m) (hp : p + m ≤ n)
    (hr : n + m + k ≤ p + r) (hd : 0 < d) (hd' : exp (1 / 2) * d ≤ 1)
    (ha : √n * a < m * d) :
    (rows p n).real (manySmall p n r a) ≤ (n * (exp (1 / 2) * d) ^ m) ^ k := by
  induction k generalizing p with
  | zero => rw [pow_zero]; exact measureReal_le_one
  | succ k ih =>
    cases p with
    | zero =>
      have he : manySmall 0 n r a = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro H ⟨W, hw, _⟩
        have h := W.finrank_le
        rw [finrank_euclideanSpace_fin] at h
        omega
      rw [he, measureReal_empty]; positivity
    | succ p =>
      let E := {z : Vec n × (Fin p → Vec n) | ∃ c : Fin p → ℝ,
        ‖z.1 - ∑ j, c j • z.2 j‖ < √m * d}
      have he : MeasurableSet E := by
        apply IsOpen.measurableSet
        simp only [E, Set.ofPred_exists]
        exact isOpen_iUnion fun c => isOpen_lt (by fun_prop) continuous_const
      let F := manySmall p n r a
      let S := fun i : Fin (p + 1) =>
        (MeasurableEquiv.piFinSuccAbove (fun _ => Vec n) i) ⁻¹' (E ∩ (Set.univ ×ˢ F))
      have hb (i : Fin (p + 1)) : (rows (p + 1) n).real (S i) ≤
          (rows p n).real F * (exp (1 / 2) * d) ^ m := by
        have hi := measurePreserving_piFinSuccAbove
          (fun _ : Fin (p + 1) => stdGaussian (Vec n)) i
        exact (ENNReal.toReal_mono (measure_ne_top _ _) (hi.measure_preimage_le _)).trans
          (tube_inter (μ := stdGaussian (Vec n)) (ν := rows p n) he F
            (fun H => row_tube H (by omega) hd hd'))
      refine le_trans (measureReal_mono (s₂ := ⋃ i, S i) ?_)
        ((measureReal_iUnion_fintype_le S).trans ((Finset.sum_le_sum fun i _ => hb i).trans ?_))
      · intro H hH
        obtain ⟨i, hi⟩ := short_row H hH (by omega) hm (by omega) hd ha
        exact Set.mem_iUnion.mpr ⟨i, hi, trivial, manySmall_restrict hH i.succAbove_right_injective⟩
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]
        have hf : (rows p n).real F ≤ _ := ih (p := p) (by omega) (by omega)
        refine le_trans (mul_le_mul (Nat.cast_le.mpr (by omega : p + 1 ≤ n))
          (mul_le_mul_of_nonneg_right hf (by positivity)) (by positivity) (by positivity)) ?_
        exact le_of_eq (by ring)

theorem restrict_rows {q : ℕ} {f : Fin q → Fin p} (hf : Function.Injective f) :
    MeasurePreserving (fun H => H ∘ f) (rows p n) (rows q n) := by
  have h : iIndepFun (fun i (H : Fin p → Vec n) => H i) (rows p n) :=
    iIndepFun_pi (μ := fun _ : Fin p => stdGaussian (Vec n)) (X := fun _ => id)
      (fun _ => aemeasurable_id)
  refine ⟨by unfold Function.comp; fun_prop, ?_⟩
  refine ((h.precomp hf).map_fun_eq_pi_map (fun _ => (measurable_pi_apply _).aemeasurable)).trans ?_
  exact congrArg Measure.pi (funext fun i =>
    (measurePreserving_eval (fun _ : Fin p => stdGaussian (Vec n)) (f i)).map_eq)

/-- Joint low-gain multiplicity for a square Gaussian channel, with no
Wishart-density, invariance-of-eigenvectors or concentration hypothesis. -/
theorem weak_dimension {m r k : ℕ} {a d : ℝ} (hm : 0 < m) (hn : m ≤ n)
    (hr : 2 * m + k ≤ r) (hd : 0 < d) (hd' : exp (1 / 2) * d ≤ 1)
    (ha : √n * a < m * d) :
    (rows n n).real (manySmall n n r a) ≤ (n * (exp (1 / 2) * d) ^ m) ^ k := by
  let f := Fin.castLE (Nat.sub_le n m)
  have hf : Function.Injective f := Fin.castLE_injective _
  have hs : manySmall n n r a ⊆ (fun H => H ∘ f) ⁻¹' manySmall (n - m) n r a :=
    fun _ h => manySmall_restrict h hf
  exact (ENNReal.toReal_mono (measure_ne_top _ _) ((measure_mono hs).trans
    ((restrict_rows hf).measure_preimage_le _))).trans
      (manySmall_peel hm (by omega) (by omega) hd hd' ha)

theorem manySmall_of_singular {H : Fin p → Vec n} {i : ℕ} (hi : i < n)
    {a : ℝ} (ha : (channel H).toLinearMap.singularValues i ≤ a) :
    H ∈ manySmall p n (n - i) a := by
  let A := (channel H).toLinearMap
  let b := A.isSymmetric_adjoint_comp_self.eigenvectorBasis finrank_euclideanSpace_fin
  let U := Submodule.span ℝ (Set.range (b ∘ Fin.castLE hi.le))
  have hu : Module.finrank ℝ U = i :=
    (finrank_span_eq_card (b.orthonormal.comp _ (Fin.castLE_injective hi.le)).linearIndependent).trans
      (Fintype.card_fin _)
  refine ⟨Uᗮ, ?_, fun x hx => ?_⟩
  · have h := U.finrank_add_finrank_orthogonal
    rw [hu, finrank_euclideanSpace_fin] at h
    omega
  have h0 := (A.singularValues_nonneg i).trans ha
  apply le_of_sq_le_sq _ (by positivity)
  change ‖A x‖ ^ 2 ≤ _
  rw [← real_inner_self_eq_norm_sq, ← A.adjoint_inner_right, ← b.sum_inner_mul_inner,
    mul_pow, ← b.sum_sq_inner_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have he : A.adjoint (A (b j)) = A.singularValues j ^ 2 • b j := by
    rw [A.sq_singularValues_fin finrank_euclideanSpace_fin j]
    exact A.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis finrank_euclideanSpace_fin j
  rw [A.adjoint_inner_right, ← A.adjoint_inner_left, he, real_inner_smul_left,
    real_inner_comm x, mul_left_comm, ← sq]
  rcases lt_or_ge j.val i with hj | hj
  · have hm : b j ∈ U := Submodule.subset_span ⟨⟨j.val, hj⟩, rfl⟩
    rw [real_inner_comm, (U.mem_orthogonal x).mp hx _ hm, zero_pow (by decide : 2 ≠ 0),
      mul_zero, mul_zero]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (A.singularValues_nonneg _)
    ((A.singularValues_antitone hj).trans ha) 2) (sq_nonneg _)

/-- A simultaneous lower tail for the bottom `n - i` singular values,
indexed in decreasing order. Unlike a single net on the whole sphere,
row deletion gives a power `m * k` of the small-ball scale. -/
theorem singular_cluster {i m k : ℕ} {a d : ℝ} (hi : i < n) (hm : 0 < m)
    (hr : i + 2 * m + k ≤ n) (hd : 0 < d) (hd' : exp (1 / 2) * d ≤ 1)
    (ha : √n * a < m * d) :
    (rows n n).real {H | (channel H).toLinearMap.singularValues i ≤ a} ≤
      (n * (exp (1 / 2) * d) ^ m) ^ k :=
  (measureReal_mono fun _ h => manySmall_of_singular hi h).trans
    (weak_dimension hm (by omega) (by omega) hd hd' ha)

/-! ### Centered diagonal Gaussian forms -/

theorem projected_upper (V : Submodule ℝ (Vec n)) (a : ℝ) :
    (stdGaussian (Vec n)).real {x | a ≤ ‖V.starProjection x‖ ^ 2} ≤
      exp (-a / 4) * √2 ^ Module.finrank ℝ V := by
  have h := norm_sq_upper (Module.finrank ℝ V) a
  rw [← (projected_law V).map_eq, measureReal_def,
    Measure.map_apply (by fun_prop) (measurableSet_le measurable_const (by fun_prop))] at h
  refine (measureReal_mono ?_).trans h
  intro x hx
  change a ≤ ‖(stdOrthonormalBasis ℝ V).repr (V.orthogonalProjectionOnto x)‖ ^ 2
  rw [LinearIsometryEquiv.norm_map]
  exact hx

theorem log_sq_mgf_bound {u : ℝ} (hu : u ≤ 1 / 4) :
    log (√(1 - 2 * u))⁻¹ ≤ u + 4 * u ^ 2 := by
  have hp : 0 < 1 - 2 * u := by linarith
  have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at h
  rw [log_inv, log_sqrt hp.le]
  suffices (1 - 2 * u)⁻¹ ≤ 1 + 2 * u + 8 * u ^ 2 by linarith
  rw [inv_le_iff_one_le_mul₀ hp]
  linarith only [mul_le_mul_of_nonneg_right hu (sq_nonneg u)]

def quad (b : Fin n → ℝ) (x : Vec n) := ∑ i, b i * x i ^ 2

theorem quad_mgf (b : Fin n → ℝ) (hb : ∀ i, |b i| ≤ 2) (hz : ∑ i, b i = 0)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 8) :
    0 < mgf (quad b) (stdGaussian (Vec n)) t ∧
    mgf (quad b) (stdGaussian (Vec n)) t ≤ exp (16 * t ^ 2 * n) := by
  have h (i) : t * b i ≤ 1 / 4 := by
    linarith only [ht', mul_le_mul_of_nonneg_left (abs_le.mp (hb i)).2 ht]
  have hm : mgf (quad b) (stdGaussian (Vec n)) t =
      ∏ i, (√(1 - 2 * (t * b i)))⁻¹ := by
    rw [← map_pi_eq_stdGaussian, mgf, integral_map (by fun_prop)
      (by unfold quad; fun_prop)]
    simp only [quad, Finset.mul_sum, ← mul_assoc t, exp_sum]
    rw [integral_fintype_prod_eq_prod (fun i (x : ℝ) => exp (t * b i * x ^ 2))]
    exact Finset.prod_congr rfl fun i _ => gaussian_sq_mgf (by linarith [h i])
  have hp (i) : 0 < (√(1 - 2 * (t * b i)))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos_of_pos (by linarith [h i]))
  rw [hm]
  have hpos := Finset.prod_pos (s := Finset.univ) (fun i _ => hp i)
  refine ⟨hpos, ?_⟩
  rw [← log_le_log_iff hpos (exp_pos _), log_exp, log_prod (fun i _ => (hp i).ne')]
  calc
    _ ≤ ∑ i, (t * b i + 16 * t ^ 2) := by
      refine Finset.sum_le_sum fun i _ => (log_sq_mgf_bound (h i)).trans ?_
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (hb i) 2
      rw [sq_abs] at hsq
      linarith only [mul_le_mul_of_nonneg_left hsq (sq_nonneg t)]
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hz]; simp [mul_comm]

theorem quad_upper (b : Fin n → ℝ) (hb : ∀ i, |b i| ≤ 2) (hz : ∑ i, b i = 0)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1) :
    (stdGaussian (Vec n)).real {x | θ * n / 64 ≤ quad b x} ≤
      exp (-(n : ℝ) * θ ^ 2 / 1000000) := by
  obtain ⟨hp, hu⟩ := quad_mgf b hb hz (t := θ / 2048) (by positivity) (by linarith)
  refine (measure_ge_le_exp_mul_mgf _ (by positivity : 0 ≤ θ / 2048)
    (mgf_pos_iff.mp hp)).trans ((mul_le_mul_of_nonneg_left hu (exp_pos _).le).trans ?_)
  rw [← exp_add, exp_le_exp]
  linarith only [mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (sq_nonneg θ)]

theorem quad_tail (b : Fin n → ℝ) (hb : ∀ i, |b i| ≤ 2) (hz : ∑ i, b i = 0)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1) :
    (stdGaussian (Vec n)).real {x | θ * n / 64 ≤ |quad b x|} ≤
      2 * exp (-(n : ℝ) * θ ^ 2 / 1000000) := by
  rw [two_mul]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add (quad_upper b hb hz hθ hθ')
      (quad_upper (-b) (by simpa) (by simp [hz]) hθ hθ')))
  intro x hx
  have he : quad (-b) x = -quad b x := by simp [quad, Finset.sum_neg_distrib]
  change θ * n / 64 ≤ quad b x ∨ θ * n / 64 ≤ quad (-b) x
  rw [he]
  exact le_abs.mp hx

/-! ### Haar averaging without choosing a measurable singular frame -/

theorem fiber_lower {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Set (α × β)} (he : MeasurableSet E) {b : ℝ}
    (h : ∀ x, b ≤ ν.real {y | (x, y) ∈ E}) : b ≤ (μ.prod ν).real E := by
  have hi : Integrable (E.indicator (1 : α × β → ℝ)) (μ.prod ν) :=
    (integrable_const (1 : ℝ)).indicator he
  rw [← integral_indicator_one he, integral_prod _ hi]
  refine le_trans (by simp : b ≤ ∫ _ : α, b ∂μ)
    (integral_mono (integrable_const b) hi.integral_prod_left ?_)
  intro x
  have hm : MeasurableSet {y | (x, y) ∈ E} := he.preimage measurable_prodMk_left
  change b ≤ ∫ y, {y | (x, y) ∈ E}.indicator (fun _ => (1 : ℝ)) y ∂ν
  rw [integral_indicator_const _ hm, smul_eq_mul, mul_one]
  exact h x

abbrev Rotation (n : ℕ) := unitary (Vec n →L[ℝ] Vec n)

local instance : ContinuousStar (Vec n →L[ℝ] Vec n) :=
  ⟨(ContinuousLinearMap.adjoint : (Vec n →L[ℝ] Vec n) ≃ₗᵢ⋆[ℝ] _).continuous⟩

theorem rotation_compact (n : ℕ) : CompactSpace (Rotation n) := by
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_closedBall (0 : Vec n →L[ℝ] Vec n) 1).of_isClosed_subset isClosed_unitary ?_
  intro Q hQ
  rw [Metric.mem_closedBall, dist_zero_right]
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by norm_num) fun v hv => ?_
  exact (Q.norm_map_of_mem_unitary hQ v).trans_le hv.le

def rotations (n : ℕ) : Measure (Rotation n) :=
  letI := rotation_compact n
  Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

instance : IsProbabilityMeasure (rotations n) := by
  let _ := rotation_compact n
  exact ⟨Measure.haarMeasure_self
    (K₀ := ⟨⟨(Set.univ : Set (Rotation n)), isCompact_univ⟩, by simp⟩)⟩

instance : Measure.IsMulLeftInvariant (rotations n) := by unfold rotations; infer_instance

def rot (Q : Rotation n) : Vec n ≃ₗᵢ[ℝ] Vec n := Unitary.linearIsometryEquiv Q⁻¹

theorem rot_mul (P Q : Rotation n) (x : Vec n) : rot (P * Q) x = rot Q (rot P x) := by
  rw [rot, mul_inv_rev, map_mul]; rfl

theorem continuous_rot : Continuous (fun z : Rotation n × Vec n => rot z.1 z.2) := by
  have hi : Continuous (fun z : Rotation n × Vec n => z.1⁻¹) := continuous_fst.inv
  exact (continuous_subtype_val.comp hi).clm_apply continuous_snd

theorem measurable_rot : Measurable (fun z : Rotation n × Vec n => rot z.1 z.2) :=
  (continuous_rot (n := n)).measurable

set_option maxHeartbeats 1000000 in
theorem measurable_rot_apply {Ω : Type*} [MeasurableSpace Ω]
    {q : Ω → Rotation n} {v : Ω → Vec n} (hq : Measurable q) (hv : Measurable v) :
    Measurable (fun z => rot (q z) (v z)) := by
  have hm := (measurable_rot (n := n)).comp (hq.prodMk hv)
  simpa only [Function.comp_def] using hm

theorem rotated_rows (Q : Rotation n) :
    MeasurePreserving (fun H => rot Q ∘ H) (rows p n) (rows p n) :=
  measurePreserving_pi (fun _ : Fin p => stdGaussian (Vec n)) (fun _ => stdGaussian (Vec n))
    (f := fun _ => rot Q) fun _ => ⟨(rot Q).continuous.measurable, stdGaussian_map _⟩

theorem rotation_average {S D : Set (Fin p → Vec n)} (hs : MeasurableSet S)
    {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ H ∉ D, (rotations n).real {Q | rot Q ∘ H ∈ S} ≤ b) :
    (rows p n).real S ≤ (rows p n).real D + b := by
  let μ := rows p n
  let ν := rotations n
  let E := {z : Rotation n × (Fin p → Vec n) | rot z.1 ∘ z.2 ∈ S}
  have he : MeasurableSet E := by
    apply hs.preimage (f := fun z : Rotation n × (Fin p → Vec n) => rot z.1 ∘ z.2)
    apply Measurable.of_eval
    intro i
    exact measurable_rot_apply (Ω := Rotation n × (Fin p → Vec n)) (n := n)
      (q := Prod.fst) (v := fun z => z.2 i)
      measurable_fst ((measurable_pi_apply i).comp measurable_snd)
  have hl : μ.real S ≤ (ν.prod μ).real E := by
    refine fiber_lower he fun Q => ?_
    change (rows p n).real S ≤ _
    rw [measureReal_def, ← (rotated_rows (p := p) Q).map_eq,
      Measure.map_apply (rotated_rows (p := p) Q).measurable hs]
    exact le_rfl
  let T := toMeasurable μ D
  let A := E ∩ (Set.univ ×ˢ Tᶜ)
  have ht : MeasurableSet T := measurableSet_toMeasurable _ _
  have ha : MeasurableSet A := he.inter (MeasurableSet.univ.prod ht.compl)
  have hu : (ν.prod μ).real A ≤ b := by
    have h' := tube_inter (μ := ν) (ν := μ) ha Set.univ (b := b) (by
      intro H
      by_cases hH : H ∈ T
      · simp [A, hH, hb]
      exact (measureReal_mono (fun _ hQ => hQ.1)).trans
        (h H fun hd => hH (subset_toMeasurable _ _ hd)))
    simpa using h'
  refine hl.trans ((measureReal_mono (s₂ := (Set.univ ×ˢ T) ∪ A) ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add ?_ hu)))
  · intro z hz
    by_cases h' : z.2 ∈ T
    · exact Or.inl ⟨trivial, h'⟩
    · exact Or.inr ⟨hz, trivial, h'⟩
  · rw [measureReal_prod_prod, probReal_univ, one_mul, measureReal_def, measure_toMeasurable]
    exact le_rfl

def sphereTest (T : Set (Vec n)) (V : Submodule ℝ (Vec n)) (Q : Rotation n) :=
  {x | Vᗮ.starProjection x = 0 ∨ rot Q (NormedSpace.normalize (Vᗮ.starProjection x)) ∈ T}

theorem measurable_sphereTest {T : Set (Vec n)} (ht : MeasurableSet T)
    (V : Submodule ℝ (Vec n)) :
    MeasurableSet {z : Vec n × Rotation n | z.1 ∈ sphereTest T V z.2} := by
  have hu : Measurable fun z : Vec n × Rotation n =>
      NormedSpace.normalize (Vᗮ.starProjection z.1) := by unfold NormedSpace.normalize; fun_prop
  have hm : Measurable fun z : Vec n × Rotation n => Vᗮ.starProjection z.1 := by fun_prop
  exact MeasurableSet.union (measurableSet_eq_fun hm (measurable_const (a := 0)))
    (ht.preimage (measurable_rot_apply (n := n) (q := Prod.snd) measurable_snd hu))

/-- Reveal a random orthonormal frame one column at a time. A reflection
fixing the earlier columns replaces the next one by a normalized projected
Gaussian. Only the event on the full product needs to be measurable. -/
theorem rotation_frame {k : ℕ} (f : Fin k → Vec n) (hf : Orthonormal ℝ f)
    {T : Set (Vec n)} (ht : MeasurableSet T) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ V : Submodule ℝ (Vec n), Module.finrank ℝ V ≤ k → ∀ Q,
      (stdGaussian (Vec n)).real (sphereTest T V Q) ≤ b) :
    (rotations n).real {Q | ∀ i, rot Q (f i) ∈ T} ≤ b ^ k := by
  let F := fun s : Finset (Fin k) => {Q : Rotation n | ∀ i ∈ s, rot Q (f i) ∈ T}
  have hm (s) : MeasurableSet (F s) := by
    have hi (i) : Measurable fun Q : Rotation n => rot Q (f i) :=
      measurable_rot_apply (n := n) (q := id) (v := fun _ => f i) measurable_id measurable_const
    simp only [F, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ht.preimage (hi i)
  suffices ∀ s, (rotations n).real (F s) ≤ b ^ s.card by simpa [F] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [F]
  | @insert i s hi ih =>
    classical
    let V := Submodule.span ℝ (↑(s.image f) : Set (Vec n))
    have hv : Module.finrank ℝ V ≤ k := (finrank_span_finset_le_card _).trans
      (Finset.card_image_le.trans ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _)))
    let E := {z : Vec n × Rotation n | z.1 ∈ sphereTest T V z.2}
    have he : MeasurableSet E := measurable_sphereTest ht V
    have hu := tube_inter (μ := stdGaussian (Vec n)) (ν := rotations n) he (F s) (h V hv)
    rw [Finset.card_insert_of_notMem hi, pow_succ]
    refine le_trans ?_ (hu.trans (mul_le_mul_of_nonneg_right ih hb))
    apply fiber_lower (he.inter (MeasurableSet.univ.prod (hm s)))
    intro x
    by_cases hx : Vᗮ.starProjection x = 0
    · refine measureReal_mono ?_
      intro Q hQ
      exact ⟨.inl hx, trivial, fun j hj => hQ j (Finset.mem_insert_of_mem hj)⟩
    let u := NormedSpace.normalize (Vᗮ.starProjection x)
    have hmem : u ∈ Vᗮ := Vᗮ.smul_mem _ (Vᗮ.starProjection_apply_mem _)
    let L := (Submodule.span ℝ ({f i - u} : Set (Vec n)))ᗮ
    let P : Rotation n := (Unitary.linearIsometryEquiv.symm L.reflection)⁻¹
    have hP : rot P = L.reflection := by simp [rot, P]
    have hi' : rot P (f i) = u := by
      rw [hP]
      exact Submodule.reflection_sub ((hf.1 i).trans (NormedSpace.norm_normalize hx).symm)
    have hj' (j) (hj : j ∈ s) : rot P (f j) = f j := by
      rw [hP]
      apply Submodule.reflection_mem_subspace_eq_self
      unfold L
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left,
        hf.2 (show i ≠ j by rintro rfl; contradiction),
        (V.mem_orthogonal' u).mp hmem _ (Submodule.subset_span (Finset.mem_image_of_mem f hj)),
        sub_zero]
    rw [measureReal_def, ← measure_preimage_mul (rotations n) P (F (insert i s))]
    refine measureReal_mono ?_
    intro Q hQ
    change ∀ j ∈ insert i s, rot (P * Q) (f j) ∈ T at hQ
    refine ⟨Or.inr ?_, trivial, fun j hj => ?_⟩
    · have hQ' := hQ i (Finset.mem_insert_self _ _)
      rw [rot_mul, hi'] at hQ'
      exact hQ'
    · have hQ' := hQ j (Finset.mem_insert_of_mem hj)
      rwa [rot_mul, hj' j hj] at hQ'

end MimoAllSNR.GaussianTails
