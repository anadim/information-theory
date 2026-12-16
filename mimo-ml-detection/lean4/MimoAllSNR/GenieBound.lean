import MimoAllSNR.Model

/-!
Pairing the two possible completions of the revealed signs proves optimality
of the one-bit genie. A projection of the actual product noise law evaluates
its risk. No independence is assumed between errors at different sites.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MimoAllSNR

variable {n : ℕ}

def sqNorm (a : Vec n) : ℝ := ∑ r, (a r) ^ 2

@[fun_prop] theorem measurable_sqNorm (n : ℕ) : Measurable (sqNorm (n := n)) := by
  unfold sqNorm
  fun_prop

theorem sqNorm_nonneg (a : Vec n) : 0 ≤ sqNorm a :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sqNorm_eq_zero_iff (a : Vec n) : sqNorm a = 0 ↔ a = 0 := by
  simp [sqNorm, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _), funext_iff]

private theorem integrable_coord_sq (i : Fin n) :
    Integrable (fun a => (a i) ^ 2) (normalVec n) :=
  integrable_comp_eval (μ := fun _ : Fin n => gaussianReal 0 1) (i := i)
    (f := fun x : ℝ => x ^ 2) (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq

theorem integrable_sqNorm (n : ℕ) : Integrable sqNorm (normalVec n) :=
  integrable_finsetSum _ fun i _ => integrable_coord_sq i

theorem integral_sqNorm (n : ℕ) : (∫ a, sqNorm a ∂normalVec n) = n := by
  have hv : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) = 1 := by
    simpa [variance_eq_integral measurable_id'.aemeasurable] using
      (variance_fun_id_gaussianReal (μ := 0) (v := 1))
  unfold sqNorm
  rw [integral_finsetSum _ fun i _ => integrable_coord_sq i]
  have he (i : Fin n) : (∫ a, (a i) ^ 2 ∂normalVec n) = 1 :=
    (integral_comp_eval (μ := fun _ : Fin n => gaussianReal 0 1) (i := i)
      (f := fun x : ℝ => x ^ 2) (by fun_prop)).trans hv
  simp [he]

theorem sqNorm_smul (s : ℝ) (w : Vec n) : sqNorm (s • w) = s ^ 2 * sqNorm w := by
  simp only [sqNorm, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

private theorem integral_normalVec {f : Vec n → ℝ} (hf : Measurable f) :
    (∫ w, f w ∂normalVec n) = ∫ w, density 0 w * f w := by
  simpa only [zero_add] using integral_shifted_normal (0 : Vec n) f hf

/-- Exponential tilting of the entire vector, including the Jacobian. -/
theorem normal_tilt {t : ℝ} (ht : 2 * t < 1) {f : Vec n → ℝ} (hf : Measurable f) :
    (∫ w, Real.exp (t * sqNorm w) * f w ∂normalVec n) =
      (Real.sqrt (1 - 2 * t))⁻¹ ^ n *
        ∫ w, f ((Real.sqrt (1 - 2 * t))⁻¹ • w) ∂normalVec n := by
  let r := Real.sqrt (1 - 2 * t)
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hd (w : Vec n) : density 0 w =
      (Real.sqrt (2 * Real.pi))⁻¹ ^ n * Real.exp (-sqNorm w / 2) := by
    simp [density, gaussianPDFReal, Finset.prod_mul_distrib, ← Real.exp_sum,
      ← Finset.sum_div, Finset.sum_neg_distrib, sqNorm]
  have hs (w : Vec n) : density 0 (r • w) = density 0 w * Real.exp (t * sqNorm w) := by
    rw [hd, hd, sqNorm_smul, show r ^ 2 = 1 - 2 * t from Real.sq_sqrt (by linarith),
      mul_assoc, ← Real.exp_add]
    congr 2
    ring
  let F := fun w => density 0 w * f (r⁻¹ • w)
  have hc : (∫ w, F (r • w)) = r⁻¹ ^ n * ∫ w, F w := by
    rw [Measure.integral_comp_smul_of_nonneg volume F r (hR := hr.le)]
    simp [smul_eq_mul, inv_pow]
  rw [integral_normalVec (by fun_prop), integral_normalVec (by fun_prop)]
  refine Eq.trans ?_ hc
  exact integral_congr_ae (ae_of_all _ fun w => by
    simp only [F, hs, inv_smul_smul₀ hr.ne', mul_assoc])

theorem sqNorm_mgf (n : ℕ) {t : ℝ} (ht : 2 * t < 1) :
    mgf sqNorm (normalVec n) t = (Real.sqrt (1 - 2 * t))⁻¹ ^ n := by
  simpa [mgf] using normal_tilt ht (f := fun _ : Vec n => (1 : ℝ)) measurable_const

def projection (a w : Vec n) : ℝ := ∑ r, a r * w r

@[fun_prop] theorem measurable_projection (a : Vec n) : Measurable (projection a) := by
  unfold projection
  fun_prop

theorem projection_law (a : Vec n) :
    (normalVec n).map (projection a) =
      (gaussianReal 0 1).map (Real.sqrt (sqNorm a) * ·) := by
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 a
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := innerSL ℝ v
  have h : projection a = L ∘ (WithLp.toLp 2) := by
    funext w
    simp [projection, L, v, PiLp.inner_apply, mul_comm]
  rw [h, ← Measure.map_map L.continuous.measurable (by fun_prop), normalVec,
    map_pi_eq_stdGaussian, IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian,
    variance_dual_stdGaussian, gaussianReal_map_const_mul, mul_zero, mul_one]
  have hL : ‖L‖ ^ 2 = sqNorm a := by
    rw [show L = innerSL ℝ v from rfl, innerSL_apply_norm, EuclideanSpace.real_norm_sq_eq]
    rfl
  rw [hL]
  congr 1
  ext
  simp [Real.sq_sqrt (sqNorm_nonneg a), Real.coe_toNNReal _ (sqNorm_nonneg a)]

/-- Degradation uses fresh noise, not a rescaling of the same noise sample. -/
theorem normal_mix (n : ℕ) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) :
    MeasurePreserving (fun p : Vec n × Vec n => a • p.1 + b • p.2)
      ((normalVec n).prod (normalVec n)) (normalVec n) := by
  let ν := gaussianReal 0 1
  have h : MeasurePreserving (fun p : ℝ × ℝ => a * p.1 + b * p.2) (ν.prod ν) ν := by
    have hp := measurePreserving_finTwoArrow ν
    refine ⟨by fun_prop, ?_⟩
    rw [← hp.map_eq, Measure.map_map (by fun_prop) hp.measurable]
    have he : (fun p : ℝ × ℝ => a * p.1 + b * p.2) ∘ MeasurableEquiv.finTwoArrow =
        projection ![a, b] := by
      funext w
      simp [projection, Fin.sum_univ_two]
    rw [he]
    simpa [sqNorm, Fin.sum_univ_two, hab, ν, normalVec] using projection_law ![a, b]
  have hv := measurePreserving_pi (fun _ : Fin n => ν.prod ν) (fun _ => ν)
    (f := fun _ p => a * p.1 + b * p.2) (fun _ => h)
  exact hv.comp (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun _ => ν) (fun _ => ν)).symm

private theorem degradation_lower {ρ σ c : ℝ} (hρ : 0 ≤ ρ) (hs : ρ ≤ σ)
    {f : Word n → Observation n → ℝ} (hf : IsLoss f)
    (hc : ∀ a b : ℝ, ∀ v : Vec n, c ≤ risk σ (fun x z => f x (z.1, a • z.2 + b • v))) :
    c ≤ risk ρ f := by
  rcases hs.eq_or_lt with rfl | hs'
  · simpa using hc 1 0 0
  have hp := hρ.trans_lt hs'
  let a := Real.sqrt (ρ / σ)
  let b := Real.sqrt (1 - ρ / σ)
  have hab : a ^ 2 + b ^ 2 = 1 := by
    unfold a b
    rw [Real.sq_sqrt (div_nonneg hρ hp.le),
      Real.sq_sqrt (sub_nonneg.mpr ((div_le_one hp).mpr hs))]
    ring
  have hm := normal_mix n hab
  let μ := (channelLaw n).prod (normalVec n)
  let F (x : Word n) (s : Channel n × Vec n) (v : Vec n) :=
    f x (s.1, a • observe σ s.1 x s.2 + b • v)
  have hi (x : Word n) : Integrable (Function.uncurry (F x)) (μ.prod (normalVec n)) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun _ => hf.2 _ _)
    apply Measurable.aestronglyMeasurable
    unfold Function.uncurry F observe signal
    have hx := hf.1 x
    fun_prop
  have he (x : Word n) : (∫ s, f x (s.1, observe ρ s.1 x s.2) ∂μ) =
      ∫ v, ∫ s, F x s v ∂μ ∂normalVec n := by
    have hi' : Integrable (fun s => ∫ v, F x s v ∂normalVec n) μ := (hi x).integral_prod_left
    rw [← integral_integral_swap (hi x), integral_prod _ hi', integral_prod _ (hf.integrable_sample ρ x)]
    refine integral_congr_ae (ae_of_all _ fun H => ?_)
    have hsig : a • signal σ H x = signal ρ H x := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, signal, a, ← mul_assoc,
        ← Real.sqrt_mul (div_nonneg hρ hp.le), div_mul_div_cancel₀ hp.ne']
    let u := fun w => f x (H, observe ρ H x w)
    have hu : Measurable u := (hf.1 x).comp (by unfold observe; fun_prop)
    have hu' : Integrable (fun p : Vec n × Vec n => u (a • p.1 + b • p.2))
        ((normalVec n).prod (normalVec n)) :=
      (integrable_const (1 : ℝ)).mono' (hu.comp hm.measurable).aestronglyMeasurable
        (ae_of_all _ fun _ => hf.2 _ _)
    change (∫ w, u w ∂normalVec n) = _
    conv_lhs => rw [← hm.map_eq, integral_map hm.measurable.aemeasurable hu.aestronglyMeasurable,
      integral_prod _ hu']
    simp only [u, F, observe, smul_add, hsig, add_assoc]
  have hv (v : Vec n) : c ≤ (Fintype.card (Word n) : ℝ)⁻¹ * ∑ x, ∫ s, F x s v ∂μ := by
    have hl : IsLoss (fun x z => f x (z.1, a • z.2 + b • v)) :=
      ⟨fun x => (hf.1 x).comp (by fun_prop), fun _ _ => hf.2 _ _⟩
    exact (hc a b v).trans_eq (risk_eq_word_average σ hl)
  have hj (x : Word n) : Integrable (fun v => ∫ s, F x s v ∂μ) (normalVec n) :=
    (hi x).integral_prod_right
  rw [risk_eq_word_average ρ hf]
  change c ≤ (Fintype.card (Word n) : ℝ)⁻¹ * ∑ x, ∫ s, f x (s.1, observe ρ s.1 x s.2) ∂μ
  simp_rw [he]
  rw [← integral_finsetSum _ (fun x _ => hj x), ← integral_const_mul]
  exact le_trans (by simp : c ≤ ∫ _ : Vec n, c ∂normalVec n)
    (integral_mono (integrable_const c)
      ((integrable_finsetSum _ (fun x _ => hj x)).const_mul _) hv)

theorem B_bit_antitoneOn (n : ℕ) : AntitoneOn (B_bit n) (Set.Ici 0) := by
  intro ρ hρ σ _ hs
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    degradation_lower hρ hs (isLoss_bit (measurable_bitMAP n ρ) i) ?_) (by positivity)
  intro a b v
  exact bitMAP_optimal σ (D := fun z => bitMAP n ρ (z.1, a • z.2 + b • v))
    ((measurable_bitMAP _ _).comp (by fun_prop)) i

theorem posteriorMSE_antitoneOn (n : ℕ) :
    AntitoneOn (fun ρ => MSE ρ (posteriorMean (n := n) ρ)) (Set.Ici 0) := by
  intro ρ hρ σ _ hs
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
  rw [risk_sq, risk_sq]
  have hf : IsLoss (fun x z => (posteriorMean ρ z i - signVal (x i)) ^ 2 / 4) :=
    isLoss_sq (fun _ => (measurable_pi_apply i).comp (measurable_posteriorMean n ρ))
      (fun _ => measurable_const) (fun _ z => abs_posteriorMean_le_one ρ z i)
      (fun x _ => by cases x i <;> simp [signVal])
  refine mul_le_mul_of_nonneg_left (degradation_lower hρ hs hf ?_) (by norm_num)
  intro a b v
  let S (z : Observation n) := posteriorMean ρ (z.1, a • z.2 + b • v)
  have hm : Measurable S := (measurable_posteriorMean _ _).comp (by fun_prop)
  change _ ≤ risk σ (fun x z => (S z i - signVal (x i)) ^ 2 / 4)
  rw [MSE_coordinate_projection σ hm (fun _ _ => abs_posteriorMean_le_one _ _ _) i]
  refine le_add_of_nonneg_right (mul_nonneg (by positivity) ?_)
  exact integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity

theorem P_ML_antitoneOn (n : ℕ) : AntitoneOn (P_ML n) (Set.Ici 0) := by
  intro ρ hρ σ _ hs
  refine degradation_lower hρ hs (isLoss_block (measurable_jointML n ρ)) ?_
  intro a b v
  exact P_ML_le σ (D := fun z => jointML n ρ (z.1, a • z.2 + b • v))
    ((measurable_jointML _ _).comp (by fun_prop))

def Q (t : ℝ) : ℝ := (gaussianReal 0 1).real (Set.Ioi t)

theorem Q_antitone : Antitone Q :=
  fun _ _ h => measureReal_mono (Set.Ioi_subset_Ioi h)

@[fun_prop] theorem measurable_Q : Measurable Q := Q_antitone.measurable

theorem Q_pos (t : ℝ) : 0 < Q t := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro h
  have hv := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero h
  exact (isOpen_Ioi.measure_pos (volume : Measure ℝ) (Set.nonempty_Ioi (a := t))).ne' hv

theorem Q_le_one (t : ℝ) : Q t ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

theorem Q_zero : Q 0 = 1 / 2 := by
  let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hn : MeasurePreserving (fun x => -x) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨by fun_prop, by simp [gaussianReal_map_neg]⟩
  have h : Q 0 = 1 - Q 0 := by
    unfold Q
    calc
      _ = (gaussianReal 0 1).real (Set.Iio 0) := by
        rw [← hn.measureReal_preimage measurableSet_Ioi.nullMeasurableSet]
        congr 1
        ext x
        simp
      _ = (gaussianReal 0 1).real (Set.Iic 0) := measureReal_congr Iio_ae_eq_Iic
      _ = _ := by rw [← Set.compl_Ioi, probReal_compl_eq_one_sub measurableSet_Ioi]
  linarith

theorem Q_sub_eq_integral {u v : ℝ} (h : u ≤ v) :
    Q u - Q v = ∫ x in Set.Ioc u v, gaussianPDFReal 0 1 x := by
  rw [Q, Q, ← measureReal_sdiff (Set.Ioi_subset_Ioi h) measurableSet_Ioi,
    Set.Ioi_sdiff_Ioi, measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc
      (fun x _ => gaussianPDFReal_nonneg _ _ x))]

theorem normal_pdf_antitone : AntitoneOn (gaussianPDFReal 0 1) (Set.Ici 0) := by
  intro u hu v _ hv
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have := pow_le_pow_left₀ (Set.mem_Ici.mp hu) hv 2
  linarith

theorem Q_tangent {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Q u - gaussianPDFReal 0 1 u * (v - u) ≤ Q v := by
  rcases le_total u v with h | h
  · have ht := setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
      (integrableOn_const (C := gaussianPDFReal 0 1 u) measure_Ioc_lt_top.ne)
      (measurableSet_Ioc (a := u) (b := v))
      (fun _ hx => normal_pdf_antitone hu (hu.trans hx.1.le) hx.1.le)
    rw [← Q_sub_eq_integral h, setIntegral_const, Real.volume_real_Ioc_of_le h, smul_eq_mul] at ht
    linarith
  · have ht := setIntegral_ge_of_const_le_real (measurableSet_Ioc (a := v) (b := u))
      measure_Ioc_lt_top.ne (fun _ hx => normal_pdf_antitone (hv.trans hx.1.le) hu hx.2)
      (integrable_gaussianPDFReal 0 1).integrableOn
    rw [← Q_sub_eq_integral h, Real.volume_real_Ioc_of_le h] at ht
    linarith

theorem projection_gt (a : Vec n) (ha : 0 < sqNorm a) (t : ℝ) :
    (normalVec n).real {w | Real.sqrt (sqNorm a) * t < projection a w} = Q t := by
  change (normalVec n).real (projection a ⁻¹' Set.Ioi _) = _
  rw [Q, measureReal_def, ← Measure.map_apply (measurable_projection _) measurableSet_Ioi,
    projection_law, Measure.map_apply (by fun_prop) measurableSet_Ioi, measureReal_def]
  congr 2
  ext u
  exact mul_lt_mul_iff_right₀ (Real.sqrt_pos.mpr ha)

theorem projection_tail (a : Vec n) (ha : 0 < sqNorm a) :
    (normalVec n).real {w | sqNorm a < projection a w} = Q (Real.sqrt (sqNorm a)) := by
  simpa only [Real.mul_self_sqrt ha.le] using projection_gt a ha (Real.sqrt (sqNorm a))

theorem projection_tail_le (a : Vec n) (ha : 0 < sqNorm a) :
    (normalVec n).real {w | sqNorm a ≤ projection a w} = Q (Real.sqrt (sqNorm a)) := by
  let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  change (normalVec n).real (projection a ⁻¹' Set.Ici (sqNorm a)) = _
  rw [Q, measureReal_congr Ioi_ae_eq_Ici, measureReal_def,
    ← Measure.map_apply (measurable_projection _) measurableSet_Ici, projection_law,
    Measure.map_apply (by fun_prop) measurableSet_Ici, measureReal_def]
  congr 2
  ext t
  change sqNorm a ≤ Real.sqrt (sqNorm a) * t ↔ Real.sqrt (sqNorm a) ≤ t
  conv_rhs => rw [← mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr ha), Real.mul_self_sqrt ha.le]

/-- The chi-square law is the sum of `n` independent squared standard normals. -/
def chiSqLaw (n : ℕ) : Measure ℝ := (normalVec n).map sqNorm

instance (n : ℕ) : IsProbabilityMeasure (chiSqLaw n) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_sqNorm n).aemeasurable).mpr inferInstance

def g (n : ℕ) (ρ : ℝ) : ℝ :=
  ∫ t, Q (Real.sqrt (ρ * t / n)) ∂chiSqLaw n

theorem g_eq_integral (n : ℕ) (ρ : ℝ) :
    g n ρ = ∫ a, Q (Real.sqrt (ρ * sqNorm a / n)) ∂normalVec n := by
  unfold g chiSqLaw
  rw [integral_map (measurable_sqNorm n).aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop))]

theorem integrable_Q_comp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) :
    Integrable (fun x => Q (f x)) μ := by
  refine (integrable_const (1 : ℝ)).mono' (measurable_Q.comp hf).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (Q_pos _).le]
  exact Q_le_one _

theorem g_pos (n : ℕ) (ρ : ℝ) : 0 < g n ρ := by
  have hi : Integrable (fun t => Q (Real.sqrt (ρ * t / n))) (chiSqLaw n) :=
    integrable_Q_comp (by fun_prop)
  rw [g, integral_pos_iff_support_of_nonneg (fun _ => (Q_pos _).le) hi]
  simp [Function.support, (Q_pos _).ne']

/-- The mean-normalized chi square has mean one. Use supporting lines to
both the square root and the normal tail, without replacing the genie law. -/
theorem Q_sqrt_le_g (hn : 0 < n) {ρ : ℝ} (hρ : 0 ≤ ρ) : Q (Real.sqrt ρ) ≤ g n ρ := by
  let c := gaussianPDFReal 0 1 (Real.sqrt ρ) * Real.sqrt ρ / 2
  have hi : Integrable (fun a => sqNorm a / n - 1) (normalVec n) :=
    ((integrable_sqNorm n).div_const (n : ℝ)).sub (integrable_const (1 : ℝ))
  rw [g_eq_integral]
  calc
    _ = ∫ a, Q (Real.sqrt ρ) - c * (sqNorm a / n - 1) ∂normalVec n := by
      rw [integral_sub (integrable_const _) (hi.const_mul c), integral_const_mul,
        integral_sub ((integrable_sqNorm n).div_const _) (integrable_const _),
        integral_div, integral_sqNorm]
      simp [hn.ne']
    _ ≤ _ := by
      refine integral_mono ((integrable_const _).sub (hi.const_mul c))
        (integrable_Q_comp (by fun_prop)) fun a => ?_
      refine le_trans ?_ (Q_tangent (Real.sqrt_nonneg ρ) (Real.sqrt_nonneg _))
      have ht : 0 ≤ sqNorm a / n := div_nonneg (sqNorm_nonneg _) (Nat.cast_nonneg _)
      have he : Real.sqrt (sqNorm a / n) ≤ (1 + sqNorm a / n) / 2 := by
        nlinarith [Real.sq_sqrt ht, sq_nonneg (Real.sqrt (sqNorm a / n) - 1)]
      have hh := mul_le_mul_of_nonneg_left he (mul_nonneg
        (gaussianPDFReal_nonneg 0 1 (Real.sqrt ρ)) (Real.sqrt_nonneg ρ))
      change Q (Real.sqrt ρ) - c * (sqNorm a / n - 1) ≤ _
      rw [mul_div_assoc ρ, Real.sqrt_mul hρ]
      unfold c
      linarith

def column (i : Fin n) (H : Channel n) : Vec n := fun r => H r i

theorem column_law (i : Fin n) : MeasurePreserving (column i) (channelLaw n) (normalVec n) :=
  measurePreserving_pi (fun _ : Fin n => normalVec n) (fun _ => gaussianReal 0 1)
    (f := fun _ => Function.eval i) fun _ =>
      measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i

/-- Independence of the *whole* columns, proved by flattening in both orders. -/
theorem columns_law (n : ℕ) :
    MeasurePreserving (fun H i => column i H) (channelLaw n) (channelLaw n) := by
  let R := fun (H : Channel n) (p : Fin n × Fin n) => H p.1 p.2
  let C := fun (H : Channel n) (p : Fin n × Fin n) => H p.2 p.1
  let U := fun (f : Fin n × Fin n → ℝ) (i j : Fin n) => f (i, j)
  let μ := Measure.pi fun _ : Fin n × Fin n => gaussianReal 0 1
  have hR : Measurable R := by unfold R; fun_prop
  have hC : Measurable C := by unfold C; fun_prop
  have hU : Measurable U := by unfold U; fun_prop
  have hr : μ = (channelLaw n).map R := by
    refine Measure.pi_eq fun s hs => ?_
    have he : R ⁻¹' Set.univ.pi s = Set.univ.pi fun i => Set.univ.pi fun j => s (i, j) := by
      ext H
      simp [R, Set.mem_pi]
    rw [Measure.map_apply hR (.univ_pi hs), he, Fintype.prod_prod_type]
    simp only [channelLaw, normalVec, Measure.pi_pi]
  have hc : μ = (channelLaw n).map C := by
    refine Measure.pi_eq fun s hs => ?_
    have he : C ⁻¹' Set.univ.pi s = Set.univ.pi fun j => Set.univ.pi fun i => s (i, j) := by
      ext H
      simp [C, Set.mem_pi]
      exact forall_comm
    rw [Measure.map_apply hC (.univ_pi hs), he, Fintype.prod_prod_type_right]
    simp only [channelLaw, normalVec, Measure.pi_pi]
  have h := congrArg (Measure.map U) (hc.symm.trans hr)
  rw [Measure.map_map hU hC, Measure.map_map hU hR, show U ∘ R = id by rfl, Measure.map_id] at h
  exact ⟨hU.comp hC, h⟩

theorem column_tests (s : Word n) (T : Finset (Fin n)) {E : Set (Vec n)} (hE : MeasurableSet E) :
    (channelLaw n).real {H | ∀ i ∈ T, column i (flipColumns s H) ∈ E} =
      ((normalVec n).real E) ^ T.card := by
  have hm := (columns_law n).comp (flipColumns_preserving s)
  have ht : MeasurableSet ((T : Set (Fin n)).pi fun _ => E) :=
    MeasurableSet.pi (Set.to_countable _) fun _ _ => hE
  refine (hm.measureReal_preimage ht.nullMeasurableSet).trans ?_
  rw [measureReal_def, channelLaw, Measure.pi_pi_finset, Finset.prod_const, ENNReal.toReal_pow]
  rfl

def toggle (i : Fin n) (x : Word n) : Word n := Function.update x i (!(x i))

@[simp] theorem toggle_same (i : Fin n) (x : Word n) : toggle i x i = !(x i) := by
  simp [toggle]

theorem toggle_ne (i : Fin n) (x : Word n) : toggle i x ≠ x := by
  intro h
  have he := congrFun h i
  rw [toggle_same] at he
  cases hx : x i <;> simp [hx] at he

theorem toggle_other (i : Fin n) (x : Word n) {j : Fin n} (hj : j ≠ i) :
    toggle i x j = x j := by simp [toggle, hj]

@[simp] theorem toggle_toggle (i : Fin n) (x : Word n) : toggle i (toggle i x) = x := by
  simp [toggle, Function.update_idem]

def toggleEquiv (i : Fin n) : Equiv.Perm (Word n) :=
  ⟨toggle i, toggle i, toggle_toggle i, toggle_toggle i⟩

theorem sum_toggle (i : Fin n) (f : Word n → ℝ) : ∑ x, f (toggle i x) = ∑ x, f x :=
  Equiv.sum_comp (toggleEquiv i) f

/-- Compare the two completions. The queried bit of `x` is overwritten in both. -/
def genie (ρ : ℝ) (i : Fin n) (x : Word n) (z : Observation n) : Bool :=
  hard (cost ρ z (Function.update x i false) - cost ρ z (Function.update x i true))

theorem measurable_genie (ρ : ℝ) (i : Fin n) (x : Word n) : Measurable (genie ρ i x) := by
  unfold genie
  fun_prop

@[simp] theorem genie_toggle (ρ : ℝ) (i : Fin n) (x : Word n) (z : Observation n) :
    genie ρ i (toggle i x) z = genie ρ i x z := by
  simp [genie, toggle, Function.update_idem]

theorem genie_formula (ρ : ℝ) (i : Fin n) (x : Word n) (z : Observation n) :
    genie ρ i x z = if x i then hard (cost ρ z (toggle i x) - cost ρ z x)
      else hard (cost ρ z x - cost ρ z (toggle i x)) := by
  have hu := Function.update_eq_self i x
  cases hx : x i <;> rw [hx] at hu <;> simp [genie, toggle, hx, hu]

def genieLoss (ρ : ℝ) (i : Fin n) (x : Word n) (z : Observation n) :=
  miss (genie ρ i x z) (x i)

theorem isLoss_genie (ρ : ℝ) (i : Fin n) : IsLoss (genieLoss ρ i) :=
  ⟨fun x => (measurable_of_finite (fun a => miss a (x i))).comp (measurable_genie ρ i x),
    fun _ _ => norm_miss_le _ _⟩

theorem genie_pair_min (ρ : ℝ) (i : Fin n) (x : Word n) (z : Observation n) :
    likelihood ρ z x * genieLoss ρ i x z +
      likelihood ρ z (toggle i x) * genieLoss ρ i (toggle i x) z =
    min (likelihood ρ z x) (likelihood ρ z (toggle i x)) := by
  simp only [genieLoss, genie_toggle, toggle_same]
  rw [genie_formula]
  simp only [hard, sub_nonneg, ← likelihood_le_iff]
  cases x i
  · by_cases h : likelihood ρ z x ≤ likelihood ρ z (toggle i x)
    · simp [h, miss]
    · simp [h, miss, min_eq_right (le_of_not_ge h)]
  · by_cases h : likelihood ρ z (toggle i x) ≤ likelihood ρ z x
    · simp [h, miss]
    · simp [h, miss, min_eq_left (le_of_not_ge h)]

/-- Even a measurable rule depending on all the *other* transmitted signs
cannot beat the genie. Invariance under `toggle i` expresses this information constraint. -/
theorem genie_optimal (ρ : ℝ) (i : Fin n) (T : Word n → Observation n → Bool)
    (hm : ∀ x, Measurable (T x)) (ht : ∀ x z, T (toggle i x) z = T x z) :
    risk ρ (genieLoss ρ i) ≤ risk ρ (fun x z => miss (T x z) (x i)) := by
  refine risk_le_of_weighted ρ (isLoss_genie _ _)
    ⟨fun x => (measurable_of_finite (fun a => miss a (x i))).comp (hm x),
      fun _ _ => norm_miss_le _ _⟩ fun z => ?_
  let u := fun x => likelihood ρ z x * genieLoss ρ i x z
  let v := fun x => likelihood ρ z x * miss (T x z) (x i)
  have h (x : Word n) : u x + u (toggle i x) ≤ v x + v (toggle i x) := by
    unfold u v
    rw [genie_pair_min, ht, toggle_same]
    cases T x z <;> cases x i <;> simp [miss]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun x _ => h x)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_toggle i u, sum_toggle i v] at hs
  change (∑ x, u x) ≤ ∑ x, v x
  linarith

def oneStep (ρ : ℝ) (H : Channel n) (x : Word n) (i : Fin n) : Vec n :=
  fun r => -(Real.sqrt (ρ / n) * H r i * signVal (x i))

theorem signal_toggle (ρ : ℝ) (H : Channel n) (x : Word n) (i r : Fin n) :
    signal ρ H (toggle i x) r = signal ρ H x r + 2 * oneStep ρ H x i r := by
  have hs : ∑ j, (H r j * signVal (toggle i x j) - H r j * signVal (x j)) =
      H r i * (-signVal (x i)) - H r i * signVal (x i) := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · simp
    · exact fun j _ hj => by rw [toggle_other _ _ hj, sub_self]
  rw [Finset.sum_sub_distrib] at hs
  unfold signal oneStep
  linear_combination Real.sqrt (ρ / n) * hs

theorem sqNorm_oneStep {ρ : ℝ} (hρ : 0 ≤ ρ) (H : Channel n) (x : Word n) (i : Fin n) :
    sqNorm (oneStep ρ H x i) = ρ * sqNorm (column i H) / n := by
  simp only [sqNorm, oneStep, column, neg_sq, mul_pow, signVal_sq, mul_one,
    Real.sq_sqrt (div_nonneg hρ (Nat.cast_nonneg n)), ← Finset.mul_sum]
  ring

theorem cost_gap (ρ : ℝ) (H : Channel n) (x y : Word n) (w a : Vec n)
    (ha : ∀ r, signal ρ H y r = signal ρ H x r + 2 * a r) :
    cost ρ (H, observe ρ H x w) y - cost ρ (H, observe ρ H x w) x =
      4 * (sqNorm a - projection a w) := by
  unfold cost sqNorm projection
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [observe, Pi.add_apply, ha]
  ring

theorem genie_noise_integral (ρ : ℝ) (H : Channel n) (x : Word n) (i : Fin n) :
    (∫ w, genieLoss ρ i x (H, observe ρ H x w) ∂normalVec n) =
      if sqNorm (oneStep ρ H x i) = 0 then miss true (x i)
      else Q (Real.sqrt (sqNorm (oneStep ρ H x i))) := by
  let a := oneStep ρ H x i
  have gap (w : Vec n) := cost_gap ρ H x (toggle i x) w a (signal_toggle ρ H x i)
  by_cases h : sqNorm a = 0
  · rw [ite_eq_left h]
    have he (w : Vec n) : cost ρ (H, observe ρ H x w) (toggle i x) =
        cost ρ (H, observe ρ H x w) x := by
      apply sub_eq_zero.mp
      rw [gap, h, (sqNorm_eq_zero_iff a).mp h]
      simp [projection]
    simp [genieLoss, genie_formula, he, hard]
  rw [ite_eq_right h]
  have hp := lt_of_le_of_ne (sqNorm_nonneg a) (Ne.symm h)
  cases hx : x i
  · rw [← projection_tail_le a hp, ← integral_indicator_one
      (measurableSet_le measurable_const (measurable_projection a))]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [genieLoss, genie_formula, hx, Bool.false_eq_true, ↓reduceIte, hard, miss,
      Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
    split_ifs <;> first | rfl | contradiction | linarith [gap w]
  · rw [← projection_tail a hp, ← integral_indicator_one
      (measurableSet_lt measurable_const (measurable_projection a))]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [genieLoss, genie_formula, hx, ↓reduceIte, hard, miss, Set.indicator,
      Set.mem_ofPred_eq, Pi.one_apply, gap]
    split_ifs <;> first | rfl | contradiction | linarith

theorem genie_channelLoss {ρ : ℝ} (hρ : 0 ≤ ρ) (H : Channel n) (i : Fin n) :
    channelLoss ρ (genieLoss ρ i) H =
      (Fintype.card (Word n) : ℝ) * Q (Real.sqrt (ρ * sqNorm (column i H) / n)) := by
  unfold channelLoss
  simp_rw [genie_noise_integral, sqNorm_oneStep hρ]
  by_cases h : ρ * sqNorm (column i H) / n = 0
  · simp only [h, ↓reduceIte, Real.sqrt_zero, Q_zero]
    have hp (x : Word n) : miss true (x i) + miss true (toggle i x i) = 1 := by
      rw [toggle_same]
      cases x i <;> simp [miss]
    have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun x _ => hp x)
    rw [Finset.sum_add_distrib, sum_toggle i (fun x => miss true (x i))] at hs
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hs
    linarith
  · simp [h]

theorem genie_risk_eq_g {ρ : ℝ} (hρ : 0 ≤ ρ) (i : Fin n) :
    risk ρ (genieLoss ρ i) = g n ρ := by
  unfold risk
  simp_rw [fun H => genie_channelLoss hρ H i]
  rw [integral_const_mul, inv_mul_cancel_left₀ (by positivity), g_eq_integral,
    ← (column_law i).map_eq, integral_map (column_law i).measurable.aemeasurable]
  apply Measurable.aestronglyMeasurable
  fun_prop

theorem g_le_bitRisk {ρ : ℝ} (hρ : 0 ≤ ρ) {D : Detector n} (hD : Measurable D) (i : Fin n) :
    g n ρ ≤ risk ρ (bitLoss D i) := by
  rw [← genie_risk_eq_g hρ i]
  exact genie_optimal ρ i (fun _ z => D z i) (fun _ => (measurable_pi_apply i).comp hD)
    (fun _ _ => rfl)

theorem g_le_B (hn : 0 < n) {ρ : ℝ} (hρ : 0 ≤ ρ) {D : Detector n} (hD : Measurable D) :
    g n ρ ≤ B ρ D := by
  calc
    g n ρ = (n : ℝ)⁻¹ * ∑ _ : Fin n, g n ρ := by simp [hn.ne']
    _ ≤ B ρ D := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => g_le_bitRisk hρ hD i) (by positivity)

theorem g_le_B_bit (hn : 0 < n) {ρ : ℝ} (hρ : 0 ≤ ρ) : g n ρ ≤ B_bit n ρ :=
  g_le_B hn hρ (measurable_bitMAP n ρ)

theorem g_le_B_ML (hn : 0 < n) {ρ : ℝ} (hρ : 0 ≤ ρ) : g n ρ ≤ B_ML n ρ :=
  (g_le_B_bit hn hρ).trans (B_bit_le_B_ML n ρ)

theorem g_le_P_ML (hn : 0 < n) {ρ : ℝ} (hρ : 0 ≤ ρ) : g n ρ ≤ P_ML n ρ :=
  (g_le_B_ML hn hρ).trans (B_le_P hn ρ (measurable_jointML n ρ))

theorem B_le_one_sub_g (hn : 0 < n) {ρ : ℝ} (hρ : 0 ≤ ρ) {D : Detector n}
    (hD : Measurable D) : B ρ D ≤ 1 - g n ρ := by
  linarith [B_add_complement hn ρ hD, g_le_B hn hρ (measurable_complement hD)]

theorem abs_B_sub_half_le (hn : 0 < n) {ρ : ℝ} (hρ : 0 ≤ ρ) {D : Detector n}
    (hD : Measurable D) :
    |B ρ D - 1 / 2| ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt ρ := by
  have h := (Q_tangent le_rfl (Real.sqrt_nonneg ρ)).trans (Q_sqrt_le_g hn hρ)
  simp only [Q_zero, gaussianPDFReal, NNReal.coe_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, neg_zero, zero_div, Real.exp_zero, mul_one] at h
  exact abs_le.mpr ⟨by linarith [g_le_B hn hρ hD], by linarith [B_le_one_sub_g hn hρ hD]⟩

open Filter
open scoped Topology

theorem tendsto_B_low_snr {ρ : ℕ → ℝ} (hρ : ∀ᶠ n in atTop, 0 ≤ ρ n)
    (hlim : Tendsto ρ atTop (𝓝 0)) {D : ∀ n, Detector n}
    (hD : ∀ᶠ n in atTop, Measurable (D n)) :
    Tendsto (fun n => B (ρ n) (D n)) atTop (𝓝 (1 / 2)) := by
  have ht : Tendsto (fun n => (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (ρ n)) atTop (𝓝 0) := by
    simpa using (hlim.sqrt.const_mul (Real.sqrt (2 * Real.pi))⁻¹)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [eventually_gt_atTop 0, hρ, hD, ht.eventually (gt_mem_nhds hε)] with n hn hp hd he
  rw [Real.dist_eq]
  exact (abs_B_sub_half_le hn hp hd).trans_lt he

theorem tendsto_B_ratio_low_snr {ρ : ℕ → ℝ} (hρ : ∀ᶠ n in atTop, 0 ≤ ρ n)
    (hlim : Tendsto ρ atTop (𝓝 0)) {D : ∀ n, Detector n}
    (hD : ∀ᶠ n in atTop, Measurable (D n)) :
    Tendsto (fun n => B (ρ n) (D n) / B_bit n (ρ n)) atTop (𝓝 1) := by
  simpa [B_bit, Pi.div_def] using (tendsto_B_low_snr hρ hlim hD).div
    (tendsto_B_low_snr hρ hlim (D := fun n => bitMAP n (ρ n))
      (Eventually.of_forall fun _ => measurable_bitMAP _ _)) (by norm_num)

/-! The joint minimizer is unique almost surely for positive SNR.
No full-rank hypothesis on an observed channel is imposed. -/

theorem projection_ne_ae {a : Vec n} (ha : a ≠ 0) (t : ℝ) :
    ∀ᵐ w ∂normalVec n, projection a w ≠ t := by
  have hp : 0 < sqNorm a := lt_of_le_of_ne (sqNorm_nonneg a) (Ne.symm (mt (sqNorm_eq_zero_iff a).mp ha))
  have h : ∀ᵐ y ∂(normalVec n).map (projection a), y ≠ t := by
    rw [projection_law, gaussianReal_map_const_mul, mul_one]
    have aux (μ : ℝ) (v : ℝ≥0) (hv : v ≠ 0) : ∀ᵐ y ∂gaussianReal μ v, y ≠ t := by
      let _ : NullSingletonClass (gaussianReal μ v) := nullSingletonClass_gaussianReal hv
      exact compl_mem_ae_iff.mpr (measure_singleton t)
    exact aux _ _ fun h0 =>
      (pow_ne_zero 2 (Real.sqrt_pos.mpr hp).ne') (congrArg (fun v : ℝ≥0 => (v : ℝ)) h0)
  exact ae_of_ae_map (p := fun y => y ≠ t) (measurable_projection a).aemeasurable h

theorem signal_injective_ae {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᵐ H ∂channelLaw n, Function.Injective (signal ρ H) := by
  suffices ∀ᵐ H ∂channelLaw n, ∀ x y, signal ρ H x = signal ρ H y → x = y from
    this.mono fun _ h _ _ => h _ _
  refine ae_all_iff.mpr fun x => ae_all_iff.mpr fun y => ?_
  by_cases h : x = y
  · exact ae_of_all _ fun _ _ => h
  obtain ⟨j, hj⟩ := Function.ne_iff.mp h
  let a : Vec n := fun l => signVal (x l) - signVal (y l)
  have ha : a ≠ 0 := by
    intro he
    have he' := congrFun he j
    apply hj
    cases hx : x j <;> cases hy : y j <;> first | rfl | norm_num [a, hx, hy, signVal] at he'
  have hm : MeasurePreserving (Function.eval j) (channelLaw n) (normalVec n) :=
    measurePreserving_eval (fun _ : Fin n => normalVec n) j
  have hne : ∀ᵐ H ∂channelLaw n, projection a (H j) ≠ 0 :=
    ae_of_ae_map (p := fun w => projection a w ≠ 0) hm.measurable.aemeasurable
      (by rw [hm.map_eq]; exact projection_ne_ae ha 0)
  filter_upwards [hne] with H hH
  intro he
  have hn : 0 < n := j.pos
  have hrow := mul_left_cancel₀ (show Real.sqrt (ρ / n) ≠ 0 by positivity)
    (congrFun he j : Real.sqrt (ρ / n) * (∑ l, H j l * signVal (x l)) =
      Real.sqrt (ρ / n) * (∑ l, H j l * signVal (y l)))
  exfalso
  apply hH
  simp only [projection, a, sub_mul, Finset.sum_sub_distrib]
  simpa only [mul_comm] using sub_eq_zero.mpr hrow

theorem cost_injective_ae {ρ : ℝ} (hρ : 0 < ρ) (truth : Word n) :
    ∀ᵐ H ∂channelLaw n, ∀ᵐ w ∂normalVec n,
      Function.Injective (cost ρ (H, observe ρ H truth w)) := by
  filter_upwards [signal_injective_ae (n := n) hρ] with H hH
  suffices ∀ᵐ w ∂normalVec n, ∀ x y, cost ρ (H, observe ρ H truth w) x =
      cost ρ (H, observe ρ H truth w) y → x = y from this.mono fun _ h _ _ => h _ _
  refine ae_all_iff.mpr fun x => ae_all_iff.mpr fun y => ?_
  by_cases h : x = y
  · exact ae_of_all _ fun _ _ => h
  let a : Vec n := fun r => 2 * (signal ρ H y r - signal ρ H x r)
  have ha : a ≠ 0 := by
    intro he
    apply h
    apply hH
    funext r
    have he' := congrFun he r
    simp only [a, Pi.zero_apply] at he'
    linarith
  let b := cost ρ (H, signal ρ H truth) y - cost ρ (H, signal ρ H truth) x
  filter_upwards [projection_ne_ae ha b] with w hw
  intro he
  have hd : projection a w - b =
      cost ρ (H, observe ρ H truth w) x - cost ρ (H, observe ρ H truth w) y := by
    simp only [projection, a, b, cost, observe, Pi.add_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  exact (hw (sub_eq_zero.mp (hd.trans (sub_eq_zero.mpr he)))).elim

theorem jointML_unique_ae {ρ : ℝ} (hρ : 0 < ρ) (truth : Word n) :
    ∀ᵐ H ∂channelLaw n, ∀ᵐ w ∂normalVec n, ∀ x, IsML ρ (H, observe ρ H truth w) x →
      x = jointML n ρ (H, observe ρ H truth w) := by
  filter_upwards [cost_injective_ae hρ truth] with H hH
  filter_upwards [hH] with w hw
  exact fun x hx => hw (le_antisymm (hx _) (jointML_spec _ _ _))

theorem jointML_flip_ae {ρ : ℝ} (hρ : 0 < ρ) (truth s : Word n) :
    ∀ᵐ H ∂channelLaw n, ∀ᵐ w ∂normalVec n,
      jointML n ρ (flipColumns s H, observe ρ H truth w) =
        flipWord s (jointML n ρ (H, observe ρ H truth w)) := by
  filter_upwards [jointML_unique_ae hρ truth] with H hH
  filter_upwards [hH] with w hw
  exact jointML_flip_of_unique ρ (H, observe ρ H truth w) s hw

/-! ### Sharp genie scale, including arbitrarily large SNR -/

section Craig
open Real Set

private theorem radial_tail (a : ℝ) {b : ℝ} (hb : 0 < b) :
    (∫ x in Ioi a, x * exp (-b * x ^ 2)) = exp (-b * a ^ 2) / (2 * b) := by
  have hd (x : ℝ) : HasDerivAt (fun x => -(2 * b)⁻¹ * exp (-b * x ^ 2))
      (x * exp (-b * x ^ 2)) x := by
    convert! ((hasDerivAt_pow 2 x).const_mul (-b)).exp.const_mul (-(2 * b)⁻¹) using 1
    field
  have ht : Tendsto (fun x : ℝ => exp (-b * x ^ 2)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (neg_lt_zero.mpr hb))
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hd x)
    (integrable_mul_exp_neg_mul_sq hb).integrableOn (ht.const_mul _)]
  ring

/-- Craig's integral in cotangent coordinates. Integrate the same nonnegative
kernel in the two orders, including the endpoint `a = 0`. -/
theorem Q_craig {a : ℝ} (ha : 0 ≤ a) :
    Q a = (∫ u in Ioi (0 : ℝ), exp (-((1 + u ^ 2) / 2) * a ^ 2) / (1 + u ^ 2)) / π := by
  let F (x u : ℝ) := x * exp (-(x ^ 2 / 2)) * exp (-(x ^ 2 / 2) * u ^ 2)
  have hrow (x : ℝ) (hx : 0 < x) :
      (∫ u in Ioi (0 : ℝ), F x u) = π * gaussianPDFReal 0 1 x := by
    unfold F
    rw [integral_const_mul, integral_gaussian_Ioi,
      show π / (x ^ 2 / 2) = (2 * π) / x ^ 2 by ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq hx.le]
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, neg_div]
    field_simp
    rw [Real.sq_sqrt (by positivity)]
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi a)).prod (volume.restrict (Ioi 0))) := by
    refine (integrable_prod_iff (by unfold Function.uncurry F; fun_prop)).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx' := ha.trans_lt (mem_Ioi.mp hx)
      exact ((integrable_exp_neg_mul_sq (by positivity : 0 < x ^ 2 / 2)).const_mul
        (x * exp (-(x ^ 2 / 2)))).integrableOn
    · refine ((integrable_gaussianPDFReal 0 1).const_mul π).integrableOn.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx' := ha.trans_lt (mem_Ioi.mp hx)
      rw [← hrow x hx']
      exact integral_congr_ae (ae_of_all _ fun u =>
        (Real.norm_of_nonneg (by unfold F; positivity)).symm)
  rw [Q, measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi
      (fun x _ => gaussianPDFReal_nonneg _ _ x)), eq_div_iff pi_pos.ne', mul_comm,
    ← integral_const_mul]
  calc
    _ = ∫ x in Ioi a, ∫ u in Ioi (0 : ℝ), F x u :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx => (hrow x (ha.trans_lt hx)).symm
    _ = ∫ u in Ioi (0 : ℝ), ∫ x in Ioi a, F x u := integral_integral_swap hi
    _ = _ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      have he (x : ℝ) : F x u = x * exp (-((1 + u ^ 2) / 2) * x ^ 2) := by
        unfold F
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      simp_rw [he]
      rw [radial_tail a (by positivity), mul_div_cancel₀ _ two_ne_zero]

/-- The Gaussian mixture is integrated exactly before taking any limit. -/
theorem g_craig (n : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    g n ρ = (∫ u in Ioi (0 : ℝ),
      (√(1 + ρ / n * (1 + u ^ 2)))⁻¹ ^ n / (1 + u ^ 2)) / π := by
  let t (u : ℝ) := -((1 + u ^ 2) / 2) * (ρ / n)
  let F (w : Vec n) (u : ℝ) := exp (t u * sqNorm w) / (1 + u ^ 2)
  have ht (u : ℝ) : t u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by simp; positivity) (by positivity)
  have hi : Integrable (Function.uncurry F)
      ((normalVec n).prod (volume.restrict (Ioi 0))) := by
    refine ((integrable_const (μ := normalVec n) (1 : ℝ)).mul_prod
      integrable_inv_one_add_sq.integrableOn).mono'
      (by apply Measurable.aestronglyMeasurable; unfold Function.uncurry F t; fun_prop)
      (ae_of_all _ fun p => ?_)
    change ‖exp (t p.2 * sqNorm p.1) / (1 + p.2 ^ 2)‖ ≤ 1 * (1 + p.2 ^ 2)⁻¹
    rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (ht _) (sqNorm_nonneg _))) (by positivity)
  have he (w : Vec n) : Q (√(ρ * sqNorm w / n)) = (∫ u in Ioi (0 : ℝ), F w u) / π := by
    rw [Q_craig (sqrt_nonneg _)]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    have hw := sqNorm_nonneg w
    rw [Real.sq_sqrt (by positivity)]
    unfold F t
    ring_nf
  rw [g_eq_integral]
  simp_rw [he]
  rw [integral_div, integral_integral_swap hi]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  unfold F
  rw [integral_div, ← mgf, sqNorm_mgf n (by linarith [ht u] : 2 * t u < 1),
    show 1 - 2 * t u = 1 + ρ / n * (1 + u ^ 2) by unfold t; ring]

private theorem rescale_craig (k : ℝ → ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ u in Ioi (0 : ℝ), k (u ^ 2) / (1 + u ^ 2)) / π =
      (∫ z in Ioi (0 : ℝ), k (s⁻¹ * z ^ 2) / (1 + s⁻¹ * z ^ 2)) / (π * √s) := by
  have he := integral_comp_mul_left_Ioi (fun u : ℝ => k (u ^ 2) / (1 + u ^ 2)) 0
    (inv_pos.mpr (sqrt_pos.mpr hs))
  simp only [mul_pow, inv_pow, Real.sq_sqrt hs.le, inv_inv, smul_eq_mul, mul_zero] at he
  rw [he]
  field_simp

theorem g_craig_rescaled (hn : 0 < n) {ρ : ℝ} (hρ : 0 < ρ) :
    g n ρ = (√(1 + ρ / n))⁻¹ ^ n / (π * √(ρ / (1 + ρ / n))) *
      ∫ z in Ioi (0 : ℝ), (√(1 + z ^ 2 / n))⁻¹ ^ n / (1 + (ρ⁻¹ + (n : ℝ)⁻¹) * z ^ 2) := by
  rw [g_craig n hρ.le, rescale_craig (fun x => (√(1 + ρ / n * (1 + x)))⁻¹ ^ n)
    (by positivity : 0 < ρ / (1 + ρ / n))]
  have h : (ρ / (1 + ρ / n))⁻¹ = ρ⁻¹ + (n : ℝ)⁻¹ := by field_simp
  rw [h, div_mul_eq_mul_div, ← integral_const_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
  have he : 1 + ρ / n * (1 + (ρ⁻¹ + (n : ℝ)⁻¹) * z ^ 2) =
      (1 + ρ / n) * (1 + z ^ 2 / n) := by field_simp; ring
  rw [he, Real.sqrt_mul (by positivity), mul_inv, mul_pow, mul_div_assoc]

theorem Q_craig_rescaled {ρ : ℝ} (hρ : 0 < ρ) :
    Q (√ρ) = exp (-ρ / 2) / (π * √ρ) *
      ∫ z in Ioi (0 : ℝ), exp (-(1 / 2) * z ^ 2) / (1 + ρ⁻¹ * z ^ 2) := by
  rw [Q_craig (sqrt_nonneg _), Real.sq_sqrt hρ.le,
    rescale_craig (fun x => exp (-((1 + x) / 2) * ρ)) hρ, div_mul_eq_mul_div,
    ← integral_const_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
  rw [← mul_div_assoc, ← Real.exp_add]
  congr 2
  field_simp
  ring

private theorem craig_limit {p : ℕ → ℝ → ℝ} {d : ℕ → ℝ}
    (hm : ∀ n, Measurable (p n)) (hb : ∀ᶠ n in atTop, ∀ z, 1 + z ^ 2 / 2 ≤ p n z)
    (hp : ∀ z, Tendsto (fun n => p n z) atTop (𝓝 (exp (z ^ 2 / 2))))
    (hd : Tendsto d atTop (𝓝 0)) (hd' : ∀ᶠ n in atTop, 0 ≤ d n) :
    Tendsto (fun n => (∫ z in Ioi (0 : ℝ), (p n z)⁻¹ / (1 + d n * z ^ 2)) / (√(2 * π) / 2))
      atTop (𝓝 1) := by
  have h : Tendsto (fun n => ∫ z in Ioi (0 : ℝ), (p n z)⁻¹ / (1 + d n * z ^ 2)) atTop
      (𝓝 (∫ z in Ioi (0 : ℝ), exp (-(1 / 2) * z ^ 2))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z => 2 * (1 + z ^ 2)⁻¹)
    · exact Eventually.of_forall fun n => Measurable.aestronglyMeasurable (by fun_prop)
    · filter_upwards [hb, hd'] with n hn hn'
      refine ae_of_all _ fun z => ?_
      have hz : 0 < p n z := lt_of_lt_of_le (by positivity) (hn z)
      rw [Real.norm_of_nonneg (by positivity)]
      refine (div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))).trans ?_
      rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ hz (by positivity)]
      linarith only [hn z]
    · exact (integrable_inv_one_add_sq.const_mul 2).integrableOn
    · refine ae_of_all _ fun z => ?_
      have hv : Tendsto (fun n => 1 + d n * z ^ 2) atTop (𝓝 1) := by
        simpa using (hd.mul_const (z ^ 2)).const_add 1
      simpa only [Pi.div_def, div_one, ← Real.exp_neg, show -(1 / 2) * z ^ 2 = -(z ^ 2 / 2) by ring] using
        ((hp z).inv₀ (by positivity)).div hv one_ne_zero
  rw [integral_gaussian_Ioi, show π / (1 / 2) = 2 * π by ring] at h
  simpa only [div_self (by positivity : √(2 * π) / 2 ≠ 0)] using h.div_const (√(2 * π) / 2)

private theorem craig_ratio {c s : ℝ} (hc : 0 < c) (hs : 0 < s) (I : ℝ) :
    c / (π * √s) * I / (c / √(2 * π * s)) = I / (√(2 * π) / 2) := by
  rw [Real.sqrt_mul (by positivity)]
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  ring

/-- Equation (5), along every diverging SNR sequence, with no restriction on `ρ / n`. -/
theorem g_asymptotic {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop atTop) :
    Tendsto (fun n => g n (ρ n) /
      ((√(1 + ρ n / n))⁻¹ ^ n / √(2 * π * (ρ n / (1 + ρ n / n))))) atTop (𝓝 1) := by
  let p (n : ℕ) (z : ℝ) := (√(1 + z ^ 2 / n)) ^ n
  have hb : ∀ᶠ n in atTop, ∀ z, 1 + z ^ 2 / 2 ≤ p n z := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    intro z
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    rw [show p n z = (1 + z ^ 2 / n) ^ ((1 / 2 : ℝ) * n) by
      rw [Real.rpow_mul_natCast (by positivity), ← Real.sqrt_eq_rpow]]
    have h := one_add_mul_self_le_rpow_one_add
      (show -1 ≤ z ^ 2 / n by linarith [show 0 ≤ z ^ 2 / n by positivity])
      (show (1 : ℝ) ≤ 1 / 2 * n by linarith)
    exact le_trans (le_of_eq (by field_simp)) h
  have hp (z : ℝ) : Tendsto (fun n => p n z) atTop (𝓝 (exp (z ^ 2 / 2))) := by
    rw [Real.exp_half]
    refine (Real.tendsto_one_add_div_pow_exp (z ^ 2)).sqrt.congr fun n => ?_
    unfold p
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (by positivity),
      ← Real.rpow_mul_natCast (by positivity), mul_comm (1 / 2 : ℝ)]
  have hs : ∀ᶠ n in atTop, 0 < ρ n := hρ.eventually (eventually_gt_atTop _)
  have hd : Tendsto (fun n => (ρ n)⁻¹ + (n : ℝ)⁻¹) atTop (𝓝 0) := by
    have hn : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa using (tendsto_inv_atTop_zero.comp hρ).add hn
  refine (craig_limit (fun n => by unfold p; fun_prop) hb hp hd
    (hs.mono fun _ h => by positivity)).congr' ?_
  filter_upwards [hs, eventually_gt_atTop 0] with n h hn
  rw [g_craig_rescaled hn h, craig_ratio (by positivity) (by positivity)]
  simp only [p, inv_pow]

theorem Q_sqrt_asymptotic {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop atTop) :
    Tendsto (fun n => Q (√(ρ n)) / (exp (-(ρ n) / 2) / √(2 * π * ρ n))) atTop (𝓝 1) := by
  let p (_ : ℕ) (z : ℝ) := exp (z ^ 2 / 2)
  have hs : ∀ᶠ n in atTop, 0 < ρ n := hρ.eventually (eventually_gt_atTop _)
  have hb : ∀ᶠ n in atTop, ∀ z, 1 + z ^ 2 / 2 ≤ p n z :=
    Eventually.of_forall fun n z => by rw [add_comm]; exact Real.add_one_le_exp _
  have hd : Tendsto (fun n => (ρ n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hρ
  refine (craig_limit (fun n => by unfold p; fun_prop) hb (fun _ => tendsto_const_nhds) hd
    (hs.mono fun _ h => by positivity)).congr' ?_
  filter_upwards [hs] with n h
  rw [Q_craig_rescaled h, craig_ratio (by positivity) h]
  simp only [p, ← Real.exp_neg, show ∀ z : ℝ, -(1 / 2) * z ^ 2 = -(z ^ 2 / 2) by intro; ring]

private theorem log_correction {t : ℕ → ℝ} {c : ℝ} (ht : Tendsto t atTop (𝓝 0))
    (hnn : ∀ᶠ n in atTop, 0 ≤ t n) (ht₂ : Tendsto (fun n => n * (t n) ^ 2) atTop (𝓝 c)) :
    Tendsto (fun n => n * ((t n - log (1 + t n)) / 2)) atTop (𝓝 (c / 4)) := by
  have he : Tendsto (fun n => n * (-t n + (t n) ^ 2 / 2 + log (1 + t n))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hb : Tendsto (fun n => n * (t n) ^ 2 * t n / (1 - t n)) atTop (𝓝 0) := by
      simpa [Pi.div_def, Pi.mul_def] using (ht₂.mul ht).div (ht.const_sub 1) (by norm_num)
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hb
    filter_upwards [hnn, ht.eventually (gt_mem_nhds zero_lt_one)] with n hn hn'
    have hx := Real.abs_log_sub_add_sum_range_le (x := -t n)
      (by rw [abs_neg, abs_of_nonneg hn]; exact hn') 2
    norm_num [Finset.sum_range_succ, abs_of_nonneg hn] at hx
    rw [Function.comp_apply, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    exact (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)).trans_eq (by ring)
  have hl := ((ht₂.div_const 2).sub he).div_const 2
  rw [sub_zero, div_div, show (2 : ℝ) * 2 = 4 by norm_num] at hl
  exact hl.congr fun n => by ring

/-- At the `√n` crossover the naive Gaussian tail misses a nonvanishing
factor. Taking `c = 0` gives the subcritical tail equivalence. -/
theorem g_div_Q_sqrt {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop atTop) {c : ℝ}
    (hc : Tendsto (fun n => ρ n / √n) atTop (𝓝 c)) :
    Tendsto (fun n => g n (ρ n) / Q (√(ρ n))) atTop (𝓝 (exp (c ^ 2 / 4))) := by
  let t (n : ℕ) := ρ n / n
  have ht : Tendsto t atTop (𝓝 0) := by
    refine (hc.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).congr
      fun n => ?_
    simp only [Function.comp_apply, div_div, Real.mul_self_sqrt (Nat.cast_nonneg _), t]
  have ht₂ : Tendsto (fun n => n * (t n) ^ 2) atTop (𝓝 (c ^ 2)) := by
    refine (hc.pow 2).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), t]
    field_simp
  have hs := hρ.eventually (eventually_gt_atTop 0)
  have he := log_correction ht (hs.mono fun n h => by unfold t; positivity) ht₂
  have h := ((g_asymptotic hρ).div (Q_sqrt_asymptotic hρ) one_ne_zero).mul
    (he.rexp.mul (ht.const_add 1).sqrt)
  rw [div_one, one_mul, add_zero, Real.sqrt_one, mul_one] at h
  refine h.congr' ?_
  filter_upwards [hs, eventually_gt_atTop 0] with n hr hn
  have hexp : exp (n * ((t n - log (1 + t n)) / 2)) =
      exp (ρ n / 2) / (√(1 + t n)) ^ n := by
    have ht' : 0 < 1 + t n := by unfold t; positivity
    rw [show (n : ℝ) * ((t n - log (1 + t n)) / 2) =
      ρ n / 2 - n * (log (1 + t n) / 2) by unfold t; field_simp,
      Real.exp_sub, Real.exp_nat_mul, Real.exp_half (log _), Real.exp_log ht']
  simp only [Pi.div_apply, hexp, t, neg_div, Real.exp_neg, inv_pow]
  rw [← mul_div_assoc (2 * π) (ρ n) (1 + ρ n / n), Real.sqrt_div (by positivity)]
  have hq := Q_pos (√(ρ n))
  field_simp

end Craig

end MimoAllSNR
