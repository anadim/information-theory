import MimoAllSNR.Basic

/-!
The real square binary Gaussian experiment. Channels are indexed by row, then
column. `true` encodes +1. Risks use the uniform *word* average, hence independent
fair bits, and two independent product Gaussian integrals. The likelihood
comparison below is proved by changing variables in these same integrals.
-/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MimoAllSNR

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Channel (n : ℕ) := Fin n → Vec n
abbrev Observation (n : ℕ) := Channel n × Vec n
abbrev Detector (n : ℕ) := Observation n → Word n

variable {n : ℕ}

def signVal (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem signVal_sq (b : Bool) : signVal b ^ 2 = 1 := by
  cases b <;> norm_num [signVal]

@[simp] theorem signVal_mul_self (b : Bool) : signVal b * signVal b = 1 := by
  rw [← sq, signVal_sq]

@[simp] theorem signVal_not (b : Bool) : signVal (!b) = -signVal b := by
  cases b <;> simp [signVal]

def hard (a : ℝ) : Bool := if 0 ≤ a then true else false

@[fun_prop] theorem measurable_hard : Measurable hard :=
  Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const

theorem hard_mismatch_bound {t a : ℝ} (h : hard t ≠ hard a) : |a| ≤ |t - a| := by
  by_cases ha : 0 ≤ a
  · have ht : t < 0 := by
      by_contra! ht
      exact h (by simp [hard, ht, ha])
    rw [abs_of_nonneg ha]
    linarith [neg_le_abs (t - a)]
  · have ht : 0 ≤ t := by
      by_contra ht
      exact h (by simp [hard, ht, ha])
    rw [abs_of_neg (lt_of_not_ge ha)]
    linarith [le_abs_self (t - a)]

def normalVec (n : ℕ) : Measure (Vec n) :=
  Measure.pi fun _ => gaussianReal 0 1

def channelLaw (n : ℕ) : Measure (Channel n) :=
  Measure.pi fun _ => normalVec n

instance (n : ℕ) : IsProbabilityMeasure (normalVec n) := by
  unfold normalVec
  infer_instance

instance (n : ℕ) : IsProbabilityMeasure (channelLaw n) := by
  unfold channelLaw
  infer_instance

def signal (ρ : ℝ) (H : Channel n) (x : Word n) : Vec n :=
  fun r => Real.sqrt (ρ / n) * ∑ i, H r i * signVal (x i)

def observe (ρ : ℝ) (H : Channel n) (x : Word n) (w : Vec n) : Vec n :=
  signal ρ H x + w

def cost (ρ : ℝ) (z : Observation n) (x : Word n) : ℝ :=
  ∑ r, (z.2 r - signal ρ z.1 x r) ^ 2

def density (m y : Vec n) : ℝ := ∏ r, gaussianPDFReal (m r) 1 (y r)

def likelihood (ρ : ℝ) (z : Observation n) (x : Word n) : ℝ :=
  density (signal ρ z.1 x) z.2

theorem density_pos (m y : Vec n) : 0 < density m y :=
  Finset.prod_pos fun _ _ => gaussianPDFReal_pos _ _ _ one_ne_zero

theorem likelihood_pos (ρ : ℝ) (z : Observation n) (x : Word n) :
    0 < likelihood ρ z x := density_pos _ _

theorem likelihood_eq (ρ : ℝ) (z : Observation n) (x : Word n) :
    likelihood ρ z x = (Real.sqrt (2 * Real.pi))⁻¹ ^ n * Real.exp (-cost ρ z x / 2) := by
  simp [likelihood, density, gaussianPDFReal, Finset.prod_mul_distrib, ← Real.exp_sum,
    ← Finset.sum_div, Finset.sum_neg_distrib, cost]

theorem likelihood_le_iff (ρ : ℝ) (z : Observation n) (x y : Word n) :
    likelihood ρ z x ≤ likelihood ρ z y ↔ cost ρ z y ≤ cost ρ z x := by
  rw [likelihood_eq, likelihood_eq, mul_le_mul_iff_right₀ (by positivity), Real.exp_le_exp]
  constructor <;> intro h <;> linarith

@[fun_prop] theorem measurable_cost (ρ : ℝ) (x : Word n) :
    Measurable fun z : Observation n => cost ρ z x := by
  unfold cost signal
  fun_prop

@[fun_prop] theorem measurable_likelihood (ρ : ℝ) (x : Word n) :
    Measurable fun z : Observation n => likelihood ρ z x := by
  simp_rw [likelihood_eq]
  fun_prop

theorem integrable_density (m : Vec n) : Integrable (density m) :=
  Integrable.fintype_prod (μ := fun _ => volume) (f := fun r => gaussianPDFReal (m r) 1)
    fun _ => integrable_gaussianPDFReal _ _

theorem shifted_normal_density (m : Vec n) :
    (normalVec n).map (fun w => m + w) =
      volume.withDensity (fun y => ENNReal.ofReal (density m y)) := by
  have ht : MeasurePreserving (fun w => m + w) (normalVec n)
      (Measure.pi fun i => gaussianReal (m i) 1) := by
    refine measurePreserving_pi _ _ (f := fun i w => m i + w) fun i => ⟨by fun_prop, ?_⟩
    simp [gaussianReal_map_const_add]
  rw [ht.map_eq]
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (.univ_pi hs), ← ofReal_integral_eq_lintegral_ofReal
    (integrable_density m).restrict (ae_of_all _ fun y => (density_pos m y).le)]
  change ENNReal.ofReal (∫ y, ∏ i, gaussianPDFReal (m i) 1 (y i)
    ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ)).restrict (Set.univ.pi s)) = _
  rw [Measure.restrict_pi_pi, integral_fintype_prod_eq_prod (fun i => gaussianPDFReal (m i) 1),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => integral_nonneg (gaussianPDFReal_nonneg _ _))]
  exact Finset.prod_congr rfl fun _ _ => (gaussianReal_apply_eq_integral _ one_ne_zero _).symm

theorem integral_shifted_normal (m : Vec n) (f : Vec n → ℝ) (hf : Measurable f) :
    (∫ w, f (m + w) ∂normalVec n) = ∫ y, density m y * f y := by
  have hm : Measurable (fun y => ENNReal.ofReal (density m y)) := by
    unfold density
    fun_prop
  rw [← integral_map (μ := normalVec n) (φ := fun w => m + w)
    (by fun_prop) hf.aestronglyMeasurable, shifted_normal_density,
    integral_withDensity_eq_integral_toReal_smul hm (by simp)]
  simp only [ENNReal.toReal_ofReal (density_pos _ _).le, smul_eq_mul]

/-- Unnormalized sum over the uniform prior, conditional on the channel. -/
def channelLoss (ρ : ℝ) (f : Word n → Observation n → ℝ) (H : Channel n) : ℝ :=
  ∑ x, ∫ w, f x (H, observe ρ H x w) ∂normalVec n

def risk (ρ : ℝ) (f : Word n → Observation n → ℝ) : ℝ :=
  (Fintype.card (Word n) : ℝ)⁻¹ * ∫ H, channelLoss ρ f H ∂channelLaw n

def IsLoss (f : Word n → Observation n → ℝ) : Prop :=
  (∀ x, Measurable (f x)) ∧ ∀ x z, ‖f x z‖ ≤ 1

variable {f g : Word n → Observation n → ℝ}

theorem IsLoss.integrable_sample (hf : IsLoss f) (ρ : ℝ) (x : Word n) :
    Integrable (fun z : Channel n × Vec n => f x (z.1, observe ρ z.1 x z.2))
      ((channelLaw n).prod (normalVec n)) := by
  refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun _ => hf.2 _ _)
  apply Measurable.aestronglyMeasurable
  apply (hf.1 x).comp
  unfold observe signal
  fun_prop

theorem IsLoss.integrable_channelLoss (hf : IsLoss f) (ρ : ℝ) :
    Integrable (channelLoss ρ f) (channelLaw n) :=
  integrable_finsetSum _ fun x _ => (hf.integrable_sample ρ x).integral_prod_left

theorem IsLoss.integrable_weighted (hf : IsLoss f) (ρ : ℝ) (H : Channel n) (x : Word n) :
    Integrable fun y => likelihood ρ (H, y) x * f x (H, y) := by
  refine (integrable_density (signal ρ H x)).mono' ?_ ?_
  · have h := hf.1 x
    exact (Measurable.mul ((measurable_likelihood ρ x).comp (measurable_const.prodMk measurable_id))
      (h.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
  · filter_upwards with y
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (likelihood_pos _ _ _)]
    exact mul_le_of_le_one_right (likelihood_pos _ _ _).le (hf.2 _ _)

theorem IsLoss.channelLoss_eq (hf : IsLoss f) (ρ : ℝ) (H : Channel n) :
    channelLoss ρ f H = ∫ y, ∑ x, likelihood ρ (H, y) x * f x (H, y) := by
  rw [integral_finsetSum _ fun x _ => hf.integrable_weighted ρ H x]
  exact Finset.sum_congr rfl fun x _ => integral_shifted_normal (signal ρ H x)
    (fun y => f x (H, y)) ((hf.1 x).comp (measurable_const.prodMk measurable_id))

/-- Decision comparison under the physical law, not a postulated Bayes rule. -/
theorem risk_le_of_weighted (ρ : ℝ) (hf : IsLoss f) (hg : IsLoss g)
    (h : ∀ z, ∑ x, likelihood ρ z x * f x z ≤ ∑ x, likelihood ρ z x * g x z) :
    risk ρ f ≤ risk ρ g := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine integral_mono (hf.integrable_channelLoss ρ) (hg.integrable_channelLoss ρ) fun H => ?_
  rw [hf.channelLoss_eq, hg.channelLoss_eq]
  exact integral_mono (integrable_finsetSum _ fun x _ => hf.integrable_weighted ρ H x)
    (integrable_finsetSum _ fun x _ => hg.integrable_weighted ρ H x) fun y => h (H, y)

theorem risk_add_of_weighted {h : Word n → Observation n → ℝ} (ρ : ℝ)
    (hf : IsLoss f) (hg : IsLoss g) (hh : IsLoss h)
    (he : ∀ z, (∑ x, likelihood ρ z x * f x z) =
      (∑ x, likelihood ρ z x * g x z) + (∑ x, likelihood ρ z x * h x z)) :
    risk ρ f = risk ρ g + risk ρ h := by
  unfold risk
  rw [← mul_add, ← integral_add (hg.integrable_channelLoss ρ) (hh.integrable_channelLoss ρ)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun H => ?_)
  dsimp only
  rw [hf.channelLoss_eq, hg.channelLoss_eq, hh.channelLoss_eq,
    ← integral_add (integrable_finsetSum _ fun x _ => hg.integrable_weighted ρ H x)
      (integrable_finsetSum _ fun x _ => hh.integrable_weighted ρ H x)]
  exact integral_congr_ae (ae_of_all _ fun y => he (H, y))

def miss {α : Type} [DecidableEq α] (a b : α) : ℝ := if a = b then 0 else 1

theorem norm_miss_le {α : Type} [DecidableEq α] (a b : α) : ‖miss a b‖ ≤ 1 := by
  unfold miss
  split <;> simp

def bitLoss (D : Detector n) (i : Fin n) (x : Word n) (z : Observation n) :=
  miss (D z i) (x i)

def blockLoss (D : Detector n) (x : Word n) (z : Observation n) :=
  miss (D z) x

theorem isLoss_bit {D : Detector n} (hD : Measurable D) (i : Fin n) :
    IsLoss (bitLoss D i) :=
  ⟨fun x => (measurable_of_finite (fun a => miss a (x i))).comp
    ((measurable_pi_apply i).comp hD), fun _ _ => norm_miss_le _ _⟩

theorem isLoss_block {D : Detector n} (hD : Measurable D) :
    IsLoss (blockLoss D) :=
  ⟨fun x => (measurable_of_finite (fun a => miss a x)).comp hD, fun _ _ => norm_miss_le _ _⟩

def B (ρ : ℝ) (D : Detector n) := (n : ℝ)⁻¹ * ∑ i, risk ρ (bitLoss D i)
def P (ρ : ℝ) (D : Detector n) := risk ρ (blockLoss D)

def evidence (ρ : ℝ) (z : Observation n) := ∑ x, likelihood ρ z x

theorem evidence_pos (ρ : ℝ) (z : Observation n) : 0 < evidence ρ z :=
  Finset.sum_pos (fun _ _ => likelihood_pos _ _ _) Finset.univ_nonempty

def posterior (ρ : ℝ) (z : Observation n) (x : Word n) :=
  likelihood ρ z x / evidence ρ z

theorem posterior_sum (ρ : ℝ) (z : Observation n) : ∑ x, posterior ρ z x = 1 := by
  simp only [posterior, ← Finset.sum_div]
  exact div_self (evidence_pos _ _).ne'

theorem posterior_pos (ρ : ℝ) (z : Observation n) (x : Word n) : 0 < posterior ρ z x :=
  div_pos (likelihood_pos _ _ _) (evidence_pos _ _)

/-- Conditional expectation identity for every measurable bounded loss.
The right side depends on the truth only through the actual observation. -/
theorem risk_posterior (ρ : ℝ) (hf : IsLoss f) :
    risk ρ f = risk ρ (fun _ z => ∑ x, posterior ρ z x * f x z) := by
  let h := fun z => ∑ x, posterior ρ z x * f x z
  have hh : IsLoss (fun _ : Word n => h) := by
    constructor
    · intro x
      unfold h posterior evidence
      have hm := hf.1
      fun_prop
    · intro x z
      refine (norm_sum_le _ _).trans ?_
      rw [← posterior_sum ρ z]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [norm_mul, Real.norm_of_nonneg (posterior_pos _ _ _).le]
      exact mul_le_of_le_one_right (posterior_pos _ _ _).le (hf.2 _ _)
  have he (z : Observation n) :
      ∑ x, likelihood ρ z x * f x z = ∑ x, likelihood ρ z x * h z := by
    rw [← Finset.sum_mul]
    change _ = evidence ρ z * (∑ x, posterior ρ z x * f x z)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [posterior, ← mul_assoc, mul_div_cancel₀ _ (evidence_pos _ _).ne']
  exact le_antisymm (risk_le_of_weighted _ hf hh fun z => (he z).le)
    (risk_le_of_weighted _ hh hf fun z => (he z).ge)

def posteriorMean (ρ : ℝ) (z : Observation n) (i : Fin n) :=
  ∑ x, posterior ρ z x * signVal (x i)

theorem abs_posteriorMean_le_one (ρ : ℝ) (z : Observation n) (i : Fin n) :
    |posteriorMean ρ z i| ≤ 1 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← posterior_sum ρ z]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [abs_mul, abs_of_pos (posterior_pos _ _ _)]
  cases x i <;> simp [signVal]

@[fun_prop] theorem measurable_posteriorMean (n : ℕ) (ρ : ℝ) :
    Measurable (posteriorMean (n := n) ρ) := by
  unfold posteriorMean posterior evidence
  fun_prop

def bitMAP (n : ℕ) (ρ : ℝ) : Detector n := fun z i => hard (posteriorMean ρ z i)

theorem measurable_bitMAP (n : ℕ) (ρ : ℝ) : Measurable (bitMAP n ρ) := by
  unfold bitMAP
  fun_prop

def IsML (ρ : ℝ) (z : Observation n) (x : Word n) : Prop :=
  ∀ y, cost ρ z x ≤ cost ρ z y

private def winners (ρ : ℝ) (z : Observation n) (x : Word n) : Bool :=
  open Classical in if IsML ρ z x then true else false

def selectWord (b : Word n → Bool) : Word n :=
  if h : ∃ x, b x = true then h.choose else fun _ => true

theorem selectWord_spec {b : Word n → Bool} (h : ∃ x, b x = true) :
    b (selectWord b) = true := by
  rw [selectWord, dite_eq_left h]
  exact h.choose_spec

/-- Tie-breaking uses only the finite mask of minimizers. -/
def jointML (n : ℕ) (ρ : ℝ) : Detector n := fun z => selectWord (winners ρ z)

theorem jointML_spec (ρ : ℝ) (z : Observation n) : IsML ρ z (jointML n ρ z) := by
  obtain ⟨x, _, hx⟩ := Finset.exists_min_image Finset.univ (cost ρ z) Finset.univ_nonempty
  have ex : ∃ y, winners ρ z y = true := by
    have h : IsML ρ z x := fun y => hx y (Finset.mem_univ _)
    exact ⟨x, by simp [winners, h]⟩
  have h : winners ρ z (jointML n ρ z) = true := selectWord_spec ex
  simpa only [winners, ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not] using h

theorem measurable_jointML (n : ℕ) (ρ : ℝ) : Measurable (jointML n ρ) := by
  apply (measurable_of_finite selectWord).comp
  refine measurable_pi_iff.mpr fun x => ?_
  unfold winners
  apply Measurable.ite _ measurable_const measurable_const
  simp only [IsML, Set.ofPred_forall]
  exact MeasurableSet.iInter fun y => measurableSet_le (measurable_cost ρ x) (measurable_cost ρ y)

def B_bit (n : ℕ) (ρ : ℝ) := B ρ (bitMAP n ρ)
def B_ML (n : ℕ) (ρ : ℝ) := B ρ (jointML n ρ)
def P_ML (n : ℕ) (ρ : ℝ) := P ρ (jointML n ρ)

theorem posteriorMean_eq (ρ : ℝ) (z : Observation n) (i : Fin n) :
    posteriorMean ρ z i =
      ((∑ x, likelihood ρ z x * miss false (x i)) -
       (∑ x, likelihood ρ z x * miss true (x i))) / evidence ρ z := by
  unfold posteriorMean posterior
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases x i <;> simp [signVal, miss, neg_div]

theorem bitMAP_optimal (ρ : ℝ) {D : Detector n} (hD : Measurable D) (i : Fin n) :
    risk ρ (bitLoss (bitMAP n ρ) i) ≤ risk ρ (bitLoss D i) := by
  refine risk_le_of_weighted ρ (isLoss_bit (measurable_bitMAP n ρ) i) (isLoss_bit hD i) fun z => ?_
  simp only [bitLoss, bitMAP, hard, posteriorMean_eq, le_div_iff₀ (evidence_pos ρ z), zero_mul,
    sub_nonneg]
  split <;> cases D z i <;> first | exact le_rfl | assumption | exact le_of_not_ge (by assumption)

theorem B_bit_le (ρ : ℝ) {D : Detector n} (hD : Measurable D) :
    B_bit n ρ ≤ B ρ D :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => bitMAP_optimal ρ hD i) (by positivity)

theorem B_bit_le_B_ML (n : ℕ) (ρ : ℝ) : B_bit n ρ ≤ B_ML n ρ :=
  B_bit_le ρ (measurable_jointML n ρ)

theorem weighted_blockLoss (ρ : ℝ) (D : Detector n) (z : Observation n) :
    (∑ x, likelihood ρ z x * blockLoss D x z) = evidence ρ z - likelihood ρ z (D z) := by
  have h : ∀ x, likelihood ρ z x * blockLoss D x z =
      likelihood ρ z x - if D z = x then likelihood ρ z x else 0 := by
    intro x
    by_cases hx : D z = x <;> simp [blockLoss, miss, hx]
  simp [h, Finset.sum_sub_distrib, evidence]

theorem P_ML_le (ρ : ℝ) {D : Detector n} (hD : Measurable D) : P_ML n ρ ≤ P ρ D := by
  refine risk_le_of_weighted ρ (isLoss_block (measurable_jointML n ρ)) (isLoss_block hD) fun z => ?_
  rw [weighted_blockLoss, weighted_blockLoss]
  exact sub_le_sub_left ((likelihood_le_iff _ _ _ _).mpr (jointML_spec ρ z _)) _

theorem B_le_P (hn : 0 < n) (ρ : ℝ) {D : Detector n} (hD : Measurable D) :
    B ρ D ≤ P ρ D := by
  have h (i : Fin n) : risk ρ (bitLoss D i) ≤ P ρ D := by
    refine risk_le_of_weighted ρ (isLoss_bit hD i) (isLoss_block hD) fun z =>
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (likelihood_pos _ _ _).le
    by_cases he : D z = x
    · simp [bitLoss, blockLoss, miss, he]
    · simp [bitLoss, blockLoss, miss, he]
      split <;> norm_num
  calc
    B ρ D ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, P ρ D :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) (by positivity)
    _ = P ρ D := by simp [hn.ne']

def errors (a b : Word n) : Finset (Fin n) := Finset.univ.filter fun i => a i ≠ b i

theorem hamming_eq (a b : Word n) : ((errors a b).card : ℝ) = ∑ i, miss (a i) (b i) := by
  simp [errors, miss, ← Finset.sum_boole, ite_not]

theorem risk_eq_word_average (ρ : ℝ) (hf : IsLoss f) :
    risk ρ f = (Fintype.card (Word n) : ℝ)⁻¹ *
      ∑ x, ∫ z, f x (z.1, observe ρ z.1 x z.2) ∂(channelLaw n).prod (normalVec n) := by
  unfold risk channelLoss
  rw [integral_finsetSum _ fun x _ => (hf.integrable_sample ρ x).integral_prod_left]
  congr 1
  exact Finset.sum_congr rfl fun x _ => (integral_prod _ (hf.integrable_sample ρ x)).symm

theorem B_eq_mean_hamming (ρ : ℝ) {D : Detector n} (hD : Measurable D) :
    B ρ D = (n : ℝ)⁻¹ * ((Fintype.card (Word n) : ℝ)⁻¹ *
      ∑ x, ∫ z, ((errors (D (z.1, observe ρ z.1 x z.2)) x).card : ℝ)
        ∂(channelLaw n).prod (normalVec n)) := by
  unfold B
  simp_rw [fun i => risk_eq_word_average ρ (isLoss_bit hD i), hamming_eq]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 2
  exact Finset.sum_congr rfl fun x _ =>
    (integral_finsetSum _ fun i _ => (isLoss_bit hD i).integrable_sample ρ x).symm

theorem risk_le_of_word_integrals (ρ : ℝ) (hf : IsLoss f) {c : ℝ}
    (h : ∀ x, (∫ s, f x (s.1, observe ρ s.1 x s.2) ∂(channelLaw n).prod (normalVec n)) ≤ c) :
    risk ρ f ≤ c := by
  rw [risk_eq_word_average ρ hf]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => h x)
    (by positivity : 0 ≤ (Fintype.card (Word n) : ℝ)⁻¹)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity)]

theorem P_le_one (ρ : ℝ) {D : Detector n} (hD : Measurable D) : P ρ D ≤ 1 := by
  refine risk_le_of_word_integrals ρ (isLoss_block hD) fun x => ?_
  refine (integral_mono ((isLoss_block hD).integrable_sample ρ x) (integrable_const (1 : ℝ))
    fun _ => (Real.le_norm_self _).trans ((isLoss_block hD).2 _ _)).trans_eq ?_
  simp

def complement (D : Detector n) : Detector n := fun z i => !(D z i)

theorem measurable_complement {D : Detector n} (hD : Measurable D) : Measurable (complement D) :=
  (measurable_of_finite (fun x : Word n => fun i => !(x i))).comp hD

theorem B_add_complement (hn : 0 < n) (ρ : ℝ) {D : Detector n} (hD : Measurable D) :
    B ρ D + B ρ (complement D) = 1 := by
  have h (i : Fin n) : risk ρ (bitLoss D i) + risk ρ (bitLoss (complement D) i) = 1 := by
    have hf := isLoss_bit hD i
    have hg := isLoss_bit (measurable_complement hD) i
    rw [risk_eq_word_average ρ hf, risk_eq_word_average ρ hg, ← mul_add, ← Finset.sum_add_distrib]
    have he (x : Word n) (z : Observation n) :
        bitLoss D i x z + bitLoss (complement D) i x z = 1 := by
      unfold bitLoss complement
      cases D z i <;> cases x i <;> simp [miss]
    simp_rw [← integral_add (hf.integrable_sample ρ _) (hg.integrable_sample ρ _), he]
    simp
  unfold B
  rw [← mul_add, ← Finset.sum_add_distrib]
  simp [h, hn.ne']

/-! The fixed-SNR reduction from a soft estimator to a bit decision. -/

def bitRegret (ρ : ℝ) (D : Detector n) (i : Fin n) (_ : Word n) (z : Observation n) :=
  |posteriorMean ρ z i| * miss (D z i) (bitMAP n ρ z i)

theorem isLoss_bitRegret (ρ : ℝ) {D : Detector n} (hD : Measurable D) (i : Fin n) :
    IsLoss (bitRegret ρ D i) := by
  constructor
  · intro x
    exact (((measurable_pi_apply i).comp (measurable_posteriorMean n ρ)).abs).mul
      ((measurable_of_finite (fun b : Bool × Bool => miss b.1 b.2)).comp
        (((measurable_pi_apply i).comp hD).prodMk
          ((measurable_pi_apply i).comp (measurable_bitMAP n ρ))))
  · intro x z
    rw [bitRegret, norm_mul, Real.norm_eq_abs, abs_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (norm_miss_le _ _)).trans
      (abs_posteriorMean_le_one _ _ _)

theorem bitRisk_eq_MAP_add (ρ : ℝ) {D : Detector n} (hD : Measurable D) (i : Fin n) :
    risk ρ (bitLoss D i) = risk ρ (bitLoss (bitMAP n ρ) i) + risk ρ (bitRegret ρ D i) := by
  refine risk_add_of_weighted ρ (isLoss_bit hD i) (isLoss_bit (measurable_bitMAP n ρ) i)
    (isLoss_bitRegret ρ hD i) fun z => ?_
  have he := (eq_div_iff (evidence_pos ρ z).ne').mp (posteriorMean_eq ρ z i)
  unfold evidence miss at he
  simp only [bitLoss, bitRegret, bitMAP, hard, ← Finset.sum_mul]
  by_cases h : 0 ≤ posteriorMean ρ z i
  · cases D z i <;> simp only [h, ↓reduceIte, abs_of_nonneg h, miss, Bool.false_eq_true,
      mul_one, mul_zero, add_zero]
    linarith
  · cases D z i <;> simp only [h, ↓reduceIte, abs_of_neg (lt_of_not_ge h), miss,
      Bool.true_eq_false, mul_one, mul_zero, add_zero]
    linarith

def MSE (ρ : ℝ) (S : Observation n → Vec n) :=
  (n : ℝ)⁻¹ * ∑ i, risk ρ (fun x z => (S z i - signVal (x i)) ^ 2)

theorem risk_sq (ρ : ℝ) (f : Word n → Observation n → ℝ) :
    risk ρ (fun x z => (f x z) ^ 2) = 4 * risk ρ (fun x z => (f x z) ^ 2 / 4) := by
  simp only [risk, channelLoss, integral_div, ← Finset.sum_div]
  ring

theorem isLoss_sq {s t : Word n → Observation n → ℝ}
    (hs : ∀ x, Measurable (s x)) (ht : ∀ x, Measurable (t x))
    (h : ∀ x z, |s x z| ≤ 1) (h' : ∀ x z, |t x z| ≤ 1) :
    IsLoss (fun x z => (s x z - t x z) ^ 2 / 4) := by
  refine ⟨fun x => by fun_prop, fun x z => ?_⟩
  rw [Real.norm_of_nonneg (by positivity)]
  have hst := (abs_sub _ _).trans (add_le_add (h x z) (h' x z))
  have hp := pow_le_pow_left₀ (abs_nonneg _) hst 2
  rw [sq_abs] at hp
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr (by norm_num at hp ⊢; exact hp)

variable {S : Observation n → Vec n}

theorem MSE_coordinate_projection (ρ : ℝ) (hS : Measurable S) (hbound : ∀ z i, |S z i| ≤ 1)
    (i : Fin n) :
    risk ρ (fun x z => (S z i - signVal (x i)) ^ 2 / 4) =
      risk ρ (fun x z => (posteriorMean ρ z i - signVal (x i)) ^ 2 / 4) +
      risk ρ (fun _ z => (S z i - posteriorMean ρ z i) ^ 2 / 4) := by
  have hs := (measurable_pi_apply i).comp hS
  have ha := (measurable_pi_apply i).comp (measurable_posteriorMean n ρ)
  have hx (x : Word n) (_ : Observation n) : |signVal (x i)| ≤ 1 := by
    cases x i <;> simp [signVal]
  refine risk_add_of_weighted ρ
    (isLoss_sq (fun _ => hs) (fun _ => measurable_const) (fun _ z => hbound z i) hx)
    (isLoss_sq (fun _ => ha) (fun _ => measurable_const)
      (fun _ z => abs_posteriorMean_le_one ρ z i) hx)
    (isLoss_sq (fun _ => hs) (fun _ => ha) (fun _ z => hbound z i)
      (fun _ z => abs_posteriorMean_le_one ρ z i)) fun z => ?_
  have hc : (∑ x, likelihood ρ z x * (posteriorMean ρ z i - signVal (x i))) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, posteriorMean, posterior,
      div_mul_eq_mul_div, ← Finset.sum_div]
    exact sub_eq_zero.mpr (mul_div_cancel₀ _ (evidence_pos _ _).ne')
  rw [← Finset.sum_add_distrib, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  calc
    _ = (S z i - posteriorMean ρ z i) / 2 *
        ∑ x, likelihood ρ z x * (posteriorMean ρ z i - signVal (x i)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by rw [hc, mul_zero]

theorem MSE_projection (ρ : ℝ) (hS : Measurable S) (hbound : ∀ z i, |S z i| ≤ 1) :
    MSE ρ S - MSE ρ (posteriorMean (n := n) ρ) =
      (n : ℝ)⁻¹ * ∑ i, risk ρ (fun _ : Word n => fun z => (S z i - posteriorMean ρ z i) ^ 2) := by
  rw [MSE, MSE, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [risk_sq, risk_sq, risk_sq, MSE_coordinate_projection ρ hS hbound i]
  ring

private theorem risk_quadratic (ρ c : ℝ) (hf : IsLoss f) (hg : IsLoss g)
    (h : ∀ x z, 2 * c * f x z ≤ c ^ 2 + 4 * g x z) :
    2 * c * risk ρ f ≤ c ^ 2 + 4 * risk ρ g := by
  have hw (x : Word n) :
      2 * c * (∫ s, f x (s.1, observe ρ s.1 x s.2) ∂(channelLaw n).prod (normalVec n)) ≤
      c ^ 2 + 4 * (∫ s, g x (s.1, observe ρ s.1 x s.2) ∂(channelLaw n).prod (normalVec n)) := by
    have ht := integral_mono ((hf.integrable_sample ρ x).const_mul (2 * c))
      ((integrable_const (c ^ 2)).add ((hg.integrable_sample ρ x).const_mul 4)) (fun s => h x _)
    simpa only [Pi.add_apply, integral_add (integrable_const _) ((hg.integrable_sample ρ x).const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul] using ht
  rw [risk_eq_word_average ρ hf, risk_eq_word_average ρ hg]
  have hh := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun x _ => hw x)
    (by positivity : 0 ≤ (Fintype.card (Word n) : ℝ)⁻¹)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_add,
    inv_mul_cancel_left₀ (by positivity), ← Finset.mul_sum, ← Finset.mul_sum] at hh
  linarith

/-- No state evolution is needed for this finite-sample transfer. The soft
estimates can be any measurable functions taking values in `[-1,1]`. -/
theorem bit_excess_sq_le_MSE (hn : 0 < n) (ρ : ℝ) (hS : Measurable S)
    (hbound : ∀ z i, |S z i| ≤ 1) :
    (B ρ (fun z i => hard (S z i)) - B_bit n ρ) ^ 2 ≤
      MSE ρ S - MSE ρ (posteriorMean (n := n) ρ) := by
  let D : Detector n := fun z i => hard (S z i)
  have hD : Measurable D := by unfold D; fun_prop
  let c := B ρ D - B_bit n ρ
  have hc : c = (n : ℝ)⁻¹ * ∑ i, risk ρ (bitRegret ρ D i) := by
    simp only [c, B_bit, B, bitRisk_eq_MAP_add ρ hD, Finset.sum_add_distrib, mul_add,
      add_sub_cancel_left]
  have hi (i : Fin n) : 2 * c * risk ρ (bitRegret ρ D i) ≤
      c ^ 2 + risk ρ (fun _ z => (S z i - posteriorMean ρ z i) ^ 2) := by
    rw [risk_sq]
    refine risk_quadratic ρ c (isLoss_bitRegret ρ hD i)
      (isLoss_sq (fun _ => (measurable_pi_apply i).comp hS)
        (fun _ => (measurable_pi_apply i).comp (measurable_posteriorMean n ρ))
        (fun _ z => hbound z i) (fun _ z => abs_posteriorMean_le_one ρ z i)) fun _ z => ?_
    have h0 : 0 ≤ c := sub_nonneg.mpr (B_bit_le _ hD)
    have hm : |posteriorMean ρ z i| * miss (D z i) (bitMAP n ρ z i) ≤
        |S z i - posteriorMean ρ z i| := by
      by_cases h : D z i = bitMAP n ρ z i
      · simp [miss, h]
      rw [miss, ite_eq_right h, mul_one]
      exact hard_mismatch_bound h
    unfold bitRegret
    nlinarith only [mul_le_mul_of_nonneg_left hm (show 0 ≤ 2 * c by positivity),
      sq_nonneg (c - |S z i - posteriorMean ρ z i|), sq_abs (S z i - posteriorMean ρ z i)]
  have hh := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i)
    (by positivity : 0 ≤ (n : ℝ)⁻¹)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_add, inv_mul_cancel_left₀ (by positivity), ← Finset.mul_sum, mul_left_comm, ← hc] at hh
  rw [MSE_projection ρ hS hbound]
  change c ^ 2 ≤ _
  linarith

/-! Column-sign symmetry. The minimizer *set* transforms even on ties. -/

def flipWord (s x : Word n) : Word n := fun i => if s i then x i else !(x i)

@[simp] theorem flipWord_flipWord (s x : Word n) : flipWord s (flipWord s x) = x := by
  funext i
  cases hs : s i <;> simp [flipWord, hs]

@[simp] theorem flipWord_self (s : Word n) : flipWord s s = fun _ => true := by
  funext i
  cases hs : s i <;> simp [flipWord, hs]

def flipEquiv (s : Word n) : Equiv.Perm (Word n) :=
  ⟨flipWord s, flipWord s, flipWord_flipWord s, flipWord_flipWord s⟩

theorem signVal_flipWord (s x : Word n) (i : Fin n) :
    signVal (flipWord s x i) = signVal (s i) * signVal (x i) := by
  cases hs : s i <;> cases hx : x i <;> simp [flipWord, hs, hx, signVal]

def flipColumns (s : Word n) (H : Fin m → Vec n) : Fin m → Vec n :=
  fun r i => H r i * signVal (s i)

def flipObs (s : Word n) (z : Observation n) : Observation n := (flipColumns s z.1, z.2)

theorem flipColumns_preserving (s : Word n) :
    MeasurePreserving (flipColumns s) (channelLaw n) (channelLaw n) := by
  refine measurePreserving_pi (fun _ : Fin n => normalVec n) (fun _ => normalVec n)
    (f := fun _ a i => a i * signVal (s i)) fun _ => ?_
  refine measurePreserving_pi (fun _ : Fin n => gaussianReal 0 1) (fun _ => gaussianReal 0 1)
    (f := fun i a => a * signVal (s i)) fun i =>
    ⟨by fun_prop, ?_⟩
  cases s i <;> simp [signVal, gaussianReal_map_neg]

@[simp] theorem signal_flip (ρ : ℝ) (H : Channel n) (s x : Word n) :
    signal ρ (flipColumns s H) (flipWord s x) = signal ρ H x := by
  funext r
  simp only [signal, flipColumns, signVal_flipWord, ← mul_assoc]
  simp [mul_assoc]

@[simp] theorem observe_flip (ρ : ℝ) (H : Channel n) (s x : Word n) (w : Vec n) :
    observe ρ (flipColumns s H) (flipWord s x) w = observe ρ H x w := by
  simp [observe]

@[simp] theorem cost_flip (ρ : ℝ) (z : Observation n) (s x : Word n) :
    cost ρ (flipObs s z) (flipWord s x) = cost ρ z x := by
  simp [cost, flipObs]

@[simp] theorem likelihood_flip (ρ : ℝ) (z : Observation n) (s x : Word n) :
    likelihood ρ (flipObs s z) (flipWord s x) = likelihood ρ z x := by
  simp [likelihood, flipObs]

theorem isML_flip_iff (ρ : ℝ) (z : Observation n) (s x : Word n) :
    IsML ρ (flipObs s z) (flipWord s x) ↔ IsML ρ z x := by
  constructor
  · intro h y
    simpa only [cost_flip] using h (flipWord s y)
  · intro h y
    rw [cost_flip, ← flipWord_flipWord s y, cost_flip]
    exact h _

theorem jointML_flip_of_unique (ρ : ℝ) (z : Observation n) (s : Word n)
    (hu : ∀ x, IsML ρ z x → x = jointML n ρ z) :
    jointML n ρ (flipObs s z) = flipWord s (jointML n ρ z) := by
  have h := hu (flipWord s (jointML n ρ (flipObs s z)))
    ((isML_flip_iff _ _ _ _).mp (by rw [flipWord_flipWord]; exact jointML_spec _ _))
  rw [← h, flipWord_flipWord]

@[simp] theorem evidence_flip (ρ : ℝ) (z : Observation n) (s : Word n) :
    evidence ρ (flipObs s z) = evidence ρ z := by
  unfold evidence
  rw [← Equiv.sum_comp (flipEquiv s) (likelihood ρ (flipObs s z))]
  simp [flipEquiv]

@[simp] theorem posterior_flip (ρ : ℝ) (z : Observation n) (s x : Word n) :
    posterior ρ (flipObs s z) (flipWord s x) = posterior ρ z x := by
  simp [posterior]

theorem posteriorMean_flip (ρ : ℝ) (z : Observation n) (s : Word n) (i : Fin n) :
    posteriorMean ρ (flipObs s z) i = signVal (s i) * posteriorMean ρ z i := by
  unfold posteriorMean
  rw [← Equiv.sum_comp (flipEquiv s) (fun x => posterior ρ (flipObs s z) x * signVal (x i)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [flipEquiv, signVal_flipWord, mul_left_comm]

theorem bitMAP_flip_of_ne_zero (ρ : ℝ) (z : Observation n) (s : Word n) (i : Fin n)
    (hi : posteriorMean ρ z i ≠ 0) :
    bitMAP n ρ (flipObs s z) i = flipWord s (bitMAP n ρ z) i := by
  unfold bitMAP flipWord
  rw [posteriorMean_flip]
  cases s i <;> rcases hi.lt_or_gt with h | h <;> simp [signVal, hard, h.le, h.not_ge]

theorem risk_all_plus (ρ : ℝ) (hf : IsLoss f)
    (he : ∀ x, ∀ᵐ H ∂channelLaw n, ∀ᵐ w ∂normalVec n,
      f x (H, observe ρ H x w) = f (fun _ => true) (flipColumns x H, observe ρ H x w)) :
    risk ρ f = ∫ H, ∫ w, f (fun _ => true) (H, observe ρ H (fun _ => true) w)
      ∂normalVec n ∂channelLaw n := by
  let o : Word n := fun _ => true
  let u := fun H => ∫ w, f o (H, observe ρ H o w) ∂normalVec n
  have hu : Integrable u (channelLaw n) := (hf.integrable_sample ρ o).integral_prod_left
  have heq (x : Word n) :
      (∫ H, ∫ w, f x (H, observe ρ H x w) ∂normalVec n ∂channelLaw n) =
        ∫ H, u H ∂channelLaw n := by
    have hm := flipColumns_preserving x
    calc
      _ = ∫ H, u (flipColumns x H) ∂channelLaw n := by
        refine integral_congr_ae ?_
        filter_upwards [he x] with H hH
        refine integral_congr_ae ?_
        filter_upwards [hH] with w hw
        have ho : observe ρ (flipColumns x H) o w = observe ρ H x w := by
          simpa only [flipWord_self] using observe_flip ρ H x x w
        rw [ho]
        exact hw
      _ = _ := by
        rw [← integral_map hm.measurable.aemeasurable (f := u) (by
          rw [hm.map_eq]; exact hu.aestronglyMeasurable), hm.map_eq]
  unfold risk channelLoss
  rw [integral_finsetSum _ fun x _ => (hf.integrable_sample ρ x).integral_prod_left]
  simp_rw [heq]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity)]

end MimoAllSNR
