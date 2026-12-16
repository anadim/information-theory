import MimoAllSNR.GenieBound
import MimoAllSNR.SpectralList
import MimoAllSNR.GaussianTails
import MimoAllSNR.GaussianTails.Regular
import MimoAllSNR.Complexity
import MimoAllSNR.LinearLift

/-! All-SNR assembly. The finite error comparison uses the actual Gaussian
experiment of `Model`. Probabilistic inputs still needed for the uniform
limit are separated from the deterministic decision rules below. -/

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Real RealInnerProductSpace

namespace MimoAllSNR.AllSNR

variable {n : ℕ} {ρ : ℝ}

abbrev Sample (n : ℕ) := Channel n × Vec n

abbrev law (n : ℕ) := (channelLaw n).prod (normalVec n)

def data (ρ : ℝ) (x : Word n) (s : Sample n) : Observation n :=
  (s.1, observe ρ s.1 x s.2)

@[fun_prop] theorem measurable_data (ρ : ℝ) (x : Word n) : Measurable (data ρ x) := by
  unfold data observe signal
  fun_prop

theorem costs_distinct (hρ : 0 < ρ) (x : Word n) :
    ∀ᵐ s ∂law n, Function.Injective (cost ρ (data ρ x s)) := by
  suffices ∀ᵐ s ∂law n, ∀ p q, cost ρ (data ρ x s) p = cost ρ (data ρ x s) q → p = q from
    this.mono fun _ h _ _ => h _ _
  refine ae_all_iff.mpr fun p => ae_all_iff.mpr fun q => ?_
  by_cases he : p = q
  · exact ae_of_all _ fun _ _ => he
  have hm : MeasurableSet {s | cost ρ (data ρ x s) p = cost ρ (data ρ x s) q → p = q} := by
    simp only [he, imp_false]
    exact (measurableSet_eq_fun ((measurable_cost _ _).comp (measurable_data _ _))
      ((measurable_cost _ _).comp (measurable_data _ _))).compl
  refine (Measure.ae_prod_iff_ae_ae hm).mpr ?_
  filter_upwards [cost_injective_ae hρ x] with H hH
  filter_upwards [hH] with w hw
  exact fun h => hw h

abbrev Event (n : ℕ) := Word n → Observation n → Prop

def prob (ρ : ℝ) (E : Event n) (x : Word n) : ℝ :=
  (law n).real {s | E x (data ρ x s)}

theorem prob_or (ρ : ℝ) (E F : Event n) (x : Word n) :
    prob ρ (fun y z => E y z ∨ F y z) x ≤ prob ρ E x + prob ρ F x :=
  measureReal_union_le _ _

private theorem fiber_upper {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Set (α × β)} (he : MeasurableSet E) {b : ℝ}
    (h : ∀ x, ν.real {y | (x, y) ∈ E} ≤ b) : (μ.prod ν).real E ≤ b := by
  have hu := GaussianTails.tube_inter (μ := ν) (ν := μ)
    (he.preimage measurable_swap) Set.univ h
  rwa [Set.univ_prod_univ, Set.inter_univ, probReal_univ, one_mul,
    ← map_measureReal_apply measurable_swap he, Measure.prod_swap] at hu

/-- On a region where `y` fits at least as well as `x`, switching the
transmitted word to `y` can only increase the probability of the region. -/
theorem change_truth (ρ : ℝ) (x y : Word n) {U : Set (Observation n)}
    (hU : MeasurableSet U) (h : ∀ z ∈ U, cost ρ z y ≤ cost ρ z x) :
    (law n).real (data ρ x ⁻¹' U) ≤ (law n).real (data ρ y ⁻¹' U) := by
  let f := U.indicator (1 : Observation n → ℝ)
  have hf : IsLoss (fun _ : Word n => f) := by
    refine ⟨fun _ => measurable_one.indicator hU, fun _ z => ?_⟩
    by_cases hz : z ∈ U <;> simp [f, hz]
  rw [← integral_indicator_one (hU.preimage (measurable_data ρ x)),
    ← integral_indicator_one (hU.preimage (measurable_data ρ y))]
  change (∫ s, f (data ρ x s) ∂law n) ≤ ∫ s, f (data ρ y s) ∂law n
  have hi (p : Word n) : Integrable (fun s => f (data ρ p s)) (law n) :=
    hf.integrable_sample ρ p
  rw [integral_prod _ (hi x), integral_prod _ (hi y)]
  refine integral_mono (hi x).integral_prod_left (hi y).integral_prod_left fun H => ?_
  have hm : Measurable fun w => f (H, w) := (hf.1 x).comp measurable_prodMk_left
  change (∫ w, f (H, signal ρ H x + w) ∂normalVec n) ≤
    ∫ w, f (H, signal ρ H y + w) ∂normalVec n
  rw [integral_shifted_normal _ _ hm, integral_shifted_normal _ _ hm]
  refine integral_mono (hf.integrable_weighted ρ H x) (hf.integrable_weighted ρ H y) fun w => ?_
  by_cases hu : (H, w) ∈ U
  · simpa [f, hu, likelihood] using (likelihood_le_iff ρ (H, w) x y).mpr (h _ hu)
  · simp [f, hu]

/-- Outer probability suffices for a covering event, so no measurability of
an exceptional set defined by quantifying over subspaces is presumed. -/
theorem risk_le_off {f h : Word n → Observation n → ℝ} (hf : IsLoss f) (hh : IsLoss h)
    (hh0 : ∀ x z, 0 ≤ h x z) (hρ : 0 < ρ) {E : Event n} {b : ℝ}
    (hb : ∀ x, prob ρ E x ≤ b)
    (hgood : ∀ x z, Function.Injective (cost ρ z) → ¬E x z → f x z ≤ h x z) :
    risk ρ f ≤ risk ρ h + b := by
  have hword (x : Word n) :
      (∫ s, f x (data ρ x s) ∂law n) ≤ (∫ s, h x (data ρ x s) ∂law n) + b := by
    let U := {s | E x (data ρ x s)}
    let T := toMeasurable (law n) U
    have hm : MeasurableSet T := measurableSet_toMeasurable _ _
    have hi := (integrable_const (μ := law n) (1 : ℝ)).indicator hm
    have he : (law n).real T ≤ b := by
      rw [measureReal_def, measure_toMeasurable]
      exact hb x
    calc
      _ ≤ ∫ s, h x (data ρ x s) + T.indicator (fun _ => (1 : ℝ)) s ∂law n := by
        refine integral_mono_ae (hf.integrable_sample ρ x)
          ((hh.integrable_sample ρ x).add hi) ?_
        filter_upwards [costs_distinct hρ x] with s hs
        change f x (data ρ x s) ≤ h x (data ρ x s) + T.indicator (fun _ => (1 : ℝ)) s
        by_cases ht : s ∈ T
        · rw [Set.indicator_of_mem ht]
          exact ((Real.le_norm_self _).trans (hf.2 _ _)).trans (le_add_of_nonneg_left (hh0 _ _))
        · rw [Set.indicator_of_notMem ht, add_zero]
          exact hgood _ _ hs (fun hu => ht (subset_toMeasurable _ U hu))
      _ ≤ _ := by
        have hh' : Integrable (fun s => h x (data ρ x s)) (law n) := hh.integrable_sample ρ x
        rw [integral_add hh' hi, integral_indicator_const _ hm,
          smul_eq_mul, mul_one]
        exact add_le_add le_rfl he
  rw [risk_eq_word_average ρ hf, risk_eq_word_average ρ hh]
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hword x)
    (by positivity)) ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_add, inv_mul_cancel_left₀ (by positivity)]
  exact le_rfl

theorem singleton_toggle {p x : Word n} (hd : hammingDist p x ≤ 1)
    (i : Fin n) (hi : p i ≠ x i) : p = toggle i x := by
  funext j
  by_cases hj : j = i
  · subst j
    rw [toggle_same]
    cases hp : p i <;> cases hx : x i <;> simp_all
  · rw [toggle_other i x hj]
    by_contra h
    exact hj (Finset.card_le_one.mp hd j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩) i
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))

theorem singleton_bit_le_genie {D : Detector n} (x : Word n) (z : Observation n)
    (hinj : Function.Injective (cost ρ z)) (hd : hammingDist (D z) x ≤ 1)
    (hc : cost ρ z (D z) ≤ cost ρ z x) (i : Fin n) :
    bitLoss D i x z ≤ genieLoss ρ i x z := by
  by_cases hi : D z i = x i
  · simp [bitLoss, genieLoss, miss, hi]
    split <;> norm_num
  have hne : D z ≠ x := fun h => hi (congrFun h i)
  have hlt := lt_of_le_of_ne hc (fun h => hne (hinj h))
  rw [singleton_toggle hd i hi] at hlt
  rw [bitLoss, genieLoss, genie_formula, miss, ite_eq_right hi]
  cases hx : x i <;> simp [hard, miss, hlt.not_ge, hlt.le]

/-- Matching the genie off an exceptional set needs only the first-order
competitors, not uniqueness of the winning singleton across all sites. -/
theorem risk_comparison (hn : 0 < n) (hρ : 0 < ρ) {D : Detector n} (hD : Measurable D)
    {E : Event n} {b : ℝ} (hb : ∀ x, prob ρ E x ≤ b)
    (hgood : ∀ x z, ¬E x z → hammingDist (D z) x ≤ 1 ∧ cost ρ z (D z) ≤ cost ρ z x) :
    B ρ D ≤ g n ρ + b ∧ P ρ D ≤ P_ML n ρ + b := by
  constructor
  · have hbit (i : Fin n) : risk ρ (bitLoss D i) ≤ g n ρ + b := by
      rw [← genie_risk_eq_g hρ.le i]
      refine risk_le_off (isLoss_bit hD _) (isLoss_genie _ _)
        (fun _ _ => by unfold genieLoss miss; split <;> norm_num) hρ hb ?_
      intro x z hinj he
      exact singleton_bit_le_genie x z hinj (hgood x z he).1 (hgood x z he).2 i
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hbit i)
      (by positivity)) ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ (by positivity)]
  · refine risk_le_off (isLoss_block hD) (isLoss_block (measurable_jointML _ _))
      (fun _ _ => by unfold blockLoss miss; split <;> norm_num) hρ hb ?_
    intro x z hinj he
    by_cases h : jointML n ρ z = x
    · have heq : D z = x := hinj (le_antisymm (hgood x z he).2
        (by simpa only [h] using jointML_spec ρ z (D z)))
      simp [blockLoss, heq, h]
    · simp [blockLoss, miss, h]
      split <;> norm_num

/-! ### Translating the normalized channel back to the physical likelihood -/

def normalized (H : Channel n) : Spectral.Map n :=
  (√n)⁻¹ • GaussianTails.channel (fun i => WithLp.toLp 2 (H i))

def scaled (ρ : ℝ) (y : Vec n) : Tail.Vec n := (√ρ)⁻¹ • WithLp.toLp 2 y

theorem normalized_signal (hρ : 0 < ρ) (H : Channel n) (x : Word n) :
    √ρ • normalized H (Tail.signal x) = WithLp.toLp 2 (signal ρ H x) := by
  ext i
  change √ρ * ((√n)⁻¹ * ⟪Tail.signal x, WithLp.toLp 2 (H i)⟫) = signal ρ H x i
  rw [Spectral.inner_eq, signal, Real.sqrt_div hρ.le, div_eq_mul_inv, mul_assoc]
  congr 2
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem physical_residual (hρ : 0 < ρ) (z : Observation n) (x : Word n) :
    √ρ • Spectral.residual (normalized z.1) (scaled ρ z.2) x =
      WithLp.toLp 2 (z.2 - signal ρ z.1 x) := by
  rw [Spectral.residual, scaled, smul_sub, smul_inv_smul₀ (by positivity), normalized_signal hρ]
  rfl

theorem cost_residual (hρ : 0 < ρ) (z : Observation n) (x : Word n) :
    cost ρ z x = ρ * ‖Spectral.residual (normalized z.1) (scaled ρ z.2) x‖ ^ 2 := by
  have hsq := congrArg (fun a => ‖a‖ ^ 2) (physical_residual hρ z x)
  simp only [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hρ.le,
    EuclideanSpace.real_norm_sq_eq] at hsq
  rw [EuclideanSpace.real_norm_sq_eq]
  exact hsq.symm

theorem cost_order (hρ : 0 < ρ) (z : Observation n) (p q : Word n) :
    cost ρ z p ≤ cost ρ z q ↔
      ‖Spectral.residual (normalized z.1) (scaled ρ z.2) p‖ ≤
        ‖Spectral.residual (normalized z.1) (scaled ρ z.2) q‖ := by
  rw [cost_residual hρ, cost_residual hρ, mul_le_mul_iff_right₀ hρ]
  exact ⟨fun h => le_of_sq_le_sq h (norm_nonneg _), fun h => pow_le_pow_left₀ (norm_nonneg _) h 2⟩

def start (n : ℕ) := max ((n : ℝ) ^ (9 / 10 : ℝ)) ((n : ℝ) / Complexity.cutoff n)
def tailStart (n : ℕ) := (Complexity.cutoff n : ℝ) ^ (1 / 64 : ℝ)
def delta (n : ℕ) := (Complexity.cutoff n : ℝ) ^ (-(1 / 32 : ℝ))
def theta (n : ℕ) := (Complexity.cutoff n : ℝ) ^ (-(1 / 6 : ℝ))
def opCutoff (n : ℕ) := (Complexity.cutoff n : ℝ) ^ (1 / 256 : ℝ)

abbrev Family := ∀ n, ℝ → Detector n

/-- Interfaces for the low-SNR detector, quick return or rejection, and the
union of the bounded pinned lists. The plan is fixed before varying `ρ`. -/
structure Plan where
  low : Family
  incumbent : Family
  quick : ∀ n, ℝ → Observation n → Option (Word n)
  pinned : ∀ n, ℝ → Observation n → Finset (Word n)

def minimize (f : Word n → ℝ) (p : Word n) (S : Finset (Word n)) :=
  (Finset.exists_min_image (insert p S) f (Finset.insert_nonempty _ _)).choose

theorem measurable_minimize {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Word n → ℝ}
    {p : Ω → Word n} {S : Ω → Finset (Word n)} (hf : ∀ q, Measurable fun z => f z q)
    (hp : Measurable p) (hs : Measurable S) :
    Measurable fun z => minimize (f z) (p z) (S z) := by
  have ht := (measurable_of_finite (fun t : Word n × Finset (Word n) => insert t.1 t.2)).comp
    (hp.prodMk hs)
  exact Tail.measurable_finite_choice
    (fun z => Finset.exists_min_image (insert (p z) (S z)) (f z)
      (Finset.insert_nonempty _ _)) fun q => ((measurable_finset_mem q).comp ht).and
    (Measurable.forall fun r => ((measurable_finset_mem r).comp ht).imp
      (measurableSet_setOfPred.mp (measurableSet_le (hf q) (hf r))))

def chooseBest (ρ : ℝ) (z : Observation n) (p : Word n) (S : Finset (Word n)) :=
  minimize (cost ρ z) p S

theorem chooseBest_le (ρ : ℝ) (z : Observation n) (p : Word n) (S : Finset (Word n))
    (q : Word n) (hq : q ∈ insert p S) : cost ρ z (chooseBest ρ z p S) ≤ cost ρ z q :=
  (Finset.exists_min_image (insert p S) (cost ρ z) (Finset.insert_nonempty _ _)).choose_spec.2 q hq

theorem measurable_chooseBest (ρ : ℝ) {p : Detector n} {S : Observation n → Finset (Word n)}
    (hp : Measurable p) (hs : Measurable S) :
    Measurable fun z => chooseBest ρ z (p z) (S z) :=
  measurable_minimize (measurable_cost ρ) hp hs

def finish (ρ : ℝ) (z : Observation n) (p : Word n) :=
  chooseBest ρ z p (Finset.univ.filter fun q => hammingDist p q ≤ 2)

theorem measurable_finish (ρ : ℝ) {p : Detector n} (hp : Measurable p) :
    Measurable fun z => finish ρ z (p z) :=
  measurable_chooseBest ρ hp ((measurable_of_finite
    (fun r : Word n => Finset.univ.filter fun q => hammingDist r q ≤ 2)).comp hp)

def detector (a : Plan) (n : ℕ) (ρ : ℝ) : Detector n := fun z =>
  if ρ < start n then a.low n ρ z
  else match a.quick n ρ z with
    | some p => p
    | none =>
      if ρ / n < tailStart n then
        Spectral.decode (normalized z.1) (scaled ρ z.2)
          (a.incumbent n ρ z) (Complexity.cutoff n) (theta n)
          (Spectral.rounds n (Complexity.cutoff n))
      else
        finish ρ z (chooseBest ρ z (a.incumbent n ρ z) (a.pinned n ρ z))

def passes (ρ : ℝ) (z : Observation n) (p : Word n) : Prop :=
  cost ρ z p ≤ 3 * n / 2 ∧
  (ρ / n < 1 → ∀ i, |Spectral.gradient (normalized z.1) (scaled ρ z.2) p i| ≤ 1 / 3)

def SafeQuick (a : Plan) (n : ℕ) (ρ : ℝ) : Prop :=
  ∀ z p, a.quick n ρ z = some p → IsML ρ z p ∨
    (passes ρ z p ∧ ∀ q, hammingDist p q ≤ 1 → cost ρ z p ≤ cost ρ z q)

def multi (ρ : ℝ) : Event n := fun x z =>
  ∃ p, 2 ≤ hammingDist p x ∧ cost ρ z p ≤ cost ρ z x

def quickBad (ρ : ℝ) : Event n := fun x z =>
  ∃ p, 2 ≤ hammingDist p x ∧ passes ρ z p

/-- Charge a non-ML one-flip minimum to a multi-bit winner *under the
neighboring truth*. No independence between singleton tests is required. -/
def collision (ρ : ℝ) : Event n := fun x z =>
  ∃ i, cost ρ z (toggle i x) ≤ cost ρ z x ∧ multi ρ (toggle i x) z

theorem collision_bound (ρ : ℝ) (x : Word n) {b : ℝ}
    (h : ∀ y : Word n, prob ρ (multi ρ) y ≤ b) :
    prob ρ (collision ρ) x ≤ n * b := by
  let U := fun i => {z | cost ρ z (toggle i x) ≤ cost ρ z x ∧ multi ρ (toggle i x) z}
  have hu (i) : MeasurableSet (U i) := by
    refine (measurableSet_le (measurable_cost ρ _) (measurable_cost ρ _)).inter ?_
    change MeasurableSet {z | multi ρ (toggle i x) z}
    simp only [multi, Set.ofPred_exists]
    refine MeasurableSet.iUnion fun p => ?_
    by_cases hp : 2 ≤ hammingDist p (toggle i x)
    · simpa only [hp, true_and] using measurableSet_le (measurable_cost ρ p)
        (measurable_cost ρ (toggle i x))
    · simp [hp]
  let V := fun i => data ρ x ⁻¹' U i
  have hv (i) : (law n).real (V i) ≤ b :=
    (change_truth ρ x (toggle i x) (hu i) (fun _ hz => hz.1)).trans
      ((measureReal_mono fun _ hz => hz.2).trans (h _))
  refine (measureReal_mono (s₂ := ⋃ i, V i) ?_).trans
    ((measureReal_iUnion_fintype_le V).trans ((Finset.sum_le_sum fun i _ => hv i).trans_eq ?_))
  · rintro s ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  · simp

/-! ### Fixed competitors in the product Gaussian experiment -/

theorem noise_law (n : ℕ) : MeasurePreserving (WithLp.toLp 2 : Vec n → Tail.Vec n)
    (normalVec n) (stdGaussian (Tail.Vec n)) :=
  ⟨by fun_prop, map_pi_eq_stdGaussian⟩

def euclideanRows (H : Channel n) := fun i => WithLp.toLp 2 (H i)

theorem rows_law (n : ℕ) : MeasurePreserving euclideanRows (channelLaw n)
    (GaussianTails.rows n n) :=
  measurePreserving_pi (fun _ : Fin n => normalVec n) (fun _ => stdGaussian (Tail.Vec n))
    (f := fun _ => WithLp.toLp 2) fun _ => noise_law _

theorem event_bound {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsFiniteMeasure ν] {f : Ω → Ω'}
    (hf : MeasurePreserving f μ ν) {U : Set Ω} {V : Set Ω'} (h : ∀ s ∈ U, f s ∈ V) :
    μ.real U ≤ ν.real V :=
  ENNReal.toReal_mono (measure_ne_top _ _) ((measure_mono (show U ⊆ f ⁻¹' V from h)).trans
    (hf.measure_preimage_le V))

/-- Half the signal difference in *physical* coordinates. -/
def step (ρ : ℝ) (x p : Word n) (H : Channel n) : Tail.Vec n :=
  (√ρ / 2) • normalized H (Tail.signal p - Tail.signal x)

theorem step_law (hρ : 0 < ρ) (x p : Word n) :
    MeasurePreserving (step ρ x p) (channelLaw n)
      (GaussianTails.dilated n (√(hammingDist p x * (ρ / n)))) := by
  let u := Tail.signal p - Tail.signal x
  let c := (√ρ / 2) * (√n)⁻¹
  have hc : c * ‖u‖ = √(hammingDist p x * (ρ / n)) := by
    symm
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by unfold c; positivity)).mpr
    rw [mul_pow, show ‖u‖ ^ 2 = _ from Spectral.signal_distance p x, hammingDist_comm x p]
    unfold c
    rw [mul_pow, div_pow, inv_pow, Real.sq_sqrt hρ.le, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  have hp : MeasurePreserving (fun H => c • GaussianTails.channel H u)
      (GaussianTails.rows n n) (GaussianTails.dilated n (√(hammingDist p x * (ρ / n)))) := by
    refine ⟨by fun_prop, ?_⟩
    change (GaussianTails.rows n n).map ((fun y => c • y) ∘
      (fun H => GaussianTails.channel H u)) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop), GaussianTails.map_channel,
      Measure.map_map (by fun_prop) (by fun_prop), GaussianTails.dilated]
    congr 1
    funext y
    exact (smul_smul c ‖u‖ y).trans (by rw [hc])
  convert hp.comp (rows_law n) using 1
  funext H
  exact smul_smul (√ρ / 2) (√n)⁻¹ (GaussianTails.channel (euclideanRows H) u)

theorem step_residual (hρ : 0 < ρ) (x p : Word n) (s : Sample n) :
    √ρ • Spectral.residual (normalized s.1) (scaled ρ (data ρ x s).2) p =
      WithLp.toLp 2 s.2 - (2 : ℝ) • step ρ x p s.1 := by
  rw [step, smul_smul, show 2 * (√ρ / 2) = √ρ by ring, map_sub, smul_sub,
    normalized_signal hρ, normalized_signal hρ, ← show (data ρ x s).1 = s.1 from rfl,
    physical_residual hρ]
  ext i
  change signal ρ s.1 x i + s.2 i - signal ρ s.1 p i = s.2 i - (signal ρ s.1 p i - signal ρ s.1 x i)
  ring

theorem cost_step (hρ : 0 < ρ) (x p : Word n) (s : Sample n) :
    cost ρ (data ρ x s) p = ‖WithLp.toLp 2 s.2 - (2 : ℝ) • step ρ x p s.1‖ ^ 2 := by
  rw [← step_residual hρ, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt hρ.le]
  exact cost_residual hρ _ _

theorem truth_cost (ρ : ℝ) (x : Word n) (s : Sample n) :
    cost ρ (data ρ x s) x = ‖WithLp.toLp 2 s.2‖ ^ 2 := by
  simp [cost, data, observe, EuclideanSpace.real_norm_sq_eq]

/-- The bound is per *fixed* word; simultaneous comparisons follow by a union. -/
theorem competitor_bound (hρ : 0 < ρ) (x p : Word n) :
    prob ρ (fun y z => cost ρ z p ≤ cost ρ z y) x ≤
      (√(1 + hammingDist p x * (ρ / n)))⁻¹ ^ n := by
  let σ := √(hammingDist p x * (ρ / n))
  have h := GaussianTails.projection_bound n σ 1 0 (r := 1) (by norm_num) (by norm_num)
  rw [show σ ^ 2 = _ from Real.sq_sqrt (by positivity : 0 ≤ hammingDist p x * (ρ / n)),
    show (2 : ℝ) * 1 * 1 - 1 ^ 2 = 1 by norm_num] at h
  simp only [one_mul, sub_zero, Real.exp_zero] at h
  refine le_trans (event_bound ((step_law hρ x p).prod (noise_law _)) ?_) h
  intro s hs
  change cost ρ (data ρ x s) p ≤ cost ρ (data ρ x s) x at hs
  rw [cost_step hρ, truth_cost, norm_sub_sq_real, norm_smul, mul_pow, inner_smul_right,
    real_inner_comm] at hs
  norm_num at hs
  change ‖step ρ x p s.1‖ ^ 2 ≤ ⟪step ρ x p s.1, WithLp.toLp 2 s.2⟫
  linarith only [hs]

theorem quick_norm_bound (hρ : 0 < ρ) (x p : Word n) :
    prob ρ (fun _ z => passes ρ z p) x ≤
      (Real.exp (1 / 2) * √((3 / 2) / (1 + 4 * (hammingDist p x * (ρ / n))))) ^ n := by
  let σ := √(hammingDist p x * (ρ / n))
  have h := GaussianTails.residual_smallBall n σ (a := 3 / 2) (by norm_num)
  rw [show σ ^ 2 = _ from Real.sq_sqrt (by positivity : 0 ≤ hammingDist p x * (ρ / n))] at h
  refine le_trans (event_bound ((step_law hρ x p).prod (noise_law _)) ?_) h
  intro s hs
  have hc : cost ρ (data ρ x s) p ≤ 3 * n / 2 := hs.1
  rw [cost_step hρ] at hc
  exact hc.trans_eq (by ring)

theorem gradient_condition (hρ : 0 < ρ) (ht : ρ / n < 1) (x p : Word n) (s : Sample n)
    (hs : passes ρ (data ρ x s) p) :
    2 * ‖step ρ x p s.1‖ ^ 2 - ρ * hammingDist p x / 3 ≤
      ⟪step ρ x p s.1, WithLp.toLp 2 s.2⟫ := by
  let A := normalized s.1
  let v := scaled ρ (data ρ x s).2
  let S := Finset.univ.filter fun i => p i ≠ x i
  have hsum : ∑ i ∈ S, Spectral.score A v p i ≤ (hammingDist p x : ℝ) / 3 := by
    refine (Finset.sum_le_sum (g := fun _ => (1 / 3 : ℝ)) ?_).trans_eq ?_
    · intro i _
      have hi : |Spectral.gradient A v p i| ≤ 1 / 3 := hs.2 ht i
      unfold Spectral.score
      cases p i <;> simp [Tail.sign] <;> linarith [abs_le.mp hi]
    · rw [Finset.sum_const, nsmul_eq_mul, hammingDist]
      unfold S
      ring
  let a := step ρ x p s.1
  have he : ⟪a, WithLp.toLp 2 s.2 - (2 : ℝ) • a⟫ =
      -ρ * ∑ i ∈ S, Spectral.score A v p i := by
    rw [show a = step ρ x p s.1 from rfl, ← step_residual hρ, step, real_inner_smul_left,
      inner_smul_right, ← neg_sub (Tail.signal x), map_neg, inner_neg_left, real_inner_comm,
      Spectral.score_sum]
    change √ρ / 2 * (√ρ * -(2 * ∑ i ∈ S, Spectral.score A v p i)) = _
    linear_combination -(∑ i ∈ S, Spectral.score A v p i) * Real.sq_sqrt hρ.le
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq] at he
  linarith only [he, mul_le_mul_of_nonneg_left hsum hρ.le]

theorem quick_gradient_bound (hρ : 0 < ρ) (ht : ρ / n < 1) (x p : Word n)
    (hk : 2 ≤ hammingDist p x) :
    prob ρ (fun _ z => passes ρ z p) x ≤
      Real.exp (ρ / 3) * (√(1 + (7 / 2) * (ρ / n)))⁻¹ ^ n := by
  let k := (hammingDist p x : ℝ)
  have hk' : 2 ≤ k := by unfold k; exact_mod_cast hk
  have hk0 : 0 < k := by linarith
  have hi : k⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; gcongr
  have hc : 0 ≤ 2 * k⁻¹ * 2 - (k⁻¹) ^ 2 := by nlinarith [inv_pos.mpr hk0]
  have h := GaussianTails.projection_bound n (√(k * (ρ / n))) 2 (ρ * k / 3)
    (inv_pos.mpr hk0).le hc
  refine le_trans (event_bound ((step_law hρ x p).prod (noise_law _))
    (V := {z | 2 * ‖z.1‖ ^ 2 - ρ * k / 3 ≤ ⟪z.1, z.2⟫})
    (fun s hs => gradient_condition hρ ht x p s hs)) (h.trans ?_)
  rw [Real.sq_sqrt (by positivity), show k⁻¹ * (ρ * k / 3) = ρ / 3 by field_simp,
    show (2 * k⁻¹ * 2 - (k⁻¹) ^ 2) * (k * (ρ / n)) = (4 - k⁻¹) * (ρ / n) by
      field_simp; ring]
  gcongr
  linarith

/-! ### The relative error scale, uniformly in positive SNR -/

open Real

def genieScale (n : ℕ) (t : ℝ) := (√(1 + t))⁻¹ ^ n

def genieConstant := (√(2 * π))⁻¹ * exp (-1) * exp (-(1 / 2))

theorem genieConstant_pos : 0 < genieConstant := by unfold genieConstant; positivity

theorem genie_lower (hn : 0 < n) (hρ : 0 < ρ) :
    genieConstant / √n * genieScale n (ρ / n) ≤ g n ρ := by
  let t := ρ / n
  let w := (√n)⁻¹
  let c := (√(2 * π))⁻¹ * exp (-1)
  let b := (1 + w ^ 2) * t
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht : 0 < t := by unfold t; positivity
  have hw : 0 < w := by unfold w; positivity
  have hw' : w ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by exact_mod_cast hn))
  have hb : 0 < b := by unfold b; positivity
  have hs : √(1 + b) ≤ exp ((n : ℝ)⁻¹ / 2) * √(1 + t) := by
    rw [exp_half, ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by positivity))
    unfold b w
    rw [inv_pow, Real.sq_sqrt hn'.le]
    linarith [inv_pos.mpr hn']
  have hs' := pow_le_pow_left₀ (by positivity : 0 ≤ (exp ((n : ℝ)⁻¹ / 2) * √(1 + t))⁻¹)
    (inv_anti₀ (by positivity) hs) n
  have hninv : (n : ℝ) * ((n : ℝ)⁻¹ / 2) = 1 / 2 := by field_simp
  rw [mul_inv, mul_pow, inv_pow (exp _), ← exp_nat_mul, hninv, ← exp_neg] at hs'
  have hg : g n ρ = ∫ y, Q (√(t * ‖y‖ ^ 2)) ∂stdGaussian (Tail.Vec n) := by
    rw [g_eq_integral, ← (noise_law n).map_eq,
      integral_map (noise_law n).measurable.aemeasurable
        (Measurable.aestronglyMeasurable (by fun_prop))]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [EuclideanSpace.real_norm_sq_eq, show ρ * sqNorm y / n = t * sqNorm y by unfold t; ring]
    rfl
  have he : (∫ y, exp (-(b / 2) * ‖y‖ ^ 2) ∂stdGaussian (Tail.Vec n)) = genieScale n b := by
    have h := GaussianTails.norm_sq_mgf n (t := -(b / 2)) (by linarith)
    rw [show 1 - 2 * -(b / 2) = 1 + b by ring] at h
    exact h
  have hi := mgf_pos_iff.mp (show 0 < mgf (fun y => ‖y‖ ^ 2) (stdGaussian (Tail.Vec n))
    (-(b / 2)) by rw [mgf, he, genieScale]; positivity)
  have hi' : Integrable (fun y => Q (√(t * ‖y‖ ^ 2))) (stdGaussian (Tail.Vec n)) := by
    refine (integrable_const (1 : ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (Q_pos _).le]
    exact Q_le_one _
  calc
    _ = w * c * (exp (-(1 / 2)) * genieScale n t) := by
      unfold genieConstant w c t; ring
    _ ≤ w * c * genieScale n b := mul_le_mul_of_nonneg_left hs' (by unfold c; positivity)
    _ ≤ _ := by
      rw [hg, ← he, ← integral_const_mul]
      refine integral_mono (hi.const_mul _) hi' fun y => ?_
      have h := GaussianTails.normal_tail_lower (Real.sqrt_nonneg (t * ‖y‖ ^ 2)) hw hw'
      rw [Real.sq_sqrt (by positivity),
        show -((1 + w ^ 2) / 2) * (t * ‖y‖ ^ 2) = -(b / 2) * ‖y‖ ^ 2 by unfold b; ring] at h
      exact h

/-! ### A two-range union bound for the high-SNR quick and ML tests -/

theorem exp_two_thirds {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    exp (2 * t / 3) ≤ 1 + t := by
  have he : exp (2 / 3) ≤ 2 := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (show 3 ≠ 0 by decide)).mp
    rw [← exp_nat_mul, show (↑(3 : ℕ) : ℝ) * (2 / 3) = 1 + 1 by norm_num, exp_add]
    nlinarith [Real.exp_one_lt_d9, exp_pos 1]
  have h := convexOn_exp.2 (Set.mem_univ (2 / 3 : ℝ)) (Set.mem_univ 0)
    ht (sub_nonneg.mpr ht') (by ring)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, exp_zero] at h
  rw [show 2 * t / 3 = t * (2 / 3) by ring]
  linarith only [h, mul_le_mul_of_nonneg_left he ht]

theorem relative_power {b t q : ℝ} (hb : 0 ≤ b) (ht : 0 < t) (hq : 0 ≤ q)
    (h : b ^ 2 * (1 + t) ≤ q ^ 2) :
    b ^ n ≤ q ^ n * genieScale n t := by
  rw [genieScale, ← mul_pow]
  apply pow_le_pow_left₀ hb
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ hq
  rwa [mul_pow, Real.sq_sqrt (by positivity)]

theorem relative_near {b t u : ℝ} (hb : 0 ≤ b) (ht : 0 < t)
    (h : b ^ 2 * (1 + t) ≤ 1 - u / 10) :
    b ^ n ≤ exp (-(u / 20)) ^ n * genieScale n t := by
  refine relative_power hb ht (by positivity) (h.trans ?_)
  rw [sq, ← exp_add]
  exact le_trans (by linarith) (Real.add_one_le_exp _)

theorem relative_quick_norm {k t : ℝ} (hk : 2 ≤ k) (ht : 0 < t) :
    (exp (1 / 2) * √((3 / 2) / (1 + 4 * (k * t)))) ^ 2 * (1 + t) ≤
      (33 / 8) * (1 + t) / (1 + 4 * (k * t)) := by
  have hk' : 0 < k := by linarith
  rw [mul_pow, Real.sq_sqrt (by positivity), sq, ← exp_add, show (1 : ℝ) / 2 + 1 / 2 = 1 by
    norm_num]
  calc
    _ ≤ 11 / 4 * (3 / 2 / (1 + 4 * (k * t))) * (1 + t) := by
      gcongr
      linarith [Real.exp_one_lt_d9]
    _ = _ := by ring

def TestBound (F : Word n → Event n) (x : Word n) (ρ : ℝ) (K : ℕ) (u : ℝ) : Prop :=
  ∀ p, 2 ≤ hammingDist p x →
    prob ρ (F p) x ≤ exp (-(u / 20)) ^ n * genieScale n (ρ / n) ∧
    (K ≤ hammingDist p x → prob ρ (F p) x ≤ (1 / 4 : ℝ) ^ n * genieScale n (ρ / n))

theorem high_test_bounds (hn : 0 < n) (hρ : 0 < ρ) (x : Word n) {K : ℕ} {u : ℝ}
    (hu : u ≤ ρ / n) (hu' : u ≤ 1 / 2) (hK : 64 * (1 + ρ / n) ≤ K * (ρ / n)) :
    TestBound (fun p y z => cost ρ z p ≤ cost ρ z y) x ρ K u ∧
    TestBound (fun p _ z => passes ρ z p) x ρ K u := by
  let t := ρ / n
  have ht : 0 < t := by unfold t; positivity
  have far {p : Word n} (hl : K ≤ hammingDist p x) :
      64 * (1 + t) ≤ hammingDist p x * t :=
    hK.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) ht.le)
  constructor
  · intro p hp
    have hk : 2 ≤ (hammingDist p x : ℝ) := by exact_mod_cast hp
    have hc := competitor_bound hρ x p
    constructor
    · refine hc.trans (relative_near (by positivity) ht ?_)
      rw [inv_pow, Real.sq_sqrt (by positivity), inv_mul_le_iff₀ (by positivity)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (show 1 + 2 * t ≤ 1 + hammingDist p x * t by gcongr) (by linarith))
      change u ≤ t at hu
      nlinarith [mul_le_mul_of_nonneg_right hu' ht.le]
    · intro hl
      refine hc.trans (relative_power (by positivity) ht (by norm_num) ?_)
      rw [inv_pow, Real.sq_sqrt (by positivity), inv_mul_le_iff₀ (by positivity)]
      linarith only [far hl, ht]
  · intro p hp
    have hk : 2 ≤ (hammingDist p x : ℝ) := by exact_mod_cast hp
    have hc := quick_norm_bound hρ x p
    have hr := relative_quick_norm hk ht
    constructor
    · rcases lt_or_ge t 1 with h | h
      · have hg := quick_gradient_bound hρ h x p hp
        have he : exp (ρ / 3) = exp (t / 3) ^ n := by
          rw [← exp_nat_mul]
          unfold t
          congr 1
          field_simp
        rw [he, ← mul_pow] at hg
        refine hg.trans (relative_near (by positivity) ht ?_)
        rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), sq, ← exp_add,
          show t / 3 + t / 3 = 2 * t / 3 by ring, mul_right_comm,
          mul_inv_le_iff₀ (by positivity)]
        change u ≤ t at hu
        refine le_trans (mul_le_mul_of_nonneg_right (exp_two_thirds ht.le h.le)
          (by positivity : 0 ≤ 1 + t)) ?_
        change (1 + t) * (1 + t) ≤ (1 - u / 10) * (1 + 7 / 2 * t)
        nlinarith [mul_le_mul_of_nonneg_right hu ht.le, mul_le_mul_of_nonneg_right h.le ht.le]
      · refine hc.trans (relative_near (by positivity) ht (hr.trans ?_))
        rw [div_le_iff₀ (by positivity)]
        refine le_trans (b := (19 / 20) * (1 + 4 * (hammingDist p x * t))) ?_
          (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        nlinarith [mul_le_mul_of_nonneg_right hk ht.le]
    · intro hl
      refine hc.trans (relative_power (by positivity) ht (by norm_num) (hr.trans ?_))
      rw [div_le_iff₀ (by positivity)]
      linarith only [far hl, ht]

theorem hamming_ball_card (hn : 0 < n) (x : Word n) (K : ℕ) :
    (Finset.univ.filter fun p : Word n => hammingDist p x < K).card ≤ K * n ^ K := by
  let diff (p : Word n) := Finset.univ.filter fun i => p i ≠ x i
  let sets := fun k => Finset.powersetCard k (Finset.univ : Finset (Fin n))
  refine le_trans (b := ((Finset.range K).biUnion sets).card)
    (Finset.card_le_card_of_injOn diff ?_ ?_) ?_
  · intro p hp
    exact Finset.mem_biUnion.mpr ⟨hammingDist p x, Finset.mem_range.mpr
      (Finset.mem_filter.mp hp).2, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
  · intro p _ q _ he
    funext i
    have h : p i ≠ x i ↔ q i ≠ x i := by
      simpa [diff] using (show i ∈ diff p ↔ i ∈ diff q by rw [he])
    cases hp : p i <;> cases hq : q i <;> cases hx : x i <;> simp_all
  · refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _ ∈ Finset.range K, n ^ K := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [show sets k = _ from rfl, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        exact (Nat.choose_le_pow n k).trans (Nat.pow_le_pow_right hn (Finset.mem_range.mp hk).le)
      _ = K * n ^ K := by simp

theorem TestBound.union {F : Word n → Event n} {x : Word n} {K : ℕ} {u : ℝ}
    (h : TestBound F x ρ K u) (hn : 0 < n) (hK : K ≤ n) :
    prob ρ (fun y z => ∃ p, 2 ≤ hammingDist p y ∧ F p y z) x ≤
      ((n : ℝ) ^ (K + 1) * exp (-(u / 20)) ^ n + (1 / 2 : ℝ) ^ n) * genieScale n (ρ / n) := by
  let S := Finset.univ.filter fun p : Word n => hammingDist p x < K
  let E := fun p => {s : Sample n | 2 ≤ hammingDist p x ∧ F p x (data ρ x s)}
  let G := fun p => {s : Sample n | K ≤ hammingDist p x ∧ s ∈ E p}
  have hu : {s : Sample n | ∃ p, 2 ≤ hammingDist p x ∧ F p x (data ρ x s)} ⊆
      (⋃ p ∈ S, E p) ∪ ⋃ p, G p := by
    rintro s ⟨p, hp, hs⟩
    rcases lt_or_ge (hammingDist p x) K with hd | hd
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩, hp, hs⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨p, hd, hp, hs⟩)
  refine le_trans (measureReal_mono hu) ((measureReal_union_le _ _).trans ?_)
  rw [add_mul]
  refine add_le_add ((measureReal_biUnion_finset_le S E).trans ?_)
    ((measureReal_iUnion_fintype_le G).trans ?_)
  · have he (p) : (law n).real (E p) ≤ exp (-(u / 20)) ^ n * genieScale n (ρ / n) := by
      by_cases hp : 2 ≤ hammingDist p x
      · exact (measureReal_mono fun _ hs => hs.2).trans (h p hp).1
      · simp [E, hp]; unfold genieScale; positivity
    refine (Finset.sum_le_sum (fun p _ => he p)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    have hs : (S.card : ℝ) ≤ (n : ℝ) ^ (K + 1) := by
      exact_mod_cast (hamming_ball_card hn x K).trans
        ((Nat.mul_le_mul_right _ hK).trans_eq (pow_succ' n K).symm)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (by positivity))
      (by unfold genieScale; positivity)
  · have hg (p) : (law n).real (G p) ≤ (1 / 4 : ℝ) ^ n * genieScale n (ρ / n) := by
      by_cases hp : K ≤ hammingDist p x ∧ 2 ≤ hammingDist p x
      · exact (measureReal_mono fun _ hs => hs.2.2).trans ((h p hp.2).2 hp.1)
      · have he : G p = ∅ := Set.eq_empty_of_forall_notMem fun _ hs => hp ⟨hs.1, hs.2.1⟩
        rw [he, measureReal_empty]; unfold genieScale; positivity
    refine (Finset.sum_le_sum (fun p _ => hg p)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat, ← mul_pow]
    norm_num

theorem cutoff_four (n : ℕ) : (4 : ℝ) ≤ Complexity.cutoff n := by
  exact_mod_cast (show 4 ≤ Complexity.cutoff n from le_max_left _ _)

theorem cutoff_tendsto : Tendsto (fun n => (Complexity.cutoff n : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (f := fun n : ℕ => (log n) ^ (1 / 10 : ℝ)) ?_
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  intro n
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))

theorem cutoff_growth (d : ℕ) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ n in atTop, A * (Complexity.cutoff n : ℝ) ^ d ≤ n := by
  have h := ((isLittleO_log_rpow_rpow_atTop d (by norm_num : (0 : ℝ) < 1)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound
      (show 0 < (A * 2 ^ d)⁻¹ by positivity)
  filter_upwards [h, (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop 2)] with n hn hl
  change 2 ≤ log n at hl
  have hl' : 1 ≤ log n := by linarith
  simp only [Function.comp_apply, Real.rpow_natCast, Real.rpow_one,
    Real.norm_of_nonneg (by positivity : 0 ≤ log n ^ d), Real.norm_natCast] at hn
  have hj : (Complexity.cutoff n : ℝ) ≤ 2 * log n := by
    have hu := Nat.ceil_lt_add_one (by positivity : 0 ≤ (log n) ^ (1 / 10 : ℝ))
    have hv := Real.rpow_le_self_of_one_le hl' (by norm_num : (1 : ℝ) / 10 ≤ 1)
    rw [Complexity.cutoff, Nat.cast_max, max_le_iff]
    constructor <;> norm_num <;> linarith
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hj d) hA.le) ?_
  rw [mul_pow, ← mul_assoc]
  exact (le_inv_mul_iff₀ (by positivity)).mp hn

theorem log_le_cutoff (hn : 0 < n) : log n ≤ (Complexity.cutoff n : ℝ) ^ 10 := by
  have h : 0 ≤ log n := Real.log_nonneg (by exact_mod_cast hn)
  have h' : (log n) ^ (1 / 10 : ℝ) ≤ (Complexity.cutoff n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h' 10)
  rw [← Real.rpow_mul_natCast h]
  norm_num

theorem above_start (hn : 0 < n) (hr : start n ≤ ρ) :
    (Complexity.cutoff n : ℝ)⁻¹ ≤ ρ / n := by
  rw [le_div_iff₀ (by positivity), mul_comm, ← div_eq_mul_inv]
  exact (le_max_right _ _).trans hr

theorem start_eventually :
    ∀ᶠ n in atTop, start n = (n : ℝ) / Complexity.cutoff n := by
  filter_upwards [eventually_gt_atTop 0, cutoff_growth 10 (by norm_num : (0 : ℝ) < 1)]
    with n hn hj
  have hj0 : (0 : ℝ) < Complexity.cutoff n := by linarith [cutoff_four n]
  refine max_eq_right ((le_div_iff₀ hj0).mpr ?_)
  have hs : (Complexity.cutoff n : ℝ) ≤ (n : ℝ) ^ (1 / 10 : ℝ) := by
    apply (pow_le_pow_iff_left₀ hj0.le (by positivity) (by decide : 10 ≠ 0)).mp
    rw [← rpow_mul_natCast (by positivity)]
    norm_num at hj ⊢
    exact hj
  refine (mul_le_mul_of_nonneg_left hs (by positivity :
    0 ≤ (n : ℝ) ^ (9 / 10 : ℝ))).trans_eq ?_
  rw [← Real.rpow_add (by positivity)]
  norm_num

theorem test_factor_rate (hn : 0 < n) {j : ℕ} (hj : 4 ≤ (j : ℝ))
    (hl : log n ≤ (j : ℝ) ^ 10) (hsize : 6000 * (j : ℝ) ^ 12 ≤ n)
    {u : ℝ} (hu : (j : ℝ)⁻¹ ≤ u) (hu' : u ≤ 1 / 2) :
    128 * j ≤ n ∧
      (n : ℝ) ^ (128 * j + 1) * exp (-(u / 20)) ^ n + (1 / 2 : ℝ) ^ n ≤
        exp (-(n : ℝ) * u / 40) * (2 / (n : ℝ) ^ 2) := by
  have hj1 : 1 ≤ (j : ℝ) := by linarith
  have hj0 : 0 < (j : ℝ) := by linarith
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hl0 := Real.log_nonneg hn1
  have hj' := le_self_pow₀ hj1 (show 12 ≠ 0 by decide)
  constructor
  · exact_mod_cast (by linarith : 128 * (j : ℝ) ≤ n)
  have he : (1 / 2 : ℝ) ≤ exp (-(u / 20)) :=
    le_trans (by linarith) (Real.add_one_le_exp _)
  have hs : (1 / 2 : ℝ) ^ n ≤
      (n : ℝ) ^ (128 * j + 1) * exp (-(u / 20)) ^ n :=
    (pow_le_pow_left₀ (by norm_num) he n).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hn1))
  have ha : (128 * (j : ℝ) + 3) * log n * (40 * j) ≤ n := by
    calc
      _ ≤ (131 * (j : ℝ)) * (j : ℝ) ^ 10 * (40 * j) := by gcongr; linarith
      _ = 5240 * (j : ℝ) ^ 12 := by ring
      _ ≤ n := by linarith [show (0 : ℝ) ≤ (j : ℝ) ^ 12 by positivity]
  have hb : (n : ℝ) ^ (128 * j + 1) * exp (-(u / 20)) ^ n ≤
      exp (-(n : ℝ) * u / 40) / (n : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity), ← Real.log_le_log_iff (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_pow, log_exp, log_pow, log_exp]
    push_cast
    apply (mul_le_mul_iff_left₀ hj0).mp
    linarith only [ha, mul_le_mul_of_nonneg_left
      ((inv_le_iff_one_le_mul₀ hj0).mp hu) (Nat.cast_nonneg n)]
  exact (add_le_add hb (hs.trans hb)).trans_eq (by ring)

theorem two_tests_rate (hn : 0 < n) (hρ : 0 < ρ) {u : ℝ}
    (hu : (Complexity.cutoff n : ℝ)⁻¹ ≤ u) (ht : u ≤ ρ / n) (hu' : u ≤ 1 / 2)
    (hsize : 6000 * (Complexity.cutoff n : ℝ) ^ 12 ≤ n) (x : Word n) :
    let R := exp (-(n : ℝ) * u / 40) * (2 / (n : ℝ) ^ 2 * genieScale n (ρ / n))
    prob ρ (multi ρ) x ≤ R ∧ prob ρ (quickBad ρ) x ≤ R ∧
      (1 / 2 : ℝ) ^ n * genieScale n (ρ / n) ≤ R := by
  let j := Complexity.cutoff n
  have hj : (4 : ℝ) ≤ j := cutoff_four _
  have hj0 : (0 : ℝ) < j := by linarith
  have hpos : 0 < ρ / n := by positivity
  have h1 := (inv_le_iff_one_le_mul₀ hj0).mp (hu.trans ht)
  have hK : 64 * (1 + ρ / n) ≤ ((128 * j : ℕ) : ℝ) * (ρ / n) := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hj hpos.le]
  obtain ⟨h, h'⟩ := high_test_bounds hn hρ x ht hu' hK
  obtain ⟨hkn, hb⟩ := test_factor_rate hn hj (log_le_cutoff hn) hsize hu hu'
  have hscale := mul_le_mul_of_nonneg_right hb (show 0 ≤ genieScale n (ρ / n) by
    unfold genieScale; positivity)
  rw [mul_assoc (exp _)] at hscale
  exact ⟨(h.union hn hkn).trans hscale, (h'.union hn hkn).trans hscale,
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
      (by unfold genieScale; positivity)).trans hscale⟩

theorem two_tests (hn : 0 < n) (hρ : 0 < ρ) (hr : start n ≤ ρ)
    (hsize : 6000 * (Complexity.cutoff n : ℝ) ^ 12 ≤ n) (x : Word n) :
    let R := 2 / (n : ℝ) ^ 2 * genieScale n (ρ / n)
    prob ρ (multi ρ) x ≤ R ∧ prob ρ (quickBad ρ) x ≤ R ∧
      (1 / 2 : ℝ) ^ n * genieScale n (ρ / n) ≤ R := by
  have hu : (Complexity.cutoff n : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]; gcongr; linarith [cutoff_four n]
  obtain ⟨hm, hq, hs⟩ := two_tests_rate hn hρ le_rfl (above_start hn hr) hu hsize x
  have h : exp (-(n : ℝ) * (Complexity.cutoff n : ℝ)⁻¹ / 40) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_div]; exact neg_nonpos.mpr (by positivity))
  have hle := mul_le_of_le_one_left
    (show 0 ≤ 2 / (n : ℝ) ^ 2 * genieScale n (ρ / n) by unfold genieScale; positivity) h
  exact ⟨hm.trans hle, hq.trans hle, hs.trans hle⟩

theorem small_relative_mul {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, 0 < ρ →
      (n : ℝ) * (2 / (n : ℝ) ^ 2 * genieScale n (ρ / n)) ≤ ε * g n ρ := by
  have hc := genieConstant_pos
  filter_upwards [eventually_gt_atTop 0, (Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop (2 / (ε * genieConstant)))] with n hn hsize
  intro ρ hρ
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (genie_lower hn hρ) hε.le)
  rw [← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold genieScale; positivity)
  change 2 / (ε * genieConstant) ≤ √n at hsize
  rw [div_le_iff₀ (by positivity)] at hsize
  field_simp
  have h := mul_le_mul_of_nonneg_right hsize (Real.sqrt_nonneg n)
  rw [mul_right_comm (√n), Real.mul_self_sqrt (by positivity)] at h
  linarith only [h]

theorem small_relative {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, 0 < ρ →
      2 / (n : ℝ) ^ 2 * genieScale n (ρ / n) ≤ ε * g n ρ := by
  filter_upwards [eventually_ge_atTop 1, small_relative_mul hε] with n hn h
  intro ρ hρ
  exact (le_mul_of_one_le_left (by unfold genieScale; positivity)
    (show 1 ≤ (n : ℝ) by exact_mod_cast hn)).trans (h ρ hρ)

def spectralBad (ρ : ℝ) : Event n := fun x z =>
  ¬(Spectral.UniformGeometry (normalized z.1) (Complexity.cutoff n) (delta n) (theta n) ∧
    ‖Spectral.residual (normalized z.1) (scaled ρ z.2) x‖ ≤ Complexity.cutoff n)

/-! ### Spectral scales and the Gaussian exceptional set -/

theorem cutoff_rpow_large {d : ℝ} (hd : 0 < d) (b : ℝ) :
    ∀ᶠ n in atTop, b ≤ (Complexity.cutoff n : ℝ) ^ d :=
  ((tendsto_rpow_atTop hd).comp cutoff_tendsto).eventually (eventually_ge_atTop b)

/-- All the finite deterministic side conditions are automatic at the
specified cutoffs. No list length is supplied by a probabilistic hypothesis. -/
theorem spectral_sizes :
    ∀ᶠ n in atTop, Spectral.Sizes n (Complexity.cutoff n) (delta n) (theta n)
      (Spectral.rounds n (Complexity.cutoff n)) := by
  filter_upwards [eventually_gt_atTop 0, cutoff_growth 6 (by norm_num : (0 : ℝ) < 9),
    cutoff_rpow_large (by norm_num : (0 : ℝ) < 7 / 16) 1000,
    cutoff_rpow_large (by norm_num : (0 : ℝ) < 1 / 24) 1000001] with n hn hg hs ht
  let j := (Complexity.cutoff n : ℝ)
  have hj : 1 ≤ j := le_trans (by norm_num) (cutoff_four n)
  have hj0 : 0 < j := by linarith
  have hd : 0 < delta n := Real.rpow_pos_of_pos hj0 _
  refine Spectral.sizes_of_slack hn (Nat.cast_pos.mp hj0) hd
    (Real.rpow_le_one_of_one_le_of_nonpos hj (by norm_num)) ?_ ?_ ?_ ?_
  · rw [Real.le_sqrt (by positivity) (by positivity : (0 : ℝ) ≤ n), mul_pow, ← pow_mul]
    norm_num
    exact hg
  · calc
      _ ≤ j ^ (7 / 16 : ℝ) * √j := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
      _ = j * delta n ^ 2 := by
        change _ = j * (j ^ (-(1 / 32 : ℝ))) ^ 2
        rw [sqrt_eq_rpow, ← rpow_add hj0, ← rpow_mul_natCast hj0.le, mul_comm j,
          ← rpow_add_one hj0.ne']
        norm_num
  · rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hj (by norm_num)
  · have hpos : 0 < theta n := Real.rpow_pos_of_pos hj0 _
    calc
      _ < j ^ (1 / 24 : ℝ) * theta n :=
        mul_lt_mul_of_pos_right (lt_of_lt_of_le (by norm_num) ht) hpos
      _ = delta n ^ 4 := by
        change j ^ (1 / 24 : ℝ) * j ^ (-(1 / 6 : ℝ)) = (j ^ (-(1 / 32 : ℝ))) ^ 4
        rw [← rpow_add hj0, ← rpow_mul_natCast hj0.le]
        norm_num

theorem opCutoff_facts (n : ℕ) :
    opCutoff n ^ 4 = tailStart n ∧ delta n * opCutoff n ^ 8 = 1 ∧
      opCutoff n ^ 2 ≤ Complexity.cutoff n := by
  have hj := cutoff_four n
  have hj0 : 0 < (Complexity.cutoff n : ℝ) := by linarith
  unfold opCutoff delta tailStart
  refine ⟨?_, ?_, ?_⟩
  · rw [← rpow_mul_natCast hj0.le]; norm_num
  · rw [← rpow_mul_natCast hj0.le, ← rpow_add hj0]; norm_num
  · rw [← rpow_mul_natCast hj0.le]
    exact rpow_le_self_of_one_le (by linarith) (by norm_num)

def frameFailure (n : ℕ) : Set (Fin n → Tail.Vec n) :=
  {H | ¬∀ W, Spectral.Thin ((√n)⁻¹ • GaussianTails.channel H) (Complexity.cutoff n) W →
    Spectral.SparseFrames W (theta n) (Complexity.cutoff n)}

theorem dimension_decay {m : ℕ} {t : ℝ} (hn : 0 < n)
    (hl : log n ≤ (m : ℝ) / 2) (hm : 2 * n * t ≤ (m : ℝ) ^ 2) :
    ((n : ℝ) * (exp (1 / 2) * (1 / 16)) ^ m) ^ m ≤ exp (-(n : ℝ) * t) := by
  have he : 2 ≤ log 16 := by
    rw [le_log_iff_exp_le (by norm_num), show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  rw [← log_le_log_iff (by positivity) (by positivity), log_pow,
    log_mul (by positivity) (by positivity), log_pow, log_mul (by positivity) (by positivity),
    log_div one_ne_zero (by norm_num), log_one, log_exp, log_exp]
  linarith only [hm, mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_left he (sq_nonneg (m : ℝ)), sq_nonneg (m : ℝ)]

theorem frame_entropy {m J : ℕ} {t θ : ℝ}
    (ht : 1000000000000 ≤ t) (hj : (J : ℝ) = t ^ 12) (hθ : θ = (t ^ 2)⁻¹)
    (hm : (m : ℝ) * t ^ 6 ≤ 2 * n) (hjn : J ≤ n) :
    (2 : ℝ) ^ n * (((1 + 2 / (θ / 64)) ^ (3 * m)) ^ J *
      (4 * exp (-(n : ℝ) * θ ^ 2 / 1000000)) ^ J) ≤ exp (-(n : ℝ) * t) := by
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hlog : log (1 + 2 / (θ / 64)) ≤ 130 * t := by
    refine (Real.log_le_log (by positivity) (show 1 + 2 / (θ / 64) ≤ 129 * t ^ 2 by
      rw [hθ, show 2 / ((t ^ 2)⁻¹ / 64) = 128 * t ^ 2 by field_simp; ring]
      linarith only [one_le_pow₀ ht1 (n := 2)])).trans ?_
    rw [log_mul (by norm_num) (by positivity), log_pow]
    push_cast
    linarith only [ht1, log_le_sub_one_of_pos ht0,
      log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 129)]
  have hdim : (J : ℝ) * m * t ≤ 2 * n * t ^ 7 := by
    rw [hj]
    linarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ t ^ 7 by positivity)]
  have hscale : (J : ℝ) * θ ^ 2 = t ^ 8 := by rw [hj, hθ]; field_simp
  have h1 : (n : ℝ) ≤ n * t ^ 7 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ ht1)
  have h2 := mul_le_mul_of_nonneg_left (le_self_pow₀ ht1 (show 7 ≠ 0 by decide))
    (Nat.cast_nonneg n)
  have h3 := mul_le_mul_of_nonneg_left ht (show (0 : ℝ) ≤ n * t ^ 7 by positivity)
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_pow,
    log_mul (by positivity) (by positivity), log_exp, log_exp]
  push_cast
  linarith only [h1, h2, h3, hdim, show (J : ℝ) ≤ n by exact_mod_cast hjn,
    Nat.cast_nonneg (α := ℝ) n,
    congrArg (fun a : ℝ => a * n) hscale,
    mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ J * m by positivity),
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2))
      (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4))
      (Nat.cast_nonneg J)]

/-- The auxiliary scale is `t = J^(1/12)`. The row-deletion bound is
applied at the larger cutoff `256 √n / t^10`, to cover weak frames without
conditioning on the dimension or selecting a measurable singular basis. -/
theorem frame_bound (hn : 0 < n) {t : ℝ} (ht : 1000000000000 ≤ t)
    (hj : (Complexity.cutoff n : ℝ) = t ^ 12) (hθ : theta n = (t ^ 2)⁻¹)
    (hs : tailStart n ≤ t) (hsize : 1000000 * (Complexity.cutoff n : ℝ) ^ 12 ≤ n) :
    (GaussianTails.rows n n).real (frameFailure n) ≤ (tailStart n)⁻¹ ^ n := by
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have big (d : ℕ) (hd : d ≤ 144) : 1000000 * t ^ d ≤ n := by
    rw [hj, ← pow_mul] at hsize
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1 hd) (by norm_num)).trans hsize
  have large (d : ℕ) (hd : d ≤ 144) : 2 * t ^ d ≤ n :=
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)).trans (big d hd)
  let m := ⌈(n : ℝ) / t ^ 6⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hmn : m ≤ n := Nat.ceil_le.mpr
    (div_le_self (by positivity) (one_le_pow₀ ht1))
  have hm₁ : (n : ℝ) ≤ m * t ^ 6 := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have hm₂ : (m : ℝ) * t ^ 6 ≤ 2 * n := by
    have h : (m : ℝ) < (n : ℝ) / t ^ 6 + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ (by positivity)] at h
    linarith only [h, large 6 (by decide), Nat.cast_nonneg (α := ℝ) n]
  have hml : log n ≤ (m : ℝ) / 2 := by
    have hl := log_le_cutoff hn
    rw [hj, ← pow_mul] at hl
    refine (mul_le_mul_iff_left₀ (by positivity : 0 < t ^ 6)).mp ?_
    have hu : log n * t ^ 6 ≤ t ^ 126 :=
      (mul_le_mul_of_nonneg_right hl (by positivity)).trans_eq (pow_add t (12 * 10) 6).symm
    linarith only [hu, large 126 (by decide), hm₁]
  have hms : 2 * n * t ≤ (m : ℝ) ^ 2 := by
    have h₁ : 2 * t ^ 7 ≤ (m : ℝ) := by
      refine (mul_le_mul_iff_left₀ (by positivity : 0 < t ^ 6)).mp ?_
      linarith only [large 13 (by decide), hm₁]
    linarith only [mul_le_mul_of_nonneg_right hm₁ ht0.le,
      mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg m)]
  have hθ0 : 0 < theta n := by rw [hθ]; positivity
  have hθ1 : theta n ≤ 1 := by rw [hθ]; exact inv_le_one_of_one_le₀ (one_le_pow₀ ht1)
  have hjn : Complexity.cutoff n ≤ n :=
    Nat.cast_le.mp (hj.le.trans (by linarith only [large 12 (by decide), hn1]))
  have hj' : (Complexity.cutoff n : ℝ) ≤ n * theta n ^ 2 / 1000000 := by
    rw [hj, hθ]
    field_simp
    linarith only [big 16 (by decide)]
  let κ := √n * 256 / t ^ 10
  have ha : √n * (2 * (Complexity.cutoff n : ℝ)⁻¹) < κ * (theta n / 64) := by
    rw [hj, hθ]
    unfold κ
    field_simp
    norm_num
  have hκ : √n * κ < m * (1 / 16) := by
    unfold κ
    rw [← mul_div_assoc, ← mul_assoc, Real.mul_self_sqrt (by positivity)]
    have hp : 4096 < t ^ 4 :=
      lt_of_lt_of_le (by linarith : 4096 < t) (le_self_pow₀ ht1 (by decide))
    field_simp
    linarith only [hm₁, mul_lt_mul_of_pos_left hp (by positivity : 0 < (m : ℝ) * t ^ 6)]
  refine (Spectral.sparse_failure hn (by unfold κ; positivity : 0 < κ) ha hθ0 hθ1 hj'
    hm hmn hκ).trans ((add_le_add (dimension_decay hn hml hms)
      (frame_entropy ht hj hθ hm₂ hjn)).trans ?_)
  have hs0 : 0 < tailStart n := by rw [tailStart, hj]; positivity
  rw [← two_mul, ← Real.log_le_log_iff (by positivity) (by positivity), log_mul (by norm_num)
    (by positivity), log_exp, log_pow, log_inv]
  linarith only [hn1, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2),
    mul_le_mul_of_nonneg_left ((log_le_sub_one_of_pos hs0).trans (sub_le_sub hs le_rfl))
      (Nat.cast_nonneg n)]

theorem frame_failure :
    ∀ᶠ n in atTop, (GaussianTails.rows n n).real (frameFailure n) ≤ (tailStart n)⁻¹ ^ n := by
  filter_upwards [eventually_gt_atTop 0, cutoff_growth 12 (by norm_num : (0 : ℝ) < 1000000),
    cutoff_rpow_large (by norm_num : (0 : ℝ) < 1 / 12) 1000000000000] with n hn hs ht
  have hj : 1 ≤ (Complexity.cutoff n : ℝ) := le_trans (by norm_num) (cutoff_four _)
  refine frame_bound hn ht ?_ ?_ (Real.rpow_le_rpow_of_exponent_le hj (by norm_num)) hs
  · rw [← Real.rpow_mul_natCast (by positivity)]; norm_num
  · rw [theta, ← Real.rpow_mul_natCast (by positivity), Real.rpow_neg (by positivity)]; norm_num

theorem spectral_failure (hn : 8 ≤ n) (hρ : 0 < ρ) (hr : (Complexity.cutoff n : ℝ)⁻¹ ≤ ρ / n)
    (hR : 1024 ≤ opCutoff n) (x : Word n) :
    prob ρ (spectralBad ρ) x ≤ (GaussianTails.rows n n).real (frameFailure n) +
      3 * (tailStart n)⁻¹ ^ n := by
  let j := (Complexity.cutoff n : ℝ)
  let R := opCutoff n
  let δ := delta n
  let U := {H : Fin n → Tail.Vec n | √n * R < ‖GaussianTails.channel H‖ ∨
    ∃ W ∈ Spectral.planes n, ∃ v ∈ W, ‖GaussianTails.channel H v‖ < √n * (8 * R * δ) * ‖v‖}
  let N := {w : Tail.Vec n | n * j ≤ ‖w‖ ^ 2}
  have hn0 : 0 < n := by omega
  have hj1 : 1 ≤ j := le_trans (by norm_num) (cutoff_four n)
  have hj0 : 0 < j := by linarith
  have hd : 0 < δ := rpow_pos_of_pos hj0 _
  obtain ⟨ht, hδ, hJ⟩ := opCutoff_facts n
  have hU : (GaussianTails.rows n n).real U ≤ 2 * (tailStart n)⁻¹ ^ n := by
    rw [← ht]
    exact GaussianTails.plane_failure _ (Spectral.planes_card hn0) (Spectral.planes_rank hn)
      hR hd hδ
  have hN : (stdGaussian (Tail.Vec n)).real N ≤ (tailStart n)⁻¹ ^ n := by
    rw [← ht]
    exact GaussianTails.large_noise n hR hJ
  refine le_trans (event_bound ((rows_law n).prod (noise_law n))
    (V := ((frameFailure n ∪ U) ×ˢ Set.univ) ∪ (Set.univ ×ˢ N)) ?_) ?_
  · rintro ⟨H, w⟩ hf
    by_cases hm : euclideanRows H ∈ frameFailure n ∪ U
    · exact Or.inl ⟨hm, trivial⟩
    by_cases hw : WithLp.toLp 2 w ∈ N
    · exact Or.inr ⟨trivial, hw⟩
    exfalso
    apply hf
    have hnorm : ‖GaussianTails.channel (euclideanRows H)‖ ≤ √n * R :=
      le_of_not_gt fun h => hm (.inr (.inl h))
    have hsmall : 6 * δ ≤ 1 := by
      have h6 : 6 ≤ opCutoff n ^ 8 :=
        (le_trans (by norm_num) hR).trans (le_self_pow₀ (by linarith) (by decide))
      rw [mul_comm, ← hδ]
      exact mul_le_mul_of_nonneg_left h6 hd.le
    have hk : 2 * j⁻¹ ≤ δ := by
      refine (mul_le_mul_of_nonneg_right (show 2 ≤ opCutoff n by linarith)
        (inv_nonneg.mpr hj0.le)).trans ?_
      change j ^ (1 / 256 : ℝ) * j⁻¹ ≤ _
      rw [← rpow_neg_one, ← rpow_add hj0]
      exact rpow_le_rpow_of_exponent_le hj1 (by norm_num)
    constructor
    · refine Spectral.geometry_of_plane_gain (le_trans (by norm_num) hR)
        (le_of_sq_le_sq (hJ.trans_eq (Real.sq_sqrt (Nat.cast_nonneg _)).symm) (by positivity))
        ?_ hd hsmall hk ?_ (not_not.mp fun h => hm (.inl h))
      · change ‖(√n)⁻¹ • GaussianTails.channel (euclideanRows H)‖ ≤ _
        rwa [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
      · intro W hW v hv
        change _ ≤ ‖(√n)⁻¹ • GaussianTails.channel (euclideanRows H) v‖
        rw [norm_smul, Real.norm_of_nonneg (by positivity), le_inv_mul_iff₀ (by positivity),
          ← mul_assoc]
        exact le_of_not_gt fun h => hm (.inr (.inr ⟨W, hW, v, hv, h⟩))
    · have hw' : cost ρ (data ρ x (H, w)) x ≤ ρ * j ^ 2 := by
        rw [truth_cost]
        have hnj : (n : ℝ) ≤ ρ * j := by
          rw [le_div_iff₀ (by positivity), inv_mul_eq_div] at hr
          exact (div_le_iff₀ hj0).mp hr
        exact (lt_of_not_ge hw).le.trans (by
          rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hnj hj0.le)
      rw [cost_residual hρ] at hw'
      exact le_of_sq_le_sq ((mul_le_mul_iff_right₀ hρ).mp hw') hj0.le
  · refine (measureReal_union_le _ _).trans ?_
    rw [measureReal_prod_prod, measureReal_prod_prod, probReal_univ, probReal_univ,
      mul_one, one_mul]
    linarith only [hU, hN, measureReal_union_le (μ := GaussianTails.rows n n) (frameFailure n) U]

def listBad (a : Plan) (ρ : ℝ) : Event n := fun x z =>
  if ρ / n < tailStart n then spectralBad ρ x z else x ∉ a.pinned n ρ z

def bad (a : Plan) (ρ : ℝ) : Event n := fun x z =>
  multi ρ x z ∨ quickBad ρ x z ∨ listBad a ρ x z

variable {a : Plan}

def SpectralComputation (ρ : ℝ) (D : Detector n) : Prop :=
  ∀ z, ‖normalized z.1‖ ≤ √(Complexity.cutoff n) →
    Spectral.Approximate (normalized z.1) (scaled ρ z.2) (Complexity.cutoff n)
      (theta n) (Spectral.rounds n (Complexity.cutoff n)) (D z)

theorem approximate_ml (hρ : 0 < ρ) (z : Observation n) (x : Word n)
    (h : ¬spectralBad ρ x z) {d : ℕ}
    (hs : Spectral.Sizes n (Complexity.cutoff n) (delta n) (theta n) d) {p : Word n}
    (hp : ‖normalized z.1‖ ≤ √(Complexity.cutoff n) →
      Spectral.Approximate (normalized z.1) (scaled ρ z.2) (Complexity.cutoff n) (theta n) d p) :
    IsML ρ z p := by
  obtain ⟨hg, hr⟩ := not_not.mp h
  have hopt := fun y => (cost_order hρ z _ _).mp (jointML_spec ρ z y)
  exact fun q => (cost_order hρ z _ _).mpr
    ((hp hg.exact_space.op).optimal hs hg hopt ((hopt x).trans hr) q)

theorem spectral_ml (hρ : 0 < ρ) (z : Observation n) (x p : Word n)
    (h : ¬spectralBad ρ x z) {d : ℕ}
    (hs : Spectral.Sizes n (Complexity.cutoff n) (delta n) (theta n) d) :
    IsML ρ z (Spectral.decode (normalized z.1) (scaled ρ z.2) p (Complexity.cutoff n)
      (theta n) d) :=
  approximate_ml hρ z x h hs fun _ => Spectral.decode_approximate _ _ _ _ _ _

theorem no_multi {p x : Word n} {z : Observation n} (h : ¬multi ρ x z)
    (hc : cost ρ z p ≤ cost ρ z x) : hammingDist p x ≤ 1 :=
  Nat.le_of_not_gt fun hd => h ⟨p, hd, hc⟩

/-- Pair comparisons remove the double-singleton ambiguity entirely on the
pinned branch: both the incumbent and the ML word are within one of truth. -/
theorem finish_ml {x p : Word n} {z : Observation n}
    (hm : ¬multi ρ x z) (hp : cost ρ z p ≤ cost ρ z x) :
    IsML ρ z (finish ρ z p) := by
  have h1 := no_multi hm hp
  have h2 := no_multi hm (jointML_spec ρ z x)
  have hd : hammingDist p (jointML n ρ z) ≤ 2 := by
    have ht := hammingDist_triangle p x (jointML n ρ z)
    rw [hammingDist_comm x] at ht
    omega
  intro q
  exact (chooseBest_le ρ z p _ (jointML n ρ z)
    (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩))).trans
      (jointML_spec ρ z q)

theorem high_certificate (hρ : 0 < ρ) (hr : start n ≤ ρ) (hq : SafeQuick a n ρ)
    (hs : Spectral.Sizes n (Complexity.cutoff n) (delta n) (theta n)
      (Spectral.rounds n (Complexity.cutoff n)))
    (x : Word n) (z : Observation n) (h : ¬bad a ρ x z) :
    let p := detector a n ρ z
    cost ρ z p ≤ cost ρ z x ∧ ∀ q, hammingDist p q ≤ 1 → cost ρ z p ≤ cost ρ z q := by
  have hm : ¬multi ρ x z := fun e => h (.inl e)
  have hl : ¬listBad a ρ x z := fun e => h (.inr (.inr e))
  have cert {p : Word n} (hp : IsML ρ z p) :
      cost ρ z p ≤ cost ρ z x ∧ ∀ q, hammingDist p q ≤ 1 → cost ρ z p ≤ cost ρ z q :=
    ⟨hp x, fun q _ => hp q⟩
  rw [detector, ite_eq_right hr.not_gt]
  cases hq' : a.quick n ρ z with
  | some p =>
    rcases hq z p hq' with hml | ⟨ht, hlocal⟩
    · exact cert hml
    · exact ⟨hlocal x (Nat.le_of_not_gt fun hd => h (.inr (.inl ⟨p, hd, ht⟩))), hlocal⟩
  | none =>
    by_cases ht : ρ / n < tailStart n
    · simp only [listBad, ht, ↓reduceIte] at hl ⊢
      exact cert (spectral_ml hρ z x _ hl hs)
    · simp only [listBad, ht, ↓reduceIte, not_not] at hl ⊢
      exact cert (finish_ml hm (chooseBest_le ρ z _ _ x (Finset.mem_insert_of_mem hl)))

theorem high_success (hρ : 0 < ρ) (hr : start n ≤ ρ) (hq : SafeQuick a n ρ)
    (hs : Spectral.Sizes n (Complexity.cutoff n) (delta n) (theta n)
      (Spectral.rounds n (Complexity.cutoff n)))
    (x : Word n) (z : Observation n) (h : ¬bad a ρ x z) :
    hammingDist (detector a n ρ z) x ≤ 1 ∧ cost ρ z (detector a n ρ z) ≤ cost ρ z x := by
  have hc := (high_certificate hρ hr hq hs x z h).1
  exact ⟨no_multi (fun e => h (.inl e)) hc, hc⟩

theorem high_exact (hρ : 0 < ρ) (hr : start n ≤ ρ) (hq : SafeQuick a n ρ)
    (hs : Spectral.Sizes n (Complexity.cutoff n) (delta n) (theta n)
      (Spectral.rounds n (Complexity.cutoff n)))
    (x : Word n) (z : Observation n) (h : ¬bad a ρ x z) (hc : ¬collision ρ x z) :
    IsML ρ z (detector a n ρ z) := by
  obtain ⟨hd, hl⟩ := high_certificate hρ hr hq hs x z h
  have hm : ¬multi ρ x z := fun e => h (.inl e)
  have hp : ¬multi ρ (detector a n ρ z) z := by
    by_cases he : detector a n ρ z = x
    · rwa [he]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    have heq := singleton_toggle (no_multi hm hd) i hi
    rw [heq] at hd ⊢
    exact fun e => hc ⟨i, hd, e⟩
  intro q
  exact (hl (jointML n ρ z) (by
    rw [hammingDist_comm]; exact no_multi hp (jointML_spec ρ z _))).trans (jointML_spec ρ z q)

/-! ### Uniform, not pointwise, risk comparison -/

def BelowStart (D : Family) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ ρ : ℝ, 0 < ρ → ρ < start n →
    B ρ (D n ρ) ≤ (1 + ε) * B_bit n ρ ∧ P ρ (D n ρ) ≤ (1 + ε) * P_ML n ρ

def NegligibleOn (regime : ℕ → ℝ → Prop) (E : ∀ n, ℝ → Event n) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ ρ : ℝ, 0 < ρ → start n ≤ ρ → regime n ρ →
    ∀ x, prob ρ (E n ρ) x ≤ ε * g n ρ

/-- Open statistical obligations. The tail input is a bound on absence of
truth from the underlying lists, not a risk or ML agreement assertion. -/
structure Estimates (a : Plan) : Prop where
  low : BelowStart a.low
  pinned : NegligibleOn (fun n ρ => tailStart n ≤ ρ / n)
    (fun n ρ x z => x ∉ a.pinned n ρ z)

structure Implementation (a : Plan) : Prop where
  measurable : ∀ n ρ, 0 < ρ → Measurable (detector a n ρ)
  quick : ∀ n ρ, 0 < ρ → start n ≤ ρ → SafeQuick a n ρ

theorem spectral_relative (hn : 0 < n) (hρ : 0 < ρ) (ht : ρ / n ≤ tailStart n)
    (hj : 8 ≤ tailStart n) :
    (tailStart n)⁻¹ ^ n ≤ (1 / 2 : ℝ) ^ n * genieScale n (ρ / n) := by
  have hj0 : 0 < tailStart n := by linarith
  refine relative_power (by positivity) (by positivity) (by norm_num) ?_
  rw [inv_pow, inv_mul_le_iff₀ (by positivity)]
  nlinarith only [hj, ht, mul_le_mul_of_nonneg_right hj hj0.le]

theorem spectral_negligible :
    NegligibleOn (fun n ρ => ρ / n < tailStart n) (fun _ => spectralBad) := by
  intro ε hε
  filter_upwards [eventually_ge_atTop 8, cutoff_growth 12 (by norm_num : (0 : ℝ) < 6000),
    cutoff_rpow_large (by norm_num : (0 : ℝ) < 1 / 256) 1024,
    cutoff_rpow_large (by norm_num : (0 : ℝ) < 1 / 64) 8,
    small_relative (by positivity : 0 < ε / 4), frame_failure] with n hn hsize hr ht hrel hf
  intro ρ hp hstart hlt x
  have hn0 : 0 < n := by omega
  have hs := (spectral_relative hn0 hp hlt.le ht).trans (two_tests hn0 hp hstart hsize x).2.2
  linarith only [hf, spectral_failure hn hp (above_start hn0 hstart) hr x, hs.trans (hrel ρ hp)]

theorem Estimates.high (h : Estimates a) :
    NegligibleOn (fun _ _ => True) (fun _ => bad a) := by
  intro ε hε
  have he : 0 < ε / 3 := by positivity
  filter_upwards [eventually_gt_atTop 0, cutoff_growth 12 (by norm_num : (0 : ℝ) < 6000),
    small_relative he, spectral_negligible _ he, h.pinned _ he] with n hn hsize hrel hs ht
  intro ρ hp hr _ x
  obtain ⟨hm, hq, _⟩ := two_tests hn hp hr hsize x
  have hl : prob ρ (listBad a ρ) x ≤ ε / 3 * g n ρ := by
    by_cases hlt : ρ / n < tailStart n
    · simpa only [prob, listBad, hlt, ↓reduceIte] using hs ρ hp hr hlt x
    · simpa only [prob, listBad, hlt, ↓reduceIte] using ht ρ hp hr (le_of_not_gt hlt) x
  refine (prob_or ρ (multi ρ) (fun y z => quickBad ρ y z ∨ listBad a ρ y z) x).trans ?_
  linarith only [hm, hq, hrel ρ hp, hl,
    prob_or ρ (quickBad ρ) (listBad a ρ) x]

theorem uniform_upper (imp : Implementation a) (est : Estimates a) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ρ : ℝ, 0 < ρ →
      B ρ (detector a n ρ) ≤ (1 + ε) * B_bit n ρ ∧
      P ρ (detector a n ρ) ≤ (1 + ε) * P_ML n ρ := by
  filter_upwards [eventually_gt_atTop 0, spectral_sizes, est.low ε hε, est.high ε hε]
    with n hn hs hl hh
  intro ρ hρ
  rcases lt_or_ge ρ (start n) with hr | hr
  · have he : detector a n ρ = a.low n ρ := by funext z; simp [detector, hr]
    rw [he]
    exact hl ρ hρ hr
  · obtain ⟨hb, hp⟩ := risk_comparison hn hρ (imp.measurable n ρ hρ) (hh ρ hρ hr trivial)
      (high_success hρ hr (imp.quick n ρ hρ hr) hs)
    have hg := g_le_B_bit hn hρ.le
    constructor
    · linarith only [hb, hg, mul_le_mul_of_nonneg_left hg hε.le]
    · linarith only [hp, mul_le_mul_of_nonneg_left (g_le_P_ML hn hρ.le) hε.le]

theorem uniform_sup (f : ℕ → ℝ → ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ ρ : ℝ, 0 < ρ → 0 ≤ f n ρ ∧ f n ρ ≤ ε) :
    Tendsto (fun n => ⨆ ρ : Set.Ioi (0 : ℝ), f n ρ) atTop (𝓝 0) := by
  let r : Set.Ioi (0 : ℝ) := ⟨1, Set.mem_Ioi.mpr zero_lt_one⟩
  let _ : Nonempty (Set.Ioi (0 : ℝ)) := ⟨r⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h (ε / 2) (half_pos hε)] with n hn
  have hu : ∀ ρ : Set.Ioi (0 : ℝ), f n ρ ≤ ε / 2 := fun ρ => (hn ρ ρ.2).2
  have hbd : BddAbove (Set.range fun ρ : Set.Ioi (0 : ℝ) => f n ρ) :=
    ⟨ε / 2, by rintro _ ⟨ρ, rfl⟩; exact hu ρ⟩
  have h0 := (hn r r.2).1.trans (le_ciSup hbd r)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  exact (ciSup_le hu).trans_lt (half_lt_self hε)

/-- Supremum corollary only: a real supremum alone does not assert boundedness. -/
def UniformRisk (D : Family) : Prop :=
  Tendsto (fun n => ⨆ ρ : Set.Ioi (0 : ℝ), B ρ (D n ρ) / B_bit n ρ - 1) atTop (𝓝 0) ∧
  Tendsto (fun n => ⨆ ρ : Set.Ioi (0 : ℝ), P ρ (D n ρ) / P_ML n ρ - 1) atTop (𝓝 0)

/-- One onset works for every positive SNR, with both denominators positive.
Unlike an unqualified real supremum, this rules out unbounded ratios. -/
def UniformRelativeRisk (D : Family) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ ρ : ℝ, 0 < ρ →
    (0 < B_bit n ρ ∧ 0 ≤ B ρ (D n ρ) / B_bit n ρ - 1 ∧ B ρ (D n ρ) / B_bit n ρ - 1 ≤ ε) ∧
    (0 < P_ML n ρ ∧ 0 ≤ P ρ (D n ρ) / P_ML n ρ - 1 ∧ P ρ (D n ρ) / P_ML n ρ - 1 ≤ ε)

theorem UniformRelativeRisk.suprema {D : Family} (h : UniformRelativeRisk D) : UniformRisk D := by
  constructor
  · refine uniform_sup (fun n ρ => B ρ (D n ρ) / B_bit n ρ - 1) fun ε hε => ?_
    filter_upwards [h ε hε] with n hn using fun ρ hρ => (hn ρ hρ).1.2
  · refine uniform_sup (fun n ρ => P ρ (D n ρ) / P_ML n ρ - 1) fun ε hε => ?_
    filter_upwards [h ε hε] with n hn using fun ρ hρ => (hn ρ hρ).2.2

theorem ratio_bounds {u v ε : ℝ} (hv : 0 < v) (hl : v ≤ u) (hu : u ≤ (1 + ε) * v) :
    0 ≤ u / v - 1 ∧ u / v - 1 ≤ ε := by
  rw [sub_nonneg, le_div_iff₀ hv, one_mul, sub_le_iff_le_add, div_le_iff₀ hv, add_comm ε]
  exact ⟨hl, hu⟩

/-- The denominators are proved positive from the actual genie risk. -/
theorem all_snr_of_estimates (imp : Implementation a) (est : Estimates a) :
    UniformRelativeRisk (detector a) := by
  intro ε hε
  filter_upwards [uniform_upper imp est ε hε, eventually_gt_atTop 0] with n hu hn
  intro ρ hρ
  have hb := (g_pos _ _).trans_le (g_le_B_bit hn hρ.le)
  have hp := (g_pos _ _).trans_le (g_le_P_ML hn hρ.le)
  have hm := imp.measurable n ρ hρ
  exact ⟨⟨hb, ratio_bounds hb (B_bit_le _ hm) (hu ρ hρ).1⟩,
    ⟨hp, ratio_bounds hp (P_ML_le _ hm) (hu ρ hρ).2⟩⟩

/-! ### Bounded high-SNR implementation -/

open BitFirst

def warm : Family := fun _ _ _ _ => true

theorem measurable_warm (n : ℕ) (ρ : ℝ) : Measurable (warm n ρ) := measurable_const

def initial : Family := fun n ρ => parallelDetector ρ (warm n ρ) true

theorem measurable_initial (n : ℕ) (ρ : ℝ) : Measurable (initial n ρ) :=
  measurable_parallelDetector _ (measurable_warm n ρ) _

/-! ### The bit-first rule below the spectral band

The two trajectories and the parallel candidate use only the training
rows. The final score uses the complementary rows, in physical units. -/

namespace Training

variable {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {A : Ω → Design m n} {v : Ω → Vec m}

abbrev State (m n : ℕ) := Vec n × Vec m × ℝ

def step (A : Design m n) (v : Vec m) (s w : ℝ) (d : State m n) : State m n :=
  let u := d.1 + applyAT A d.2.1
  let x := fun i => tanh (u i / d.2.2)
  let c := (∑ i, (1 - x i ^ 2)) / (m : ℝ)
  let r := v - applyA A x + (c / d.2.2) • d.2.1
  ((1 - w) • d.1 + w • x, (1 - w) • d.2.1 + w • r, (1 - w) * d.2.2 + w * (s⁻¹ + c))

def path (A : Design m n) (v : Vec m) (s w : ℝ) (t : ℕ) : State m n :=
  (step A v s w)^[t] (0, v, s⁻¹ + (n : ℝ) / m)

theorem measurable_path (hA : Measurable A) (hv : Measurable v) (s w : ℝ) (t : ℕ) :
    Measurable fun z => path (A z) (v z) s w t := by
  induction t with
  | zero => exact measurable_const.prodMk (hv.prodMk measurable_const)
  | succ t ih =>
    let d := fun z => path (A z) (v z) s w t
    let x := fun z i => tanh (((d z).1 i + applyAT (A z) (d z).2.1 i) / (d z).2.2)
    have hd : Measurable d := ih
    have hx : Measurable x := by
      unfold x applyAT
      simp_rw [Real.tanh_eq]
      fun_prop
    let c := fun z => (∑ i, (1 - x z i ^ 2)) / (m : ℝ)
    have hc : Measurable c := by unfold c; fun_prop
    have hr : Measurable fun z =>
        v z - applyA (A z) (x z) + (c z / (d z).2.2) • (d z).2.1 := by
      unfold applyA
      fun_prop
    simp only [path, Function.iterate_succ_apply']
    have hw : Measurable (fun _ : Ω => w) := measurable_const
    have hw' : Measurable (fun _ : Ω => 1 - w) := measurable_const
    exact ((hw'.smul hd.fst).add (hw.smul hx)).prodMk
      (((hw'.smul hd.snd.fst).add (hw.smul hr)).prodMk
        ((hw'.mul hd.snd.snd).add (hw.mul ((measurable_const (a := s⁻¹)).add hc))))

def words (A : Design m n) (v : Vec m) (s w : ℝ) (t : ℕ) :=
  Finset.univ.image fun i : Fin t => rounded (path A v s w (i.val + 1)).1

private theorem measurable_rounded {u : Ω → Vec n} (hu : Measurable u) :
    Measurable fun z => rounded (u z) :=
  Measurable.of_eval fun i => measurable_hard.comp ((measurable_pi_apply i).comp hu)

theorem measurable_words (hA : Measurable A) (hv : Measurable v) (s w : ℝ) (t : ℕ) :
    Measurable fun z => words (A z) (v z) s w t :=
  (measurable_of_finite (fun f : Fin t → Word n => Finset.univ.image f)).comp
    (Measurable.of_eval fun i => measurable_rounded (measurable_path hA hv s w (i.val + 1)).fst)

def proposals (A : Design m n) (v : Vec m) (s : ℝ) (J : ℕ) :
    Word n × Word n × Finset (Word n) :=
  let last := rounded (path A v s 0.65 (8 * J + 16)).1
  let S := words A v s 1 (6 * J + 8) ∪ words A v s 0.65 (8 * J + 16)
  let p := minimize (leastSquares A v) last S
  (last, candidate A v p (min J ⌈s ^ (1 / 4 : ℝ)⌉₊) (4 * J + 80), S)

def menu (A : Design m n) (v : Vec m) (s : ℝ) (J : ℕ) : Word n × Finset (Word n) :=
  let t := proposals A v s J
  (t.1, insert t.2.1 t.2.2)

theorem menu_card (A : Design m n) (v : Vec m) (s : ℝ) (J : ℕ) :
    (menu A v s J).2.card ≤ 14 * J + 25 := by
  have h (w : ℝ) (t : ℕ) : (words A v s w t).card ≤ t :=
    Finset.card_image_le.trans (by simp)
  have hs := (Finset.card_union_le _ _).trans
    (Nat.add_le_add (h 1 (6 * J + 8)) (h 0.65 (8 * J + 16)))
  simp only [menu, proposals]
  exact (Finset.card_insert_le _ _).trans ((Nat.add_le_add_right hs 1).trans (by omega))

theorem measurable_proposals (hA : Measurable A) (hv : Measurable v) (s : ℝ) (J : ℕ) :
    Measurable fun z => proposals (A z) (v z) s J := by
  have hl : Measurable fun z => rounded (path (A z) (v z) s 0.65 (8 * J + 16)).1 :=
    measurable_rounded (measurable_path hA hv s 0.65 (8 * J + 16)).fst
  have hs := (measurable_of_finite (fun p : Finset (Word n) × Finset (Word n) => p.1 ∪ p.2)).comp
    ((measurable_words hA hv s 1 (6 * J + 8)).prodMk (measurable_words hA hv s 0.65 (8 * J + 16)))
  have hf (q : Word n) : Measurable fun z => leastSquares (A z) (v z) q := by
    unfold leastSquares predict applyA
    fun_prop
  have hp := measurable_candidate hA hv (measurable_minimize hf hl hs)
    (min J ⌈s ^ (1 / 4 : ℝ)⌉₊) (4 * J + 80)
  exact hl.prodMk (hp.prodMk hs)

theorem measurable_menu (hA : Measurable A) (hv : Measurable v) (s : ℝ) (J : ℕ) :
    Measurable fun z => menu (A z) (v z) s J := by
  have h := measurable_proposals hA hv s J
  exact h.fst.prodMk ((measurable_of_finite (fun p : Word n × Finset (Word n) =>
    insert p.1 p.2)).comp h.snd)

def train (hm : m ≤ n) (ρ : ℝ) (z : Observation n) :=
  let s := ρ * m / n
  menu (unitDesign (fun i : Fin m => z.1 (Fin.castLE hm i)))
    (scaledData s (fun i : Fin m => z.2 (Fin.castLE hm i))) s (1 + Nat.clog 2 (Nat.clog 2 n))

def corrected (hm : m ≤ n) (ρ : ℝ) (z : Observation n) :=
  let s := ρ * m / n
  (proposals (unitDesign (fun i : Fin m => z.1 (Fin.castLE hm i)))
    (scaledData s (fun i : Fin m => z.2 (Fin.castLE hm i))) s (1 + Nat.clog 2 (Nat.clog 2 n))).2.1

theorem measurable_corrected (hm : m ≤ n) (ρ : ℝ) : Measurable (corrected hm ρ) := by
  unfold corrected
  refine (measurable_proposals ?_ ?_ _ _).snd.fst
  · unfold unitDesign; fun_prop
  · unfold scaledData; fun_prop

theorem corrected_mem (hm : m ≤ n) (ρ : ℝ) (z : Observation n) :
    corrected hm ρ z ∈ (train hm ρ z).2 := Finset.mem_insert_self _ _

abbrev score (m : ℕ) (ρ : ℝ) (z : Observation n) (last q : Word n) :=
  Validation.score m ρ z last q

def heldOut (hm : m ≤ n) (ρ : ℝ) : Detector n := fun z =>
  let u := train hm ρ z
  minimize (score m ρ z u.1) u.1 u.2

theorem measurable_heldOut (hm : m ≤ n) (ρ : ℝ) : Measurable (heldOut hm ρ) := by
  have ht : Measurable (train hm ρ) := by
    unfold train
    refine measurable_menu ?_ ?_ _ _
    · unfold unitDesign; fun_prop
    · unfold scaledData; fun_prop
  refine measurable_minimize (f := fun z => score m ρ z (train hm ρ z).1) ?_ ht.fst ht.snd
  intro q
  unfold score Validation.score
  exact Measurable.add (by unfold signal; fun_prop)
    (Measurable.ite (measurableSet_eq_fun measurable_const ht.fst) measurable_const measurable_const)

def soft (hm : m ≤ n) (ρ : ℝ) (t : ℕ) (z : Observation n) : Vec n :=
  let s := ρ * m / n
  (path (unitDesign (fun i : Fin m => z.1 (Fin.castLE hm i)))
    (scaledData s (fun i : Fin m => z.2 (Fin.castLE hm i))) s 1 (t + 1)).1

theorem measurable_soft (hm : m ≤ n) (ρ : ℝ) (t : ℕ) : Measurable (soft hm ρ t) := by
  unfold soft
  refine (measurable_path ?_ ?_ _ _ _).fst
  · unfold unitDesign; fun_prop
  · unfold scaledData; fun_prop

theorem soft_bound (hm : m ≤ n) (ρ : ℝ) (t : ℕ) (z : Observation n) (i : Fin n) :
    |soft hm ρ t z i| ≤ 1 := by
  simp only [soft, path, Function.iterate_succ_apply', step, sub_self, zero_smul, zero_add, one_smul]
  exact (Real.abs_tanh_lt_one _).le

theorem soft_mem (hm : m ≤ n) (ρ : ℝ) (t : ℕ) (z : Observation n)
    (ht : t < 6 * (1 + Nat.clog 2 (Nat.clog 2 n)) + 8) :
    rounded (soft hm ρ t z) ∈ (train hm ρ z).2 :=
  Finset.mem_insert_of_mem (Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_univ _, rfl⟩))

theorem heldOut_spec (hm : m ≤ n) (ρ : ℝ) {D : Detector n}
    (hD : ∀ z, D z ∈ (train hm ρ z).2) :
    Validation.Covers hm (heldOut hm ρ) D (14 * (1 + Nat.clog 2 (Nat.clog 2 n)) + 26) ∧
      Validation.Wins m ρ (heldOut hm ρ) D := by
  let S := fun z => insert (train hm ρ z).1 (train hm ρ z).2
  have h (z) := (Finset.exists_min_image (S z) (score m ρ z (train hm ρ z).1)
    (Finset.insert_nonempty _ _)).choose_spec
  constructor
  · intro z
    refine ⟨S z, (Finset.card_insert_le _ _).trans ?_, fun z' hz => ?_⟩
    · exact Nat.add_le_add_right (menu_card _ _ _ _) 1
    · have he : train hm ρ z' = train hm ρ z := by
        have h₁ := funext fun i => (hz i).1
        have h₂ := funext fun i => (hz i).2
        simp only [train, h₁, h₂]
      have hs : S z' = S z := by unfold S; rw [he]
      rw [← hs]
      exact ⟨(h z').1, Finset.mem_insert_of_mem (hD z')⟩
  · exact fun z => ⟨(train hm ρ z).1, (h z).2 _ (Finset.mem_insert_of_mem (hD z))⟩

end Training

def trainingRows (n : ℕ) := n - ⌈(n : ℝ) ^ (2 / 3 : ℝ)⌉₊

theorem trainingRows_le (n : ℕ) : trainingRows n ≤ n := Nat.sub_le _ _

theorem Training.trained_corrected (n : ℕ) (ρ : ℝ) :
    Trained ρ (Training.corrected (trainingRows_le n) ρ) := by
  intro z
  let m := trainingRows n
  let hm := trainingRows_le n
  let s := ρ * m / n
  let J := 1 + Nat.clog 2 (Nat.clog 2 n)
  let A := unitDesign (fun i : Fin m => z.1 (Fin.castLE hm i))
  let v := scaledData s (fun i : Fin m => z.2 (Fin.castLE hm i))
  let last := rounded (Training.path A v s 0.65 (8 * J + 16)).1
  let S := Training.words A v s 1 (6 * J + 8) ∪ Training.words A v s 0.65 (8 * J + 16)
  refine ⟨minimize (leastSquares A v) last S, fun z' hz => ?_⟩
  change (Training.proposals (unitDesign (fun i : Fin m => z'.1 (Fin.castLE hm i)))
    (scaledData s (fun i : Fin m => z'.2 (Fin.castLE hm i))) s J).2.1 = _
  have h₁ : (fun i : Fin m => z'.1 (Fin.castLE hm i)) = fun i => z.1 (Fin.castLE hm i) :=
    funext fun i => (hz i).1
  have h₂ : (fun i : Fin m => z'.2 (Fin.castLE hm i)) = fun i => z.2 (Fin.castLE hm i) :=
    funext fun i => (hz i).2
  rw [h₁, h₂]
  rfl

def bitFirst : Family := fun n ρ =>
  let L := (Nat.clog 2 n : ℝ)
  if ρ ≤ L / 8 then Training.heldOut (trainingRows_le n) ρ
  else if 4 * L / 3 ≤ ρ ∧ ρ < 6 * L then localDetector ρ (warm n ρ)
  else initial n ρ

theorem measurable_bitFirst (n : ℕ) (ρ : ℝ) : Measurable (bitFirst n ρ) := by
  simp only [bitFirst]
  split
  · exact Training.measurable_heldOut _ _
  split
  · exact measurable_localDetector _ (measurable_warm _ _)
  · exact measurable_initial n ρ

theorem depth_tendsto : Tendsto (Nat.clog 2) atTop atTop := by
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [eventually_gt_atTop (2 ^ m)] with k hk
  exact ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hk).le

theorem heldOut_selection {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ρ : ℝ, a ≤ ρ → ρ ≤ (Nat.clog 2 n : ℝ) / 8 →
      ∀ D : Detector n, Measurable D → (∀ z, D z ∈ (Training.train (trainingRows_le n) ρ z).2) →
        B ρ (bitFirst n ρ) ≤ B ρ D + ε * g n ρ := by
  filter_upwards [Validation.selection ha hε] with n h
  intro ρ hρ hr D hD hd
  obtain ⟨hc, hw⟩ := Training.heldOut_spec (trainingRows_le n) ρ hd
  simp only [bitFirst, hr, ↓reduceIte]
  exact h ρ hρ hr _ D (Training.measurable_heldOut _ _) hD hc hw

theorem soft_selection {a b η : ℝ} (ha : 0 < a) (hη : 0 < η) (t : ℕ) :
    ∀ᶠ n in atTop, ∀ ρ : ℝ, a ≤ ρ → ρ ≤ b → B ρ (bitFirst n ρ) ≤
      B ρ (fun z => rounded (Training.soft (trainingRows_le n) ρ t z)) + η := by
  filter_upwards [eventually_gt_atTop 0, heldOut_selection ha hη,
    (depth_tendsto.comp depth_tendsto).eventually (eventually_ge_atTop t),
    (tendsto_natCast_atTop_atTop.comp depth_tendsto).eventually (eventually_ge_atTop (8 * b))]
    with n hn hs ht hb
  intro ρ hρ hρ'
  have hd : Measurable fun z => rounded (Training.soft (trainingRows_le n) ρ t z) :=
    Training.measurable_rounded (Training.measurable_soft _ _ _)
  change 8 * b ≤ (Nat.clog 2 n : ℝ) at hb
  change t ≤ Nat.clog 2 (Nat.clog 2 n) at ht
  refine (hs ρ hρ (by linarith) _ hd (fun z => Training.soft_mem _ _ _ z (by omega))).trans
    (add_le_add le_rfl (mul_le_of_le_one_right hη.le ?_))
  have hr := (ha.trans_le hρ).le
  linarith only [g_le_B hn hr hd, B_le_one_sub_g hn hr hd]

/-- Approximation at a fixed positive limiting SNR. The depth may depend
on that limit, but never on the particular draw of the training data. -/
def FixedAMP : Prop :=
  ∀ c : ℝ, 0 < c → ∀ η : ℝ, 0 < η → ∃ t : ℕ, ∀ᶠ z : ℕ × ℝ in atTop ×ˢ 𝓝 c,
    MSE z.2 (Training.soft (trainingRows_le z.1) z.2 t) -
      MSE z.2 (posteriorMean (n := z.1) z.2) ≤ η ^ 2

theorem FixedAMP.of_scalar (hs : BitFirst.Scalar.StateEvolution
    (fun n ρ t => Training.soft (trainingRows_le n) ρ t)) (hb : BitFirst.Scalar.BayesLower) :
    FixedAMP := by
  unfold FixedAMP
  exact BitFirst.Scalar.fixedAMP_of
    (S := fun n ρ t => Training.soft (trainingRows_le n) ρ t) hs hb

/-- Compactness is applied to the selected risk, not to the AMP depth.
No state evolution theorem for a growing number of iterations is needed. -/
theorem FixedAMP.compact (h : FixedAMP) {a b ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ρ : ℝ, a ≤ ρ → ρ ≤ b → B ρ (bitFirst n ρ) ≤ (1 + ε) * B_bit n ρ := by
  let η := ε * Q (√b) / 2
  have hη : 0 < η := half_pos (mul_pos hε (Q_pos _))
  have hu : ∀ᶠ z : ℕ × ℝ in atTop ×ˢ 𝓝ˢ (Set.Icc a b), a ≤ z.2 → z.2 ≤ b →
      B z.2 (bitFirst z.1 z.2) ≤ (1 + ε) * B_bit z.1 z.2 := by
    apply isCompact_Icc.mem_prod_nhdsSet_of_forall
    intro c hc
    obtain ⟨t, ht⟩ := h c (ha.trans_le hc.1) η hη
    filter_upwards [ht, (soft_selection (b := b) ha hη t).prod_inl (𝓝 c),
      (eventually_gt_atTop (0 : ℕ)).prod_inl (𝓝 c)] with z ht hs hn
    intro hl hr
    have hsq := (bit_excess_sq_le_MSE hn z.2 (Training.measurable_soft (trainingRows_le z.1) z.2 t)
      (Training.soft_bound _ _ _)).trans ht
    have hg := (Q_antitone (Real.sqrt_le_sqrt hr)).trans
      ((Q_sqrt_le_g hn (ha.trans_le hl).le).trans (g_le_B_bit hn (ha.trans_le hl).le))
    have ht' : B z.2 (fun y => rounded (Training.soft (trainingRows_le z.1) z.2 t y)) -
        B_bit z.1 z.2 ≤ η := le_of_sq_le_sq hsq hη.le
    unfold η at ht' hs
    linarith only [ht', hs z.2 hl hr, mul_le_mul_of_nonneg_left hg hε.le]
  exact hu.curry.mono fun _ hn ρ hl hr => hn.self_of_nhdsSet ρ ⟨hl, hr⟩ hl hr

/-! ### The two correction schedules between the block transition and `start`

All scalar comparisons are made before choosing the channel or the warm
start. One unit of the error budget is `exp (-ρ/2) / n²`; even a linear
number of units is negligible relative to the exact genie probability. -/

namespace Correction

def unitCost (n : ℕ) (ρ : ℝ) := exp (-(ρ / 2 + 2 * log n))

theorem relative {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ρ : ℝ, 0 < ρ → 16 * n * unitCost n ρ ≤ ε * g n ρ := by
  filter_upwards [eventually_gt_atTop 0, small_relative_mul (by positivity : 0 < ε / 8)]
    with n hn h
  intro ρ hρ
  have hu : unitCost n ρ ≤ genieScale n (ρ / n) / (n : ℝ) ^ 2 := by
    rw [unitCost, genieScale, ← log_le_log_iff (by positivity) (by positivity), log_exp,
      log_div (by positivity) (by positivity), log_pow, log_pow, log_inv, log_sqrt (by positivity)]
    push_cast
    have hlog := log_le_sub_one_of_pos (show 0 < 1 + ρ / n by positivity)
    have hm := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg n)
    rw [add_sub_cancel_left, mul_div_cancel₀ _ (by positivity : (n : ℝ) ≠ 0)] at hm
    linarith only [hm]
  refine (mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ 16 * n)).trans ?_
  have hb := h ρ hρ
  rw [div_mul_eq_mul_div, mul_div_assoc] at hb
  linarith only [hb]

private structure Scales (n : ℕ) : Prop where
  pos : 0 < n
  large : 10000 ≤ (Nat.clog 2 n : ℝ)
  lower : 0.68 * (Nat.clog 2 n : ℝ) ≤ log n
  upper : log n ≤ 0.70 * (Nat.clog 2 n : ℝ)
  slack : 1000000000 * (Nat.clog 2 n : ℝ) ≤ exp (0.001 * (Nat.clog 2 n : ℝ))

private theorem scales : ∀ᶠ n in atTop, Scales n := by
  filter_upwards [eventually_gt_atTop 1,
    (tendsto_natCast_atTop_atTop.comp depth_tendsto).eventually
      (eventually_ge_atTop (10000000000000000 : ℝ))] with n hn hL
  let L := (Nat.clog 2 n : ℝ)
  change 10000000000000000 ≤ L at hL
  have hl : 10000 ≤ L := by linarith
  have hp : (0 : ℝ) < n := by positivity
  refine ⟨by omega, hl, ?_, ?_, ?_⟩
  · have h := Real.log_lt_log (by positivity) (show (2 : ℝ) ^ (Nat.clog 2 n - 1) < n by
      exact_mod_cast Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hn)
    rw [log_pow, Nat.cast_sub (Nat.clog_pos (by decide) hn), Nat.cast_one] at h
    linarith only [h, hl, mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
      (show 0 ≤ L - 1 by linarith)]
  · have h := Real.log_le_log hp (show (n : ℝ) ≤ 2 ^ Nat.clog 2 n by
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n)
    rw [log_pow] at h
    linarith only [h, hl, mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
      (show 0 ≤ L by linarith)]
  · have hl0 : 0 ≤ L := by linarith
    linarith only [hl0, mul_le_mul_of_nonneg_right hL hl0,
      Real.quadratic_le_exp_of_nonneg (show 0 ≤ 0.001 * L by positivity)]

private theorem level {b : ℕ} (hb : b ≤ Nat.clog 2 n) :
    b ≤ 2 ^ (1 + Nat.clog 2 (Nat.clog 2 n)) :=
  hb.trans ((Nat.le_pow_clog (by decide) _).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)))

private theorem log_fraction (b : ℕ) : log (fraction b) = -(b : ℝ) * log 2 := by
  rw [fraction, one_div, log_inv, log_pow, neg_mul]

private theorem Scales.mass (s : Scales n) {b : ℕ}
    (hb : (b : ℝ) ≤ 7 * (Nat.clog 2 n : ℝ) / 8) :
    1000000000 * (Nat.clog 2 n : ℝ) ≤ n * fraction b := by
  have hn := s.pos
  refine s.slack.trans ((le_log_iff_exp_le (mul_pos (by positivity) (fraction_pos b))).mp ?_)
  rw [log_mul (by positivity) (fraction_pos _).ne', log_fraction]
  linarith only [hb, s.lower, s.large, mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
    (Nat.cast_nonneg b), Nat.cast_nonneg (α := ℝ) b]

/-- A single full-channel event suffices at every level used in training.
The union is taken before the warm word and the stopping level are chosen. -/
theorem training_geometry : TrainingGeometryTail := by
  obtain ⟨T, a, A, c, ha, _, hc, hfirst⟩ := Complexity.FirstBall.tail
  let d := min c (1 / 4)
  have hd : 0 < d := lt_min hc (by norm_num)
  refine ⟨T, a, ha, ?_⟩
  filter_upwards [scales, hfirst, cutoff_growth 10 (show 0 < 3 / d by positivity),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (max A 4))]
    with n s hfirst hsize hn
  intro x
  have hn0 := s.pos
  obtain ⟨hA, hn4⟩ := max_le_iff.mp hn
  let I := Finset.Icc 128 (Nat.clog 2 n / 8)
  let U := {H : Channel n | ¬Complexity.FirstBall H x T a}
  let V := {H : Complexity.FirstBall.Rows n | 3 < ‖Complexity.FirstBall.normalized H‖}
  let R := fun j => {H : Channel n | ‖Complexity.FirstBall.normalized
    (Complexity.FirstBall.asRows H)‖ ≤ 3 ∧ ¬RestrictedGram (unitDesign H) (budget n j) (tolerance j)}
  have ht {u : ℝ} (hu : 3 * log n ≤ u) : exp (-u) ≤ ((n : ℝ) ^ 3)⁻¹ := by
    rw [← log_le_log_iff (by positivity) (by positivity), log_exp, log_inv, log_pow]
    push_cast
    exact neg_le_neg hu
  have hs : 3 * log n ≤ d * n := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hd] at hsize
    linarith only [hsize, log_le_cutoff hn0]
  have hU : (channelLaw n).real U ≤ n * ((n : ℝ) ^ 3)⁻¹ := by
    refine (hfirst x).trans (mul_le_mul hA ?_ (exp_pos _).le (by positivity))
    rw [neg_mul]
    exact ht (hs.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n)))
  have hV : (channelLaw n).real (Complexity.FirstBall.asRows ⁻¹' V) ≤ ((n : ℝ) ^ 3)⁻¹ := by
    refine (event_bound (Complexity.FirstBall.asRows_law n)
      (U := Complexity.FirstBall.asRows ⁻¹' V) (V := V) (fun _ h => h)).trans
      ((Complexity.FirstBall.operator_tail hn0).trans ?_)
    rw [neg_div]
    exact ht (by linarith only [hs,
      mul_le_mul_of_nonneg_right (show d ≤ 1 / 4 from min_le_right _ _) (Nat.cast_nonneg n)])
  have hR (j) (hj : j ∈ I) : (channelLaw n).real (R j) ≤ 2 * ((n : ℝ) ^ 3)⁻¹ := by
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hj
    have hj' : (j : ℝ) * 8 ≤ Nat.clog 2 n := by
      exact_mod_cast (by omega : j * 8 ≤ Nat.clog 2 n)
    refine (Complexity.FirstBall.restricted_tail hn0 hl).trans
      (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [neg_mul]
    exact ht (by linarith only [s.upper, s.large, s.mass (b := j) (by linarith only [hj', s.large])])
  have hI : (I.card : ℝ) ≤ n := by
    have hl : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow n.lt_two_pow_self.le
    unfold I
    rw [Nat.card_Icc]
    exact_mod_cast (by omega : Nat.clog 2 n / 8 + 1 - 128 ≤ n)
  refine (measureReal_mono (s₂ := (U ∪ Complexity.FirstBall.asRows ⁻¹' V) ∪ ⋃ j ∈ I, R j) ?_).trans
    ((measureReal_union_le _ _).trans ((add_le_add ((measureReal_union_le _ _).trans
      (add_le_add hU hV)) ((measureReal_biUnion_finset_le I R).trans
        (Finset.sum_le_sum hR))).trans ?_))
  · intro H hH
    by_contra he
    obtain ⟨h₁, h₂⟩ := not_or.mp he
    apply hH
    have hb : Complexity.FirstBall H x T a := not_not.mp fun h => h₁ (.inl h)
    refine ⟨hb.gain, hb.dual_gain, hb.bias, hb.separation, fun j hl hu => ?_⟩
    by_contra h
    exact h₂ (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_Icc.mpr ⟨hl, hu⟩,
      le_of_not_gt fun h' => h₁ (.inr h'), h⟩)
  · rw [Finset.sum_const, nsmul_eq_mul]
    field_simp
    nlinarith only [hI, hn4]

private theorem Scales.tolerance_bound (s : Scales n) {b : ℕ} (hb : b ≤ Nat.clog 2 n) :
    16 * tolerance b ^ 2 / (0.01 : ℝ) ^ 2 ≤ exp (0.001 * (Nat.clog 2 n : ℝ)) * fraction b := by
  have hf := fraction_pos b
  rw [tolerance, mul_pow, Real.sq_sqrt (by positivity)]
  have h : 163840000 * (b : ℝ) ≤ exp (0.001 * (Nat.clog 2 n : ℝ)) := by
    linarith only [s.slack, (show (b : ℝ) ≤ Nat.clog 2 n by exact_mod_cast hb), s.large]
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 0.01 ^ 2)]
  linarith only [mul_le_mul_of_nonneg_right h hf.le]

structure Ready (n : ℕ) (ρ : ℝ) : Prop where
  noise : exp (-(0.01 ^ 2 / 8) * n) ≤ unitCost n ρ
  fixed : ρ / 2 + 2 * log n ≤ n * fraction 128 / 2
  geometry : ∀ (x : Word n) (b : ℕ), b ≤ Nat.clog 2 n → ρ / 2 + 2 * log n ≤ n * fraction b / 2 →
    (law n).real {z | ¬CorrectionGeometry ρ x z.1 z.2 b} ≤ 5 * n * unitCost n ρ

/-- Uniform channel estimate including simultaneous restricted Gram bounds,
unnormalized noise, and the data-dependent choice of the initial word. -/
theorem geometry :
    ∀ᶠ n in atTop, ∀ ρ : ℝ, (Nat.clog 2 n : ℝ) / 8 ≤ ρ → ρ < start n →
      Ready n ρ := by
  obtain ⟨T, a, A, c, ha, hA, hc, hfirst⟩ := Complexity.FirstBall.tail
  let d := min c (min (0.01 ^ 2 / 8) (fraction 128 / 2))
  have hd : 0 < d := lt_min hc (lt_min (by norm_num) (half_pos (fraction_pos _)))
  have hpow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    ((tendsto_natCast_atTop_atTop.comp depth_tendsto).atTop_div_const (by norm_num : (0 : ℝ) < 8))
  filter_upwards [scales, hfirst, start_eventually,
    cutoff_tendsto.eventually (eventually_ge_atTop (12 / d)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop A),
    (depth_tendsto.comp depth_tendsto).eventually (eventually_ge_atTop T),
    hpow.eventually (eventually_ge_atTop (max 1 (max (16 / a) (T : ℝ))))]
    with n s hfirst he hj hA' hT hpow
  intro ρ hr hstart
  have hn := s.pos
  have hρ : 0 < ρ := by linarith only [s.large, hr]
  have hj0 : (0 : ℝ) < Complexity.cutoff n := by linarith [cutoff_four n]
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  rw [he, lt_div_iff₀ hj0] at hstart
  have hscale : ρ / 2 + 2 * log n ≤ d * n := by
    have h₁ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hd).mp hj) hρ.le
    linarith only [s.upper, s.large, hr, h₁, mul_le_mul_of_nonneg_left hstart.le hd.le]
  have hmin := le_min_iff.mp (show d ≤ min (0.01 ^ 2 / 8) (fraction 128 / 2) from min_le_right _ _)
  have htail {v : ℝ} (hv : d ≤ v) : exp (-v * n) ≤ unitCost n ρ := by
    rw [unitCost, exp_le_exp]
    linarith only [hscale, mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg n)]
  refine ⟨htail hmin.1, by linarith only [hscale,
    mul_le_mul_of_nonneg_right hmin.2 (Nat.cast_nonneg n)], ?_⟩
  intro x b hb hmass
  let F := {H : Channel n | Complexity.FirstBall H x T a ∧
    ‖Complexity.FirstBall.normalized (Complexity.FirstBall.asRows H)‖ ≤ 3}
  have hq := hpow.trans (rpow_le_rpow (by positivity : (0 : ℝ) ≤ (Nat.clog 2 n : ℝ) / 8)
    hr (by norm_num : (0 : ℝ) ≤ 1 / 4))
  obtain ⟨h₁, h₂, h₃⟩ := (show 1 ≤ ρ ^ (1 / 4 : ℝ) ∧ 16 / a ≤ ρ ^ (1 / 4 : ℝ) ∧
    (T : ℝ) ≤ ρ ^ (1 / 4 : ℝ) by simpa only [max_le_iff] using hq)
  have hinit : T ≤ min (1 + Nat.clog 2 (Nat.clog 2 n)) ⌈ρ ^ (1 / 4 : ℝ)⌉₊ :=
    le_min (hT.trans (Nat.le_add_left _ _)) (Nat.cast_le.mp (h₃.trans (Nat.le_ceil _)))
  refine (correctionGeometry_tail hρ x b F (fun _ hH _ hw =>
    hH.1.entry hn hρ ha hw h₁ ((div_le_iff₀' ha).mp h₂) hinit (min_le_right _ _))
    (fun _ hl _ => by
      refine le_trans ?_ (Complexity.FirstBall.restricted_tail hn hl)
      exact measureReal_mono fun _ h => ⟨h.1.2, h.2⟩)).trans ?_
  have hu : 0 ≤ unitCost n ρ := (exp_pos _).le
  have hun := le_mul_of_one_le_left hu hn1
  have hf : (channelLaw n).real Fᶜ ≤ n * unitCost n ρ + unitCost n ρ := by
    let U := {H : Channel n | ¬Complexity.FirstBall H x T a}
    let V := {H : Complexity.FirstBall.Rows n | 3 < ‖Complexity.FirstBall.normalized H‖}
    refine (measureReal_mono (s₂ := U ∪ Complexity.FirstBall.asRows ⁻¹' V) ?_).trans
      ((measureReal_union_le _ _).trans (add_le_add ((hfirst x).trans
        (mul_le_mul hA' (htail (min_le_left _ _)) (exp_pos _).le (by positivity)))
        ((event_bound (Complexity.FirstBall.asRows_law n)
          (U := Complexity.FirstBall.asRows ⁻¹' V) (V := V) (fun _ hz => hz)).trans
          ((Complexity.FirstBall.operator_tail hn).trans ?_))))
    · intro H hH
      exact or_iff_not_imp_left.mpr fun h => lt_of_not_ge fun h' => hH ⟨not_not.mp h, h'⟩
    · rw [show -(n : ℝ) / 4 = -(1 / 4) * n by ring]
      exact htail (hmin.1.trans (by norm_num))
  have hcard : ((Finset.Icc 128 b).card : ℝ) ≤ n := by
    have hl : Nat.clog 2 n ≤ n := Nat.clog_le_of_le_pow n.lt_two_pow_self.le
    rw [Nat.card_Icc]
    exact_mod_cast (by omega : b + 1 - 128 ≤ n)
  have hq' : exp (-fraction b * n) ≤ unitCost n ρ := by
    rw [unitCost, exp_le_exp]
    linarith only [hmass, mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (fraction_pos b).le]
  linarith only [hf, hun, htail (hmin.1.trans (by norm_num : (0.01 : ℝ) ^ 2 / 8 ≤ 0.5 ^ 2 / 8)),
    mul_le_mul hcard (mul_le_mul_of_nonneg_left hq' (by norm_num : (0 : ℝ) ≤ 2))
      (by positivity) (Nat.cast_nonneg n)]

theorem geometry_relative {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ρ : ℝ, (Nat.clog 2 n : ℝ) / 8 ≤ ρ → ρ ≤ 6 * (Nat.clog 2 n : ℝ) →
      ρ < start n → ∀ b : ℕ, (b : ℝ) ≤ 7 * (Nat.clog 2 n : ℝ) / 8 → ∀ x : Word n,
        (law n).real {z | ¬CorrectionGeometry ρ x z.1 z.2 b} ≤ ε * g n ρ := by
  filter_upwards [scales, geometry, relative hε] with n s hg hc
  intro ρ hr hu hs b hb x
  have hρ : 0 < ρ := by linarith only [hr, s.large]
  have hl : b ≤ Nat.clog 2 n := by
    exact_mod_cast (by linarith only [hb, s.large] : (b : ℝ) ≤ Nat.clog 2 n)
  refine ((hg ρ hr hs).geometry x b hl ?_).trans (le_trans ?_ (hc ρ hρ))
  · linarith only [hu, s.mass hb, s.upper, s.large]
  · have he : 0 < unitCost n ρ := exp_pos _
    gcongr
    norm_num

private theorem Scales.budget_ge (s : Scales n) {b : ℕ}
    (hb : (b : ℝ) ≤ 7 * (Nat.clog 2 n : ℝ) / 8) : 2 ≤ budget n b :=
  Nat.le_floor (by push_cast; linarith only [s.large, s.mass hb])

private theorem Scales.radius (s : Scales n) :
    localRadius n ≤ 0.005 ∧ 1000000000 * (Nat.clog 2 n : ℝ) ≤ localRadius n ^ 2 * n := by
  have hn := s.pos
  constructor
  · rw [localRadius, rpow_neg (by positivity), inv_le_iff_one_le_mul₀ (by positivity),
      rpow_def_of_pos (by positivity)]
    linarith only [s.large, s.lower, Real.add_one_le_exp (log n * (1 / 4))]
  · refine s.slack.trans ((le_log_iff_exp_le (by unfold localRadius; positivity)).mp ?_)
    rw [localRadius, log_mul (by positivity) (by positivity), log_pow, log_rpow (by positivity)]
    push_cast
    linarith only [s.lower, s.large]

private theorem window_bound (s : Scales n) (hr : 4 * (Nat.clog 2 n : ℝ) / 3 ≤ ρ)
    (hu : ρ ≤ 6 * (Nat.clog 2 n : ℝ)) :
    (n * (16 * localRadius n * √ρ * exp (-0.47 * ρ))) ^ (Nat.clog 2 n + 1) ≤ unitCost n ρ := by
  have hn := s.pos
  have hρ : 1 ≤ ρ := by linarith only [s.large, hr]
  have hρ0 : 0 < ρ := by linarith
  have hsq : √ρ ≤ ρ := le_of_sq_le_sq (by rw [Real.sq_sqrt hρ0.le]; nlinarith) hρ0.le
  have hs : log (16 * √ρ) ≤ 0.001 * (Nat.clog 2 n : ℝ) :=
    (log_le_iff_le_exp (by positivity)).mpr (by linarith only [hsq, hu, s.slack, s.large])
  have hb : n * (16 * localRadius n * √ρ * exp (-0.47 * ρ)) ≤ exp (-5) := by
    rw [mul_right_comm (16 : ℝ), ← log_le_log_iff (by unfold localRadius; positivity)
      (by positivity), log_mul (by positivity) (by unfold localRadius; positivity),
      log_mul (by unfold localRadius; positivity) (by positivity),
      log_mul (by positivity) (by unfold localRadius; positivity), localRadius,
      log_rpow (by positivity), log_exp, log_exp]
    linarith only [hr, s.large, s.upper, hs]
  refine (pow_le_pow_left₀ (by unfold localRadius; positivity) hb _).trans ?_
  rw [← exp_nat_mul, unitCost, exp_le_exp]
  push_cast
  linarith only [hu, s.upper, s.large]

private theorem local_rate (s : Scales n) (h : Ready n ρ)
    (hr : 4 * (Nat.clog 2 n : ℝ) / 3 ≤ ρ) (hu : ρ ≤ 6 * (Nat.clog 2 n : ℝ))
    (x : Word n) (w : Detector n) :
    prob ρ (fun _ z => localDetector ρ w z ≠ jointML n ρ z) x ≤ 16 * n * unitCost n ρ := by
  let b := 7 * Nat.clog 2 n / 8
  have hn := s.pos
  have hL : 10000 ≤ Nat.clog 2 n := by exact_mod_cast s.large
  have hb : b ≤ Nat.clog 2 n := by unfold b; omega
  have hb' : (b : ℝ) ≤ 7 * (Nat.clog 2 n : ℝ) / 8 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 8)]
    exact_mod_cast (show b * 8 ≤ 7 * Nat.clog 2 n by unfold b; omega)
  have hb'' : 7 * (Nat.clog 2 n : ℝ) ≤ 8 * b + 7 := by
    exact_mod_cast (show 7 * Nat.clog 2 n ≤ 8 * b + 7 by unfold b; omega)
  have hm : ρ / 2 + 2 * log n ≤ n * fraction b / 2 := by
    linarith only [s.mass hb', hu, s.upper, s.large]
  have he : 16 * tolerance b ^ 2 * budget n b ≤ localRadius n ^ 2 := by
    have hf := fraction_pos b
    have ht := (div_le_iff₀ (by norm_num : (0 : ℝ) < 0.01 ^ 2)).mp (s.tolerance_bound hb)
    refine (mul_le_mul (ht.trans (mul_le_of_le_one_right (by positivity) (by norm_num)))
      (budget_le n b) (by positivity) (by positivity)).trans ?_
    rw [← log_le_log_iff (by positivity) (by unfold localRadius; positivity),
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_exp, log_fraction, log_pow, localRadius,
      log_rpow (by positivity)]
    push_cast
    linarith only [s.upper, s.large, hb'', mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
      (Nat.cast_nonneg b), Nat.cast_nonneg (α := ℝ) b]
  refine (localDetector_disagreement hn (by linarith only [hr, s.large]) x w
    (show 128 ≤ b by unfold b; omega) (by linarith only [hb', hr, s.large]) (level hb)
    (by have := s.budget_ge hb'; omega) s.radius.1 he).trans ?_
  have hf : exp (-(n * fraction b / 2)) ≤ unitCost n ρ :=
    exp_le_exp.mpr (neg_le_neg hm)
  have hd : exp (-(localRadius n ^ 2 / 8) * n) ≤ unitCost n ρ := by
    rw [unitCost, exp_le_exp]
    linarith only [s.radius.2, s.upper, s.large, hu]
  have hpos : 0 ≤ unitCost n ρ := (exp_pos _).le
  have htwo : (0 : ℝ) ≤ 2 := by norm_num
  refine (add_le_add (add_le_add (add_le_add (h.geometry x b hb hm) (add_le_add h.noise hf))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd htwo) (Nat.cast_nonneg n)))
    (add_le_add (mul_le_mul_of_nonneg_left h.noise htwo) (window_bound s hr hu))).trans ?_
  linarith only [hpos, le_mul_of_one_le_left hpos (Nat.one_le_cast.mpr hn)]

private theorem rare_level (s : Scales n) (h : Ready n ρ) :
    ∃ b : ℕ, 128 ≤ b ∧ b ≤ Nat.clog 2 n ∧ 2 ≤ budget n b ∧
      ρ / 2 + 2 * log n ≤ n * fraction b / 2 ∧
      (ρ ≤ (n : ℝ) ^ (9 / 10 : ℝ) →
        (16 * tolerance b ^ 2 / (0.01 : ℝ) ^ 2) ^ 20 * budget n b ≤ 1) := by
  have hn := s.pos
  have hL : 10000 ≤ Nat.clog 2 n := by exact_mod_cast s.large
  by_cases hr : ρ ≤ (n : ℝ) ^ (9 / 10 : ℝ)
  · let b := Nat.clog 2 n / 16
    have hb : b ≤ Nat.clog 2 n := by unfold b; omega
    have hb' : (b : ℝ) * 16 ≤ Nat.clog 2 n := by
      exact_mod_cast (show b * 16 ≤ Nat.clog 2 n by unfold b; omega)
    have hb'' : (Nat.clog 2 n : ℝ) ≤ 16 * b + 15 := by
      exact_mod_cast (show Nat.clog 2 n ≤ 16 * b + 15 by unfold b; omega)
    have hl : (b : ℝ) ≤ 7 * (Nat.clog 2 n : ℝ) / 8 := by linarith only [hb', s.large]
    have hf := fraction_pos b
    refine ⟨b, by unfold b; omega, hb, s.budget_ge hl, ?_, fun _ => ?_⟩
    · have hu : 2 * (n : ℝ) ^ (9 / 10 : ℝ) ≤ n * fraction b := by
        rw [← log_le_log_iff (by positivity) (by positivity),
          log_mul (by norm_num) (by positivity), log_mul (by positivity) (by positivity),
          log_fraction, log_rpow (by positivity)]
        linarith only [hb', s.large, s.lower, Real.log_two_lt_d9,
          mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg b),
          Nat.cast_nonneg (α := ℝ) b]
      linarith only [s.mass hl, s.large, s.upper, hr, hu]
    · refine (mul_le_mul (pow_le_pow_left₀ (by positivity) (s.tolerance_bound hb) 20)
        (Nat.cast_le.mpr (budget_le_n n b)) (by positivity) (by positivity)).trans ?_
      rw [← log_le_log_iff (by positivity) zero_lt_one, log_one, log_mul (by positivity)
        (by positivity), log_pow, log_mul (by positivity) (by positivity), log_exp, log_fraction]
      push_cast
      linarith only [s.upper, s.large, hb'', mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le
        (Nat.cast_nonneg b), Nat.cast_nonneg (α := ℝ) b]
  · refine ⟨128, le_rfl, by omega, s.budget_ge ?_, h.fixed, fun e => (hr e).elim⟩
    push_cast
    linarith only [s.large]

private theorem rare_rate (s : Scales n) (h : Ready n ρ)
    (hr : 6 * (Nat.clog 2 n : ℝ) ≤ ρ) (x : Word n) (w : Detector n) :
    prob ρ (fun y z => parallelDetector ρ w true z ≠ jointML n ρ z ∨
      jointML n ρ z ≠ fun i => genie ρ i y z) x ≤ 16 * n * unitCost n ρ := by
  obtain ⟨b, hb, hL, hk, hm, he⟩ := rare_level s h
  have hn := s.pos
  have hρ : 0 < ρ := by linarith only [hr, s.large]
  refine (parallelDetector_disagreement hn hρ x w hb (level hL) hk he).trans ?_
  have hp : (n : ℝ) ^ 2 * exp (-0.94 * ρ) ≤ n * unitCost n ρ := by
    rw [unitCost, ← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity)
      (by positivity), log_mul (by positivity) (by positivity), log_pow, log_exp, log_exp]
    push_cast
    linarith only [hr, s.upper, s.large]
  have hu : 0 < unitCost n ρ := exp_pos _
  linarith only [h.geometry x b hL hm, h.noise, hp, hu,
    le_mul_of_one_le_left hu.le (Nat.one_le_cast.mpr hn)]

/-- The capped list and both parallel schedules. Agreement with the genie
is asserted only in the rare-error range, not throughout the block transition. -/
theorem agreement {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ρ : ℝ, 4 * (Nat.clog 2 n : ℝ) / 3 ≤ ρ → ρ < start n → ∀ x : Word n,
      prob ρ (fun y z => bitFirst n ρ z ≠ jointML n ρ z ∨
        6 * (Nat.clog 2 n : ℝ) ≤ ρ ∧ jointML n ρ z ≠ fun i => genie ρ i y z) x ≤ ε * g n ρ := by
  filter_upwards [scales, geometry, relative hε] with n s hg hc
  intro ρ hr hu x
  have hρ : 0 < ρ := by linarith only [hr, s.large]
  have hlow : ¬ρ ≤ (Nat.clog 2 n : ℝ) / 8 := by linarith only [hr, s.large]
  have h := hg ρ (le_of_not_ge hlow) hu
  refine le_trans ?_ (hc ρ hρ)
  rcases lt_or_ge ρ (6 * (Nat.clog 2 n : ℝ)) with hl | hl
  · simpa only [prob, bitFirst, hlow, hl.not_ge, hr, hl, ↓reduceIte, and_self,
      false_and, or_false] using local_rate s h hr hl.le x (warm n ρ)
  · simpa only [prob, bitFirst, hlow, hl, hl.not_gt, and_false, ↓reduceIte, true_and, initial]
      using rare_rate s h hl x (warm n ρ)

theorem block_below {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ρ : ℝ, 0 < ρ → ρ < start n →
      P ρ (bitFirst n ρ) ≤ (1 + ε) * P_ML n ρ := by
  filter_upwards [eventually_gt_atTop 0, block_ratio_below hε, agreement hε] with n hn hp he
  intro ρ hρ hr
  have hD := measurable_bitFirst n ρ
  rcases le_or_gt ρ (4 * (Nat.clog 2 n : ℝ) / 3) with hl | hl
  · have hp' := (hp ρ hρ.le hl _ hD).2
    rw [sub_le_iff_le_add, div_le_iff₀ ((g_pos _ _).trans_le (g_le_P_ML hn hρ.le)),
      add_comm ε] at hp'
    exact hp'
  have hx := risk_le_off (isLoss_block hD) (isLoss_block (measurable_jointML n ρ))
    (fun _ _ => by unfold blockLoss miss; split <;> norm_num) hρ (he ρ hl.le hr)
    (fun _ _ _ hh => by simp only [blockLoss, not_not.mp (not_or.mp hh).1, le_refl])
  change P ρ (bitFirst n ρ) ≤ P_ML n ρ + ε * g n ρ at hx
  linarith only [hx, mul_le_mul_of_nonneg_left (g_le_P_ML hn hρ.le) hε.le]

theorem rare_bit {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ρ : ℝ, 0 < ρ → 6 * (Nat.clog 2 n : ℝ) ≤ ρ → ρ < start n →
      B ρ (bitFirst n ρ) ≤ (1 + ε) * B_bit n ρ := by
  filter_upwards [eventually_gt_atTop 0, agreement hε] with n hn he
  intro ρ hρ hl hr
  have hb (i : Fin n) : risk ρ (bitLoss (bitFirst n ρ) i) ≤ g n ρ + ε * g n ρ := by
    conv_rhs => lhs; rw [← genie_risk_eq_g hρ.le i]
    refine risk_le_off (isLoss_bit (measurable_bitFirst n ρ) i) (isLoss_genie _ _)
      (fun _ _ => by unfold genieLoss miss; split <;> norm_num) hρ
      (he ρ (by linarith only [hl, hρ]) hr) ?_
    intro x z _ hx
    have heq : bitFirst n ρ z = fun j => genie ρ j x z :=
      (not_not.mp (not_or.mp hx).1).trans (not_not.mp fun h => hx (.inr ⟨hl, h⟩))
    simp only [bitLoss, heq, genieLoss, le_refl]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hb i)
    (by positivity : 0 ≤ (n : ℝ)⁻¹)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ (by positivity)]
  linarith only [g_le_B_bit hn hρ.le, mul_le_mul_of_nonneg_left (g_le_B_bit hn hρ.le) hε.le]

theorem transition_bit {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ρ : ℝ, 0 < ρ → (Nat.clog 2 n : ℝ) / 8 < ρ → ρ < start n →
      B ρ (bitFirst n ρ) ≤ (1 + ε) * B_bit n ρ := by
  have he : 0 < ε / 3 := by positivity
  filter_upwards [eventually_gt_atTop 0, full_margins he, geometry_relative he,
    agreement he, rare_bit hε] with n hn hm hg ha hr
  intro ρ hρ hl hs
  rcases le_or_gt (6 * (Nat.clog 2 n : ℝ)) ρ with hu | hu
  · exact hr ρ hρ hu hs
  obtain ⟨b, hb, hm⟩ := hm ρ hl.le hu.le
  obtain ⟨hml, hpar⟩ := hm _ (hg ρ hl.le hu.le hs b hb)
  have hbit : B ρ (bitFirst n ρ) - g n ρ ≤ ε * g n ρ := by
    rcases le_or_gt (4 * (Nat.clog 2 n : ℝ) / 3) ρ with h | h
    · have hi (i : Fin n) : risk ρ (bitLoss (bitFirst n ρ) i) ≤
          risk ρ (bitLoss (jointML n ρ) i) + ε / 3 * g n ρ := by
        refine risk_le_off (isLoss_bit (measurable_bitFirst n ρ) i)
          (isLoss_bit (measurable_jointML n ρ) i)
          (fun _ _ => by unfold bitLoss miss; split <;> norm_num) hρ (ha ρ h hs) ?_
        intro x z _ hx
        simp only [bitLoss, not_not.mp (not_or.mp hx).1, le_refl]
      have hd := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ)
        fun i _ => hi i) (by positivity : 0 ≤ (n : ℝ)⁻¹)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ (by positivity)] at hd
      change B ρ (bitFirst n ρ) ≤ B_ML n ρ + ε / 3 * g n ρ at hd
      linarith only [hd, hml]
    · have hd : bitFirst n ρ = initial n ρ := by simp [bitFirst, hl.not_ge, h.not_ge]
      rw [hd, initial]
      linarith only [hpar (warm n ρ) (measurable_warm n ρ) true, mul_pos hε (g_pos n ρ)]
  have hgb := g_le_B_bit hn hρ.le
  linarith only [hbit, hgb, mul_le_mul_of_nonneg_left hgb hε.le]

end Correction

/-- Excess risk of the corrected training word, before validation. -/
def TrainingMargins : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop,
    ∀ ρ : ℝ, b ≤ ρ → ρ ≤ (Nat.clog 2 n : ℝ) / 8 →
      (n : ℝ)⁻¹ * ∑ i, risk ρ (excessLoss ρ (Training.corrected (trainingRows_le n) ρ) i) ≤
        ε * g n ρ

theorem training_excess : TrainingMargins := by
  intro ε hε
  obtain ⟨b, hb, hm⟩ := training_margins Correction.training_geometry hε
  refine ⟨b, hb, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hm] with n hn h
  intro ρ hr hl
  have hd := Training.measurable_corrected (trainingRows_le n) ρ
  rw [← B_sub_g_eq_excess hn (hb.le.trans hr) hd]
  exact h ρ hr hl _ hd (Training.trained_corrected n ρ)

theorem TrainingMargins.above (m : TrainingMargins) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop, ∀ ρ : ℝ, b ≤ ρ → ρ < start n →
      B ρ (bitFirst n ρ) ≤ (1 + ε) * B_bit n ρ := by
  obtain ⟨b, hb, hm⟩ := m _ (half_pos hε)
  refine ⟨b, hb, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hm, heldOut_selection hb (half_pos hε),
    Correction.transition_bit hε] with n hn hm hv he
  intro ρ hr hs
  have hρ := hb.trans_le hr
  rcases lt_or_ge ((Nat.clog 2 n : ℝ) / 8) ρ with hl | hl
  · exact he ρ hρ hl hs
  have hd := Training.measurable_corrected (trainingRows_le n) ρ
  have hx := hm ρ hr hl
  rw [← B_sub_g_eq_excess hn hρ.le hd] at hx
  have hv' := hv ρ hr hl _ hd (Training.corrected_mem _ _)
  have hg := g_le_B_bit hn hρ.le
  linarith only [hx, hv', hg, mul_le_mul_of_nonneg_left hg hε.le]

structure BitEstimates : Prop where
  amp : FixedAMP
  margins : TrainingMargins

theorem FixedAMP.bits (h : FixedAMP) : BitEstimates := ⟨h, training_excess⟩

theorem BitEstimates.below (h : BitEstimates) : BelowStart bitFirst := by
  intro ε hε
  obtain ⟨b, _, hm⟩ := h.margins.above hε
  let c := (√(2 * π))⁻¹
  have hc : 0 < c := by unfold c; positivity
  let a := (ε / (2 * (2 + ε) * c)) ^ 2
  have ha : 0 < a := by unfold a; positivity
  filter_upwards [eventually_gt_atTop 0, hm, h.amp.compact (b := b) ha hε,
    Correction.block_below hε] with n hn hm ht hp
  intro ρ hρ hr
  have hD := measurable_bitFirst n ρ
  constructor
  · rcases le_total ρ a with hsmall | hsmall
    · have hc' := Real.sqrt_le_sqrt hsmall
      unfold a at hc'
      rw [Real.sqrt_sq (by positivity), le_div_iff₀ (by positivity)] at hc'
      have h₁ := (abs_le.mp (abs_B_sub_half_le hn hρ.le hD)).2
      have h₂ : -(c * √ρ) ≤ B_bit n ρ - 1 / 2 :=
        (abs_le.mp (abs_B_sub_half_le hn hρ.le (measurable_bitMAP n ρ))).1
      change B ρ (bitFirst n ρ) - 1 / 2 ≤ c * √ρ at h₁
      linarith only [hc', h₁, h₂, mul_le_mul_of_nonneg_left h₂ hε.le]
    rcases le_total ρ b with hb' | hb'
    · exact ht ρ hsmall hb'
    · exact hm ρ hb' hr
  · exact hp ρ hρ hr

open Classical in
def quick (n : ℕ) (ρ : ℝ) (z : Observation n) :=
  if Complexity.QuickPass ρ z (initial n ρ z) then some (initial n ρ z) else none

private theorem normalized_apply (H : Channel n) (v : Vec n) :
    normalized H (WithLp.toLp 2 v) = WithLp.toLp 2 (applyA (unitDesign H) v) := by
  ext i
  change (√n)⁻¹ * ⟪WithLp.toLp 2 v, WithLp.toLp 2 (H i)⟫ = _
  simp [applyA, unitDesign, PiLp.inner_apply, Finset.mul_sum, mul_assoc]

theorem gradient_eq (ρ : ℝ) (z : Observation n) (p : Word n) :
    Spectral.gradient (normalized z.1) (scaled ρ z.2) p =
      WithLp.toLp 2 (applyAT (unitDesign z.1) (scaledData ρ z.2 - predict (unitDesign z.1) p)) := by
  have he : Spectral.residual (normalized z.1) (scaled ρ z.2) p =
      WithLp.toLp 2 (scaledData ρ z.2 - predict (unitDesign z.1) p) := by
    rw [Spectral.residual, WithLp.toLp_sub]
    change _ - normalized z.1 (WithLp.toLp 2 (symbols p)) = _
    rw [normalized_apply]
    rfl
  rw [Spectral.gradient, he]
  apply ext_inner_left ℝ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right, ← WithLp.toLp_ofLp 2 u, normalized_apply]
  simpa only [PiLp.inner_apply, Real.inner_apply, WithLp.ofLp_toLp, projection, mul_comm]
    using (projection_adjoint (unitDesign z.1) (WithLp.ofLp u)
      (scaledData ρ z.2 - predict (unitDesign z.1) p)).symm

/-- The list for small dimensions is unused by the asymptotic proof. For
`n = 3+p` this tries eight assignments, with the shifted or signed lift. -/
def pins (n : ℕ) (ρ : ℝ) : Observation n → Finset (Word n) :=
  if hn : 3 ≤ n then
    (show 3 + (n - 3) = n by omega) ▸
      (fun z : Observation (3 + (n - 3)) => Tail.pinnedList ρ z (fun _ _ => true))
  else fun _ => ∅

theorem pins_eq (p : ℕ) (ρ : ℝ) :
    pins (3 + p) ρ = fun z => Tail.pinnedList ρ z (fun _ _ => true) := by
  have transport (k : ℕ) (h : 3 + k = 3 + p) :
      Eq.rec (motive := fun n _ => Observation n → Finset (Word n))
        (fun z => Tail.pinnedList ρ z (fun _ _ => true)) h =
      fun z => Tail.pinnedList ρ z (fun _ _ => true) := by
    obtain rfl := Nat.add_left_cancel h
    rfl
  rw [pins, dite_eq_left (show 3 ≤ 3 + p by omega)]
  exact transport _ _

theorem pins_card (n : ℕ) (ρ : ℝ) (z : Observation n) :
    (pins n ρ z).card ≤ 8 * ((1 + max 16 (4 * Nat.clog 2 n)) * (n + 1)) := by
  by_cases h : 3 ≤ n
  · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pins_eq]
    exact (Tail.card_pinnedList _ _ _).trans (by gcongr; omega)
  · simp [pins, h]

theorem measurable_pins (n : ℕ) (ρ : ℝ) : Measurable (pins n ρ) := by
  by_cases h : 3 ≤ n
  · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pins_eq]
    exact Tail.measurable_pinnedList ρ measurable_const
  · simp only [pins, dite_eq_right h]
    exact measurable_const

def boundedPlan (low : Family) : Plan := ⟨low, initial, quick, pins⟩

theorem safe_quick (low : Family) (hρ : 0 < ρ) : SafeQuick (boundedPlan low) n ρ := by
  intro z p hp
  change quick n ρ z = some p at hp
  unfold quick at hp
  split at hp
  next h =>
    obtain rfl := Option.some.inj hp
    refine Or.inr ⟨⟨h.1, fun ht i => ?_⟩, ?_⟩
    · rw [gradient_eq]
      exact h.2.2 ht i
    intro q hq
    by_cases he : q = initial n ρ z
    · rw [he]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp he
    rw [hammingDist_comm] at hq
    rw [singleton_toggle hq i hi]
    exact h.local_min hρ i
  next => contradiction

def spectralRule : Family := fun n ρ z =>
  Spectral.decode (normalized z.1) (scaled ρ z.2) (initial n ρ z)
    (Complexity.cutoff n) (theta n) (Spectral.rounds n (Complexity.cutoff n))

theorem measurable_spectralRule (n : ℕ) (ρ : ℝ) : Measurable (spectralRule n ρ) := by
  have hA : Measurable fun z : Observation n => normalized z.1 :=
    (measurable_const (a := (√n)⁻¹)).smul (GaussianTails.continuous_channel.measurable.comp
      ((rows_law n).measurable.comp measurable_fst))
  have hv : Measurable fun z : Observation n => scaled ρ z.2 :=
    (measurable_const (a := (√ρ)⁻¹)).smul ((noise_law n).measurable.comp measurable_snd)
  exact Spectral.measurable_decode hA hv (measurable_initial n ρ) _ _ _

theorem spectralRule_computation (n : ℕ) (ρ : ℝ) : SpectralComputation ρ (spectralRule n ρ) :=
  fun _ _ => Spectral.decode_approximate _ _ _ _ _ _

def RiskGuarantee (ρ : ℝ) (D : Detector n) (ε : ℝ) : Prop :=
  (Complexity.observationLaw n ρ).real {z | D z ≠ jointML n ρ z} / B_bit n ρ ≤ ε ∧
  (0 < B_bit n ρ ∧ 0 ≤ B ρ D / B_bit n ρ - 1 ∧ B ρ D / B_bit n ρ - 1 ≤ ε) ∧
  (0 < P_ML n ρ ∧ 0 ≤ P ρ D / P_ML n ρ - 1 ∧ P ρ D / P_ML n ρ - 1 ≤ ε)

theorem risk_guarantee (hn : 0 < n) (hρ : 0 < ρ) {ε : ℝ} (hε : 0 ≤ ε)
    {D : Detector n} (hm : Measurable D) {E : Event n}
    (he : ∀ x, prob ρ E x ≤ ε * g n ρ)
    (hok : ∀ x z, ¬E x z → ¬multi ρ x z ∧ IsML ρ z (D z)) :
    RiskGuarantee ρ D ε := by
  obtain ⟨hb, hp⟩ := risk_comparison hn hρ hm he (fun x z h => by
    obtain ⟨hu, hml⟩ := hok x z h
    exact ⟨no_multi hu (hml x), hml x⟩)
  have hB := g_le_B_bit hn hρ.le
  have hP := g_le_P_ML hn hρ.le
  have hb0 := (g_pos _ _).trans_le hB
  have hp0 := (g_pos _ _).trans_le hP
  refine ⟨(div_le_iff₀ hb0).mpr (le_trans ?_ (mul_le_mul_of_nonneg_left hB hε)),
    ⟨hb0, ratio_bounds hb0 (B_bit_le _ hm)
    (by linarith only [hb, hB, mul_le_mul_of_nonneg_left hB hε])⟩,
    ⟨hp0, ratio_bounds hp0 (P_ML_le _ hm)
      (by linarith only [hp, mul_le_mul_of_nonneg_left hP hε])⟩⟩
  let f := fun s : Word n × Sample n => data ρ s.1 s.2
  have hf : Measurable f := by unfold f data observe signal; fun_prop
  have hd := (measurableSet_eq_fun hm (measurable_jointML n ρ)).compl
  have h (x : Word n) : (law n).real
      {s | D (data ρ x s) ≠ jointML n ρ (data ρ x s)} ≤ ε * g n ρ := by
    refine le_trans ?_ (he x)
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    apply measure_mono_ae
    filter_upwards [costs_distinct hρ x] with s hi
    intro hne
    by_contra hu
    exact hne (hi (le_antisymm ((hok x _ hu).2 _) (jointML_spec ρ _ _)))
  have hu := fiber_upper (μ := (PMF.uniformOfFintype (Word n)).toMeasure)
    (ν := law n) (hd.preimage hf) h
  rw [← map_measureReal_apply hf hd] at hu
  exact hu

def SpectralGuarantee (n : ℕ) (ρ ε : ℝ) : Prop := RiskGuarantee ρ (spectralRule n ρ) ε

theorem spectral_comparison (hn : 0 < n) (hρ : 0 < ρ) {ε : ℝ} (hε : 0 ≤ ε)
    (hs : Spectral.Sizes n (Complexity.cutoff n) (delta n) (theta n)
      (Spectral.rounds n (Complexity.cutoff n)))
    (he : ∀ x : Word n, prob ρ (fun y z => multi ρ y z ∨ spectralBad ρ y z) x ≤ ε * g n ρ) :
    SpectralGuarantee n ρ ε :=
  risk_guarantee hn hρ hε (measurable_spectralRule n ρ) he fun x z h =>
    ⟨(not_or.mp h).1, spectral_ml hρ z x (initial n ρ z) (not_or.mp h).2 hs⟩

/-- The same Gaussian estimate works for *every* measurable implementation
using orthonormal bases with off-diagonal Frobenius error at most `n⁻⁶`.
No independence between diagonalizations or between list nodes is required. -/
theorem approximate_band_rate :
    ∀ᶠ n in atTop, ∀ ρ : ℝ, 0 < ρ → (Complexity.cutoff n : ℝ)⁻¹ ≤ ρ / n →
      ρ / n ≤ tailStart n → ∀ D : Detector n, Measurable D → SpectralComputation ρ D →
      RiskGuarantee ρ D (exp (-(n : ℝ) * min (ρ / n) (1 / 2) / 40)) := by
  filter_upwards [eventually_ge_atTop 8, spectral_sizes, frame_failure,
    cutoff_growth 12 (by norm_num : (0 : ℝ) < 6000),
    cutoff_rpow_large (by norm_num : (0 : ℝ) < 1 / 256) 1024,
    cutoff_rpow_large (by norm_num : (0 : ℝ) < 1 / 64) 8,
    small_relative (by norm_num : (0 : ℝ) < 1 / 5)] with n hn hs hf hc hR ht hg
  intro ρ hρ hr hl D hD hcomp
  have hn0 : 0 < n := by omega
  let u := min (ρ / n) (1 / 2)
  have hu : (Complexity.cutoff n : ℝ)⁻¹ ≤ u := le_min hr (by
    rw [inv_eq_one_div]; gcongr; linarith [cutoff_four n])
  refine risk_guarantee hn0 hρ (by positivity) hD
    (E := fun y z => multi ρ y z ∨ spectralBad ρ y z) (fun x => ?_) fun x z h =>
      ⟨(not_or.mp h).1, approximate_ml hρ z x (not_or.mp h).2 hs (hcomp z)⟩
  obtain ⟨hm, _, hb⟩ := two_tests_rate hn0 hρ hu (min_le_left _ _) (min_le_right _ _) hc x
  have hd := (spectral_relative hn0 hρ hl ht).trans hb
  refine (prob_or ρ (multi ρ) (spectralBad ρ) x).trans ?_
  linarith only [hm, hf, hd, spectral_failure hn hρ hr hR x,
    mul_le_mul_of_nonneg_left (hg ρ hρ) (exp_pos (-(n : ℝ) * u / 40)).le]

/-- On the entire closed spectral band the exponent is at least `n / (40 J)`.
Keeping the actual SNR in the exponent also gives exponential decay at
every fixed linear SNR. No AMP or pinned-channel estimate is used. -/
theorem spectral_band_rate :
    ∀ᶠ n in atTop, ∀ ρ : ℝ, 0 < ρ → (Complexity.cutoff n : ℝ)⁻¹ ≤ ρ / n →
      ρ / n ≤ tailStart n →
      SpectralGuarantee n ρ (exp (-(n : ℝ) * min (ρ / n) (1 / 2) / 40)) := by
  filter_upwards [approximate_band_rate] with n h
  exact fun ρ hρ hr hl => h ρ hρ hr hl _ (measurable_spectralRule n ρ)
    (spectralRule_computation n ρ)

theorem spectral_linear {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in atTop, SpectralGuarantee n (c * n) (exp (-(n : ℝ) * min c (1 / 2) / 40)) := by
  filter_upwards [eventually_gt_atTop 0, spectral_band_rate,
    cutoff_tendsto.eventually (eventually_ge_atTop c⁻¹),
    cutoff_rpow_large (by norm_num : (0 : ℝ) < 1 / 64) c] with n hn h hj ht
  have he : c * n / (n : ℝ) = c := mul_div_cancel_right₀ _ (by positivity)
  have hu : (Complexity.cutoff n : ℝ)⁻¹ ≤ c :=
    (inv_le_iff_one_le_mul₀ (by linarith [cutoff_four n])).mpr
      ((inv_le_iff_one_le_mul₀' hc).mp hj)
  simpa only [he] using h (c * n) (by positivity) (by rwa [he]) (by rwa [he])

theorem spectral_band_uniform {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ρ : ℝ, 0 < ρ → start n ≤ ρ → ρ / n < tailStart n →
      SpectralGuarantee n ρ ε := by
  filter_upwards [eventually_gt_atTop 0, spectral_sizes,
    cutoff_growth 12 (by norm_num : (0 : ℝ) < 6000), small_relative (half_pos hε),
    spectral_negligible _ (half_pos hε)] with n hn hs hc ht hbad
  intro ρ hρ hr hl
  refine spectral_comparison hn hρ hε.le hs fun x => ?_
  refine (prob_or ρ (multi ρ) (spectralBad ρ) x).trans ?_
  linarith only [((two_tests hn hρ hr hc x).1.trans (ht ρ hρ)), hbad ρ hρ hr hl x]

def pinnedRule : Family := fun n ρ z =>
  finish ρ z (chooseBest ρ z (initial n ρ z) (pins n ρ z))

open Classical in
theorem bounded_detector (low : Family) (n : ℕ) (ρ : ℝ) (z : Observation n) :
    detector (boundedPlan low) n ρ z =
      if ρ < start n then low n ρ z
      else if z ∈ Complexity.quickReject warm n ρ then
        if ρ / n < tailStart n then spectralRule n ρ z else pinnedRule n ρ z
      else initial n ρ z := by
  classical
  by_cases hr : ρ < start n
  · simp [detector, hr, boundedPlan]
  have he : Complexity.quickReject warm n ρ = {z | ¬Complexity.QuickPass ρ z (initial n ρ z)} :=
    ite_eq_left (le_of_not_gt hr)
  by_cases h : Complexity.QuickPass ρ z (initial n ρ z) <;>
    simp [detector, hr, boundedPlan, quick, h, he, spectralRule, pinnedRule]

theorem implementation {low : Family} (h : ∀ n ρ, Measurable (low n ρ)) :
    Implementation (boundedPlan low) := by
  classical
  refine ⟨fun n ρ hρ => ?_, fun _ _ hρ _ => safe_quick _ hρ⟩
  rw [funext (bounded_detector low n ρ)]
  by_cases hr : ρ < start n
  · simpa only [hr, ↓reduceIte] using h n ρ
  simp only [hr, ↓reduceIte]
  refine Measurable.ite (Complexity.measurable_quickReject measurable_warm _ _) ?_
    (measurable_initial _ _)
  by_cases ht : ρ / n < tailStart n
  · simpa only [ht, ↓reduceIte] using measurable_spectralRule n ρ
  simp only [ht, ↓reduceIte]
  exact measurable_finish _ (measurable_chooseBest _ (measurable_initial _ _) (measurable_pins _ _))

theorem concrete_implementation : Implementation (boundedPlan bitFirst) :=
  implementation measurable_bitFirst

/-! ### From channel obstructions to the genie-relative target

The statistical inputs here no longer mention a list or a decision. The
moderate branch needs only the joint shifted witness/second-gain estimate;
the terminal bucket loss is bounded separately under the Gaussian law. -/

namespace Radius

private theorem shell_tail (n : ℕ) (a : ℝ) :
    (stdGaussian (Tail.Vec n)).real {w | n * a ^ 2 ≤ ‖w‖ ^ 2} ≤
      (√2 * exp (-(a ^ 2) / 4)) ^ n := by
  refine (GaussianTails.norm_sq_upper n _).trans_eq ?_
  rw [mul_pow, ← exp_nat_mul, mul_comm (√2 ^ n)]
  congr 2
  ring

private theorem shell_factor (k : ℕ) :
    (k + 2 : ℝ) * (√2 * exp (-((k : ℝ) ^ 2) / 4)) ≤ 512 * (1 / 2 : ℝ) ^ k := by
  have hk : 0 ≤ (k : ℝ) := by positivity
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_exp, log_sqrt (by norm_num), log_pow, log_div one_ne_zero (by norm_num), log_one,
    show (512 : ℝ) = 2 ^ 9 by norm_num, log_pow]
  push_cast
  linarith only [log_le_sub_one_of_pos (by positivity : 0 < (k : ℝ) + 2), log_two_gt_d9,
    mul_le_mul_of_nonneg_left log_two_lt_d9.le hk, hk, sq_nonneg ((k : ℝ) - 4)]

/-- Integrate a fixed-radius channel estimate without assuming measurability
of the existential witness. The large-noise remainder must retain a power
of `1/r` per row, however fast the SNR grows. -/
theorem mixture {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hn : 0 < n) {a r η : ℝ} (ha : 0 < a) (hr : 0 < r) (hη : 0 < η)
    (hl : 4 ≤ a * r) (hu : 64 ≤ η * a ^ 2 * r)
    (S : ℝ → Set Ω) (hm : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → S u ⊆ S v)
    (hs : ∀ u : ℝ, 1 / r ≤ u → u ≤ a → μ.real (S u) ≤ (η / 2048 * u) ^ n) :
    (μ.prod (stdGaussian (Tail.Vec n))).real
      {z | z.1 ∈ S ((1 + ‖z.2‖ / √n) / r)} ≤ (η / r) ^ n := by
  let ν := stdGaussian (Tail.Vec n)
  let T := {w : Tail.Vec n | n * (a * r / 2) ^ 2 ≤ ‖w‖ ^ 2}
  let I := Finset.range (⌊a * r⌋₊ + 1)
  let u := fun k : ℕ => min a (((k : ℝ) + 2) / r)
  let U := fun k : ℕ => S (u k) ×ˢ {w : Tail.Vec n | n * (k : ℝ) ^ 2 ≤ ‖w‖ ^ 2}
  have htail : ν.real T ≤ (η / (2 * r)) ^ n := by
    refine (shell_tail _ _).trans (pow_le_pow_left₀ (by positivity) ?_ _)
    rw [neg_div, exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    have h₂ : √2 ≤ 2 := by norm_num [Real.sqrt_le_iff]
    linarith only [hη, mul_le_mul_of_nonneg_right hu hr.le, mul_le_mul_of_nonneg_right h₂ hr.le,
      mul_le_mul_of_nonneg_left (add_one_le_exp ((a * r / 2) ^ 2 / 4)) hη.le]
  have hk (k : ℕ) : (μ.prod ν).real (U k) ≤ (η / (4 * r)) ^ n * (1 / 2 : ℝ) ^ k := by
    have hk0 : 0 ≤ (k : ℝ) := by positivity
    have hlu : 1 / r ≤ u k := le_min ((div_le_iff₀ hr).mpr (by linarith only [hl]))
      (div_le_div_of_nonneg_right (by linarith only [hk0]) hr.le)
    have hup := min_le_right a (((k : ℝ) + 2) / r)
    unfold U
    rw [measureReal_prod_prod]
    refine (mul_le_mul (hs _ hlu (min_le_left _ _)) (shell_tail n k) measureReal_nonneg
      (by unfold u; positivity)).trans ?_
    rw [← mul_pow]
    refine le_trans (pow_le_pow_left₀ (by unfold u; positivity)
      (show η / 2048 * u k * (√2 * exp (-((k : ℝ) ^ 2) / 4)) ≤
        η / (4 * r) * (1 / 2 : ℝ) ^ k from ?_) n) ?_
    · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hup (by positivity :
        0 ≤ η / 2048)) (by positivity)).trans ?_
      convert mul_le_mul_of_nonneg_left (shell_factor k)
        (by positivity : 0 ≤ η / (2048 * r)) using 1 <;> ring
    · rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_of_le_one (by positivity)
        (pow_le_one₀ (by norm_num) (by norm_num)) hn.ne') (by positivity)
  have hnoise (w : Tail.Vec n) {c : ℝ} (hc : 0 ≤ c) (h : c ≤ ‖w‖ / √n) :
      n * c ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [le_div_iff₀ (by positivity)] at h
    simpa only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), mul_comm] using
      pow_le_pow_left₀ (by positivity) h 2
  refine (measureReal_mono (s₂ := (Set.univ ×ˢ T) ∪ ⋃ k ∈ I, U k) ?_).trans
    ((measureReal_union_le _ _).trans ?_)
  · rintro ⟨H, w⟩ hz
    rcases le_or_gt (a * r / 2) (‖w‖ / √n) with h | h
    · exact .inl ⟨trivial, hnoise w (by positivity) h⟩
    let k := ⌊‖w‖ / √n⌋₊
    have hk₁ : (k : ℝ) ≤ ‖w‖ / √n := Nat.floor_le (by positivity)
    have hk₂ : ‖w‖ / √n < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hi : k ∈ I := Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono
      (show ‖w‖ / √n ≤ a * r by linarith only [h, hl])))
    refine .inr (Set.mem_iUnion₂.mpr ⟨k, hi, hm ?_ ?_ hz, hnoise w (by positivity) hk₁⟩)
    · positivity
    · exact le_min ((div_le_iff₀ hr).mpr (by linarith only [hl, h]))
        (div_le_div_of_nonneg_right (by linarith only [hk₂]) hr.le)
  · rw [measureReal_prod_prod, probReal_univ, one_mul]
    refine (add_le_add htail ((measureReal_biUnion_finset_le I U).trans
      (Finset.sum_le_sum fun k _ => hk k))).trans ?_
    rw [← Finset.mul_sum]
    have hd (d : ℝ) (hd : 1 ≤ d) : (η / (d * r)) ^ n * d ≤ (η / r) ^ n := by
      have hd0 : 0 < d := by linarith
      refine (mul_le_mul_of_nonneg_left (le_self_pow₀ hd hn.ne') (by positivity)).trans_eq ?_
      rw [← mul_pow]
      congr 1
      field_simp
    linarith only [hd 2 (by norm_num), hd 4 (by norm_num),
      mul_le_mul_of_nonneg_left (sum_geometric_two_le (⌊a * r⌋₊ + 1))
        (by positivity : 0 ≤ (η / (4 * r)) ^ n)]

end Radius

def ShiftedEstimate : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ p, 3 + p = n → ∀ ρ : ℝ, 0 < ρ →
    tailStart n ≤ ρ / n → logb 2 ρ ≤ (n : ℝ) ^ 6 → ∀ x : Tail.Word p,
    ((GaussianTails.rows n p).prod (stdGaussian (Tail.Vec n))).real (Tail.shiftedWitnessBad x n ρ) ≤
      (1 / 8 / √(ρ / n)) ^ n

structure ChannelEstimates : Prop where
  shifted : ShiftedEstimate
  signed : ∃ C : ℕ, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ p, 3 + p = n → ∀ ρ : ℝ, 0 < ρ →
    (n : ℝ) ^ 6 < logb 2 ρ → ∀ x : Tail.Word p, Tail.SignedNetEstimate C n x ρ

theorem ShiftedEstimate.channel (h : ShiftedEstimate) : ChannelEstimates := by
  refine ⟨h, 1, le_rfl, ?_⟩
  filter_upwards [eventually_ge_atTop 256] with n hn
  exact fun p hp ρ hρ he x => Tail.signedNetEstimate x hn (by omega) hρ he

def witnessSection {p : ℕ} (n : ℕ) (x : Tail.Word p) (k : ℕ) (u : ℝ) :=
  {H : Fin n → Tail.Vec p | let B := Tail.normalizedChannel H
    B.toEuclideanLin.singularValues (p - 2) ≤ 4 * u ∧ Tail.Shifted.Witness B x k u}

/-- Fixed `k`, fixed radius, channel only. The simultaneous second-gain
test and the signed, shifted witness are essential parts of this event. -/
def FixedRadiusEstimate : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ᶠ n : ℕ in atTop, ∀ p, 3 + p = n → ∀ x : Tail.Word p,
    ∀ k, Tail.smallBucketCount n / 4 < k → k ≤ p → ∀ u : ℝ, exp (-((n : ℝ) ^ 6)) ≤ u → u ≤ a →
      (GaussianTails.rows n p).real (witnessSection n x k u) ≤ (u / 32768) ^ n

/-- The net argument is needed only above the tiny-radius floor and off
the large singular cluster. The cutoff uses the unnormalized matrix and
decreasing indices. -/
def RegularRadiusEstimate : Prop :=
  ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ p, 3 + p = n → ∀ x : Tail.Word p,
    ∀ k, Tail.smallBucketCount n / 4 < k → k ≤ p → ∀ u : ℝ, exp (-((n : ℝ) ^ 3)) < u → u ≤ a →
      (GaussianTails.rows n p).real (witnessSection n x k u ∩ {H |
        C * u < (GaussianTails.channel H).toLinearMap.singularValues
          (p - GaussianTails.clusterIndex n)}) ≤ (u / 65536) ^ n

/-- Only the orientation is random here. The radii, spectrum and word are
fixed first; the signed certificate may still depend on the rotation. -/
def FiberEstimate : Prop :=
  ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ p, 3 + p = n → ∀ x : Tail.Word p,
    ∀ k, Tail.smallBucketCount n / 4 < k → k ≤ p → ∀ u : ℝ, exp (-((n : ℝ) ^ 3)) < u → u ≤ a →
      GaussianTails.Regular.Fibers n x k C u

theorem FiberEstimate.regular (h : FiberEstimate) : RegularRadiusEstimate := by
  obtain ⟨a, C, ha, hC, h⟩ := h
  refine ⟨min a 1, C, lt_min ha one_pos, hC, ?_⟩
  filter_upwards [h, GaussianTails.Regular.integrate] with n hf hi
  intro p hp x k hl hk u hu hu'
  obtain ⟨hau, hu₁⟩ := le_min_iff.mp hu'
  exact hi p hp x k C u ((exp_pos _).trans hu) hu₁ (hf p hp x k hl hk u hu hau)

theorem RegularRadiusEstimate.fixed (h : RegularRadiusEstimate) : FixedRadiusEstimate := by
  obtain ⟨a, C, ha, hC, h⟩ := h
  refine ⟨min a 1, lt_min ha one_pos, ?_⟩
  filter_upwards [eventually_gt_atTop 0, GaussianTails.rare_cluster hC, Tail.shifted_tiny_radius, h]
    with n hn hc htiny h
  intro p hp x k hl hk u hu hu'
  have hu₀ := (exp_pos _).trans_le hu
  rcases le_or_gt u (exp (-((n : ℝ) ^ 3))) with ht | ht
  · exact (htiny p hp x k hl hk u hu₀ ht).trans (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left hu₀.le (by norm_num) (by norm_num)) _)
  let S := {H : Fin n → Tail.Vec p | C * u < (GaussianTails.channel H).toLinearMap.singularValues
    (p - GaussianTails.clusterIndex n)}
  have hb : (GaussianTails.rows n p).real Sᶜ ≤ (u / 65536) ^ n := by
    refine le_trans ?_ (hc p hp u hu₀ (le_min_iff.mp hu').2)
    refine measureReal_mono ?_
    intro H h'
    change ¬ C * u < (GaussianTails.channel H).toLinearMap.singularValues
      (p - GaussianTails.clusterIndex n) at h'
    exact le_of_not_gt h'
  refine (measureReal_mono (s₂ := (witnessSection n x k u ∩ S) ∪ Sᶜ)
    (fun H hH => or_iff_not_imp_right.mpr fun h' => ⟨hH, not_not.mp h'⟩)).trans
    ((measureReal_union_le _ _).trans ((add_le_add (h p hp x k hl hk u ht
      (le_min_iff.mp hu').1) hb).trans ?_))
  rw [← two_mul]
  refine (mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 2) hn.ne')
    (by positivity)).trans_eq ?_
  rw [← mul_pow, show 2 * (u / 65536) = u / 32768 by ring]

private theorem log_moderate (n : ℕ) (hlog : logb 2 ρ ≤ (n : ℝ) ^ 6) :
    log ρ ≤ (n : ℝ) ^ 6 := by
  rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))] at hlog
  exact hlog.trans (mul_le_of_le_one_right (by positivity) (by linarith only [Real.log_two_lt_d9]))

theorem FixedRadiusEstimate.shifted (h : FixedRadiusEstimate) : ShiftedEstimate := by
  obtain ⟨a, ha, h⟩ := h
  filter_upwards [h, eventually_gt_atTop 0, cutoff_rpow_large
    (by norm_num : (0 : ℝ) < 1 / 64) (max (4 / a) (512 / a ^ 2) ^ 2)] with n h hn hcut
  intro p hd ρ hρ ht hlog x
  let r := √(ρ / n)
  have hr : 0 < r := by unfold r; positivity
  have hmax : max (4 / a) (512 / a ^ 2) ≤ r := le_sqrt_of_sq_le (hcut.trans ht)
  have hl := (div_le_iff₀' ha).mp ((le_max_left _ _).trans hmax)
  have hu := (div_le_iff₀' (sq_pos_of_pos ha)).mp ((le_max_right _ _).trans hmax)
  let I := Finset.Icc (Tail.smallBucketCount n / 4 + 1) p
  let S := fun u => ⋃ k ∈ I, witnessSection n x k u
  have hm : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v → S u ⊆ S v := by
    intro u v h₀ huv H hH
    obtain ⟨k, hk, hσ, d, P, N, hP, hN, he, h₁, h₂, h₃, h₄, h₅, h₆⟩ := Set.mem_iUnion₂.mp hH
    have hsq := pow_le_pow_left₀ h₀ huv 2
    exact Set.mem_iUnion₂.mpr ⟨k, hk, hσ.trans (by gcongr), d, P, N, hP, hN, he, h₁, h₂,
      h₃.trans (by gcongr), h₄, h₅.trans (by gcongr), h₆⟩
  have hs (u : ℝ) (hu : 1 / r ≤ u) (hu' : u ≤ a) :
      (GaussianTails.rows n p).real (S u) ≤ (1 / 8 / 2048 * u) ^ n := by
    have he : exp (-((n : ℝ) ^ 6)) ≤ u := by
      refine le_trans ?_ hu
      rw [← log_le_log_iff (by positivity) (by positivity), log_exp, log_div one_ne_zero hr.ne',
        log_one]
      unfold r
      rw [log_sqrt (by positivity), log_div hρ.ne' (by positivity)]
      linarith only [log_moderate n hlog, Real.log_nonneg (show 1 ≤ (n : ℝ) by exact_mod_cast hn),
        show 0 ≤ (n : ℝ) ^ 6 by positivity]
    have hc : (I.card : ℝ) ≤ 2 ^ n := by
      have hi : I.card ≤ n := by unfold I; rw [Nat.card_Icc]; omega
      exact_mod_cast hi.trans n.lt_two_pow_self.le
    refine (measureReal_biUnion_finset_le I _).trans ((Finset.sum_le_sum (fun k hk =>
      h p hd x k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2 u he hu')).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    have hu₀ := (exp_pos _).trans_le he
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
    rw [← mul_pow]
    congr 1
    ring
  refine (measureReal_mono ?_).trans (Radius.mixture (GaussianTails.rows n p) hn ha hr
    (by norm_num : (0 : ℝ) < 1 / 8) hl (by linarith only [hu]) S hm hs)
  rintro ⟨H, w⟩ ⟨hσ, k, hk, hp, hw⟩
  have he : (1 + ‖w‖ / √n) / r = Tail.Shifted.noiseRadius n ρ ‖w‖ := by
    unfold r
    rw [Tail.Shifted.noiseRadius, Real.sqrt_div hρ.le]
    field_simp
  change H ∈ S ((1 + ‖w‖ / √n) / r)
  rw [he]
  exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk, hp⟩, hσ, hw⟩

theorem shifted_noise_relative (hn : 8 ≤ n) (hρ : 0 < ρ) (ht : 1 ≤ ρ / n)
    (hlog : logb 2 ρ ≤ (n : ℝ) ^ 6) :
    exp (-((n : ℝ) ^ 9) / 4) * √2 ^ n ≤ (1 / 2 : ℝ) ^ n * genieScale n (ρ / n) := by
  have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : 1 ≤ (n : ℝ) := by linarith
  have hln : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog' := log_moderate n hlog
  have hu : log (1 + ρ / n) ≤ 1 + (n : ℝ) ^ 6 := by
    have h : 1 + ρ / n ≤ 2 * ρ := by linarith only [ht, div_le_self hρ.le hn1]
    refine (log_le_log (by positivity) h).trans ?_
    rw [log_mul (by norm_num) hρ.ne']
    exact add_le_add hln hlog'
  have h7 : (n : ℝ) ≤ (n : ℝ) ^ 7 := le_self_pow₀ hn1 (by decide)
  have h9 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hn8 2)
    (show (0 : ℝ) ≤ (n : ℝ) ^ 7 by positivity)
  unfold genieScale
  rw [← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_inv,
    log_sqrt (by norm_num), log_sqrt (by positivity), log_div one_ne_zero (by norm_num),
    log_one, log_exp]
  linarith only [h7, h9, hn1, mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left hln (Nat.cast_nonneg n)]

theorem extreme_relative (hn : 8 ≤ n) (hρ : 0 < ρ) (ht : 1 ≤ ρ / n) :
    1 / √ρ ^ (n + 1) ≤ (1 / 2 : ℝ) ^ n * genieScale n (ρ / n) := by
  have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have he : 8 * (ρ / n) ≤ ρ := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have hs : 1 ≤ √ρ := Real.one_le_sqrt.mpr (by linarith)
  rw [one_div, ← inv_pow]
  refine (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hs) (Nat.le_succ _)).trans
    (relative_power (by positivity) (by positivity) (by norm_num) ?_)
  rw [inv_pow, Real.sq_sqrt hρ.le, inv_mul_le_iff₀ hρ]
  linarith

theorem ChannelEstimates.pinned_bound (h : ChannelEstimates) :
    ∀ᶠ n in atTop, ∀ ρ : ℝ, 0 < ρ → tailStart n ≤ ρ / n → ∀ x : Word n,
      prob ρ (fun y z => y ∉ pins n ρ z) x ≤ 2 * ((1 / 2 : ℝ) ^ n * genieScale n (ρ / n)) := by
  obtain ⟨C, hc, hs⟩ := h.signed
  filter_upwards [eventually_ge_atTop 256, eventually_ge_atTop C, hs, h.shifted,
    cutoff_rpow_large (by norm_num : (0 : ℝ) < 1 / 64) (Tail.bucketTailStart (1 / 8))]
    with n hn hC hs hm hcut
  intro ρ hρ ht x
  have ht1 : 1 ≤ ρ / n := (Real.one_le_rpow
    (le_trans (by norm_num) (cutoff_four n)) (by norm_num : (0 : ℝ) ≤ 1 / 64)).trans ht
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ n by omega)
  rw [pins_eq]
  refine (Tail.pinnedList_miss x hρ (fun _ _ _ => true)).trans ?_
  let y : Tail.Word p := fun j => x (Fin.natAdd 3 j)
  rw [Tail.tailFailureBound, two_mul]
  split
  next hext =>
    have hu := extreme_relative (by omega) hρ ht1
    have hb := le_trans (hs p rfl ρ hρ hext y)
      (Tail.signedNetCost_bound hn (by omega) hc hC hρ hext)
    exact add_le_add (hb.trans hu) ((Tail.extreme_noise_sharp hn hρ hext).trans hu)
  next hext =>
    have hw := hm p rfl ρ hρ ht (le_of_not_gt hext) y
    have hb := Tail.shiftedBad_le_witness y (by omega) (by omega) hρ
      (by norm_num : (0 : ℝ) < 1 / 8) (hcut.trans ht)
    refine add_le_add (hb.trans ((add_le_add hw le_rfl).trans ?_))
      (shifted_noise_relative (by omega) hρ ht1 (le_of_not_gt hext))
    rw [← two_mul]
    refine (mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ 2 ^ (3 + p) from
      le_self_pow₀ (by norm_num) (by omega)) (by positivity)).trans ?_
    rw [← mul_pow]
    refine relative_power (by positivity) (by positivity) (by norm_num) ?_
    rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    linarith only [ht1]

theorem ChannelEstimates.pinned (h : ChannelEstimates) :
    NegligibleOn (fun n ρ => tailStart n ≤ ρ / n) (fun n ρ x z => x ∉ pins n ρ z) := by
  intro ε hε
  filter_upwards [eventually_gt_atTop 0, h.pinned_bound,
    cutoff_growth 12 (by norm_num : (0 : ℝ) < 6000), small_relative (half_pos hε)]
    with n hn hp hg he
  intro ρ hρ hstart ht x
  exact (hp ρ hρ ht x).trans ((mul_le_mul_of_nonneg_left
    ((two_tests hn hρ hstart hg x).2.2.trans (he ρ hρ)) (by norm_num)).trans_eq (by ring))

/-! ### Exponential accuracy including the observable quick return -/

def bounded : Family := detector (boundedPlan bitFirst)

open Classical in
/-- Change only the spectral kernel, retaining both switches and the quick return. -/
def withSpectral (S : Family) : Family := fun n ρ z =>
  if ρ < start n then bitFirst n ρ z
  else if z ∈ Complexity.quickReject warm n ρ then
    if ρ / n < tailStart n then S n ρ z else pinnedRule n ρ z
  else initial n ρ z

theorem withSpectral_exact : withSpectral spectralRule = bounded := by
  funext n ρ z
  exact (bounded_detector bitFirst n ρ z).symm

theorem withSpectral_outside (S : Family) (h : ρ < start n ∨ tailStart n ≤ ρ / n) :
    withSpectral S n ρ = bounded n ρ := by
  rw [← withSpectral_exact]
  funext z
  rcases h with h | h
  · simp only [withSpectral, h, ↓reduceIte]
  · simp only [withSpectral, h.not_gt, ↓reduceIte]

theorem measurable_withSpectral {S : Family} (hρ : 0 < ρ) (hS : Measurable (S n ρ)) :
    Measurable (withSpectral S n ρ) := by
  by_cases h : ρ < start n ∨ tailStart n ≤ ρ / n
  · rw [withSpectral_outside S h]
    exact concrete_implementation.measurable n ρ hρ
  obtain ⟨hr, ht⟩ := not_or.mp h
  unfold withSpectral
  simp only [hr, lt_of_not_ge ht, ↓reduceIte]
  exact Measurable.ite (Complexity.measurable_quickReject measurable_warm _ _) hS
    (measurable_initial _ _)

def highRate (n : ℕ) (ρ : ℝ) : ℝ := exp (-(n : ℝ) * min (ρ / n) (1 / 2) / 40)

theorem highRate_uniform {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ρ : ℝ, start n ≤ ρ → highRate n ρ / 2 ≤ ε := by
  filter_upwards [eventually_gt_atTop 0,
    cutoff_growth 1 (show 0 < 1 + 40 * |log ε| by positivity)] with n hn hj
  intro ρ hr
  have hj0 : 0 < (Complexity.cutoff n : ℝ) := by linarith [cutoff_four n]
  rw [pow_one, ← le_div_iff₀ hj0] at hj
  have hu : (Complexity.cutoff n : ℝ)⁻¹ ≤ min (ρ / n) (1 / 2) := le_min (above_start hn hr) (by
    rw [inv_eq_one_div]; gcongr; linarith [cutoff_four n])
  have hd := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n)
  rw [← div_eq_mul_inv] at hd
  refine (half_le_self (exp_pos _).le).trans ((le_log_iff_exp_le hε).mp ?_)
  linarith only [hd, hj, neg_le_abs (log ε)]

/-- Even without either pinned-channel estimate, joint ML itself has
exponentially small relative excess bit risk throughout the high regime. -/
theorem jointML_high_rate :
    ∀ᶠ n in atTop, ∀ ρ : ℝ, 0 < ρ → start n ≤ ρ →
      0 ≤ B_ML n ρ / B_bit n ρ - 1 ∧ B_ML n ρ / B_bit n ρ - 1 ≤ highRate n ρ / 2 := by
  filter_upwards [eventually_gt_atTop 0, cutoff_growth 12 (by norm_num : (0 : ℝ) < 6000),
    small_relative (by norm_num : (0 : ℝ) < 1 / 2)] with n hn hc hg
  intro ρ hρ hr
  have hu : (Complexity.cutoff n : ℝ)⁻¹ ≤ min (ρ / n) (1 / 2) := le_min (above_start hn hr) (by
    rw [inv_eq_one_div]; gcongr; linarith [cutoff_four n])
  have he (x : Word n) : prob ρ (multi ρ) x ≤ highRate n ρ / 2 * g n ρ := by
    refine (two_tests_rate hn hρ hu (min_le_left _ _) (min_le_right _ _) hc x).1.trans ?_
    exact (mul_le_mul_of_nonneg_left (hg ρ hρ) (exp_pos _).le).trans_eq (by unfold highRate; ring)
  exact (risk_guarantee hn hρ (by unfold highRate; positivity) (measurable_jointML n ρ) he
    (fun _ z h => ⟨h, jointML_spec ρ z⟩)).2.1.2

/-- The factor `n` for collisions comes from changing the transmitted
word, not from multiplying two probabilities of dependent comparisons. -/
theorem high_rate_of_list_with :
    ∀ᶠ n in atTop, ∀ ρ : ℝ, 0 < ρ → start n ≤ ρ →
      (∀ x : Word n, prob ρ (listBad (boundedPlan bitFirst) ρ) x ≤
        4 * ((1 / 2 : ℝ) ^ n * genieScale n (ρ / n))) →
      ∀ S : Family, Measurable (S n ρ) → SpectralComputation ρ (S n ρ) →
      RiskGuarantee ρ (withSpectral S n ρ) (highRate n ρ / 2) := by
  filter_upwards [eventually_gt_atTop 0, spectral_sizes,
    cutoff_growth 12 (by norm_num : (0 : ℝ) < 6000),
    small_relative_mul (by norm_num : (0 : ℝ) < 1 / 14)] with n hn hs hc hg
  intro ρ hρ hr hl S hS hcomp
  let a := boundedPlan bitFirst
  let u := min (ρ / n) (1 / 2)
  let R := highRate n ρ * (2 / (n : ℝ) ^ 2 * genieScale n (ρ / n))
  have hu : (Complexity.cutoff n : ℝ)⁻¹ ≤ u := le_min (above_start hn hr) (by
    rw [inv_eq_one_div]; gcongr; linarith [cutoff_four n])
  have htest := two_tests_rate hn hρ hu (min_le_left _ _) (min_le_right _ _) hc
  have hb (x : Word n) :
      prob ρ (fun y z => bad a ρ y z ∨ collision ρ y z) x ≤ highRate n ρ / 2 * g n ρ := by
    have hm (y : Word n) : prob ρ (multi ρ) y ≤ R := (htest y).1
    have hq : prob ρ (quickBad ρ) x ≤ R := (htest x).2.1
    have hlist : prob ρ (listBad a ρ) x ≤ 4 * R :=
      (hl x).trans (mul_le_mul_of_nonneg_left (htest x).2.2 (by norm_num))
    have hR : 0 ≤ R := measureReal_nonneg.trans (hm x)
    have hsmall : (n : ℝ) * R ≤ highRate n ρ * (1 / 14 * g n ρ) := by
      unfold R
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hg ρ hρ) (exp_pos _).le
    refine (prob_or ρ (bad a ρ) (collision ρ) x).trans ?_
    unfold bad
    linarith only [hm x, hq, hlist, collision_bound ρ x hm, hsmall,
      le_mul_of_one_le_left hR (Nat.one_le_cast.mpr hn),
      prob_or ρ (multi ρ) (fun y z => quickBad ρ y z ∨ listBad a ρ y z) x,
      prob_or ρ (quickBad ρ) (listBad a ρ) x]
  refine risk_guarantee hn hρ (by unfold highRate; positivity)
    (measurable_withSpectral (S := S) hρ hS) hb fun x z h => ?_
  obtain ⟨hb', hc'⟩ := not_or.mp h
  refine ⟨fun e => hb' (.inl e), ?_⟩
  have hexact := high_exact hρ hr (safe_quick _ hρ) hs x z hb' hc'
  rw [bounded_detector] at hexact
  by_cases ht : ρ / n < tailStart n
  · by_cases hz : z ∈ Complexity.quickReject warm n ρ
    · simp only [withSpectral, hr.not_gt, hz, ht, ↓reduceIte]
      refine approximate_ml hρ z x ?_ hs (hcomp z)
      exact fun he => hb' (.inr (.inr (by simpa only [listBad, ht, ↓reduceIte] using he)))
    · simpa only [withSpectral, hr.not_gt, hz, ↓reduceIte] using hexact
  · simpa only [withSpectral, ht, ↓reduceIte] using hexact

theorem high_rate_of_list :
    ∀ᶠ n in atTop, ∀ ρ : ℝ, 0 < ρ → start n ≤ ρ →
      (∀ x : Word n, prob ρ (listBad (boundedPlan bitFirst) ρ) x ≤
        4 * ((1 / 2 : ℝ) ^ n * genieScale n (ρ / n))) →
      RiskGuarantee ρ (bounded n ρ) (highRate n ρ / 2) := by
  filter_upwards [high_rate_of_list_with] with n h
  intro ρ hρ hr hl
  rw [← withSpectral_exact]
  exact h ρ hρ hr hl _ (measurable_spectralRule n ρ) (spectralRule_computation n ρ)

/-- Unlike `spectral_band_rate`, this is for the complete detector with
early returns. The upper endpoint belongs to the pinned branch. -/
theorem withSpectral_band_rate :
    ∀ᶠ n in atTop, ∀ ρ : ℝ, 0 < ρ → (Complexity.cutoff n : ℝ)⁻¹ ≤ ρ / n →
      ρ / n < tailStart n → ∀ S : Family, Measurable (S n ρ) → SpectralComputation ρ (S n ρ) →
      RiskGuarantee ρ (withSpectral S n ρ) (highRate n ρ / 2) := by
  filter_upwards [eventually_ge_atTop 8, start_eventually, frame_failure, high_rate_of_list_with,
    cutoff_rpow_large (by norm_num : (0 : ℝ) < 1 / 256) 1024,
    cutoff_rpow_large (by norm_num : (0 : ℝ) < 1 / 64) 8] with n hn he hf h hR ht
  intro ρ hρ hr hl
  have hn0 : 0 < n := by omega
  have hs : start n ≤ ρ := by
    rw [he, div_eq_mul_inv, mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hr
  refine h ρ hρ hs fun x => ?_
  simp only [prob, listBad, hl, ↓reduceIte]
  change prob ρ (spectralBad ρ) x ≤ _
  linarith only [spectral_failure hn hρ hr hR x, hf, spectral_relative hn0 hρ hl.le ht]

theorem bounded_band_rate :
    ∀ᶠ n in atTop, ∀ ρ : ℝ, 0 < ρ → (Complexity.cutoff n : ℝ)⁻¹ ≤ ρ / n →
      ρ / n < tailStart n → RiskGuarantee ρ (bounded n ρ) (highRate n ρ / 2) := by
  filter_upwards [withSpectral_band_rate] with n h
  intro ρ hρ hr hl
  rw [← withSpectral_exact]
  exact h ρ hρ hr hl _ (measurable_spectralRule n ρ) (spectralRule_computation n ρ)

theorem bounded_linear {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, RiskGuarantee (c * n) (bounded n (c * n))
      (exp (-(n : ℝ) * min c (1 / 2) / 40) / 2) := by
  filter_upwards [eventually_gt_atTop 0, bounded_band_rate,
    cutoff_tendsto.eventually (eventually_ge_atTop c⁻¹),
    cutoff_rpow_large (by norm_num : (0 : ℝ) < 1 / 64) (c + 1)] with n hn h hj ht
  have he : c * n / (n : ℝ) = c := mul_div_cancel_right₀ _ (by positivity)
  have hu : (Complexity.cutoff n : ℝ)⁻¹ ≤ c :=
    (inv_le_iff_one_le_mul₀ (by linarith [cutoff_four n])).mpr
      ((inv_le_iff_one_le_mul₀' hc).mp hj)
  have hl : c < tailStart n := (lt_add_one c).trans_le ht
  simpa only [highRate, he] using h (c * n) (by positivity) (by rwa [he]) (by rwa [he])

/-- The signed estimate already controls failed halvings below the extreme
switch. This includes equality at both cutoffs and all quick returns. -/
theorem bounded_high :
    ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, 0 < ρ → (n : ℝ) ^ (70000 * n ^ 2) ≤ ρ →
      RiskGuarantee ρ (bounded n ρ) (exp (-(n : ℝ) / 80) / 2) := by
  filter_upwards [eventually_ge_atTop 256, high_rate_of_list, start_eventually,
    cutoff_growth 1 (by norm_num : (0 : ℝ) < 1)] with n hn h hs hj
  intro ρ hρ he
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have ht : (n : ℝ) ≤ ρ / n := by
    rw [le_div_iff₀ (by linarith), ← sq]
    exact (pow_le_pow_right₀ hn₁ (show 2 ≤ 70000 * n ^ 2 by
      have := Nat.le_self_pow (by decide : 2 ≠ 0) n
      omega)).trans he
  have ht₁ := hn₁.trans ht
  have hc : 1 ≤ (Complexity.cutoff n : ℝ) := by linarith [cutoff_four n]
  have hstart : start n ≤ ρ := by
    rw [hs]
    exact (div_le_self (Nat.cast_nonneg n) hc).trans
      ((one_le_div (by linarith : (0 : ℝ) < n)).mp ht₁)
  have htail : tailStart n ≤ ρ / n := by
    rw [one_mul, pow_one] at hj
    exact (Real.rpow_le_self_of_one_le hc (by norm_num : (1 : ℝ) / 64 ≤ 1)).trans (hj.trans ht)
  rw [show exp (-(n : ℝ) / 80) = highRate n ρ by
    rw [highRate, min_eq_right (by linarith)]; congr 1; ring]
  refine h ρ hρ hstart fun x => ?_
  have hu := extreme_relative (by omega) hρ ht₁
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ n by omega)
  simp only [prob, listBad, htail.not_gt, ↓reduceIte, boundedPlan, pins_eq]
  refine (Tail.gaussian_pinned_high x hn hρ he (fun _ _ _ => true)).trans ?_
  rw [show 4 / √ρ ^ (3 + p + 1) = 4 * (1 / √ρ ^ (3 + p + 1)) by ring]
  exact mul_le_mul_of_nonneg_left hu (by norm_num)

theorem bounded_extreme :
    ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, 0 < ρ → (n : ℝ) ^ 6 < logb 2 ρ →
      RiskGuarantee ρ (bounded n ρ) (exp (-(n : ℝ) / 80) / 2) := by
  filter_upwards [eventually_ge_atTop 256, bounded_high] with n hn h
  exact fun ρ hρ he => h ρ hρ (Tail.high_of_extreme hn hρ he)

/-- The lower endpoint depends only on the error tolerance, not on `n`.
This covers arbitrarily slowly diverging SNRs up to the pinned switch. -/
theorem bounded_growing {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop, ∀ ρ : ℝ, b ≤ ρ → ρ / n < tailStart n →
      (0 < B_bit n ρ ∧ 0 ≤ B ρ (bounded n ρ) / B_bit n ρ - 1 ∧
        B ρ (bounded n ρ) / B_bit n ρ - 1 ≤ ε) ∧
      (0 < P_ML n ρ ∧ 0 ≤ P ρ (bounded n ρ) / P_ML n ρ - 1 ∧
        P ρ (bounded n ρ) / P_ML n ρ - 1 ≤ ε) := by
  obtain ⟨b, hb, hm⟩ := training_excess.above hε
  refine ⟨b, hb, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hm, Correction.block_below hε,
    bounded_band_rate, highRate_uniform hε] with n hn hbit hp hs hd
  intro ρ hr ht
  have hρ := hb.trans_le hr
  rcases lt_or_ge ρ (start n) with hl | hl
  · have he : bounded n ρ = bitFirst n ρ := by funext z; simp [bounded, detector, hl, boundedPlan]
    rw [he]
    have h₁ := (g_pos _ _).trans_le (g_le_B_bit hn hρ.le)
    have h₂ := (g_pos _ _).trans_le (g_le_P_ML hn hρ.le)
    have hm := measurable_bitFirst n ρ
    exact ⟨⟨h₁, ratio_bounds h₁ (B_bit_le _ hm) (hbit ρ hr hl)⟩,
      ⟨h₂, ratio_bounds h₂ (P_ML_le _ hm) (hp ρ hρ hl)⟩⟩
  · obtain ⟨_, ⟨h₁, h₂, h₃⟩, h₄, h₅, h₆⟩ := hs ρ hρ (above_start hn hl) ht
    exact ⟨⟨h₁, h₂, h₃.trans (hd ρ hl)⟩, h₄, h₅, h₆.trans (hd ρ hl)⟩

theorem bounded_middle {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ρ : ℝ, (Nat.clog 2 n : ℝ) / 8 < ρ → ρ / n < tailStart n →
      (0 < B_bit n ρ ∧ 0 ≤ B ρ (bounded n ρ) / B_bit n ρ - 1 ∧
        B ρ (bounded n ρ) / B_bit n ρ - 1 ≤ ε) ∧
      (0 < P_ML n ρ ∧ 0 ≤ P ρ (bounded n ρ) / P_ML n ρ - 1 ∧
        P ρ (bounded n ρ) / P_ML n ρ - 1 ≤ ε) := by
  obtain ⟨b, _, h⟩ := bounded_growing hε
  filter_upwards [h, (tendsto_natCast_atTop_atTop.comp depth_tendsto).eventually
    (eventually_ge_atTop (8 * b))] with n hn hl
  intro ρ hr
  change 8 * b ≤ (Nat.clog 2 n : ℝ) at hl
  exact hn ρ (by linarith)

theorem ChannelEstimates.high_rate (hc : ChannelEstimates) :
    ∀ᶠ n in atTop, ∀ ρ : ℝ, 0 < ρ → start n ≤ ρ →
      RiskGuarantee ρ (bounded n ρ) (highRate n ρ / 2) := by
  filter_upwards [eventually_gt_atTop 0, bounded_band_rate, high_rate_of_list, hc.pinned_bound]
    with n hn hb h hp
  intro ρ hρ hs
  rcases lt_or_ge (ρ / n) (tailStart n) with ht | ht
  · exact hb ρ hρ (above_start hn hs) ht
  refine h ρ hρ hs fun x => ?_
  simp only [prob, listBad, ht.not_gt, ↓reduceIte, boundedPlan]
  exact (hp ρ hρ ht x).trans (mul_le_mul_of_nonneg_right (by norm_num)
    (by unfold genieScale; positivity))

/-- Claim (A) of `all-rho`, with a fixed exponent, for the actual bounded
detector. Neither the AMP nor the low-SNR margin hypotheses occur here. -/
theorem ChannelEstimates.tail_rate (hc : ChannelEstimates) :
    ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, 0 < ρ → 1 / 2 ≤ ρ / n →
      (Complexity.observationLaw n ρ).real {z | bounded n ρ z ≠ jointML n ρ z} / B_bit n ρ +
        (B ρ (bounded n ρ) / B_bit n ρ - 1) ≤ exp (-(n : ℝ) / 80) := by
  filter_upwards [eventually_gt_atTop 0, start_eventually, hc.high_rate] with n hn he h
  intro ρ hρ ht
  have hs : start n ≤ ρ := by
    rw [he, div_eq_mul_inv, mul_comm]
    refine (le_div_iff₀ (by positivity)).mp (le_trans ?_ ht)
    rw [inv_eq_one_div]; gcongr; linarith [cutoff_four n]
  have hr := h ρ hρ hs
  refine (add_le_add hr.1 hr.2.1.2.2).trans_eq ?_
  rw [add_halves, highRate, min_eq_right ht]
  congr 1
  ring

/-- The block theorem is independent of fixed-SNR AMP and all bit-margin
estimates. Only the high-SNR pinned-channel events are still inputs. -/
theorem ChannelEstimates.block_uniform (hc : ChannelEstimates) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ρ : ℝ, 0 < ρ → 0 < P_ML n ρ ∧
      0 ≤ P ρ (bounded n ρ) / P_ML n ρ - 1 ∧ P ρ (bounded n ρ) / P_ML n ρ - 1 ≤ ε := by
  filter_upwards [eventually_gt_atTop 0, Correction.block_below hε, hc.high_rate,
    highRate_uniform hε] with n hn hl hh hd
  intro ρ hρ
  rcases lt_or_ge ρ (start n) with hr | hr
  · have he : bounded n ρ = bitFirst n ρ := by funext z; simp [bounded, detector, hr, boundedPlan]
    rw [he]
    have hp := (g_pos n ρ).trans_le (g_le_P_ML hn hρ.le)
    exact ⟨hp, ratio_bounds hp (P_ML_le ρ (measurable_bitFirst n ρ)) (hl ρ hρ hr)⟩
  · obtain ⟨hp, h₁, h₂⟩ := (hh ρ hρ hr).2.2
    exact ⟨hp, h₁, h₂.trans (hd ρ hr)⟩

theorem bounded_all_snr (hb : BitEstimates) (hc : ChannelEstimates) :
    UniformRelativeRisk (detector (boundedPlan bitFirst)) :=
  all_snr_of_estimates concrete_implementation ⟨hb.below, hc.pinned⟩

theorem all_snr_of_regular (ha : FixedAMP) (hr : RegularRadiusEstimate) :
    UniformRelativeRisk bounded :=
  bounded_all_snr ha.bits hr.fixed.shifted.channel

theorem all_snr_of_fibers (ha : FixedAMP) (hf : FiberEstimate) :
    UniformRelativeRisk bounded :=
  all_snr_of_regular ha hf.regular

theorem withSpectral_all_snr (hb : BitEstimates) (hc : ChannelEstimates) {S : Family}
    (hS : ∀ n ρ, 0 < ρ → Measurable (S n ρ) ∧ SpectralComputation ρ (S n ρ)) :
    UniformRelativeRisk (withSpectral S) := by
  intro ε hε
  filter_upwards [eventually_gt_atTop 0, bounded_all_snr hb hc ε hε,
    withSpectral_band_rate, highRate_uniform hε] with n hn h hr hd
  intro ρ hρ
  by_cases he : ρ < start n ∨ tailStart n ≤ ρ / n
  · rw [withSpectral_outside S he]
    exact h ρ hρ
  obtain ⟨hl, ht⟩ := not_or.mp he
  obtain ⟨hm, hs⟩ := hS n ρ hρ
  obtain ⟨_, ⟨hb₀, hb₁, hb₂⟩, hp₀, hp₁, hp₂⟩ :=
    hr ρ hρ (above_start hn (le_of_not_gt hl)) (lt_of_not_ge ht) S hm hs
  have hu := hd ρ (le_of_not_gt hl)
  exact ⟨⟨hb₀, hb₁, hb₂.trans hu⟩, hp₀, hp₁, hp₂.trans hu⟩

/-! ### Charging the same branch that returns the decision -/

def spectralSlots (n : ℕ) : ℕ :=
  let j := Complexity.cutoff n
  (2 * j + 3) ^ (j ^ 2) * (Spectral.rounds n j + 1) + (j ^ 14 + 1) ^ (j ^ 8)

theorem spectral_slots_from (A : Spectral.Map n) (v : Tail.Vec n) (p : Word n)
    (U : Submodule ℝ (Tail.Vec n)) (z : Tail.Vec n) (B : Spectral.Masks U) :
    let j := Complexity.cutoff n
    let η := (j : ℝ)⁻¹
    let S := Spectral.candidates U j (theta n) (√n * η) η (j ^ 2) (Spectral.rounds n j) z B
    let q := Spectral.best A v p S
    S.card + (Spectral.tree (Spectral.repairStep A v η (j ^ 14)) (j ^ 8) q).card ≤ spectralSlots n :=
  Nat.add_le_add (Spectral.candidates_card _ _ _ _ _ _ _ _ B)
    (Spectral.tree_card _ (Spectral.card_repairStep _ _ _ _) _ _)

theorem spectral_slots (A : Spectral.Map n) (v : Tail.Vec n) (p : Word n) :
    let j := Complexity.cutoff n
    let η := (j : ℝ)⁻¹
    let S := Spectral.candidates (Spectral.weak A η) j (theta n) (√n * η) η (j ^ 2)
      (Spectral.rounds n j) (Spectral.center A η v)
    let q := Spectral.best A v p S
    S.card + (Spectral.tree (Spectral.repairStep A v η (j ^ 14)) (j ^ 8) q).card ≤ spectralSlots n :=
  spectral_slots_from A v p _ _ (Spectral.frame _)

theorem spectral_slots_le (hn : 0 < n) : (spectralSlots n : ℝ) ≤ Complexity.candidates 32 n := by
  let j := Complexity.cutoff n
  have hj : 4 ≤ j := by exact_mod_cast cutoff_four n
  have hj1 : 1 ≤ j := by omega
  have hp : 0 < j := by omega
  have hd : Spectral.rounds n j ≤ j ^ 12 := by
    apply Nat.ceil_le.mpr
    push_cast
    exact (mul_le_mul_of_nonneg_left (log_le_cutoff hn) (sq_nonneg (j : ℝ))).trans_eq
      (pow_add (j : ℝ) 2 10).symm
  have ha (d : ℕ) : j ^ d + 1 ≤ j ^ (d + 1) := by
    rw [pow_succ]
    have h := Nat.mul_le_mul_left (j ^ d) hj
    have := one_le_pow₀ hj1 (n := d)
    omega
  let e := 2 * j ^ 2 + 13 + 15 * j ^ 8
  have h₁ : (2 * j + 3) ^ (j ^ 2) * (Spectral.rounds n j + 1) ≤ j ^ e := by
    refine le_trans (b := (j ^ 2) ^ (j ^ 2) * j ^ 13)
      (Nat.mul_le_mul (Nat.pow_le_pow_left (by nlinarith) _) ((Nat.add_le_add_right hd 1).trans
        (ha 12))) ?_
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_right₀ hj1 (by unfold e; omega)
  have h₂ : (j ^ 14 + 1) ^ (j ^ 8) ≤ j ^ e := by
    refine (Nat.pow_le_pow_left (ha 14) _).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ hj1 (by unfold e; omega)
  have h₃ : spectralSlots n ≤ j ^ (32 * (j ^ 2 + j ^ 8)) := by
    refine (Nat.add_le_add h₁ h₂).trans ?_
    rw [← two_mul]
    refine (Nat.mul_le_mul_right _ (show 2 ≤ j by omega)).trans ?_
    rw [← pow_succ']
    apply pow_le_pow_right₀ hj1
    have := one_le_pow₀ hj1 (n := 2)
    unfold e
    omega
  refine (Nat.cast_le.mpr h₃).trans_eq ?_
  rw [Nat.cast_pow, ← Real.exp_log (by positivity : 0 < (j : ℝ) ^ (32 * (j ^ 2 + j ^ 8) : ℕ)),
    Real.log_pow]
  unfold Complexity.candidates Complexity.listExponent
  congr 1
  push_cast
  unfold j
  ring

open Classical in
/-- The second component is the reserved arithmetic budget, not a timing
measurement. Only an actual failed high-SNR test reserves the large kernels.
In particular the cheap return cannot be charged for a Gram product. -/
def executeWith (S : Family) (M : ℕ → ℕ) (n : ℕ) (ρ : ℝ) (z : Observation n) : Word n × ℝ :=
  let front := (Complexity.frontOps n ρ : ℝ)
  if ρ < start n then (bitFirst n ρ z, front)
  else if z ∈ Complexity.quickReject warm n ρ then
    (if ρ / n < tailStart n then S n ρ z else pinnedRule n ρ z,
      front + 40 * Complexity.fullWork M 32 2 n)
  else (initial n ρ z, front)

theorem executeWith_spec (S : Family) (M : ℕ → ℕ) (n : ℕ) (ρ : ℝ) (z : Observation n) :
    executeWith S M n ρ z = (withSpectral S n ρ z, Complexity.reservedWork M 32 2 warm n ρ z) := by
  classical
  rw [executeWith, withSpectral, Complexity.reservedWork]
  by_cases hr : ρ < start n
  · have he : z ∉ Complexity.quickReject warm n ρ := by
      unfold start at hr
      rw [Complexity.quickReject, ite_eq_right (not_le.mpr hr)]
      exact Set.notMem_empty _
    simp [Set.indicator, hr, he]
  by_cases he : z ∈ Complexity.quickReject warm n ρ <;> simp [Set.indicator, hr, he]

def execute := executeWith spectralRule

theorem execute_spec (M : ℕ → ℕ) (n : ℕ) (ρ : ℝ) (z : Observation n) :
    execute M n ρ z =
      (detector (boundedPlan bitFirst) n ρ z, Complexity.reservedWork M 32 2 warm n ρ z) := by
  rw [execute, executeWith_spec, withSpectral_exact]
  rfl

def work (M : ℕ → ℕ) : Complexity.Work := fun n ρ z => (execute M n ρ z).2

theorem work_eq (M : ℕ → ℕ) : work M = Complexity.reservedWork M 32 2 warm := by
  funext n ρ z
  exact congrArg Prod.snd (execute_spec M n ρ z)

def WorkBounds (M : ℕ → ℕ) (a : ℝ) : Prop :=
  (∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, ∀ ρ : ℝ, 0 < ρ → ∀ z,
    ‖work M n ρ z‖ ≤ K * ‖(n : ℝ) ^ a‖) ∧
  (∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, ∀ ρ : ℝ, 0 < ρ →
    Integrable (work M n ρ) (Complexity.observationLaw n ρ) ∧
    ‖Complexity.meanWork (work M) n ρ‖ ≤ K * ((n : ℝ) ^ 2 * Real.log n))

private theorem worst_reservation {M : ℕ → ℕ} {f : ℕ → ℝ}
    (h : Asymptotics.IsBigO atTop (Complexity.fullWork M 32 2) f) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, ∀ ρ : ℝ, 0 < ρ → ∀ z,
      ‖work M n ρ z‖ ≤ K * ‖f n‖ := by
  rw [work_eq]
  obtain ⟨K, hK, hk⟩ := h.exists_pos
  refine ⟨840 * K, by positivity, ?_⟩
  filter_upwards [Asymptotics.isBigOWith_iff.mp hk] with n hn
  intro ρ _ z
  rw [mul_assoc]
  exact (Complexity.reserved_bounds M 32 2 warm n ρ z).1.trans
    (mul_le_mul_of_nonneg_left ((Real.le_norm_self _).trans hn) (by norm_num))

theorem work_bounds {M : ℕ → ℕ} {w ε : ℝ} (hw : 2 ≤ w) (hε : 0 < ε)
    (hm : Complexity.ProductBound M (w + ε / 2)) : WorkBounds M (w + 1 / 2 + ε) := by
  refine ⟨worst_reservation (Complexity.generic_work 32 2 hw hε hm), ?_⟩
  rw [work_eq]
  exact Complexity.mean_reserved _ _ (by linarith) hm measurable_warm

/-- Little-oh uniformly over observations and SNR, without taking a
conditionally complete supremum over the observation space. -/
theorem subcubic_reservation {M : ℕ → ℕ} {w ε : ℝ} (hw : 2 ≤ w) (hε : 0 < ε)
    (hsub : w + 1 / 2 + ε < 3) (hm : Complexity.ProductBound M (w + ε / 2)) :
    ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, ∀ ρ z, ‖work M n ρ z‖ ≤ c * (n : ℝ) ^ 3 := by
  intro c hc
  rw [work_eq]
  filter_upwards [(Complexity.generic_subcubic 32 2 hw hε hsub hm).bound
    (show 0 < c / 840 by positivity)] with n hn
  intro ρ z
  change ‖Complexity.fullWork M 32 2 n‖ ≤ c / 840 * ‖(n : ℝ) ^ 3‖ at hn
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ 3)] at hn
  exact (Complexity.reserved_bounds M 32 2 warm n ρ z).1.trans
    (by linarith only [(Real.le_norm_self _).trans hn])

/-- The same decision with conventional products. Neither the product
exponent nor any risk estimate is an input to these two budget bounds. -/
theorem dense_work_bounds :
    (∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, ∀ ρ : ℝ, 0 < ρ → ∀ z,
      ‖work Complexity.denseProduct n ρ z‖ ≤ K * ‖(n : ℝ) ^ (7 / 2 : ℝ) * log n ^ 2‖) ∧
    (∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, ∀ ρ : ℝ, 0 < ρ →
      Integrable (work Complexity.denseProduct n ρ) (Complexity.observationLaw n ρ) ∧
      ‖Complexity.meanWork (work Complexity.denseProduct) n ρ‖ ≤ K * ((n : ℝ) ^ 2 * log n)) := by
  refine ⟨worst_reservation (Complexity.dense_work 32 2), ?_⟩
  rw [work_eq]
  exact Complexity.mean_reserved _ _ (by norm_num) Complexity.dense_product_bound measurable_warm

/-- Conditional on the named statistical estimates and product exponent.
The branch budget is fixed by `execute`; a fast realization of exact
spectral decomposition is not inferred from this reservation bound. -/
theorem all_snr_and_work (hb : BitEstimates) (hc : ChannelEstimates)
    {M : ℕ → ℕ} {ε : ℝ} (hε : 0 < ε) (hm : Complexity.ProductBound M (9 / 4 + ε / 2)) :
    UniformRelativeRisk (fun n ρ z => (execute M n ρ z).1) ∧ WorkBounds M (11 / 4 + ε) := by
  have he : (fun n ρ z => (execute M n ρ z).1) = detector (boundedPlan bitFirst) := by
    funext n ρ z
    exact congrArg Prod.fst (execute_spec M n ρ z)
  rw [he, show (11 / 4 : ℝ) = 9 / 4 + 1 / 2 by norm_num]
  exact ⟨bounded_all_snr hb hc, work_bounds (by norm_num) hε hm⟩

/-- The matrix price is now the minimum size of a certified square-product
circuit, not a free function. The work statement is for the reservation;
accuracy of a spectral kernel does not bound its own running time. -/
theorem circuit_reservation (hb : BitEstimates) (hc : ChannelEstimates) {S : Family}
    (hS : ∀ n ρ, 0 < ρ → Measurable (S n ρ) ∧ SpectralComputation ρ (S n ρ))
    {w ε : ℝ} (hw : 2 ≤ w) (hε : 0 < ε) (hsub : w + 1 / 2 + ε < 3)
    (hm : Complexity.ProductBound Complexity.productSize (w + ε / 2)) :
    let run := executeWith S Complexity.productSize
    (∀ n ρ, 0 < ρ → Measurable (fun z => (run n ρ z).1)) ∧
    UniformRelativeRisk (fun n ρ z => (run n ρ z).1) ∧
    (∀ n ρ z, (run n ρ z).2 = work Complexity.productSize n ρ z) ∧
    WorkBounds Complexity.productSize (w + 1 / 2 + ε) ∧
    ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, ∀ ρ z, ‖(run n ρ z).2‖ ≤ c * (n : ℝ) ^ 3 := by
  dsimp only
  simp only [executeWith_spec, work_eq, implies_true, true_and]
  exact ⟨fun n ρ hρ => measurable_withSpectral hρ (hS n ρ hρ).1,
    withSpectral_all_snr hb hc hS, work_bounds hw hε hm, by
      rw [← work_eq]
      exact subcubic_reservation hw hε hsub hm⟩

/-- The exact measurable spectral rule witnesses the accuracy interface.
Only the fixed-depth MSE comparison, the regular shifted-witness estimate
and the product exponent are inputs to this risk and reservation result. -/
theorem all_snr_subcubic_reservation (ha : FixedAMP) (hr : RegularRadiusEstimate)
    {ε : ℝ} (hε : 0 < ε) (h₁ : ε < 1 / 4)
    (hm : Complexity.ProductBound Complexity.productSize (9 / 4 + ε / 2)) :
    let run := execute Complexity.productSize
    (∀ n ρ, 0 < ρ → Measurable (fun z => (run n ρ z).1)) ∧
    UniformRelativeRisk (fun n ρ z => (run n ρ z).1) ∧
    WorkBounds Complexity.productSize (11 / 4 + ε) ∧
    ∀ c : ℝ, 0 < c → ∀ᶠ n in atTop, ∀ ρ z, ‖(run n ρ z).2‖ ≤ c * (n : ℝ) ^ 3 := by
  obtain ⟨hmeas, risk, _, bound, sub⟩ := circuit_reservation ha.bits hr.fixed.shifted.channel
    (S := spectralRule) (fun n ρ _ => ⟨measurable_spectralRule n ρ, spectralRule_computation n ρ⟩)
    (by norm_num : (2 : ℝ) ≤ 9 / 4) hε (by linarith) hm
  rw [show (11 / 4 : ℝ) = 9 / 4 + 1 / 2 by norm_num]
  exact ⟨hmeas, risk, bound, sub⟩

end MimoAllSNR.AllSNR
