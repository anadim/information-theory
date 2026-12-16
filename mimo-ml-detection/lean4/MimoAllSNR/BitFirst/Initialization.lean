import MimoAllSNR.BitFirst.FirstField
import MimoAllSNR.BitFirst.Coupling

/-! The first step of state evolution, including the effect of using only
the training rows. No field-limit or Bayes-optimality input is needed. -/

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped Topology

namespace MimoAllSNR.AllSNR.AMP

open BitFirst BitFirst.Stability

variable {c : ℝ}

namespace First

def scale (n : ℕ) := (√(trainingRows n))⁻¹
def sigma (c : ℝ) := (√c)⁻¹
def tau (n : ℕ) (c : ℝ) := √(c⁻¹ + (n : ℝ) / trainingRows n)
def input (n : ℕ) (c : ℝ) := field (trainingRows_le n) (scale n) (sigma c)
def surrogate (n : ℕ) (c : ℝ) := replica (trainingRows_le n) (scale n) (tau n c) (sigma c)

theorem initial_law (hc : 0 < c) :
    ∀ᶠ n in atTop, (law n).map (input n c) = (law n).map (surrogate n c) := by
  filter_upwards [eventually_gt_atTop 0, rows_eventually] with n hn hr
  have hm := hr.1
  have hs : sigma c ^ 2 = c⁻¹ := by rw [sigma, inv_pow, Real.sq_sqrt hc.le]
  have ht : tau n c ^ 2 = c⁻¹ + (n : ℝ) / trainingRows n :=
    Real.sq_sqrt (by positivity)
  have ha : scale n ^ 2 = (trainingRows n : ℝ)⁻¹ := by
    rw [scale, inv_pow, Real.sq_sqrt (by positivity)]
  have hb : 0 < tau n c - sigma c := by
    apply sub_pos.mpr
    apply lt_of_pow_lt_pow_left₀ 2 (show 0 ≤ tau n c from sqrt_nonneg _)
    rw [ht, hs]
    exact lt_add_of_pos_right _ (by positivity)
  refine field_law _ hn (by unfold tau; positivity) hb ?_
  rw [mul_comm (tau n c - sigma c), ← sq_sub_sq, ht, hs, ha, add_sub_cancel_left, div_eq_mul_inv]

def power (d : Draw) := scale d.1 ^ 2 * sqNorm (noise d)
def width (d : Draw) := scale d.1 * √(sqNorm (noise d))

theorem power_limit : Tendsto power typical (𝓝 1) := by
  refine noise_energy.congr fun d => ?_
  rw [power, scale, inv_pow, Real.sq_sqrt (by positivity), inv_mul_eq_div]

theorem width_limit : Tendsto width typical (𝓝 1) := by
  have h := power_limit.sqrt
  rw [Real.sqrt_one] at h
  refine h.congr fun d => ?_
  rw [power, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by unfold scale; positivity), width]

theorem tau_limit (c : ℝ) :
    Tendsto (fun d : Draw => tau d.1 c) typical (𝓝 (√(Scalar.variance c 0))) := by
  exact ((inverse_ratio_limit.comp dim_limit).const_add c⁻¹).sqrt

def offset (d : Draw) (c : ℝ) :=
  power d - (tau d.1 c + sigma c) * (width d * avg id (Z d))

theorem offset_limit (c : ℝ) : Tendsto (fun d => offset d c) typical (𝓝 1) := by
  simpa only [mul_zero, sub_zero, offset] using
    power_limit.sub (((tau_limit c).add_const (sigma c)).mul (width_limit.mul Z_mean))

def ones (d : Draw) : Vec d.1 := fun _ => 1

theorem surrogate_eq (d : Draw) (c : ℝ) :
    surrogate d.1 c d.2 =
      offset d c • ones d + (tau d.1 c * width d) • Z d := by
  change combine (power d) (tau d.1 c) (sigma c) (width d • Z d) = _
  funext i
  simp only [combine, avg, offset, id_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ones,
    ← mul_sum]
  ring

def ideal (d : Draw) (c : ℝ) : Vec d.1 :=
  let u := (Scalar.variance c 0)⁻¹
  fun i => tanh (u + √u * Z d i)

def normalized (c : ℝ) {n : ℕ} (x : Vec n) := squash ((Scalar.variance c 0)⁻¹ • x)

theorem ideal_eq (hc : 0 < c) (d : Draw) :
    normalized c ((1 : ℝ) • ones d + √(Scalar.variance c 0) • Z d) = ideal d c := by
  have hv := Scalar.variance_pos hc 0
  have he : (Scalar.variance c 0)⁻¹ * √(Scalar.variance c 0) = √((Scalar.variance c 0)⁻¹) := by
    rw [Real.sqrt_inv]
    field_simp
    rw [Real.sq_sqrt hv.le]
  funext i
  simp only [normalized, squash, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ones,
    ideal, mul_add, mul_one, ← mul_assoc, he]

theorem coupled (hc : 0 < c) :
    Coupled typical Sigma.fst (fun d => normalized c (surrogate d.1 c d.2)) (fun d => ideal d c) := by
  have h₁ : Coupled typical Sigma.fst ones ones := by
    refine Coupled.refl ⟨1, Eventually.of_forall fun d => ?_⟩
    refine div_le_one_of_le₀ ?_ (sqrt_nonneg _)
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [length₂_sq, Real.sq_sqrt (by positivity)]
    simp [sqNorm, ones]
  have h₂ : Coupled typical Sigma.fst Z Z := by
    refine Coupled.refl ⟨2, ?_⟩
    filter_upwards [Z_size.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))] with d hd
    exact hd.le
  have hτ := (tau_limit c).mul width_limit
  rw [mul_one] at hτ
  have h := (h₁.smul (offset_limit c) tendsto_const_nhds).add
    (h₂.smul hτ tendsto_const_nhds)
  simp_rw [surrogate_eq, ← ideal_eq hc]
  exact (h.smul (tendsto_const_nhds (x := (Scalar.variance c 0)⁻¹)) tendsto_const_nhds).squash

private theorem transfer (hc : 0 < c) {F : ∀ n, Vec n → ℝ}
    (hf : ∀ n, Measurable (F n)) {b : ℝ}
    (h : Tendsto (fun d : Draw => F d.1 (surrogate d.1 c d.2)) typical (𝓝 b)) :
    Tendsto (fun d : Draw => F d.1 (input d.1 c d.2)) typical (𝓝 b) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => typical_iff.mpr fun δ hδ => ?_
  filter_upwards [initial_law hc, typical_iff.mp (Metric.tendsto_nhds.mp h ε hε) δ hδ]
    with n he hn
  let E := {x : Vec n | ¬dist (F n x) b < ε}
  have hm : MeasurableSet E := (measurableSet_lt ((hf n).dist measurable_const) measurable_const).compl
  change (law n).real (input n c ⁻¹' E) ≤ δ
  rw [← map_measureReal_apply (show Measurable (input n c) from measurable_field _ _ _) hm, he,
    map_measureReal_apply (show Measurable (surrogate n c) from measurable_replica _ _ _ _) hm]
  exact hn

private theorem iid_test (u : ℝ) {f : ℝ → ℝ} (hf : Measurable f)
    (hb : ∀ x, |x| ≤ 1 → |f x| ≤ 4) :
    Tendsto (fun d => avg (fun z => f (tanh (u + √u * z))) (Z d)) typical
      (𝓝 (∫ z, f (tanh (u + √u * z)) ∂gaussianReal 0 1)) := by
  have hm : Measurable (fun z => f (tanh (u + √u * z))) :=
    hf.comp (show Measurable fun z => tanh (u + √u * z) by simp_rw [tanh_eq]; fun_prop)
  have hi : MemLp (fun z => f (tanh (u + √u * z))) 2 (gaussianReal 0 1) := by
    refine MemLp.of_bound hm.aestronglyMeasurable 4 (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs]
    exact hb _ (abs_tanh_lt_one (u + √u * z)).le
  have h := iid_mean (r := id) (X := fun _ s => iid s.1) tendsto_id Z_law hm hi
  unfold Z
  exact h

theorem estimate_zero (d : Draw) (c : ℝ) :
    estimate d c 0 = normalized c (input d.1 c d.2) := by
  simp only [estimate, reference, denoise, zero_add]
  rfl

theorem test_limit (hc : 0 < c) {f : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hf : Measurable f)
    (hb : ∀ x, |x| ≤ 1 → |f x| ≤ 4)
    (hl : ∀ {x y : ℝ}, |x| ≤ 1 → |y| ≤ 1 → |f x - f y| ≤ K * |x - y|) :
    TestLimit c 0 f := by
  have hF (n : ℕ) : Measurable (fun x : Vec n => avg f (normalized c x)) := by
    unfold avg normalized squash
    simp_rw [tanh_eq]
    fun_prop
  unfold TestLimit
  simp_rw [estimate_zero]
  refine transfer hc (F := fun _ x => avg f (normalized c x)) hF ?_
  refine (coupled hc).transfer ?_ ?_ hK hl ?_
  · intro d i
    exact (abs_tanh_lt_one _).le
  · intro d i
    exact (abs_tanh_lt_one _).le
  exact iid_test (Scalar.variance c 0)⁻¹ hf hb

end First

theorem two_tests_zero (hc : 0 < c) : TwoTests c 0 := by
  refine ⟨First.test_limit hc (by norm_num) (by unfold uncertainty; fun_prop) ?_ uncertainty_lip,
    First.test_limit hc (by norm_num) (by unfold loss; fun_prop) ?_ loss_lip⟩
  · intro x hx
    rw [uncertainty, abs_le]
    constructor <;> linarith [sq_nonneg x, sq_abs x, pow_le_pow_left₀ (abs_nonneg _) hx 2]
  intro x hx
  rw [abs_of_nonneg (show 0 ≤ loss x from sq_nonneg _)]
  exact loss_bound hx

theorem first_mse_limit (hc : 0 < c) :
    Tendsto (fun z : ℕ × ℝ => MSE z.2 (Training.soft (trainingRows_le z.1) z.2 0))
      (atTop ×ˢ 𝓝 c) (𝓝 (Scalar.mmse (c⁻¹ + 1)⁻¹)) :=
  mse_limit hc 0 (fun _ hj => False.elim (Nat.not_lt_zero _ hj)) (two_tests_zero hc).2

def LaterTests : Prop := ∀ c : ℝ, 0 < c → ∀ t : ℕ, TwoTests c (t + 1)

theorem state_evolution_of_later (h : LaterTests) :
    Scalar.StateEvolution (fun n ρ t => Training.soft (trainingRows_le n) ρ t) := by
  refine state_evolution fun c hc t => ?_
  cases t with
  | zero => exact two_tests_zero hc
  | succ t => exact h c hc t

theorem fixed_of_later (h : LaterTests) (hb : Scalar.BayesLower) : FixedAMP :=
  FixedAMP.of_scalar (state_evolution_of_later h) hb

end MimoAllSNR.AllSNR.AMP
