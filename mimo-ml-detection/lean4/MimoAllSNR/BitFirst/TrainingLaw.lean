import MimoAllSNR.BitFirst.Stability
import MimoAllSNR.Reduction

/-! The common probability space for comparing the two training paths.
Each dimension has its own law. No independence across dimensions or
between a trajectory and a gain event is required. -/

noncomputable section

open Filter Finset MeasureTheory Real
open scoped Topology

namespace MimoAllSNR.AllSNR.AMP

open BitFirst BitFirst.Stability

variable {m n : ℕ} {c ρ : ℝ}

abbrev Draw := Σ n : ℕ, Sample n

def inProbability {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] : Filter (Σ n, Ω n) :=
  Filter.comk (fun E => ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    (μ n).real {s | ⟨n, s⟩ ∈ E} ≤ ε)
    (fun ε hε => Eventually.of_forall fun _ => by simpa using hε.le)
    (by
      intro E hE F hF ε hε
      filter_upwards [hE ε hε] with n hn
      exact (measureReal_mono (μ := μ n) (s₂ := {s | ⟨n, s⟩ ∈ E})
        (fun _ h => hF h)).trans hn)
    (by
      intro E hE F hF ε hε
      filter_upwards [hE _ (half_pos hε), hF _ (half_pos hε)] with n hn hn'
      exact (measureReal_union_le {s | ⟨n, s⟩ ∈ E} {s | ⟨n, s⟩ ∈ F}).trans
        ((add_le_add hn hn').trans_eq (add_halves _)))

theorem inProbability_iff {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)] {A : (Σ n, Ω n) → Prop} :
    (∀ᶠ d in inProbability μ, A d) ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (μ n).real {s | ¬A ⟨n, s⟩} ≤ ε := Iff.rfl

def typical : Filter Draw := inProbability law

theorem typical_iff {A : Draw → Prop} :
    (∀ᶠ d in typical, A d) ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (law n).real {s | ¬A ⟨n, s⟩} ≤ ε := Iff.rfl

theorem dim_limit : Tendsto (fun d : Draw => d.1) typical atTop := by
  refine tendsto_atTop.2 fun N => typical_iff.mpr fun ε hε => ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  simpa [hn] using hε.le

instance typical_neBot : NeBot typical := by
  refine neBot_iff.mpr fun h => ?_
  have hh : ∀ᶠ _ in typical, False := by rw [h]; simp
  obtain ⟨n, hn⟩ := (typical_iff.mp hh (1 / 2) (by norm_num)).exists
  norm_num at hn

private theorem small_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} {a ε : ℝ} (hε : 0 < ε) (hf : Measurable f)
    (hb : ∀ x, |f x - a| ≤ 5) {E : Set α} (he : μ.real E ≤ ε / 20)
    (hg : ∀ x ∉ E, |f x - a| < ε / 2) : |(∫ x, f x ∂μ) - a| < ε := by
  let B := toMeasurable μ E
  have hm : MeasurableSet B := measurableSet_toMeasurable _ _
  have hB : μ.real B ≤ ε / 20 := by rwa [measureReal_def, measure_toMeasurable]
  have hi : Integrable (fun x => f x - a) μ :=
    (integrable_const (5 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact hb x)
  have hi' : Integrable f μ := by
    simpa only [Pi.add_def, sub_add_cancel] using hi.add (integrable_const a)
  have ht := (integrable_const (5 : ℝ)).indicator (μ := μ) hm
  have heq : (∫ x, f x ∂μ) - a = ∫ x, f x - a ∂μ := by
    rw [integral_sub hi' (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [heq, ← Real.norm_eq_abs]
  refine lt_of_le_of_lt ((norm_integral_le_integral_norm _).trans
    (integral_mono hi.norm ((integrable_const (ε / 2)).add ht) ?_)) ?_
  · intro x
    simp only [Real.norm_eq_abs, Pi.add_apply]
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
      exact (hb x).trans (le_add_of_nonneg_left (half_pos hε).le)
    rw [Set.indicator_of_notMem hx, add_zero]
    exact (hg x fun h => hx (subset_toMeasurable μ E h)).le
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) ht, integral_const, probReal_univ, one_smul,
    integral_indicator_const _ hm, smul_eq_mul]
  linarith only [hB, hε]

/-- Bounded convergence in probability, locally uniform in the physical SNR. -/
theorem mean_limit {F : ∀ n, ℝ → Sample n → ℝ} {a : ℝ}
    (hf : ∀ n ρ, Measurable (F n ρ)) (hb : ∀ n ρ x, |F n ρ x - a| ≤ 5)
    (h : Tendsto (fun z : Draw × ℝ => F z.1.1 z.2 z.1.2) (typical ×ˢ 𝓝 c) (𝓝 a)) :
    Tendsto (fun z : ℕ × ℝ => ∫ s, F z.1 z.2 s ∂law z.1) (atTop ×ˢ 𝓝 c) (𝓝 a) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨A, hA, B, hB, ht⟩ := eventually_prod_iff.mp (Metric.tendsto_nhds.mp h
    (ε / 2) (half_pos hε))
  filter_upwards [(typical_iff.mp hA _ (by positivity : 0 < ε / 20)).prod_inl (𝓝 c),
    hB.prod_inr (atTop : Filter ℕ)] with z hn hρ
  rw [Real.dist_eq]
  refine small_integral hε (hf _ _) (hb _ _) hn fun x hx => ?_
  exact (Real.dist_eq _ _).symm ▸ ht (not_not.mp hx) hρ

def cut {α : Type} (hm : m ≤ n) (x : Fin n → α) : Fin m → α :=
  fun i => x (Fin.castLE hm i)

def design (d : Draw) := unitDesign (cut (trainingRows_le d.1) d.2.1)

def noise (d : Draw) := cut (trainingRows_le d.1) d.2.2

def plus (n : ℕ) : Word n := fun _ => true

def response (d : Draw) (s : ℝ) :=
  predict (design d) (plus d.1) + scaledData s (noise d)

def effective (n : ℕ) (ρ : ℝ) := ρ * trainingRows n / n

theorem cut_length (hm : m ≤ n) (x : Vec n) : length₂ (cut hm x) ≤ length₂ x := by
  apply le_of_sq_le_sq _ (length₂_nonneg _)
  rw [length₂_sq, length₂_sq]
  let f := Fin.castLE hm
  have he : sqNorm (cut hm x) = ∑ j ∈ univ.image f, x j ^ 2 :=
    (sum_image (f := fun j => x j ^ 2) (Fin.castLE_injective hm).injOn).symm
  rw [he]
  exact sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

theorem ratio_limit :
    Tendsto (fun n : ℕ => (trainingRows n : ℝ) / n) atTop (𝓝 1) := by
  have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
    tendsto_natCast_atTop_atTop).add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  rw [zero_add] at ht
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn₀ : (0 : ℝ) < n := by positivity
  have hl : (n : ℝ) ≤ trainingRows n + (⌈(n : ℝ) ^ (2 / 3 : ℝ)⌉₊ : ℝ) := by
    exact_mod_cast (show n ≤ trainingRows n + ⌈(n : ℝ) ^ (2 / 3 : ℝ)⌉₊ by
      unfold trainingRows; omega)
  have hu : (trainingRows n : ℝ) / n ≤ 1 :=
    (div_le_one hn₀).mpr (Nat.cast_le.mpr (trainingRows_le n))
  simp only [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu), Function.comp_apply]
  rw [show -(1 / 3 : ℝ) = 2 / 3 - 1 by norm_num, Real.rpow_sub hn₀, Real.rpow_one,
    ← one_div, ← add_div, neg_sub, sub_le_iff_le_add, ← add_div, le_div_iff₀ hn₀]
  linarith only [hl, Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ))]

theorem effective_limit (c : ℝ) :
    Tendsto (fun z : Draw × ℝ => effective z.1.1 z.2) (typical ×ˢ 𝓝 c) (𝓝 c) := by
  simpa only [effective, mul_div_assoc, mul_one, Function.comp_def] using
    (tendsto_snd (f := typical) (g := 𝓝 c)).mul (ratio_limit.comp (dim_limit.comp tendsto_fst))

theorem inverse_ratio_limit :
    Tendsto (fun n : ℕ => (n : ℝ) / trainingRows n) atTop (𝓝 1) := by
  simpa only [inv_div, inv_one] using ratio_limit.inv₀ one_ne_zero

theorem rows_eventually : ∀ᶠ n in atTop, 0 < trainingRows n ∧ n ≤ 2 * trainingRows n := by
  filter_upwards [eventually_gt_atTop 0,
    ratio_limit.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))] with n hn h
  have h₁ : n ≤ 2 * trainingRows n := by
    rw [lt_div_iff₀ (by positivity)] at h
    exact_mod_cast (show (n : ℝ) ≤ 2 * trainingRows n by linarith only [h])
  exact ⟨by omega, h₁⟩

private theorem projection_le (x y : Vec n) : projection x y ≤ length₂ x * length₂ y := by
  apply le_of_sq_le_sq _ (mul_nonneg (length₂_nonneg _) (length₂_nonneg _))
  rw [mul_pow, length₂_sq, length₂_sq]
  exact sum_mul_sq_le_sq_mul_sq univ x y

theorem transpose_bound (A : Design m n) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x, length₂ (applyA A x) ≤ K * length₂ x) (y : Vec m) :
    length₂ (applyAT A y) ≤ K * length₂ y := by
  let x := applyAT A y
  rcases (length₂_nonneg x).eq_or_lt with hz | hx
  · exact hz.ge.trans (mul_nonneg hK (length₂_nonneg _))
  apply le_of_mul_le_mul_left _ hx
  calc
    length₂ x * length₂ x = projection (applyA A x) y := by
      rw [← sq, length₂_sq, ← projection_adjoint]
      simp only [projection, sqNorm, sq, x]
    _ ≤ length₂ (applyA A x) * length₂ y := projection_le _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_right (h x) (length₂_nonneg _)).trans_eq (by ring)

theorem cut_gain (hm : m ≤ n) (hn : 0 < n) (hrows : n ≤ 2 * m) (H : Channel n)
    (h : ∀ v, sqNorm (applyA (unitDesign H) v) ≤ 9 * sqNorm v) (x : Vec n) :
    length₂ (applyA (unitDesign (cut hm H)) x) ≤ 6 * length₂ x := by
  have hm₀ : 0 < m := by omega
  have hg : length₂ (applyA (unitDesign H) x) ≤ 3 * length₂ x := by
    apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (length₂_nonneg _))
    rw [length₂_sq, mul_pow, length₂_sq]
    exact (h x).trans_eq (by norm_num)
  have hr : √n / √m ≤ 2 := by
    rw [div_le_iff₀ (by positivity), Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (by positivity)]
    exact ⟨by positivity, by norm_num; exact_mod_cast (show n ≤ 4 * m by omega)⟩
  have he : applyA (unitDesign (cut hm H)) x =
      (√n / √m) • cut hm (applyA (unitDesign H) x) := by
    funext i
    simp only [applyA, unitDesign, cut, Pi.smul_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun j _ => by field_simp
  rw [he, length₂, WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul hr ((cut_length hm _).trans hg) (length₂_nonneg _) (by norm_num)).trans_eq
    (by ring)

theorem typical_gain :
    ∀ᶠ d in typical, (∀ x, length₂ (applyA (design d) x) ≤ 6 * length₂ x) ∧
      (∀ y, length₂ (applyAT (design d) y) ≤ 6 * length₂ y) := by
  obtain ⟨t, a, _, ht⟩ := Correction.training_geometry
  refine typical_iff.mpr fun ε hε => ?_
  filter_upwards [ht, rows_eventually, eventually_gt_atTop 0,
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds hε)]
    with n h hn hn₀ hε'
  let E := {H | ¬TrainingGeometry H (plus n) t a}
  refine (measureReal_mono (s₂ := E ×ˢ (Set.univ : Set (Vec n))) ?_).trans ?_
  · intro z hz
    refine ⟨fun hg => hz ?_, trivial⟩
    have hA := cut_gain (trainingRows_le n) hn₀ hn.2 z.1 hg.gain
    exact ⟨hA, transpose_bound _ (by norm_num) hA⟩
  rw [measureReal_prod_prod, probReal_univ, mul_one]
  exact (h (plus n)).trans hε'.le

theorem typical_noise : ∀ᶠ d in typical, size d.1 (noise d) ≤ 2 := by
  refine typical_iff.mpr fun ε hε => ?_
  have ht : Tendsto (fun n : ℕ => exp (-((1 : ℝ) ^ 2 / 8) * n)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by norm_num))
  filter_upwards [eventually_gt_atTop 0, ht.eventually (gt_mem_nhds hε)] with n hn hε'
  let E := {w : Vec n | (n : ℝ) * (1 + 1) ≤ sqNorm w}
  refine (measureReal_mono (s₂ := (Set.univ : Set (Channel n)) ×ˢ E) ?_).trans ?_
  · intro z hz
    refine ⟨trivial, ?_⟩
    change (n : ℝ) * (1 + 1) ≤ sqNorm z.2
    refine le_of_not_gt fun hw => hz ?_
    change length₂ (cut (trainingRows_le n) z.2) / √n ≤ 2
    rw [div_le_iff₀ (by positivity)]
    refine (cut_length _ _).trans (le_of_sq_le_sq ?_ (by positivity))
    rw [length₂_sq, mul_pow, Real.sq_sqrt (by positivity)]
    linarith only [hw, Nat.cast_nonneg (α := ℝ) n]
  rw [measureReal_prod_prod, probReal_univ, one_mul]
  exact (sqNorm_upper n zero_le_one le_rfl).trans hε'.le

theorem response_eq (hn : 0 < n) (hm : 0 < trainingRows n) (hρ : 0 < ρ) (z : Sample n) :
    scaledData (effective n ρ) (cut (trainingRows_le n) (observe ρ z.1 (plus n) z.2)) =
      response ⟨n, z⟩ (effective n ρ) := by
  have hs : (√(effective n ρ))⁻¹ * √(ρ / n) = (√(trainingRows n))⁻¹ := by
    rw [effective, Real.sqrt_div (by positivity), Real.sqrt_mul hρ.le, Real.sqrt_div hρ.le]
    field_simp
  funext i
  simp only [response, predict, design, noise, cut, scaledData, observe, signal, applyA,
    unitDesign, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add]
  rw [← mul_assoc, hs, mul_sum]
  simp only [mul_assoc]

end MimoAllSNR.AllSNR.AMP
