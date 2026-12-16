import MimoAllSNR.GenieBound

/-! A finite-prior Gaussian experiment. Keeping the mass correction
in the entropy integrand gives pointwise nonnegativity and domination
before interchanging any integrals. -/

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset

namespace MimoAllSNR.BitFirst.Information

variable {n : ℕ} {ι : Type*} [Fintype ι]

def divergence (x y : ℝ) := x * (log x - log y) - x + y

theorem divergence_nonneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 ≤ divergence x y := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rw [log_div hy.ne' hx.ne', mul_sub x (y / x), mul_div_cancel₀ _ hx.ne'] at h
  unfold divergence
  linarith only [h]

theorem density_integral (a : Vec n) : (∫ y, density a y) = 1 := by
  simpa using (integral_shifted_normal a (fun _ => (1 : ℝ)) measurable_const).symm

theorem log_density (a y : Vec n) :
    log (density a y) = log ((√(2 * π))⁻¹ ^ n) - sqNorm (y - a) / 2 := by
  have h : density a y = (√(2 * π))⁻¹ ^ n * exp (-sqNorm (y - a) / 2) := by
    simp [density, gaussianPDFReal, prod_mul_distrib, ← Real.exp_sum,
      ← Finset.sum_div, Finset.sum_neg_distrib, sqNorm]
  rw [h, log_mul (by positivity) (exp_pos _).ne', log_exp]
  ring

private def ratio (a b : Vec n) (y : Vec n) := log (density a y) - log (density b y)

private theorem ratio_shift (a b w : Vec n) :
    ratio a b (a + w) = sqNorm (a - b) / 2 + projection (a - b) w := by
  rw [ratio, log_density, log_density, add_sub_cancel_left]
  have he : sqNorm (a + w - b) = sqNorm (a - b) + sqNorm w + 2 * projection (a - b) w := by
    simp only [sqNorm, projection, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [he]
  ring

private theorem projection_mean (a : Vec n) :
    Integrable (projection a) (normalVec n) ∧ (∫ w, projection a w ∂normalVec n) = 0 := by
  have hi (i : Fin n) : Integrable (fun w => a i * w i) (normalVec n) :=
    (integrable_comp_eval (μ := fun _ : Fin n => gaussianReal 0 1) (i := i) (f := id)
      ((memLp_id_gaussianReal' 2 (by norm_num)).integrable (by norm_num))).const_mul (a i)
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  unfold projection
  rw [integral_finsetSum _ fun i _ => hi i]
  refine sum_eq_zero fun i _ => ?_
  rw [integral_const_mul]
  have h : (∫ w, w i ∂normalVec n) = 0 :=
    (integral_comp_eval (μ := fun _ : Fin n => gaussianReal 0 1) (i := i) (f := id)
      aestronglyMeasurable_id).trans integral_id_gaussianReal
  rw [h, mul_zero]

theorem gaussian_divergence (a b : Vec n) :
    Integrable (fun y => divergence (density a y) (density b y)) ∧
    (∫ y, divergence (density a y) (density b y)) = sqNorm (a - b) / 2 := by
  have hm : Measurable (ratio a b) := by unfold ratio density; fun_prop
  obtain ⟨hi, he⟩ := projection_mean (a - b)
  have hw : Integrable (fun w => ratio a b (a + w)) (normalVec n) := by
    simp_rw [ratio_shift]
    exact (integrable_const _).add hi
  have ht : Integrable (fun y => density a y * ratio a b y) := by
    have hd := (integrable_map_measure hm.aestronglyMeasurable
      (show Measurable (fun w => a + w) by fun_prop).aemeasurable).mpr hw
    rw [shifted_normal_density, integrable_withDensity_iff_integrable_smul'
      (by unfold density; fun_prop) (by simp)] at hd
    simpa only [ENNReal.toReal_ofReal (density_pos _ _).le, smul_eq_mul] using hd
  have hu : Integrable (fun y => density a y * ratio a b y - density a y) :=
    ht.sub (integrable_density a)
  refine ⟨hu.add (integrable_density b), ?_⟩
  change (∫ y, density a y * ratio a b y - density a y + density b y) = _
  rw [integral_add hu (integrable_density b),
    integral_sub ht (integrable_density a), density_integral, density_integral,
    sub_add_cancel, ← integral_shifted_normal a _ hm]
  simp_rw [ratio_shift]
  rw [integral_add (integrable_const _) hi, he, add_zero, integral_const, probReal_univ, one_smul]

def mixture (p : ι → ℝ) (A : ι → Vec n) (y : Vec n) :=
  ∑ x, p x * density (A x) y

def contribution (p : ι → ℝ) (A : ι → Vec n) (y : Vec n) :=
  ∑ x, p x * divergence (density (A x) y) (mixture p A y)

def gain (p : ι → ℝ) (A : ι → Vec n) := ∫ y, contribution p A y

private theorem mixture_pos {p : ι → ℝ} (hp : ∀ x, 0 < p x) (hs : ∑ x, p x = 1)
    (A : ι → Vec n) (y : Vec n) : 0 < mixture p A y := by
  have hu : (univ : Finset ι).Nonempty := by
    by_contra h
    simp [not_nonempty_iff_eq_empty.mp h] at hs
  exact sum_pos (fun x _ => mul_pos (hp x) (density_pos _ _)) hu

theorem mixture_identity {p : ι → ℝ} (hs : ∑ x, p x = 1) (A : ι → Vec n) (b y : Vec n) :
    ∑ x, p x * divergence (density (A x) y) (density b y) =
      contribution p A y + divergence (mixture p A y) (density b y) := by
  let q := mixture p A y
  have he (x : ι) : p x * divergence (density (A x) y) (density b y) =
      p x * divergence (density (A x) y) q +
      (p x * density (A x) y) * (log q - log (density b y)) + p x * (density b y - q) := by
    unfold divergence
    ring
  simp_rw [he]
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, hs, one_mul]
  change contribution p A y + q * (log q - log (density b y)) + (density b y - q) =
    contribution p A y + divergence q (density b y)
  unfold divergence
  ring

/-- Upper bound the information by the mean KL to any Gaussian center,
not by interchanging differentiation and a high-dimensional limit. -/
theorem gain_bounds {p : ι → ℝ} (hp : ∀ x, 0 < p x) (hs : ∑ x, p x = 1)
    (A : ι → Vec n) (b : Vec n) :
    0 ≤ gain p A ∧ gain p A ≤ ∑ x, p x * (sqNorm (A x - b) / 2) := by
  have hn (y) : 0 ≤ contribution p A y :=
    sum_nonneg fun x _ => mul_nonneg (hp x).le
      (divergence_nonneg (density_pos _ _) (mixture_pos hp hs A y))
  let g := fun x y => p x * divergence (density (A x) y) (density b y)
  have hg (x) : Integrable (g x) := (gaussian_divergence (A x) b).1.const_mul _
  have hi := integrable_finsetSum (μ := volume) univ (fun x _ => hg x)
  have hle (y) : contribution p A y ≤ ∑ x, g x y := by
    rw [show (∑ x, g x y) = _ from mixture_identity hs A b y]
    exact le_add_of_nonneg_right (divergence_nonneg (mixture_pos hp hs A y) (density_pos _ _))
  have hm : Measurable (contribution p A) := by
    unfold contribution divergence mixture density
    fun_prop
  have hc := hi.mono_nonneg hm.aestronglyMeasurable (ae_of_all _ hn) (ae_of_all _ hle)
  refine ⟨integral_nonneg hn, (integral_mono hc hi hle).trans_eq ?_⟩
  rw [integral_finsetSum _ fun x _ => hg x]
  exact sum_congr rfl fun x _ => (integral_const_mul _ _).trans
    (congrArg (p x * ·) (gaussian_divergence (A x) b).2)

end MimoAllSNR.BitFirst.Information
