import MimoAllSNR.BitFirst.Recursion

/-! Transfer the two fixed-noise scalar tests to `Training.soft`. The
depth is fixed throughout; the physical SNR can vary with dimension. -/

noncomputable section

open Filter Finset MeasureTheory Real
open scoped Topology

namespace MimoAllSNR.AllSNR.AMP

open BitFirst BitFirst.Stability

variable {n m t : ℕ} {c : ℝ}

abbrev Trial := Draw × ℝ
abbrev N (z : Trial) := z.1.1
abbrev R (z : Trial) := trainingRows (N z)
abbrev nearSNR (c : ℝ) := typical ×ˢ 𝓝 c

def snr (z : Trial) := effective (N z) z.2

def actual (z : Trial) (t : ℕ) :=
  Training.path (design z.1) (response z.1 (snr z)) (snr z) 1 t

def learned (z : Trial) (t : ℕ) :=
  denoise (design z.1) (actual z t).1 (actual z t).2.1 (actual z t).2.2

theorem actual_succ (z : Trial) (t : ℕ) :
    actual z (t + 1) =
      (learned z t, response z.1 (snr z) - applyA (design z.1) (learned z t) +
        (coeff (R z) (learned z t) / (actual z t).2.2) • (actual z t).2.1,
        (snr z)⁻¹ + coeff (R z) (learned z t)) :=
  undamped _ _ _ _

theorem learned_eq (hc : 0 < c) (t : ℕ) :
    ∀ᶠ z in nearSNR c, learned z t =
      Training.soft (trainingRows_le (N z)) z.2 t (data z.2 (plus (N z)) z.1.2) := by
  filter_upwards [(dim_limit.eventually (eventually_gt_atTop 0)).prod_inl (𝓝 c),
    (dim_limit.eventually rows_eventually).prod_inl (𝓝 c),
    (eventually_gt_nhds hc).prod_inr typical] with z hn hr hρ
  change learned z t = (Training.path (design z.1)
    (scaledData (effective (N z) z.2) (cut (trainingRows_le (N z))
      (observe z.2 z.1.2.1 (plus (N z)) z.1.2.2))) (snr z) 1 (t + 1)).1
  rw [response_eq hn hr.1 hρ]
  exact (congrArg Prod.fst (actual_succ z t)).symm

private theorem size_map {f : Vec n → Vec m}
    (h : ∀ x, length₂ (f x) ≤ 6 * length₂ x) (d : ℕ) (x : Vec n) :
    size d (f x) ≤ 6 * size d x := by
  rw [size, size, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h x) (sqrt_nonneg _)

private theorem forward {x y : ∀ z, Vec (N z)} (h : Coupled (nearSNR c) N x y) :
    Coupled (nearSNR c) N (fun z => applyA (design z.1) (x z))
      (fun z => applyA (design z.1) (y z)) := by
  refine h.map (fun z => applyA (design z.1)) (by norm_num : (0 : ℝ) ≤ 6) ?_
  filter_upwards [typical_gain.prod_inl (𝓝 c)] with z hz
  intro u v
  rw [← applyA_sub]
  exact ⟨size_map hz.1 _ _, size_map hz.1 _ _⟩

private theorem adjoint {x y : ∀ z, Vec (R z)} (h : Coupled (nearSNR c) N x y) :
    Coupled (nearSNR c) N (fun z => applyAT (design z.1) (x z))
      (fun z => applyAT (design z.1) (y z)) := by
  refine h.map (fun z => applyAT (design z.1)) (by norm_num : (0 : ℝ) ≤ 6) ?_
  filter_upwards [typical_gain.prod_inl (𝓝 c)] with z hz
  intro u v
  rw [← applyAT_sub]
  exact ⟨size_map hz.2 _ _, size_map hz.2 _ _⟩

private theorem responses (hc : 0 < c) :
    Coupled (nearSNR c) N (fun z => response z.1 (snr z)) (fun z => response z.1 c) := by
  have hw : Coupled (nearSNR c) N (fun z => noise z.1) (fun z => noise z.1) :=
    Coupled.refl ⟨2, typical_noise.prod_inl (𝓝 c)⟩
  have hx : Coupled (nearSNR c) N (fun z => symbols (plus (N z))) (fun z => symbols (plus (N z))) := by
    refine Coupled.refl ⟨1, Eventually.of_forall fun z => ?_⟩
    refine div_le_one_of_le₀ ?_ (Real.sqrt_nonneg _)
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [length₂_sq, Real.sq_sqrt (by positivity)]
    simp [sqNorm, symbols]
  exact (forward hx).add
    (hw.smul ((effective_limit c).sqrt.inv₀ (sqrt_pos.mpr hc).ne') tendsto_const_nhds)

structure Tracks (c : ℝ) (t : ℕ) : Prop where
  iterate : Coupled (nearSNR c) N (fun z => (actual z t).1)
    (fun z => (reference z.1 c t).1)
  residual : Coupled (nearSNR c) N (fun z => (actual z t).2.1)
    (fun z => (reference z.1 c t).2)
  variance : Tendsto (fun z => (actual z t).2.2) (nearSNR c) (𝓝 (Scalar.variance c t))

theorem tracks_zero (hc : 0 < c) : Tracks c 0 := by
  have hr : Tendsto (fun z : Trial => (N z : ℝ) / R z) (nearSNR c) (𝓝 1) :=
    inverse_ratio_limit.comp (dim_limit.comp tendsto_fst)
  exact ⟨Coupled.zero, responses hc, ((effective_limit c).inv₀ hc.ne').add hr⟩

theorem Tracks.output (h : Tracks c t) (hc : 0 < c) :
    Coupled (nearSNR c) N (fun z => learned z t) (fun z => estimate z.1 c t) :=
  ((h.iterate.add (adjoint h.residual)).smul
    (h.variance.inv₀ (Scalar.variance_pos hc t).ne') tendsto_const_nhds).squash

private theorem coefficient_limit {x : ∀ z : Trial, Vec (N z)} {a : ℝ}
    (h : Tendsto (fun z => avg uncertainty (x z)) (nearSNR c) (𝓝 a)) :
    Tendsto (fun z => coeff (R z) (x z)) (nearSNR c) (𝓝 a) := by
  have hr : Tendsto (fun z : Trial => (N z : ℝ) / R z) (nearSNR c) (𝓝 1) :=
    inverse_ratio_limit.comp (dim_limit.comp tendsto_fst)
  have ht := h.mul hr
  rw [mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [(dim_limit.eventually (eventually_gt_atTop 0)).prod_inl (𝓝 c)] with z hz
  have hn : (N z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hz.ne'
  exact div_mul_div_cancel₀ hn

theorem Tracks.succ (h : Tracks c t) (hc : 0 < c) (ht : TestLimit c t uncertainty) :
    Tracks c (t + 1) := by
  have htest : Tendsto (fun z : Trial => avg uncertainty (estimate z.1 c t))
      (nearSNR c) (𝓝 (Scalar.mmse (Scalar.variance c t)⁻¹)) := by
    rw [Scalar.mmse_eq_variance]
    exact (show Tendsto _ _ _ from ht).comp tendsto_fst
  have hx := h.output hc
  have h₁ := coefficient_limit (hx.transfer (fun _ _ => denoise_bound _ _ _ _ _)
    (fun _ _ => denoise_bound _ _ _ _ _) (by norm_num) uncertainty_lip htest)
  have h₂ := coefficient_limit htest
  have hr := ((responses hc).sub (forward hx)).add (h.residual.smul
    (h₁.div h.variance (Scalar.variance_pos hc t).ne')
    (h₂.div tendsto_const_nhds (Scalar.variance_pos hc t).ne'))
  constructor
  · simp only [actual_succ, reference]
    exact hx
  · simp only [actual_succ, reference]
    exact hr
  · simp only [actual_succ, Scalar.variance_succ]
    exact ((effective_limit c).inv₀ hc.ne').add h₁

theorem tracks (hc : 0 < c) (t : ℕ) (h : ∀ j < t, TestLimit c j uncertainty) :
    Tracks c t := by
  induction t with
  | zero => exact tracks_zero hc
  | succ t ih =>
    exact (ih fun j hj => h j (Nat.lt_succ_of_lt hj)).succ hc (h t (Nat.lt_succ_self _))

/-- At depth `t + 1`, only the variance tests before `t` and the loss
test at `t` in the deterministic-variance recursion are needed. -/
theorem mse_limit (hc : 0 < c) (t : ℕ) (h : ∀ j < t, TestLimit c j uncertainty)
    (ht : TestLimit c t loss) :
    Tendsto (fun z : ℕ × ℝ => MSE z.2 (Training.soft (trainingRows_le z.1) z.2 t))
      (atTop ×ˢ 𝓝 c) (𝓝 (Scalar.mmse (Scalar.variance c t)⁻¹)) := by
  have htest : Tendsto (fun z : Trial => avg loss (estimate z.1 c t))
      (nearSNR c) (𝓝 (Scalar.mmse (Scalar.variance c t)⁻¹)) := by
    rw [← scalar_loss (inv_nonneg.mpr (Scalar.variance_pos hc t).le)]
    exact (show Tendsto _ _ _ from ht).comp tendsto_fst
  have h₁ := ((tracks hc t h).output hc).transfer (fun _ _ => denoise_bound _ _ _ _ _)
    (fun _ _ => denoise_bound _ _ _ _ _) (by norm_num) loss_lip htest
  simp_rw [mse_eq]
  refine mean_limit (F := sampleLoss t) (measurable_sampleLoss t)
    (fun _ _ _ => sampleLoss_bound _ _ _ _ _) (h₁.congr' ?_)
  filter_upwards [learned_eq hc t] with z hz
  exact congrArg (avg loss) hz

theorem state_evolution (h : ∀ c : ℝ, 0 < c → ∀ t, TwoTests c t) :
    Scalar.StateEvolution (fun n ρ t => Training.soft (trainingRows_le n) ρ t) :=
  fun c hc t => mse_limit hc t (fun j _ => (h c hc j).1) (h c hc t).2

end MimoAllSNR.AllSNR.AMP
