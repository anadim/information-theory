import MimoAllSNR.BitFirst.TrainingLaw

/-! A weak law on the varying training spaces. The auxiliary iid vector
can be any pushforward with the stated law, even if it is coupled with
the rest of the experiment. -/

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped Topology

namespace MimoAllSNR.AllSNR.AMP

open BitFirst BitFirst.Stability

variable {m n : ℕ} {f : ℝ → ℝ}

theorem cut_law (hm : m ≤ n) :
    MeasurePreserving (cut (α := ℝ) hm) (normalVec n) (normalVec m) := by
  have hi : iIndepFun (fun i (w : Vec n) => w i) (normalVec n) :=
    iIndepFun_pi (μ := fun _ : Fin n => gaussianReal 0 1) (X := fun _ => id)
      (fun _ => aemeasurable_id)
  refine ⟨by unfold cut; fun_prop, ?_⟩
  refine ((hi.precomp (Fin.castLE_injective hm)).map_fun_eq_pi_map
    (fun _ => (measurable_pi_apply _).aemeasurable)).trans ?_
  exact congrArg Measure.pi (funext fun i =>
    (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) (Fin.castLE hm i)).map_eq)

theorem rows_limit : Tendsto trainingRows atTop atTop := by
  refine tendsto_atTop.2 fun r => ?_
  filter_upwards [rows_eventually, eventually_ge_atTop (2 * r)] with n hn hr
  omega

theorem pi_deviation {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (hn : 0 < n) (hf : MemLp f 2 μ) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin n => μ).real {x | ε ≤ |(∑ i, f (x i)) / n - ∫ z, f z ∂μ|} ≤
      (variance f μ / ε ^ 2) * (n : ℝ)⁻¹ := by
  let ν := Measure.pi fun _ : Fin n => μ
  let F := ∑ i : Fin n, fun x : Fin n → α => f (x i)
  have hi (i : Fin n) : MemLp (fun x => f (x i)) 2 ν :=
    hf.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n => μ) i)
  have hF : MemLp F 2 ν := memLp_finsetSum' univ fun i _ => hi i
  have hv : variance F ν = n * variance f μ := by
    have h := variance_sum_pi (μ := fun _ : Fin n => μ) (X := fun _ => f) (fun _ => hf)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    exact h
  have he : (∫ x, F x ∂ν) = n * ∫ z, f z ∂μ := by
    simp only [F, Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (hi i).integrable (by norm_num))]
    have h (i : Fin n) : (∫ x, f (x i) ∂ν) = ∫ z, f z ∂μ :=
      integral_comp_eval (μ := fun _ : Fin n => μ) (i := i) hf.aestronglyMeasurable
    simp [h]
  have hn' : 0 < (n : ℝ) := by positivity
  have hbound := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (meas_ge_le_variance_div_sq hF (mul_pos hε hn'))
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)), hv, he] at hbound
  change _ ≤ (variance f μ / ε ^ 2) * (n : ℝ)⁻¹
  refine le_trans (measureReal_mono (s₂ := {x | ε * n ≤ |F x - n * ∫ z, f z ∂μ|}) ?_)
    (le_trans hbound (le_of_eq (by field_simp)))
  intro x hx
  change ε * n ≤ |F x - n * ∫ z, f z ∂μ|
  change ε ≤ |(∑ i, f (x i)) / n - ∫ z, f z ∂μ| at hx
  rw [div_sub' hn'.ne', abs_div, abs_of_pos hn', le_div_iff₀ hn'] at hx
  simpa only [F, Finset.sum_apply] using hx

theorem iid_deviation (hn : 0 < n) (hf : MemLp f 2 (gaussianReal 0 1)) {ε : ℝ} (hε : 0 < ε) :
    (normalVec n).real {x | ε ≤ |avg f x - ∫ z, f z ∂gaussianReal 0 1|} ≤
      (variance f (gaussianReal 0 1) / ε ^ 2) * (n : ℝ)⁻¹ :=
  pi_deviation hn hf hε

theorem pi_mean {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] {ν : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (ν n)] {α : Type} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ} {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    {X : ∀ n, Ω n → Fin (r n) → α}
    (hX : ∀ n, MeasurePreserving (X n) (ν n) (Measure.pi fun _ => μ))
    (hm : Measurable f) (hf : MemLp f 2 μ) :
    Tendsto (fun d : Σ n, Ω n => (∑ i, f (X d.1 d.2 i)) / r d.1) (inProbability ν)
      (𝓝 (∫ z, f z ∂μ)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => inProbability_iff.mpr fun δ hδ => ?_
  have ht := ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hr)).const_mul
    (variance f μ / ε ^ 2))
  rw [mul_zero] at ht
  filter_upwards [hr.eventually (eventually_gt_atTop 0), ht.eventually (gt_mem_nhds hδ)] with n hn h
  let E := {x : Fin (r n) → α | ε ≤ |(∑ i, f (x i)) / r n - ∫ z, f z ∂μ|}
  have he : MeasurableSet E := measurableSet_le measurable_const (by fun_prop)
  refine (measureReal_mono (s₂ := X n ⁻¹' E) ?_).trans ?_
  · intro x hx
    exact not_lt.mp (by simpa only [Set.mem_ofPred_eq, Real.dist_eq] using hx)
  rw [(hX n).measureReal_preimage he.nullMeasurableSet]
  exact (pi_deviation hn hf hε).trans h.le

theorem iid_mean {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    {X : ∀ n, Sample n → Vec (r n)} (hX : ∀ n, MeasurePreserving (X n) (law n) (normalVec (r n)))
    (hm : Measurable f) (hf : MemLp f 2 (gaussianReal 0 1)) :
    Tendsto (fun d : Draw => avg f (X d.1 d.2)) typical (𝓝 (∫ z, f z ∂gaussianReal 0 1)) :=
  pi_mean (X := X) hr hX hm hf

theorem iid_energy {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    {X : ∀ n, Sample n → Vec (r n)} (hX : ∀ n, MeasurePreserving (X n) (law n) (normalVec (r n))) :
    Tendsto (fun d : Draw => sqNorm (X d.1 d.2) / r d.1) typical (𝓝 1) := by
  have hf : MemLp (fun x : ℝ => x ^ 2) 2 (gaussianReal 0 1) := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    have hi : MemLp id (↑(4 : ℕ)) (gaussianReal 0 1) := memLp_id_gaussianReal' _ (by norm_num)
    simpa only [Real.norm_eq_abs, id_eq, show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs] using
      hi.integrable_norm_pow'
  have he : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) = 1 := by
    simpa [variance_eq_integral measurable_id'.aemeasurable] using
      (variance_fun_id_gaussianReal (μ := 0) (v := 1))
  have h := iid_mean hr hX (by fun_prop) hf
  rw [he] at h
  exact h

def iid (H : Channel n) : Vec n := fun i => H i i

theorem iid_law (n : ℕ) : MeasurePreserving (iid (n := n)) (channelLaw n) (normalVec n) :=
  measurePreserving_pi (fun _ : Fin n => normalVec n) (fun _ => gaussianReal 0 1)
    (f := fun i x => x i) fun i => measurePreserving_eval _ i

def Z (d : Draw) := iid d.2.1

theorem Z_law (n : ℕ) : MeasurePreserving (fun s : Sample n => iid s.1) (law n) (normalVec n) :=
  (iid_law n).comp measurePreserving_fst

theorem Z_mean :
    Tendsto (fun d => avg id (Z d)) typical (𝓝 0) := by
  simpa only [Z, id_eq, integral_id_gaussianReal] using
    iid_mean tendsto_id Z_law measurable_id (memLp_id_gaussianReal' 2 (by norm_num))

theorem Z_size : Tendsto (fun d => size d.1 (Z d)) typical (𝓝 1) := by
  have h := (iid_energy tendsto_id Z_law).sqrt
  rw [Real.sqrt_one] at h
  refine h.congr fun d => ?_
  change √(sqNorm (Z d) / d.1) = length₂ (Z d) / √d.1
  rw [Real.sqrt_div (sqNorm_nonneg _), ← length₂_sq, Real.sqrt_sq (length₂_nonneg _)]

theorem noise_energy :
    Tendsto (fun d => sqNorm (noise d) / trainingRows d.1) typical (𝓝 1) :=
  iid_energy rows_limit (X := fun n s => cut (trainingRows_le n) s.2)
    (fun n => (cut_law (trainingRows_le n)).comp measurePreserving_snd)

end MimoAllSNR.AllSNR.AMP
