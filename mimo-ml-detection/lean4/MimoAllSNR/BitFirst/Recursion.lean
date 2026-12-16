import MimoAllSNR.BitFirst.TrainingLaw

/-! The undamped recursion in (amp), and its fixed-noise, deterministic-
variance counterpart. Both use the empirical Onsager correction. -/

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped Topology

namespace MimoAllSNR.AllSNR.AMP

open BitFirst BitFirst.Stability

variable {m n : ℕ} {c ρ : ℝ}

def denoise (A : Design m n) (x : Vec n) (r : Vec m) (a : ℝ) :=
  squash (a⁻¹ • (x + applyAT A r))

def coeff (m : ℕ) (x : Vec n) := (∑ i, uncertainty (x i)) / m

theorem denoise_bound (A : Design m n) (x : Vec n) (r : Vec m) (a : ℝ) (i : Fin n) :
    |denoise A x r a i| ≤ 1 := (abs_tanh_lt_one _).le

theorem undamped (A : Design m n) (v : Vec m) (s : ℝ) (t : ℕ) :
    Training.path A v s 1 (t + 1) =
      let d := Training.path A v s 1 t
      let x := denoise A d.1 d.2.1 d.2.2
      (x, v - applyA A x + (coeff m x / d.2.2) • d.2.1, s⁻¹ + coeff m x) := by
  have hs (x : Vec n) : squash x = fun i => tanh (x i) := rfl
  simp only [Training.path, Function.iterate_succ_apply', Training.step, sub_self, zero_smul,
    zero_mul, zero_add, one_smul, one_mul, denoise, hs, Pi.smul_apply, smul_eq_mul,
    Pi.add_apply, div_eq_inv_mul, coeff, uncertainty]

def reflect (b : Word n) (x : Vec n) : Vec n := fun i => signVal (b i) * x i

private theorem reflect_estimate (A : Design m n) (b : Word n) (x : Vec n) (r : Vec m) (a : ℝ) :
    denoise (flipColumns b A) (reflect b x) r a = reflect b (denoise A x r a) := by
  funext i
  have he : applyAT (flipColumns b A) r i = signVal (b i) * applyAT A r i := by
    simp only [applyAT, flipColumns, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  simp only [denoise, squash, Pi.smul_apply, smul_eq_mul, Pi.add_apply, he, reflect]
  cases b i <;> simp only [signVal, Bool.false_eq_true, ↓reduceIte, neg_one_mul, one_mul,
    ← neg_add, mul_neg, tanh_neg]

private theorem reflect_path (A : Design m n) (b : Word n) (v : Vec m) (s : ℝ) (t : ℕ) :
    Training.path (flipColumns b A) v s 1 t =
      (reflect b (Training.path A v s 1 t).1, (Training.path A v s 1 t).2) := by
  have hc (x : Vec n) : coeff m (reflect b x) = coeff m x := by
    simp only [coeff, uncertainty, reflect, mul_pow, signVal_sq, one_mul]
  have ha (x : Vec n) : applyA (flipColumns b A) (reflect b x) = applyA A x := by
    funext r
    simp only [applyA, flipColumns, reflect]
    exact sum_congr rfl fun i _ => by rw [mul_assoc, ← mul_assoc (signVal _), signVal_mul_self, one_mul]
  induction t with
  | zero =>
    have hz : reflect b 0 = 0 := by ext; simp [reflect]
    change (0, v, s⁻¹ + (n : ℝ) / m) = (reflect b 0, v, s⁻¹ + (n : ℝ) / m)
    rw [hz]
  | succ t ih =>
    rw [undamped, undamped]
    simp only [ih, reflect_estimate, hc, ha]

theorem soft_reflect (hm : m ≤ n) (ρ : ℝ) (t : ℕ) (b : Word n) (z : Observation n) :
    Training.soft hm ρ t (flipObs b z) = reflect b (Training.soft hm ρ t z) := by
  have he : unitDesign (cut hm (flipColumns b z.1)) =
      flipColumns b (unitDesign (cut hm z.1)) := by
    funext r i
    simp [cut, unitDesign, flipColumns, mul_assoc]
  unfold Training.soft
  change (Training.path (unitDesign (cut hm (flipColumns b z.1))) _ _ _ _).1 = _
  rw [he, reflect_path]
  rfl

def sampleLoss (t n : ℕ) (ρ : ℝ) (z : Sample n) :=
  avg loss (Training.soft (trainingRows_le n) ρ t (data ρ (plus n) z))

theorem measurable_sampleLoss (t n : ℕ) (ρ : ℝ) : Measurable (sampleLoss t n ρ) := by
  have hm := (Training.measurable_soft (trainingRows_le n) ρ t).comp (measurable_data ρ (plus n))
  unfold sampleLoss avg loss
  exact Measurable.div_const (Finset.measurable_fun_sum _ fun i _ =>
    (((measurable_pi_apply i).comp hm).sub_const _).pow_const _) _

theorem loss_bound {x : ℝ} (hx : |x| ≤ 1) : loss x ≤ 4 := by
  have h := (abs_sub x 1).trans (add_le_add hx (le_of_eq (abs_one (α := ℝ))))
  simpa only [loss, sq_abs, show ((1 : ℝ) + 1) ^ 2 = 4 by norm_num] using
    pow_le_pow_left₀ (abs_nonneg _) h 2

theorem sampleLoss_bound (t n : ℕ) (ρ u : ℝ) (z : Sample n) :
    |sampleLoss t n ρ z - Scalar.mmse u| ≤ 5 := by
  have h₀ : 0 ≤ sampleLoss t n ρ z := by
    unfold sampleLoss avg loss
    positivity
  have h₁ : sampleLoss t n ρ z ≤ 4 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [sampleLoss, avg]
    rw [sampleLoss, avg, div_le_iff₀ (by positivity)]
    exact (sum_le_sum fun i _ => loss_bound (Training.soft_bound _ _ _ _ i)).trans_eq
      (by simp [mul_comm])
  have h₂ : 0 ≤ Scalar.mmse u := Scalar.moment_nonneg _ _
  rw [abs_le]
  constructor <;> linarith only [h₀, h₁, h₂, Scalar.mmse_le_one u]

/-- The uniform prior can be removed exactly, before taking limits. -/
theorem mse_eq (n t : ℕ) (ρ : ℝ) :
    MSE ρ (Training.soft (trainingRows_le n) ρ t) = ∫ s, sampleLoss t n ρ s ∂law n := by
  let S := Training.soft (trainingRows_le n) ρ t
  let f (i : Fin n) (x : Word n) (z : Observation n) := (S z i - signVal (x i)) ^ 2 / 4
  have hf (i : Fin n) : IsLoss (f i) := isLoss_sq
    (fun _ => (measurable_pi_apply i).comp (Training.measurable_soft _ _ _))
    (fun _ => measurable_const) (fun _ _ => Training.soft_bound _ _ _ _ _)
    (fun x _ => by cases x i <;> simp [signVal])
  have he (i : Fin n) : risk ρ (fun x z => (S z i - signVal (x i)) ^ 2) =
      ∫ s, loss (S (data ρ (plus n) s) i) ∂law n := by
    rw [risk_sq, risk_all_plus ρ (hf i) (fun x => ae_of_all _ fun H => ae_of_all _ fun w => ?_)]
    · have hi : Integrable (fun s => f i (plus n) (data ρ (plus n) s)) (law n) :=
        (hf i).integrable_sample ρ (plus n)
      change 4 * (∫ H, ∫ w, f i (plus n) (data ρ (plus n) (H, w)) ∂normalVec n ∂channelLaw n) = _
      rw [← integral_prod _ hi]
      simp only [f, plus, signVal, ↓reduceIte, loss, integral_div]
      ring
    change f i x _ = f i (plus n) (flipObs x (H, observe ρ H x w))
    simp only [f, S, soft_reflect, reflect, plus]
    cases x i <;> simp [signVal]
    ring
  have hi (i : Fin n) : Integrable (fun s => loss (S (data ρ (plus n) s) i)) (law n) := by
    have h : Integrable (fun s => f i (plus n) (data ρ (plus n) s)) (law n) :=
      (hf i).integrable_sample ρ (plus n)
    simpa only [f, plus, signVal, ↓reduceIte, loss, div_mul_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
      using h.mul_const 4
  change (n : ℝ)⁻¹ * ∑ i, risk ρ (fun x z => (S z i - signVal (x i)) ^ 2) =
    ∫ s, avg loss (S (data ρ (plus n) s)) ∂law n
  simp_rw [he]
  unfold avg
  rw [← integral_finsetSum _ fun i _ => hi i, integral_div, div_eq_inv_mul]

abbrev Pair (d : Draw) := Vec d.1 × Vec (trainingRows d.1)

def reference (d : Draw) (c : ℝ) : ℕ → Pair d
  | 0 => (0, response d c)
  | t + 1 =>
    let v := reference d c t
    let a := Scalar.variance c t
    let x := denoise (design d) v.1 v.2 a
    (x, response d c - applyA (design d) x + (coeff (trainingRows d.1) x / a) • v.2)

def estimate (d : Draw) (c : ℝ) (t : ℕ) :=
  denoise (design d) (reference d c t).1 (reference d c t).2 (Scalar.variance c t)

def TestLimit (c : ℝ) (t : ℕ) (f : ℝ → ℝ) : Prop :=
  let u := (Scalar.variance c t)⁻¹
  Tendsto (fun d => avg f (estimate d c t)) typical
    (𝓝 (∫ z, f (tanh (u + √u * z)) ∂gaussianReal 0 1))

def TwoTests (c : ℝ) (t : ℕ) : Prop := TestLimit c t uncertainty ∧ TestLimit c t loss

theorem scalar_loss {u : ℝ} (hu : 0 ≤ u) :
    (∫ z, loss (tanh (u + √u * z)) ∂gaussianReal 0 1) = Scalar.mmse u := by
  have h := Scalar.mse_tanh hu
  have hn : (gaussianReal 0 1).map (fun z => -z) = gaussianReal 0 1 := by
    simp [gaussianReal_map_neg]
  have he : (∫ z, (tanh (√u * (-√u + z)) - -1) ^ 2 ∂gaussianReal 0 1) =
      ∫ z, (tanh (√u * (√u + z)) - 1) ^ 2 ∂gaussianReal 0 1 := by
    conv_lhs => rw [← hn, integral_map (φ := fun z : ℝ => -z) (by fun_prop)
      (by apply Measurable.aestronglyMeasurable; simp_rw [tanh_eq]; fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [← neg_add, mul_neg, tanh_neg]
    ring
  rw [Scalar.mse, he, ← two_mul, mul_div_cancel_left₀ _ two_ne_zero] at h
  simpa only [loss, mul_add, Real.mul_self_sqrt hu] using h

end MimoAllSNR.AllSNR.AMP
