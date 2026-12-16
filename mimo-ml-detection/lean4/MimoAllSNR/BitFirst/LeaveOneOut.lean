import MimoAllSNR.BitFirst.Innovations
import MimoAllSNR.BitFirst.Refresh

/-! Add a single independent row. For each output coordinate the other
rows have exactly the original square-channel law. Predict with a soft
estimator on those rows, then linearly update using the held-out datum. -/

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real

namespace MimoAllSNR.BitFirst.Area

open AllSNR AllSNR.AMP.Innovation

variable {n : ℕ} {c : ℝ} {S : Observation n → Vec n}

def diff (S : Observation n → Vec n) (c : ℝ) (x : Word n) (s : Sample n) :=
  S (data c x s) - symbols x

def loss (S : Observation n → Vec n) (c : ℝ) (x : Word n) (s : Sample n) :=
  sqNorm (diff S c x s) / n

theorem loss_integrable (hm : Measurable S) (hb : ∀ z i, |S z i| ≤ 1)
    (c : ℝ) (x : Word n) : Integrable (loss S c x) (law n) := by
  have hi (i : Fin n) : Integrable (fun s => (diff S c x s i) ^ 2 / 4) (law n) :=
    (isLoss_sq (s := fun _ z => S z i) (t := fun y _ => signVal (y i))
      (fun _ => (measurable_pi_apply i).comp hm) (fun _ => measurable_const)
      (fun _ z => hb z i) (fun y _ => by cases y i <;> simp [signVal])).integrable_sample c x
  have h := ((integrable_finsetSum univ fun i _ => hi i).mul_const 4).div_const (n : ℝ)
  unfold loss sqNorm
  simpa only [← sum_div, div_mul_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)] using h

abbrev count (n : ℕ) : ℝ := Fintype.card (Word n)

theorem count_pos (n : ℕ) : 0 < count n := by unfold count; positivity

theorem loss_sum (hm : Measurable S) (hb : ∀ z i, |S z i| ≤ 1) (c : ℝ) :
    (∑ x, ∫ s, loss S c x s ∂law n) = count n * MSE c S := by
  let f := fun (i : Fin n) (x : Word n) (z : Observation n) => (S z i - signVal (x i)) ^ 2 / 4
  have hf (i) : IsLoss (f i) :=
    isLoss_sq (fun _ => (measurable_pi_apply i).comp hm) (fun _ => measurable_const)
      (fun _ z => hb z i) (fun x _ => by cases x i <;> simp [signVal])
  have he (x : Word n) : (∫ s, loss S c x s ∂law n) =
      (4 * ∑ i, ∫ s, f i x (data c x s) ∂law n) / n := by
    have hi (i) : Integrable (fun s => f i x (data c x s)) (law n) := (hf i).integrable_sample c x
    rw [← integral_finsetSum _ fun i _ => hi i, ← integral_const_mul,
      ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only [loss, sqNorm, diff, f, Pi.sub_apply, symbols, ← sum_div,
      mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
  have hr (i) : risk c (fun x z => (S z i - signVal (x i)) ^ 2) =
      4 * ((count n)⁻¹ * ∑ x, ∫ s, f i x (data c x s) ∂law n) := by
    rw [risk_sq]
    exact congrArg (4 * ·) (risk_eq_word_average c (hf i))
  simp_rw [he, MSE, hr]
  rw [← sum_div, ← mul_sum, sum_comm, ← mul_sum, ← mul_sum]
  change _ = count n * ((n : ℝ)⁻¹ * (4 * ((count n)⁻¹ * _)))
  have hc := count_pos n
  field_simp

theorem mse_nonneg (hm : Measurable S) (hb : ∀ z i, |S z i| ≤ 1) (c : ℝ) :
    0 ≤ MSE c S := by
  apply nonneg_of_mul_nonneg_right _ (count_pos n)
  rw [← loss_sum hm hb]
  exact sum_nonneg fun x _ => integral_nonneg fun _ =>
    div_nonneg (sqNorm_nonneg _) (by positivity)

abbrev Extended (n : ℕ) := Design (n + 1) n × Vec (n + 1)
abbrev extendedLaw (n : ℕ) := (gaussian (n + 1) n).prod (normalVec (n + 1))
abbrev Held (n : ℕ) := Vec n × ℝ
abbrev heldLaw (n : ℕ) := (normalVec n).prod (gaussianReal 0 1)

def omitRow {α : Type} (i : Fin (n + 1)) (H : Fin (n + 1) → α) :=
  fun j => H (i.succAbove j)

def remove (i : Fin (n + 1)) (z : Extended n) := (omitRow i z.1, omitRow i z.2)

def held (i : Fin (n + 1)) (z : Extended n) := (z.1 i, z.2 i)

theorem independent_row (i : Fin (n + 1)) :
    MeasurePreserving (fun z => (remove i z, held i z)) (extendedLaw n)
      ((law n).prod (heldLaw n)) := by
  have h (m : ℕ) := measurePreserving_arrowProdEquivProdArrow (Vec n) ℝ (Fin m)
    (fun _ => normalVec n) (fun _ => gaussianReal 0 1)
  exact Measure.measurePreserving_swap.comp
    (((MeasurePreserving.id _).prod (h n)).comp
      ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => heldLaw n) i).comp
        (h (n + 1)).symm))

def response (H : Design (n + 1) n) (v : Vec n) : Vec (n + 1) :=
  fun i => (√n)⁻¹ * projection v (H i)

def means (H : Design (n + 1) n) (x : Word n) := response H (symbols x)

def drawn (c : ℝ) (x : Word n) (z : Extended n) :=
  √c • means z.1 x + z.2

theorem omit_drawn (hc : 0 ≤ c) (x : Word n) (z : Extended n) (i : Fin (n + 1)) :
    (omitRow i z.1, omitRow i (drawn c x z)) = data c x (remove i z) := by
  refine Prod.ext rfl ?_
  funext j
  simp only [data, remove, observe, signal, Real.sqrt_div hc, omitRow, drawn, means,
    response, Pi.add_apply, Pi.smul_apply, smul_eq_mul, projection, symbols]
  rw [div_eq_mul_inv, mul_assoc]
  congr 3
  exact sum_congr rfl fun _ _ => mul_comm _ _

def predict (S : Observation n → Vec n) (c a : ℝ) (H : Design (n + 1) n)
    (y : Vec (n + 1)) : Vec (n + 1) :=
  fun i => (1 - a * √c) * response H (S (omitRow i H, omitRow i y)) i + a * y i

theorem measurable_predict (hm : Measurable S) (c a : ℝ) (H : Design (n + 1) n) :
    Measurable (predict S c a H) := by
  unfold predict response omitRow projection
  fun_prop

def mismatch (S : Observation n → Vec n) (c a : ℝ) (x : Word n) (z : Extended n) :=
  means z.1 x - predict S c a z.1 (drawn c x z)

def rowLoss (a b : ℝ) (v : Vec n) (h : Held n) :=
  (a * projection v h.1 + b * h.2) ^ 2

theorem row_moment (a b : ℝ) (v : Vec n) :
    Integrable (rowLoss a b v) (heldLaw n) ∧
      (∫ h, rowLoss a b v h ∂heldLaw n) = a ^ 2 * sqNorm v + b ^ 2 := by
  have hp := (lp_proj v).integrable (by norm_num)
  have hq := (lp_mul (lp_proj v) (lp_proj v)).integrable (by norm_num)
  have hg := memLp_id_gaussianReal' 2 (by norm_num) (μ := 0) (v := 1)
  have hz : (∫ y : ℝ, y ^ 2 ∂gaussianReal 0 1) = 1 := by
    simpa [variance_eq_integral measurable_id'.aemeasurable] using
      (variance_fun_id_gaussianReal (μ := 0) (v := 1))
  let f := fun h : Held n => a ^ 2 * (projection v h.1 * projection v h.1)
  let g := fun h : Held n => b ^ 2 * h.2 ^ 2
  let k := fun h : Held n => (2 * a * b) * (projection v h.1 * h.2)
  have hf : Integrable f (heldLaw n) :=
    (measurePreserving_fst.integrable_comp_of_integrable hq).const_mul _
  have hgg : Integrable g (heldLaw n) :=
    (measurePreserving_snd.integrable_comp_of_integrable hg.integrable_sq).const_mul _
  have hk : Integrable k (heldLaw n) := (hp.mul_prod (hg.integrable (by norm_num))).const_mul _
  have he : rowLoss a b v = f + g + k := by
    funext h
    simp only [rowLoss, f, g, k, Pi.add_apply]
    ring
  rw [he]
  refine ⟨(hf.add hgg).add hk, ?_⟩
  rw [integral_add' (hf.add hgg) hk, integral_add' hf hgg]
  unfold f g k heldLaw
  rw [integral_const_mul, integral_const_mul, integral_const_mul,
    integral_prod_mul (projection v) (fun y => y), integral_id_gaussianReal,
    mul_zero, mul_zero, add_zero]
  rw [integral_fun_fst (fun y => projection v y * projection v y),
    integral_fun_snd (fun y : ℝ => y ^ 2), proj_cov, proj_self, hz]
  simp

theorem row_error (hc : 0 ≤ c) (S : Observation n → Vec n) (a : ℝ)
    (x : Word n) (z : Extended n) (i : Fin (n + 1)) :
    mismatch S c a x z i ^ 2 =
      rowLoss ((1 - a * √c) * (√n)⁻¹) a (diff S c x (remove i z)) (held i z) := by
  rw [mismatch, Pi.sub_apply, predict, omit_drawn hc]
  have he (u v h : Vec n) : projection (u - v) h = projection u h - projection v h := by
    rw [proj_comm, proj_sub, proj_comm h u, proj_comm h v]
  simp only [means, response, drawn, rowLoss, diff, held, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, he]
  ring

theorem error_moment (hm : Measurable S) (hb : ∀ z i, |S z i| ≤ 1)
    (hc : 0 ≤ c) (a : ℝ) (x : Word n) (i : Fin (n + 1)) :
    Integrable (fun z => mismatch S c a x z i ^ 2) (extendedLaw n) ∧
    (∫ z, mismatch S c a x z i ^ 2 ∂extendedLaw n) =
      (1 - a * √c) ^ 2 * (∫ s, loss S c x s ∂law n) + a ^ 2 := by
  let r := (1 - a * √c) * (√n)⁻¹
  let F := fun p : Sample n × Held n => rowLoss r a (diff S c x p.1) p.2
  have hF : Measurable F := by unfold F rowLoss diff projection; fun_prop
  have he (s : Sample n) : (∫ w, F (s, w) ∂heldLaw n) =
      (1 - a * √c) ^ 2 * loss S c x s + a ^ 2 := by
    rw [(row_moment r a (diff S c x s)).2]
    unfold r loss
    rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
    ring
  have hi := ((loss_integrable hm hb c x).const_mul ((1 - a * √c) ^ 2)).add
    (integrable_const (a ^ 2))
  have hj : Integrable F ((law n).prod (heldLaw n)) := by
    refine (integrable_prod_iff hF.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun s => (row_moment r a (diff S c x s)).1, ?_⟩
    refine hi.congr (ae_of_all _ fun s => ?_)
    have hpos (w) : 0 ≤ F (s, w) := sq_nonneg _
    simp_rw [Real.norm_of_nonneg (hpos _), he]
    rfl
  have hr := independent_row i
  have hid : (fun z => mismatch S c a x z i ^ 2) = F ∘ (fun z => (remove i z, held i z)) :=
    funext fun z => row_error hc S a x z i
  rw [hid]
  refine ⟨hr.integrable_comp_of_integrable hj, ?_⟩
  rw [Function.comp_def, ← integral_map (f := F) hr.measurable.aemeasurable
    hF.aestronglyMeasurable, hr.map_eq, integral_prod _ hj]
  simp_rw [he]
  rw [integral_add ((loss_integrable hm hb c x).const_mul _) (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul]

theorem prediction_error (hm : Measurable S) (hb : ∀ z i, |S z i| ≤ 1)
    (hc : 0 ≤ c) (a : ℝ) (x : Word n) :
    Integrable (fun z => sqNorm (mismatch S c a x z)) (extendedLaw n) ∧
    (∫ z, sqNorm (mismatch S c a x z) ∂extendedLaw n) =
      (n + 1 : ℝ) * ((1 - a * √c) ^ 2 * (∫ s, loss S c x s ∂law n) + a ^ 2) := by
  have hi (i) := (error_moment hm hb hc a x i).1
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  unfold sqNorm
  rw [integral_finsetSum _ fun i _ => hi i]
  simp only [(error_moment hm hb hc a x _).2, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

end MimoAllSNR.BitFirst.Area
