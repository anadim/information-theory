import MimoAllSNR.BitFirst.LeaveOneOut
import MimoAllSNR.BitFirst.Secant

/-! The finite-dimensional area budget. Measure conditional entropy per
*output* in the experiment with one extra row, so the slope bound uses
the original square experiment with no aspect-ratio remainder. -/

noncomputable section

open Finset MeasureTheory Real

namespace MimoAllSNR.BitFirst.Area

open AllSNR AllSNR.AMP.Innovation Information

variable {n : ℕ} {c d L : ℝ} {S : Observation n → Vec n}

def conditional (c : ℝ) (H : Design (n + 1) n) :=
  entropy (fun x => √c • means H x)

def remaining (n : ℕ) (c : ℝ) :=
  (∫ H, conditional c H ∂gaussian (n + 1) n) / (count n * (n + 1 : ℝ))

def slope (c e : ℝ) := e / (2 * (1 + c * e))

theorem integrable_conditional (c : ℝ) (n : ℕ) :
    Integrable (conditional c) (gaussian (n + 1) n) := by
  have hm : Measurable (conditional (n := n) c) :=
    measurable_entropy.comp (by unfold means response projection; fun_prop)
  exact (integrable_const (count n * log (count n))).mono_nonneg hm.aestronglyMeasurable
    (ae_of_all _ fun _ => (entropy_bounds _).1) (ae_of_all _ fun _ => (entropy_bounds _).2)

theorem remaining_zero (n : ℕ) :
    remaining n 0 = n / (n + 1 : ℝ) * log 2 := by
  have hc := count_pos n
  have hl : log (count n) = n * log 2 := by
    simp [count, Word, log_pow]
  have he (H : Design (n + 1) n) : conditional 0 H = count n * log (count n) := by
    simp only [conditional, sqrt_zero, zero_smul, entropy_zero]
  simp_rw [remaining, he, integral_const, probReal_univ, one_smul, hl]
  field_simp

private theorem integrated_prediction (hm : Measurable S) (hb : ∀ z i, |S z i| ≤ 1)
    (hc : 0 ≤ c) (a : ℝ) :
    let f := fun H => ∑ x, ∫ w, sqNorm (mismatch S c a x (H, w)) ∂normalVec (n + 1)
    Integrable f (gaussian (n + 1) n) ∧ (∫ H, f H ∂gaussian (n + 1) n) =
      (count n * (n + 1 : ℝ)) * ((1 - a * √c) ^ 2 * MSE c S + a ^ 2) := by
  have hi (x) := (prediction_error hm hb hc a x).1
  refine ⟨integrable_finsetSum _ fun x _ => (hi x).integral_prod_left, ?_⟩
  dsimp only
  rw [integral_finsetSum _ fun x _ => (hi x).integral_prod_left]
  have he (x) : (∫ H, ∫ w, sqNorm (mismatch S c a x (H, w)) ∂normalVec (n + 1)
      ∂gaussian (n + 1) n) =
      (n + 1 : ℝ) * ((1 - a * √c) ^ 2 * (∫ s, loss S c x s ∂law n) + a ^ 2) :=
    (integral_prod _ (hi x)).symm.trans (prediction_error hm hb hc a x).2
  simp_rw [he]
  rw [← mul_sum, sum_add_distrib, ← mul_sum, loss_sum hm hb, sum_const, card_univ, nsmul_eq_mul]
  unfold count
  ring

theorem linear_secant (hm : Measurable S) (hb : ∀ z i, |S z i| ≤ 1)
    (hc : 0 ≤ c) (hd : c < d) (a : ℝ) :
    remaining n c - remaining n d ≤
      (d - c) / 2 * ((1 - a * √c) ^ 2 * MSE c S + a ^ 2) := by
  obtain ⟨hi, he⟩ := integrated_prediction hm hb hc a
  have hp := count_pos n
  rw [remaining, remaining, ← sub_div, div_le_iff₀ (by positivity),
    ← integral_sub (integrable_conditional _ _) (integrable_conditional _ _)]
  refine (integral_mono_ae ((integrable_conditional _ _).sub (integrable_conditional _ _))
    (hi.const_mul ((d - c) / 2)) ?_).trans_eq ?_
  · have hf : ∀ᵐ H ∂gaussian (n + 1) n, ∀ x,
        Integrable (fun w => sqNorm (mismatch S c a x (H, w))) (normalVec (n + 1)) :=
      ae_all_iff.mpr fun x => (prediction_error hm hb hc a x).1.prod_right_ae
    filter_upwards [hf] with H h
    unfold mismatch drawn at h
    unfold conditional
    exact entropy_secant (means H) hc hd (T := predict S c a H) (measurable_predict hm c a H) h
  rw [integral_const_mul, he]
  ring

/-- The update weight is optimized only after averaging the prediction
error over the other rows. No concentration of a posterior is required. -/
theorem output_secant (hm : Measurable S) (hb : ∀ z i, |S z i| ≤ 1)
    (hc : 0 ≤ c) (hd : c < d) :
    remaining n c - remaining n d ≤ (d - c) * slope c (MSE c S) := by
  let e := MSE c S
  have he : 0 ≤ e := mse_nonneg hm hb c
  have hp : 0 < 1 + c * e := by positivity
  let a := √c * e / (1 + c * e)
  refine (linear_secant hm hb hc hd a).trans_eq ?_
  have heq : (1 - a * √c) ^ 2 * e + a ^ 2 = e / (1 + c * e) := by
    have hw : a * √c = c * e / (1 + c * e) := by
      unfold a
      rw [div_mul_eq_mul_div, mul_right_comm, Real.mul_self_sqrt hc]
    rw [hw, show a ^ 2 = c * e ^ 2 / (1 + c * e) ^ 2 by
      unfold a; rw [div_pow, mul_pow, Real.sq_sqrt hc]]
    field_simp
    ring
  change (d - c) / 2 * ((1 - a * √c) ^ 2 * e + a ^ 2) = (d - c) * slope c e
  rw [heq, slope]
  field_simp

theorem initial_cost (hn : 0 < n) (hc : 0 < c) :
    remaining n 0 - remaining n c ≤ c / 2 := by
  let S := fun _ : Observation n => (0 : Vec n)
  have hm : Measurable S := measurable_const
  have hb : ∀ z i, |S z i| ≤ 1 := by simp [S]
  have he : MSE 0 S = 1 := by
    apply mul_left_cancel₀ (count_pos n).ne'
    rw [← loss_sum hm hb]
    have hl (x : Word n) (s : Sample n) : loss S 0 x s = 1 := by
      simp [loss, sqNorm, diff, S, symbols, hn.ne']
    simp [hl, count]
  simpa [he] using linear_secant hm hb le_rfl hc 0

private def codeCost (S : Observation n → Vec n) (L : ℝ) (x : Word n)
    (H : Design (n + 1) n) (y : Vec (n + 1)) :=
  (n : ℝ) * exp (-L) + L * sqNorm (S (omitRow 0 H, omitRow 0 y) - symbols x)

private theorem code_expectation (hn : 0 < n) (hm : Measurable S) (hb : ∀ z i, |S z i| ≤ 1)
    (hc : 0 ≤ c) (L : ℝ) (x : Word n) :
    let f := fun z : Extended n => codeCost S L x z.1 (drawn c x z)
    Integrable f (extendedLaw n) ∧ (∫ z, f z ∂extendedLaw n) =
      n * exp (-L) + (L * n) * ∫ s, loss S c x s ∂law n := by
  let F := fun s => (n : ℝ) * exp (-L) + (L * n) * loss S c x s
  have hi : Integrable F (law n) := (integrable_const _).add ((loss_integrable hm hb c x).const_mul _)
  have hm' : Measurable F := by unfold F loss diff; fun_prop
  have hr : MeasurePreserving (remove 0) (extendedLaw n) (law n) :=
    measurePreserving_fst.comp (independent_row 0)
  have he (z : Extended n) : codeCost S L x z.1 (drawn c x z) = F (remove 0 z) := by
    rw [codeCost, omit_drawn hc]
    unfold F loss diff
    field_simp
  dsimp only
  simp_rw [he]
  refine ⟨hr.integrable_comp_of_integrable hi, ?_⟩
  rw [← integral_map (f := F) hr.measurable.aemeasurable hm'.aestronglyMeasurable, hr.map_eq]
  unfold F
  rw [integral_add (integrable_const _) ((loss_integrable hm hb c x).const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul]

theorem terminal_cost (hn : 0 < n) (hm : Measurable S) (hb : ∀ z i, |S z i| ≤ 1)
    (hc : 0 ≤ c) (hL : 0 ≤ L) :
    remaining n c ≤ exp (-L) + L * MSE c S := by
  let F := fun x (z : Extended n) => codeCost S L x z.1 (drawn c x z)
  have hi (x) : Integrable (F x) (extendedLaw n) := (code_expectation hn hm hb hc L x).1
  let g := fun H => ∑ x, ∫ w, F x (H, w) ∂normalVec (n + 1)
  have hg : Integrable g (gaussian (n + 1) n) :=
    integrable_finsetSum _ fun x _ => (hi x).integral_prod_left
  have hle : ∀ᵐ H ∂gaussian (n + 1) n, conditional c H ≤ g H := by
    have hf : ∀ᵐ H ∂gaussian (n + 1) n, ∀ x,
        Integrable (fun w => F x (H, w)) (normalVec (n + 1)) :=
      ae_all_iff.mpr fun x => (hi x).prod_right_ae
    filter_upwards [hf] with H h
    let A := fun x => √c • means H x
    obtain ⟨hj, he⟩ := weighted_sum A (f := fun x => codeCost S L x H)
      (fun _ => by unfold codeCost omitRow; fun_prop) h
    exact (integral_mono (integrable_uncertainty A) hj fun y =>
      uncertainty_code (fun _ => density_pos _ _) (S (omitRow 0 H, omitRow 0 y)) hL).trans_eq he
  have hp := count_pos n
  rw [remaining, div_le_iff₀ (by positivity)]
  refine (integral_mono_ae (integrable_conditional _ _) hg hle).trans ?_
  unfold g
  rw [integral_finsetSum _ fun x _ => (hi x).integral_prod_left]
  have he (x) : (∫ H, ∫ w, F x (H, w) ∂normalVec (n + 1) ∂gaussian (n + 1) n) =
      n * exp (-L) + (L * n) * ∫ s, loss S c x s ∂law n :=
    (integral_prod _ (hi x)).symm.trans (code_expectation hn hm hb hc L x).2
  simp_rw [he]
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, loss_sum hm hb]
  have hmse := mse_nonneg hm hb c
  change count n * _ + _ ≤ _
  linarith only [show 0 ≤ count n * (exp (-L) + L * MSE c S) by positivity]

end MimoAllSNR.BitFirst.Area
