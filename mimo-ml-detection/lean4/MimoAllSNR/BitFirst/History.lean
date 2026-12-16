import MimoAllSNR.BitFirst.Innovations
import MimoAllSNR.BitFirst.Refresh

/-! A finite tape of row and column innovations. The noise is column zero
of the same rectangular matrix. Only earlier columns determine the next
query, so the backwards Gaussian resampling has exactly the design law. -/

noncomputable section

open Finset MeasureTheory Real

namespace MimoAllSNR.AllSNR.AMP.Innovation

open BitFirst BitFirst.Stability

variable {L m n s t : ℕ} {c : ℝ}

def value (c : ℝ) : ℕ → Vec L → ℝ
  | 0 => fun _ => 0
  | t + 1 => soft (Scalar.variance c t) (dir L c t)

def error (c : ℝ) (t : ℕ) (x : Vec L) := 1 - value c t x

@[fun_prop] theorem measurable_value (c : ℝ) (t : ℕ) : Measurable (value (L := L) c t) := by
  cases t with
  | zero => exact measurable_const
  | succ t => exact measurable_soft _ _

@[fun_prop] theorem measurable_error (c : ℝ) (t : ℕ) : Measurable (error (L := L) c t) :=
  measurable_const.sub (measurable_value _ _)

theorem value_bound (c : ℝ) (t : ℕ) (x : Vec L) : |value c t x| ≤ 1 := by
  cases t with
  | zero => simp [value]
  | succ => exact soft_bound _ _ _

theorem lp_error (c : ℝ) (t : ℕ) : MemLp (error c t) 4 (normalVec L) := by
  cases t with
  | zero =>
    have h : error (L := L) c 0 = fun _ => 1 := by ext; simp [error, value]
    rw [h]; exact memLp_const _
  | succ t => exact lp_err _ _

theorem error_cov (hc : 0 < c) (hs : s ≤ t) (ht : t ≤ L) :
    (∫ x, error c s x * error c t x ∂normalVec L) =
      Scalar.variance c t - c⁻¹ := by
  cases t with
  | zero =>
    simp [show s = 0 by omega, error, value, Scalar.variance]
  | succ t =>
    rw [Scalar.variance_succ, add_sub_cancel_left]
    cases s with
    | zero =>
      simpa only [error, value, sub_zero, one_mul, err] using
        err_mean (Scalar.variance_pos hc t) (dir_energy hc ht)
    | succ s =>
      exact err_cov (Scalar.variance_pos hc t) (dir_energy hc ht)
        (dir_cov hc (Nat.le_of_succ_le_succ hs) ht) _

def onsager (c : ℝ) (t : ℕ) := Scalar.mmse (Scalar.variance c t)⁻¹ / Scalar.variance c t

theorem error_mixed (hc : 0 < c) (ht : t < L) (p : Vec L) :
    (∫ x, projection p x * error c (t + 1) x ∂normalVec L) =
      -onsager c t * projection p (dir L c t) :=
  mixed (Scalar.variance_pos hc t) (dir_energy hc ht) p

theorem error_fresh (hc : 0 < c) (hs : s ≤ t) (ht : t < L) :
    (∫ x, projection (fresh L c t) x * error c s x ∂normalVec L) = 0 := by
  cases s with
  | zero => simpa only [error, value, sub_zero, mul_one] using proj_mean (fresh L c t)
  | succ s =>
    rw [error_mixed hc (by omega), proj_comm, past_fresh ht hs, mul_zero]

def row (w : Tape L m n) (i : Fin m) : Vec L := fun j => (w j).1 i
def col (w : Tape L m n) (i : Fin n) : Vec L := fun j => (w j).2 i

def select (w : Tape L m n) (t : ℕ) := if h : t < L then w ⟨t, h⟩ else (0, 0)

def diff (c : ℝ) {V : Type} [AddCommGroup V] [Module ℝ V] (f : ℕ → V) : ℕ → V
  | 0 => f 0
  | t + 1 => f (t + 1) - shrink c t • f t

def query (w : Tape L m (n + 1)) (c : ℝ) (t : ℕ) : Vec (n + 1) :=
  Fin.cons (√m * (√c)⁻¹) (fun i : Fin n => error c t (col w i.succ))

def pivot (w : Tape L m (n + 1)) (c : ℝ) := diff c (query w c)

def sweep (c : ℝ) : ℕ → Tape L m (n + 1) → Design m (n + 1) → Design m (n + 1)
  | 0, _, H => H
  | t + 1, w, H => sweep c t w (both (pivot w c t) (√(energy c t)) (select w t) H)

@[fun_prop] theorem measurable_select (t : ℕ) :
    Measurable (fun w : Tape L m n => select w t) := by
  unfold select
  split <;> fun_prop

@[fun_prop] theorem measurable_query (c : ℝ) (t : ℕ) :
    Measurable (fun w : Tape L m (n + 1) => query w c t) := by
  apply Measurable.of_eval
  intro i
  cases i using Fin.cases with
  | zero => simp [query]
  | succ i =>
    simp only [query, Fin.cons_succ]
    exact (measurable_error _ _).comp (by unfold col; fun_prop)

@[fun_prop] theorem measurable_pivot (c : ℝ) (t : ℕ) :
    Measurable (fun w : Tape L m (n + 1) => pivot w c t) := by
  cases t with
  | zero => exact measurable_query _ _
  | succ t => simp only [pivot, diff]; fun_prop

private theorem measurable_sweep (c : ℝ) (t : ℕ) :
    Measurable (Function.uncurry (sweep (L := L) (m := m) (n := n) c t)) := by
  induction t with
  | zero => exact measurable_snd
  | succ t ih =>
    have hm : Measurable (fun z : Tape L m (n + 1) × Design m (n + 1) =>
        both (pivot z.1 c t) (√(energy c t)) (select z.1 t) z.2) := by
      unfold both tr refresh replaceRow length₂ projection sqNorm
      fun_prop
    exact ih.comp (measurable_fst.prodMk hm)

private theorem select_replace {i : Fin L} (hs : s < i.val) (z w : Tape L m n) :
    select (replaceAt i z w) s = select z s := by
  have h : s < L := hs.trans i.isLt
  have hne : i ≠ ⟨s, h⟩ := fun he => hs.ne' (congrArg Fin.val he)
  simp [select, h, replaceAt, hne]

private theorem query_replace (c : ℝ) {i : Fin L} (hs : s ≤ i.val) (z w : Tape L m (n + 1)) :
    query (replaceAt i z w) c s = query z c s := by
  cases s with
  | zero => rfl
  | succ s =>
    have he (j : Fin (n + 1)) :
        projection (dir L c s) (col (replaceAt i z w) j) = projection (dir L c s) (col z j) := by
      apply sum_congr rfl
      intro k _
      by_cases h : i = k
      · subst k; rw [dir_support _ _ _ _ hs, zero_mul, zero_mul]
      simp [col, replaceAt, h]
    simp only [query, error, value, soft, he]

private theorem pivot_replace (c : ℝ) {i : Fin L} (hs : s ≤ i.val) (z w : Tape L m (n + 1)) :
    pivot (replaceAt i z w) c s = pivot z c s := by
  cases s with
  | zero => exact query_replace c hs _ _
  | succ s => simp only [pivot, diff, query_replace c hs, query_replace c (show s ≤ i.val by omega)]

private theorem sweep_replace (c : ℝ) {i : Fin L} (ht : t ≤ i.val) (z w : Tape L m (n + 1)) :
    sweep c t (replaceAt i z w) = sweep c t z := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext H
    rw [sweep, sweep, ih (by omega), select_replace ht, pivot_replace c (show t ≤ i.val by omega)]

theorem sweep_law (c : ℝ) (ht : t ≤ L) (m n : ℕ) :
    MeasurePreserving (Function.uncurry (sweep c t))
      ((tapes L m (n + 1)).prod (gaussian m (n + 1))) (gaussian m (n + 1)) := by
  induction t with
  | zero => exact measurePreserving_snd
  | succ t ih =>
    have he (w : Tape L m (n + 1)) : select w t = w ⟨t, ht⟩ := dite_eq_left ht
    have heq : Function.uncurry (sweep (L := L) (m := m) (n := n) c (t + 1)) =
        fun z => sweep c t z.1 (both (pivot z.1 c t) (√(energy c t)) (z.1 ⟨t, ht⟩) z.2) := by
      funext z; simp only [Function.uncurry, sweep, he]
    rw [heq]
    exact adaptive ⟨t, ht⟩ _ _ (measurable_pivot _ _) (pivot_replace c le_rfl) _
      (ih (by omega)) (sweep_replace c le_rfl) (heq ▸ measurable_sweep c (t + 1))

end MimoAllSNR.AllSNR.AMP.Innovation
