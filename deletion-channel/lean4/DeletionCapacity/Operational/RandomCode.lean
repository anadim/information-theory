import DeletionCapacity.Operational.Basic
import BdcUpper.Basic
import Mathlib.Data.List.FinRange

/-! Average over a finite i.i.d. codebook, not over a channel with marked
deletions. The decoder only needs to test subsequence membership. -/

namespace DeletionCapacity.RandomCode
open BDCFormal BdcUpper Filter
open Finset hiding expect expect_const
open scoped List
noncomputable section

variable {α : Type} [Fintype α] {M n : ℕ}

private def books (M : ℕ) (P : Law α) : Law (Fin M → α) where
  mass c := ∏ i, P.mass (c i)
  nonneg c := prod_nonneg fun _ _ => P.nonneg _
  total := by
    have h := Fintype.prod_sum (fun (_ : Fin M) (x : α) => P.mass x)
    simpa [P.total] using h.symm

private theorem pair (P : Law α) (i j : Fin M) (ne : j ≠ i) (f g : α → ℝ) :
    expect (books M P) (fun c => f (c i) * g (c j)) = expect P f * expect P g := by
  let weight (k : Fin M) (x : α) :=
    (if k = i then f x else 1) * (if k = j then g x else 1)
  have a (c : Fin M → α) : (∏ k, weight k (c k)) = f (c i) * g (c j) := by
    simp only [weight, prod_mul_distrib, Fintype.prod_ite_eq']
  have b (k : Fin M) : expect P (weight k) =
      (if k = i then expect P f else 1) * (if k = j then expect P g else 1) := by
    by_cases h : k = i
    · subst k; simp [weight, ne.symm]
    by_cases e : k = j
    · subst k; simp [weight, ne]
    simp [weight, h, e, expect_const]
  calc
    _ = ∏ k, expect P (weight k) := by
      simp only [expect, Fintype.prod_sum, prod_mul_distrib, a, books]
    _ = _ := by simp only [b, prod_mul_distrib, Fintype.prod_ite_eq']

theorem expect_sum {ι : Type} [Fintype ι] (P : Law α) (f : α → ι → ℝ) :
    expect P (fun x => ∑ i, f x i) = ∑ i, expect P (fun x => f x i) := by
  simp only [expect, mul_sum]
  exact sum_comm

private theorem pick [Nonempty α] (P : Law α) (f : α → ℝ) : ∃ x, f x ≤ expect P f := by
  obtain ⟨x, _, hx⟩ := exists_min_image univ f univ_nonempty
  exact ⟨x, (expect_const P (f x)).symm.trans_le (expect_mono P (fun y => hx y (mem_univ y)))⟩

def hit (x : BitWord n) (y : List Bool) : ℝ := if y <+ List.ofFn x then 1 else 0

theorem hit_nonneg (x : BitWord n) (y : List Bool) : 0 ≤ hit x y := by
  unfold hit; split <;> norm_num

private def decode (hM : 0 < M) (c : Fin M → BitWord n) (y : Output n) : Fin M := by
  classical
  exact if h : ∃ i, y.val <+ List.ofFn (c i) then h.choose else ⟨0, hM⟩

variable (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1)

private theorem union_bound (hM : 0 < M) (c : Fin M → BitWord n) (i : Fin M) (y : Output n) :
    (if decode hM c y = i then 0 else (deletionChannel n d hd hd1 (c i)).mass y) ≤
    ∑ j, if j = i then 0 else (deletionChannel n d hd hd1 (c i)).mass y * hit (c j) y.val := by
  classical
  let W := deletionChannel n d hd hd1 (c i)
  let f (j : Fin M) := if j = i then 0 else W.mass y * hit (c j) y.val
  have hn (j : Fin M) (_ : j ∈ univ) : 0 ≤ f j := by
    unfold f; split
    · exact le_rfl
    · exact mul_nonneg (W.nonneg _) (hit_nonneg _ _)
  by_cases e : decode hM c y = i
  · rw [ite_eq_left e]; exact sum_nonneg hn
  rw [ite_eq_right e]
  by_cases h : ∃ j, y.val <+ List.ofFn (c j)
  · have hm : y.val <+ List.ofFn (c (decode hM c y)) := by
      simpa only [decode, dite_eq_left h] using h.choose_spec
    have hs := single_le_sum hn (mem_univ (decode hM c y))
    exact (show W.mass y = f (decode hM c y) by simp [f, e, hit, hm]).trans_le hs
  · have hy : (deletionChannel n d hd hd1 (c i)).mass y = 0 := by
      rw [deletion_probability]
      refine sum_eq_zero fun mask _ => ite_eq_right ?_
      rintro rfl
      apply h
      refine ⟨i, ?_⟩
      rw [List.ofFn_eq_map]
      exact List.filter_sublist.map _
    exact hy.trans_le (sum_nonneg hn)

/-- The chance that an independent input word contains the transmitted trace. -/
def risk (P : Law (BitWord n)) : ℝ :=
  expect (P.mix (deletionChannel n d hd hd1)) (fun y => expect P (fun x => hit x y.val))

private theorem sum_bound (f : Fin M → ℝ) (a : ℝ) (h : ∀ i, f i ≤ a) :
    ∑ i, f i ≤ M * a := by
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using
    (sum_le_sum (s := univ) (fun i _ => h i))

theorem exists_code (P : Law (BitWord n)) (hM : 0 < M) :
    ∃ code : BlockCode n, code.messages = M ∧ code.error d hd hd1 ≤ M * risk d hd hd1 P := by
  let W := deletionChannel n d hd hd1
  let Q := P.mix W
  let cost (c : Fin M → BitWord n) (i : Fin M) (y : Output n) :=
    if decode hM c y = i then 0 else (W (c i)).mass y
  let fail (c : Fin M → BitWord n) := ∑ i, ∑ y, cost c i y
  have row (i : Fin M) (y : Output n) :
      expect (books M P) (fun c => cost c i y) ≤ M * (Q.mass y * expect P (fun x => hit x y.val)) := by
    refine (expect_mono (books M P) (fun c => union_bound d hd hd1 hM c i y)).trans ?_
    rw [expect_sum]
    apply sum_bound
    intro j
    by_cases e : j = i
    · simp only [e, ↓reduceIte, expect_const]
      exact mul_nonneg (Q.nonneg _) (sum_nonneg fun _ _ => mul_nonneg (P.nonneg _) (hit_nonneg _ _))
    simp only [ite_eq_right e]
    exact (pair P i j e (fun x => (W x).mass y) (fun x => hit x y.val)).le
  have upper : expect (books M P) fail ≤ M * (M * risk d hd hd1 P) := by
    unfold fail
    rw [expect_sum]
    apply sum_bound
    intro i
    rw [expect_sum]
    rw [risk, expect, mul_sum]
    exact sum_le_sum fun y _ => row i y
  obtain ⟨c, hc⟩ := pick (books M P) fail
  refine ⟨⟨M, hM, c, decode hM c⟩, rfl, ?_⟩
  exact (div_le_iff₀ (Nat.cast_pos.mpr hM : (0 : ℝ) < M)).mpr
    ((hc.trans upper).trans_eq (mul_comm _ _))

private theorem ceil_bounds {s : ℝ} (hs : 1 ≤ s) (n : ℕ) :
    s^n ≤ (⌈s^n⌉₊ : ℝ) ∧ (⌈s^n⌉₊ : ℝ) ≤ 2 * s^n := by
  have hp := one_le_pow₀ hs (n := n)
  exact ⟨Nat.le_ceil _, (Nat.ceil_lt_add_one (zero_le_one.trans hp)).le.trans (by linarith)⟩

private theorem ceil_rate {s : ℝ} (hs : 1 ≤ s) (codes : (n : ℕ) → BlockCode n)
    (size : ∀ n, (codes n).messages = ⌈s^n⌉₊) :
    Tendsto (fun n => (codes n).rate) atTop (nhds (Real.log s / Real.log 2)) := by
  have h₂ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have s0 := zero_lt_one.trans_le hs
  have hi : Tendsto (fun n : ℕ => Real.log s / Real.log 2 + 1 / (n : ℝ))
      atTop (nhds (Real.log s / Real.log 2)) := by
    simpa using tendsto_one_div_atTop_nhds_zero_nat.const_add (Real.log s / Real.log 2)
  refine tendsto_const_nhds.squeeze' hi ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have h := Real.log_le_log (pow_pos s0 n) (ceil_bounds hs n).1
    rw [BlockCode.rate, size, le_div_iff₀ (Nat.cast_pos.mpr hn), div_mul_eq_mul_div,
      div_le_div_iff_of_pos_right h₂, mul_comm]
    rwa [Real.log_pow] at h
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h := Real.log_le_log ((pow_pos s0 n).trans_le (ceil_bounds hs n).1) (ceil_bounds hs n).2
    rw [Real.log_mul (by norm_num) (pow_pos s0 n).ne', Real.log_pow] at h
    rw [BlockCode.rate, size, div_le_iff₀ hn', add_mul, one_div_mul_cancel hn'.ne',
      div_le_iff₀ h₂, add_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ h₂.ne']
    linarith

/-- Exponential collision bound to operational capacity, including the supremum
step. No coding theorem or capacity formula is assumed. -/
theorem capacity_of_risk (P : (n : ℕ) → Law (BitWord n)) {K μ : ℝ}
    (hK : 0 ≤ K) (hμ : 0 < μ) (bound : ∀ n, risk d hd hd1 (P n) ≤ K * μ^n) :
    -Real.log μ / Real.log 2 ≤ operationalCapacity d hd hd1 := by
  by_contra! lt
  obtain ⟨R, hR, hR'⟩ := exists_between lt
  have h₂ := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have h0 := (capacity_bounds d hd hd1).1.trans_lt hR
  let s := Real.exp (R * Real.log 2)
  have hs : 1 ≤ s := Real.one_le_exp_iff.mpr (mul_pos h0 h₂).le
  have st : s * μ < 1 := by
    rw [show s * μ = Real.exp (R * Real.log 2 + Real.log μ) by
      rw [Real.exp_add, Real.exp_log hμ]]
    exact Real.exp_lt_one_iff.mpr (by linarith [(lt_div_iff₀ h₂).mp hR'])
  choose codes size err using fun n =>
    exists_code d hd hd1 (P n) (Nat.ceil_pos.mpr (pow_pos (zero_lt_one.trans_le hs) n))
  suffices h : Achievable d hd hd1 R from hR.not_ge (achievable_le_capacity h)
  refine ⟨h0.le, codes, ?_, ?_⟩
  · have hlim : Tendsto (fun n : ℕ => (2 * K) * (s * μ)^n) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (mul_nonneg (zero_le_one.trans hs) hμ.le) st).const_mul (2 * K)
    refine tendsto_const_nhds.squeeze hlim (fun n => (codes n).error_nonneg d hd hd1) ?_
    intro n
    refine (err n).trans ((mul_le_mul_of_nonneg_left (bound n) (Nat.cast_nonneg _)).trans ?_)
    simp only [mul_pow]
    exact (mul_le_mul_of_nonneg_right (ceil_bounds hs n).2 (by positivity : 0 ≤ K * μ^n)).trans_eq
      (by ring)
  · simpa only [s, Real.log_exp, mul_div_cancel_right₀ _ h₂.ne'] using ceil_rate hs codes size

end
end DeletionCapacity.RandomCode
