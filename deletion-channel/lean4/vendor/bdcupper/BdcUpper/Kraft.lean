import BdcUpper.Certificate

namespace BdcUpper
open BDCFormal Finset

noncomputable def partition (f : List Bool → ℝ) (n : ℕ) := ∑ y : Output n, f y.val

theorem partition_zero (f : List Bool → ℝ) : partition f 0 = f [] := by
  have hy (y : Output 0) : y.val = [] :=
    List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero y.property)
  let : Unique (Output 0) :=
    { default := Output.empty 0, uniq := fun y => Subtype.ext (hy y) }
  simp [partition, hy]

theorem partition_succ (f : List Bool → ℝ) (n : ℕ) :
    partition f (n+1) = f [] +
    ∑ y : Output n, (f (false::y.val) + f (true::y.val)) :=
  output_sum_succ n (fun y => f y.val)

noncomputable def weight (L : List Bool → ℝ) (x : List Bool) := Real.exp (-L x)

theorem weight_add (K : BinaryCode) (a : Bool) (x : ℝ) :
    Real.exp (-(K.cost a + x)) = K.prob a * Real.exp (-x) := by
  rw [neg_add, Real.exp_add, BinaryCode.cost, neg_neg, Real.exp_log (K.pos a)]

theorem output_partition {I : Type*} (o : Observer I) (q : I → BinaryCode) (n : ℕ) :
    partition (weight (outputCost o q)) n ≤ n+1 := by
  induction n with
  | zero => simp [partition_zero, weight, outputCost]
  | succ n ih =>
    rw [partition_succ]
    have h : (∑ y : Output n, (weight (outputCost o q) (false::y.val) +
        weight (outputCost o q) (true::y.val))) ≤ partition (weight (outputCost o q)) n := by
      apply sum_le_sum; intro y _
      simp only [weight, outputCost, weight_add, ← add_mul]
      simpa using mul_le_mul_of_nonneg_right (q (o.read y.val)).kraft (Real.exp_pos _).le
    simp only [weight, outputCost, neg_zero, Real.exp_zero] at *
    push_cast; linarith

noncomputable def forward (k : Bool → BinaryCode) (b : Bool) : List Bool → ℝ
  | [] => (k b).prob false
  | a::w => (k b).prob a * forward k a w

theorem input_weight_cons (k : Bool → BinaryCode) (b : Bool) (w : List Bool) :
    weight (inputCost k) (b::w) = forward k b w := by
  induction w generalizing b with
  | nil => simp [weight, inputCost, BinaryCode.cost, forward, Real.exp_log ((k b).pos false)]
  | cons a t ih =>
    change Real.exp (-((k b).cost a + inputCost k (a::t))) = _
    rw [weight_add]; exact congrArg ((k b).prob a * ·) (ih a)

theorem forward_partition (k : Bool → BinaryCode) (n : ℕ) (b : Bool) :
    partition (forward k b) n ≤ n+1 := by
  have h₀ (a : Bool) : (k a).prob false ≤ 1 := by
    linarith [(k a).kraft, (k a).pos true]
  induction n generalizing b with
  | zero => simpa [partition_zero, forward] using h₀ b
  | succ n ih =>
    rw [partition_succ]
    simp only [forward, sum_add_distrib, ← mul_sum]
    have h₁ := mul_le_mul_of_nonneg_left (ih false) ((k b).pos false).le
    have h₂ := mul_le_mul_of_nonneg_left (ih true) ((k b).pos true).le
    have h₃ := mul_le_mul_of_nonneg_right (k b).kraft (show 0 ≤ (n:ℝ)+1 by positivity)
    unfold partition at h₁ h₂
    push_cast; nlinarith only [h₀ b,h₁,h₂,h₃]

theorem input_partition (k : Bool → BinaryCode) (n : ℕ) :
    partition (weight (inputCost k)) n ≤ 2*(n+1) := by
  cases n with
  | zero => norm_num [partition_zero, weight, inputCost]
  | succ n =>
    rw [partition_succ]
    simp only [input_weight_cons, sum_add_distrib]
    change Real.exp (-0) + (partition (forward k false) n + partition (forward k true) n) ≤ _
    simp only [neg_zero, Real.exp_zero, Nat.cast_add, Nat.cast_one]
    linarith [forward_partition k n false, forward_partition k n true]

theorem part_pos (L : List Bool → ℝ) (n : ℕ) : 0 < partition (weight L) n :=
  sum_pos' (fun _ _ => (Real.exp_pos _).le) ⟨Output.empty n, mem_univ _, Real.exp_pos _⟩

noncomputable def wordLaw (L : List Bool → ℝ) (n : ℕ) : Law (Output n) where
  mass y := weight L y.val / partition (weight L) n
  nonneg _ := (div_pos (Real.exp_pos _) (part_pos L n)).le
  total := by simp only [div_eq_mul_inv, ← sum_mul]; exact mul_inv_cancel₀ (part_pos L n).ne'

theorem wordLaw_pos (L : List Bool → ℝ) (n : ℕ) (y : Output n) :
    0 < (wordLaw L n).mass y := div_pos (Real.exp_pos _) (part_pos L n)

theorem wordLaw_log (L : List Bool → ℝ) (n : ℕ) (y : Output n) :
    Real.log ((wordLaw L n).mass y) = -L y.val - Real.log (partition (weight L) n) := by
  exact (Real.log_div (Real.exp_pos _).ne' (part_pos L n).ne').trans
    (by rw [Real.log_exp])

theorem wordLaw_div (L : List Bool → ℝ) (n : ℕ) (P : Law (Output n)) :
    P.divergence (wordLaw L n) =
    expect P (fun z => L z.val) - P.entropy + Real.log (partition (weight L) n) := by
  rw [Law.divergence_eq]
  simp only [Law.crossEntropy, wordLaw_log, mul_sub, mul_neg, sum_sub_distrib,
    sum_neg_distrib, ← sum_mul, P.total, one_mul, expect]
  ring

end BdcUpper
