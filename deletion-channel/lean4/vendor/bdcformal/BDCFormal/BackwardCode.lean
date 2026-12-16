import BDCFormal.DeletionRecursion

namespace BDCFormal
open Finset

def outputContext : List Bool → Fin 64
  | [] => 0
  | c :: y => shift c (outputContext y)

noncomputable def backwardCost (w : Fin 64 → Bool → ℝ) : List Bool → ℝ
  | [] => 0
  | c :: y => w (outputContext y) c + backwardCost w y

noncomputable def backwardWeight (w : Fin 64 → Bool → ℝ) (y : List Bool) : ℝ :=
  Real.exp (-backwardCost w y * Real.log 2)

theorem backwardWeight_pos (w : Fin 64 → Bool → ℝ) (y : List Bool) :
    0 < backwardWeight w y := Real.exp_pos _

@[simp] theorem backwardWeight_nil (w : Fin 64 → Bool → ℝ) :
    backwardWeight w [] = 1 := by simp [backwardWeight, backwardCost]

theorem backwardWeight_cons (w : Fin 64 → Bool → ℝ) (c : Bool) (y : List Bool) :
    backwardWeight w (c :: y) =
      Real.exp (-w (outputContext y) c * Real.log 2) * backwardWeight w y := by
  unfold backwardWeight
  rw [backwardCost]
  rw [show -(w (outputContext y) c + backwardCost w y) * Real.log 2 =
    -w (outputContext y) c * Real.log 2 + -backwardCost w y * Real.log 2 by ring]
  exact Real.exp_add _ _

def outputUnsplit (n : ℕ) : Unit ⊕ (Bool × Output n) → Output (n+1)
  | .inl _ => ⟨[], by simp⟩
  | .inr (c,y) => Output.prepend c y

theorem outputUnsplit_bijective (n : ℕ) : Function.Bijective (outputUnsplit n) := by
  constructor
  · intro a b h
    cases a with
    | inl a =>
      cases b with
      | inl b => rfl
      | inr b => have hh := congrArg Subtype.val h; simp [outputUnsplit, Output.prepend] at hh
    | inr a =>
      cases b with
      | inl b => have hh := congrArg Subtype.val h; simp [outputUnsplit, Output.prepend] at hh
      | inr b =>
        have hh := List.cons.inj (congrArg Subtype.val h)
        congr 1
        exact Prod.ext hh.1 (Subtype.ext hh.2)
  · rintro ⟨y,hy⟩
    cases y with
    | nil => exact ⟨.inl (), rfl⟩
    | cons c y => exact ⟨.inr (c, ⟨y, Nat.le_of_succ_le_succ hy⟩), rfl⟩

noncomputable def outputSplitEquiv (n : ℕ) :
    Unit ⊕ (Bool × Output n) ≃ Output (n+1) :=
  Equiv.ofBijective (outputUnsplit n) (outputUnsplit_bijective n)

theorem output_sum_succ (n : ℕ) (f : Output (n+1) → ℝ) :
    ∑ y, f y = f ⟨[], by simp⟩ + ∑ y : Output n,
      (f (Output.prepend false y) + f (Output.prepend true y)) := by
  rw [← (outputSplitEquiv n).sum_comp f]
  simp [outputSplitEquiv, Equiv.ofBijective, outputUnsplit,
    Fintype.sum_sum_type, Fintype.sum_prod_type, sum_add_distrib, add_comm]

noncomputable def backwardPartition (w : Fin 64 → Bool → ℝ) (n : ℕ) : ℝ :=
  ∑ y : Output n, backwardWeight w y.val

theorem backwardPartition_pos (w : Fin 64 → Bool → ℝ) (n : ℕ) :
    0 < backwardPartition w n := by
  apply sum_pos'
  · intro y _; exact (backwardWeight_pos w y.val).le
  · exact ⟨⟨[], by simp⟩, mem_univ _, backwardWeight_pos w []⟩

/-- Global normalization costs only the logarithm of the number of possible lengths. -/
theorem backwardPartition_le (w : Fin 64 → Bool → ℝ)
    (hk : ∀ u, Real.exp (-w u false * Real.log 2) +
      Real.exp (-w u true * Real.log 2) ≤ 1) (n : ℕ) :
    backwardPartition w n ≤ n+1 := by
  induction n with
  | zero =>
    have hy (y : Output 0) : y.val = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero y.property)
    have : Subsingleton (Output 0) := ⟨fun a b => Subtype.ext ((hy a).trans (hy b).symm)⟩
    have : Unique (Output 0) := ⟨⟨⟨[], by simp⟩⟩, fun a => Subsingleton.elim _ _⟩
    simp [backwardPartition, hy]
  | succ n ih =>
    unfold backwardPartition
    rw [output_sum_succ]
    simp only [Output.prepend, backwardWeight_nil, backwardWeight_cons]
    have hsum : (∑ y : Output n,
        (Real.exp (-w (outputContext y.val) false * Real.log 2) * backwardWeight w y.val +
        Real.exp (-w (outputContext y.val) true * Real.log 2) * backwardWeight w y.val)) ≤
        backwardPartition w n := by
      apply sum_le_sum
      intro y _
      rw [← add_mul]
      simpa using mul_le_mul_of_nonneg_right (hk (outputContext y.val))
        (backwardWeight_pos w y.val).le
    push_cast
    linarith

noncomputable def backwardLaw (w : Fin 64 → Bool → ℝ) (n : ℕ) : Law (Output n) where
  mass y := backwardWeight w y.val / backwardPartition w n
  nonneg y := (div_pos (backwardWeight_pos w y.val) (backwardPartition_pos w n)).le
  total := by
    simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ (ne_of_gt (backwardPartition_pos w n))

theorem backwardLaw_pos (w : Fin 64 → Bool → ℝ) (n : ℕ) (y : Output n) :
    0 < (backwardLaw w n).mass y :=
  div_pos (backwardWeight_pos w y.val) (backwardPartition_pos w n)

theorem backward_crossEntropy (w : Fin 64 → Bool → ℝ) (n : ℕ) (P : Law (Output n)) :
    P.crossEntropy (backwardLaw w n) =
      Real.log (backwardPartition w n) + Real.log 2 *
        ∑ y, P.mass y * backwardCost w y.val := by
  have hlog (y : Output n) : Real.log ((backwardLaw w n).mass y) =
      -backwardCost w y.val * Real.log 2 - Real.log (backwardPartition w n) := by
    rw [backwardLaw, Real.log_div (ne_of_gt (backwardWeight_pos w y.val))
      (ne_of_gt (backwardPartition_pos w n)), backwardWeight, Real.log_exp]
  calc
    _ = ∑ y, -P.mass y * Real.log ((backwardLaw w n).mass y) := by
      simp only [Law.crossEntropy, neg_mul, sum_neg_distrib]
    _ = ∑ y, (P.mass y * backwardCost w y.val * Real.log 2 +
        P.mass y * Real.log (backwardPartition w n)) := by
      apply sum_congr rfl
      intro y _
      rw [hlog]
      ring
    _ = _ := by
      simp only [sum_add_distrib, ← sum_mul, P.total, one_mul]
      ring

theorem backward_divergence_bound (w : Fin 64 → Bool → ℝ)
    (hk : ∀ u, Real.exp (-w u false * Real.log 2) +
      Real.exp (-w u true * Real.log 2) ≤ 1) (n : ℕ) (P : Law (Output n)) :
    P.divergence (backwardLaw w n) ≤ Real.log (n+1) +
      Real.log 2 * (∑ y, P.mass y * backwardCost w y.val) - P.entropy := by
  rw [Law.divergence_eq, backward_crossEntropy]
  have h := Real.log_le_log (backwardPartition_pos w n) (backwardPartition_le w hk n)
  linarith

end BDCFormal
