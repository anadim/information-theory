module

public import K2.BoolAndTransfer.Entropy

@[expose] public section

open scoped BigOperators Classical
open Finset

private lemma sum_ite_eq_any {α : Type*} [Fintype α] (a : α) (f : α → ℝ)
    [DecidablePred (fun x => x = a)] :
    (∑ x : α, if x = a then f x else 0) = f a := by
  rw [Finset.sum_eq_single a (fun x _ hx => if_neg hx) (fun h => absurd (Finset.mem_univ a) h), if_pos rfl]

set_option linter.unusedSectionVars false

noncomputable section

namespace K2.BoolAndTransfer

/-!
## Section 4: Finite Rational DMBCs, Hash-Mask Channel, and Whole-Word Converse

We define ordinary finite rational two-receiver DMBCs `DMBC X Y Z`, deterministic codes with
average joint error, `InCapacityRegion`, and `SumCapacity`. We construct `hashMaskDMBC H b₁ b₂`
for any Boolean free game `H` with at least one winning quadruple, prove the single-cell
lookup-table hash-mask equivocation lemma (§6.1), and derive the whole-word converse
`SumCapacity (hashMaskDMBC H b₁ b₂) ≤ (b₁ + b₂) + log₂ (H.qA * H.qB) + log₂ (boolRoot H) + κ₁ + κ₂`.
-/

section DMBCAndConverse

/-- A finite rational two-receiver discrete memoryless broadcast channel (DMBC) with marginal
transition laws `W_Y` and `W_Z`. -/
structure DMBC (X Y Z : Type*) [Fintype X] [Fintype Y] [Fintype Z] where
  W_Y : X → Y → ℚ
  W_Z : X → Z → ℚ
  W_Y_nonneg : ∀ x y, 0 ≤ W_Y x y
  W_Z_nonneg : ∀ x z, 0 ≤ W_Z x z
  W_Y_sum_one : ∀ x, ∑ y : Y, W_Y x y = 1
  W_Z_sum_one : ∀ x, ∑ z : Z, W_Z x z = 1

namespace DMBC

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

def probY (W : DMBC X Y Z) (x : X) (y : Y) : ℝ := (W.W_Y x y : ℝ)
def probZ (W : DMBC X Y Z) (x : X) (z : Z) : ℝ := (W.W_Z x z : ℝ)

theorem probY_nonneg (W : DMBC X Y Z) (x : X) (y : Y) : 0 ≤ W.probY x y := by
  unfold probY
  exact_mod_cast W.W_Y_nonneg x y

theorem probZ_nonneg (W : DMBC X Y Z) (x : X) (z : Z) : 0 ≤ W.probZ x z := by
  unfold probZ
  exact_mod_cast W.W_Z_nonneg x z

theorem probY_sum_one (W : DMBC X Y Z) (x : X) : ∑ y : Y, W.probY x y = 1 := by
  unfold probY
  exact_mod_cast W.W_Y_sum_one x

theorem probZ_sum_one (W : DMBC X Y Z) (x : X) : ∑ z : Z, W.probZ x z = 1 := by
  unfold probZ
  exact_mod_cast W.W_Z_sum_one x

def probYWord (W : DMBC X Y Z) {n : ℕ} (x : Fin n → X) (y : Fin n → Y) : ℝ :=
  ∏ i : Fin n, W.probY (x i) (y i)

def probZWord (W : DMBC X Y Z) {n : ℕ} (x : Fin n → X) (z : Fin n → Z) : ℝ :=
  ∏ i : Fin n, W.probZ (x i) (z i)

theorem probYWord_nonneg (W : DMBC X Y Z) {n : ℕ} (x : Fin n → X) (y : Fin n → Y) :
    0 ≤ W.probYWord x y :=
  Finset.prod_nonneg (fun i _ => W.probY_nonneg _ _)

theorem probZWord_nonneg (W : DMBC X Y Z) {n : ℕ} (x : Fin n → X) (z : Fin n → Z) :
    0 ≤ W.probZWord x z :=
  Finset.prod_nonneg (fun i _ => W.probZ_nonneg _ _)

theorem probYWord_sum_one (W : DMBC X Y Z) {n : ℕ} (x : Fin n → X) :
    ∑ y : Fin n → Y, W.probYWord x y = 1 := by
  unfold probYWord
  rw [← Fintype.prod_sum (fun i y => W.probY (x i) y)]
  exact Finset.prod_eq_one (fun i _ => W.probY_sum_one (x i))

theorem probZWord_sum_one (W : DMBC X Y Z) {n : ℕ} (x : Fin n → X) :
    ∑ z : Fin n → Z, W.probZWord x z = 1 := by
  unfold probZWord
  rw [← Fintype.prod_sum (fun i z => W.probZ (x i) z)]
  exact Finset.prod_eq_one (fun i _ => W.probZ_sum_one (x i))

end DMBC

/-- Deterministic blocklength-`n` private-message code for a two-receiver DMBC. -/
structure Code {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (W : DMBC X Y Z) (n A B : ℕ) where
  enc : Fin A → Fin B → (Fin n → X)
  decY : (Fin n → Y) → Fin A
  decZ : (Fin n → Z) → Fin B

namespace Code

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
variable {W : DMBC X Y Z} {n A B : ℕ}

/-- Average joint decoding success probability (using conditionally independent product joint law). -/
noncomputable def avgJointSuccess (C : Code W n A B) : ℝ :=
  (1 / ((A : ℝ) * (B : ℝ))) *
    ∑ m : Fin A × Fin B,
      ∑ y : Fin n → Y, ∑ z : Fin n → Z,
        if C.decY y = m.1 ∧ C.decZ z = m.2
        then W.probYWord (C.enc m.1 m.2) y * W.probZWord (C.enc m.1 m.2) z else 0

noncomputable def avgJointError (C : Code W n A B) : ℝ := 1 - C.avgJointSuccess

noncomputable def avgErrorY (C : Code W n A B) : ℝ :=
  (1 / ((A : ℝ) * (B : ℝ))) *
    ∑ m : Fin A × Fin B, ∑ y : Fin n → Y,
      if C.decY y ≠ m.1 then W.probYWord (C.enc m.1 m.2) y else 0

noncomputable def avgErrorZ (C : Code W n A B) : ℝ :=
  (1 / ((A : ℝ) * (B : ℝ))) *
    ∑ m : Fin A × Fin B, ∑ z : Fin n → Z,
      if C.decZ z ≠ m.2 then W.probZWord (C.enc m.1 m.2) z else 0

theorem avgJointSuccess_eq_mul (C : Code W n A B) :
    C.avgJointSuccess =
      (1 / ((A : ℝ) * (B : ℝ))) *
        ∑ m : Fin A × Fin B,
          (∑ y : Fin n → Y, if C.decY y = m.1 then W.probYWord (C.enc m.1 m.2) y else 0) *
          (∑ z : Fin n → Z, if C.decZ z = m.2 then W.probZWord (C.enc m.1 m.2) z else 0) := by
  unfold avgJointSuccess
  congr 1
  apply Finset.sum_congr rfl; intro m _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro y _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro z _
  by_cases h1 : C.decY y = m.1 <;> by_cases h2 : C.decZ z = m.2 <;> simp [h1, h2]

theorem avgErrorY_le_avgJointError (C : Code W n A B) (hA : 0 < A) (hB : 0 < B) :
    C.avgErrorY ≤ C.avgJointError := by
  have hAB : (0 : ℝ) < (A : ℝ) * (B : ℝ) := mul_pos (Nat.cast_pos.2 hA) (Nat.cast_pos.2 hB)
  unfold avgJointError avgErrorY
  rw [avgJointSuccess_eq_mul]
  have h1 : (1 : ℝ) = (1 / ((A : ℝ) * (B : ℝ))) * ∑ _m : Fin A × Fin B, (1 : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_mul]
    field_simp [hAB.ne']
  conv_rhs => arg 1; rw [h1]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply Finset.sum_le_sum; intro m _
  have hYsum :
      (∑ y : Fin n → Y, if C.decY y ≠ m.1 then W.probYWord (C.enc m.1 m.2) y else 0) +
      (∑ y : Fin n → Y, if C.decY y = m.1 then W.probYWord (C.enc m.1 m.2) y else 0) = 1 := by
    rw [← Finset.sum_add_distrib]
    have hsplit : ∀ y : Fin n → Y,
        (if C.decY y ≠ m.1 then W.probYWord (C.enc m.1 m.2) y else 0) +
        (if C.decY y = m.1 then W.probYWord (C.enc m.1 m.2) y else 0) =
          W.probYWord (C.enc m.1 m.2) y := by
      intro y; by_cases h : C.decY y = m.1 <;> simp [h]
    simp_rw [hsplit]
    exact W.probYWord_sum_one _
  have hZle1 :
      (∑ z : Fin n → Z, if C.decZ z = m.2 then W.probZWord (C.enc m.1 m.2) z else 0) ≤ 1 := by
    calc _ ≤ ∑ z : Fin n → Z, W.probZWord (C.enc m.1 m.2) z := by
            apply Finset.sum_le_sum; intro z _
            split_ifs
            · exact le_rfl
            · exact W.probZWord_nonneg _ _
      _ = 1 := W.probZWord_sum_one _
  have hYnn : 0 ≤ ∑ y : Fin n → Y, if C.decY y = m.1 then W.probYWord (C.enc m.1 m.2) y else 0 :=
    Finset.sum_nonneg (fun y _ => by split_ifs <;> [exact W.probYWord_nonneg _ _; exact le_rfl])
  nlinarith

theorem avgErrorZ_le_avgJointError (C : Code W n A B) (hA : 0 < A) (hB : 0 < B) :
    C.avgErrorZ ≤ C.avgJointError := by
  have hAB : (0 : ℝ) < (A : ℝ) * (B : ℝ) := mul_pos (Nat.cast_pos.2 hA) (Nat.cast_pos.2 hB)
  unfold avgJointError avgErrorZ
  rw [avgJointSuccess_eq_mul]
  have h1 : (1 : ℝ) = (1 / ((A : ℝ) * (B : ℝ))) * ∑ _m : Fin A × Fin B, (1 : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_mul]
    field_simp [hAB.ne']
  conv_rhs => arg 1; rw [h1]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply Finset.sum_le_sum; intro m _
  have hZsum :
      (∑ z : Fin n → Z, if C.decZ z ≠ m.2 then W.probZWord (C.enc m.1 m.2) z else 0) +
      (∑ z : Fin n → Z, if C.decZ z = m.2 then W.probZWord (C.enc m.1 m.2) z else 0) = 1 := by
    rw [← Finset.sum_add_distrib]
    have hsplit : ∀ z : Fin n → Z,
        (if C.decZ z ≠ m.2 then W.probZWord (C.enc m.1 m.2) z else 0) +
        (if C.decZ z = m.2 then W.probZWord (C.enc m.1 m.2) z else 0) =
          W.probZWord (C.enc m.1 m.2) z := by
      intro z; by_cases h : C.decZ z = m.2 <;> simp [h]
    simp_rw [hsplit]
    exact W.probZWord_sum_one _
  have hYle1 :
      (∑ y : Fin n → Y, if C.decY y = m.1 then W.probYWord (C.enc m.1 m.2) y else 0) ≤ 1 := by
    calc _ ≤ ∑ y : Fin n → Y, W.probYWord (C.enc m.1 m.2) y := by
            apply Finset.sum_le_sum; intro y _
            split_ifs
            · exact le_rfl
            · exact W.probYWord_nonneg _ _
      _ = 1 := W.probYWord_sum_one _
  have hZnn : 0 ≤ ∑ z : Fin n → Z, if C.decZ z = m.2 then W.probZWord (C.enc m.1 m.2) z else 0 :=
    Finset.sum_nonneg (fun z _ => by split_ifs <;> [exact W.probZWord_nonneg _ _; exact le_rfl])
  nlinarith

/-- A zero-error code on both arms has zero average joint error. -/
theorem avgJointError_eq_zero_of_zero_error (C : Code W n A B) (hA : 0 < A) (hB : 0 < B)
    (hY : ∀ m : Fin A × Fin B, ∀ y : Fin n → Y, 0 < W.probYWord (C.enc m.1 m.2) y → C.decY y = m.1)
    (hZ : ∀ m : Fin A × Fin B, ∀ z : Fin n → Z, 0 < W.probZWord (C.enc m.1 m.2) z → C.decZ z = m.2) :
    C.avgJointError = 0 := by
  have hAB : (0 : ℝ) < (A : ℝ) * (B : ℝ) := mul_pos (Nat.cast_pos.2 hA) (Nat.cast_pos.2 hB)
  unfold avgJointError
  rw [avgJointSuccess_eq_mul]
  have hterm : ∀ m : Fin A × Fin B,
      (∑ y : Fin n → Y, if C.decY y = m.1 then W.probYWord (C.enc m.1 m.2) y else 0) *
      (∑ z : Fin n → Z, if C.decZ z = m.2 then W.probZWord (C.enc m.1 m.2) z else 0) = 1 := by
    intro m
    have hsY : (∑ y : Fin n → Y, if C.decY y = m.1 then W.probYWord (C.enc m.1 m.2) y else 0) = 1 := by
      rw [← W.probYWord_sum_one (C.enc m.1 m.2)]
      apply Finset.sum_congr rfl; intro y _
      by_cases hp : W.probYWord (C.enc m.1 m.2) y = 0
      · simp [hp]
      · have hpos : 0 < W.probYWord (C.enc m.1 m.2) y :=
          lt_of_le_of_ne (W.probYWord_nonneg _ _) (Ne.symm hp)
        rw [if_pos (hY m y hpos)]
    have hsZ : (∑ z : Fin n → Z, if C.decZ z = m.2 then W.probZWord (C.enc m.1 m.2) z else 0) = 1 := by
      rw [← W.probZWord_sum_one (C.enc m.1 m.2)]
      apply Finset.sum_congr rfl; intro z _
      by_cases hp : W.probZWord (C.enc m.1 m.2) z = 0
      · simp [hp]
      · have hpos : 0 < W.probZWord (C.enc m.1 m.2) z :=
          lt_of_le_of_ne (W.probZWord_nonneg _ _) (Ne.symm hp)
        rw [if_pos (hZ m z hpos)]
    rw [hsY, hsZ, mul_one]
  simp_rw [hterm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_mul]
  field_simp [hAB.ne']
  ring

/-- Pad a length-`m` code to length `n ≥ m` with a fixed filler input `x₀`, preserving joint error. -/
def pad (C : Code W m A B) {n : ℕ} (hmn : m ≤ n) (x₀ : X) : Code W n A B where
  enc a b i := if h : i.1 < m then C.enc a b ⟨i.1, h⟩ else x₀
  decY y := C.decY (fun i => y ⟨i.1, lt_of_lt_of_le i.2 hmn⟩)
  decZ z := C.decZ (fun i => z ⟨i.1, lt_of_lt_of_le i.2 hmn⟩)

theorem pad_avgJointError (C : Code W m A B) {n : ℕ} (hmn : m ≤ n) (x₀ : X) :
    (C.pad hmn x₀).avgJointError = C.avgJointError := by
  unfold avgJointError
  rw [avgJointSuccess_eq_mul, avgJointSuccess_eq_mul]
  congr 1; congr 1
  apply Finset.sum_congr rfl; intro ab _
  -- Factor `Fin n → Y` into `(Fin m → Y) × ({i : Fin n // ¬ i.1 < m} → Y)`.
  have hY :
      (∑ y : Fin n → Y, if (C.pad hmn x₀).decY y = ab.1
        then W.probYWord ((C.pad hmn x₀).enc ab.1 ab.2) y else 0) =
      ∑ y : Fin m → Y, if C.decY y = ab.1 then W.probYWord (C.enc ab.1 ab.2) y else 0 := by
    let rest := {i : Fin n // ¬ i.1 < m}
    let e : (Fin m → Y) × (rest → Y) ≃ (Fin n → Y) :=
      { toFun := fun p i => if h : i.1 < m then p.1 ⟨i.1, h⟩ else p.2 ⟨i, h⟩
        invFun := fun y => (fun i => y ⟨i.1, lt_of_lt_of_le i.2 hmn⟩, fun j => y j.1)
        left_inv := fun ⟨y1, y2⟩ => by
          ext i
          · simp [i.2]
          · simp [i.2]
        right_inv := fun y => by
          funext i
          by_cases h : i.1 < m <;> simp [h] }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro y1 _
    have hdec : ∀ y2 : rest → Y, (C.pad hmn x₀).decY (e (y1, y2)) = C.decY y1 := by
      intro y2; simp [pad, e]
    have hprob : ∀ y2 : rest → Y,
        W.probYWord ((C.pad hmn x₀).enc ab.1 ab.2) (e (y1, y2)) =
          W.probYWord (C.enc ab.1 ab.2) y1 * ∏ j : rest, W.probY x₀ (y2 j) := by
      intro y2
      unfold DMBC.probYWord
      let s1 : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.1 < m)
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i.1 < m)]
      congr 1
      · symm
        refine Finset.prod_bij (fun (i : Fin m) _ => ⟨i.1, lt_of_lt_of_le i.2 hmn⟩) ?_ ?_ ?_ ?_
        · intro i _; simp [i.2]
        · intro i1 _ i2 _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨⟨j.1, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro i _; simp [pad, e, i.2]
      · rw [Finset.prod_subtype (Finset.univ.filter (fun i : Fin n => ¬ i.1 < m))
          (p := fun i : Fin n => ¬ i.1 < m) (fun i => by simp)]
        apply Finset.prod_congr rfl; intro ⟨i, hi⟩ _
        simp [pad, e, hi]
    simp_rw [hdec, hprob]
    by_cases h1 : C.decY y1 = ab.1
    · simp only [if_pos h1, ← Finset.mul_sum, ← Fintype.prod_sum (fun (_ : rest) y => W.probY x₀ y)]
      simp [W.probY_sum_one]
    · simp [h1]
  have hZ :
      (∑ z : Fin n → Z, if (C.pad hmn x₀).decZ z = ab.2
        then W.probZWord ((C.pad hmn x₀).enc ab.1 ab.2) z else 0) =
      ∑ z : Fin m → Z, if C.decZ z = ab.2 then W.probZWord (C.enc ab.1 ab.2) z else 0 := by
    let rest := {i : Fin n // ¬ i.1 < m}
    let e : (Fin m → Z) × (rest → Z) ≃ (Fin n → Z) :=
      { toFun := fun p i => if h : i.1 < m then p.1 ⟨i.1, h⟩ else p.2 ⟨i, h⟩
        invFun := fun z => (fun i => z ⟨i.1, lt_of_lt_of_le i.2 hmn⟩, fun j => z j.1)
        left_inv := fun ⟨z1, z2⟩ => by
          ext i
          · simp [i.2]
          · simp [i.2]
        right_inv := fun z => by
          funext i
          by_cases h : i.1 < m <;> simp [h] }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro z1 _
    have hdec : ∀ z2 : rest → Z, (C.pad hmn x₀).decZ (e (z1, z2)) = C.decZ z1 := by
      intro z2; simp [pad, e]
    have hprob : ∀ z2 : rest → Z,
        W.probZWord ((C.pad hmn x₀).enc ab.1 ab.2) (e (z1, z2)) =
          W.probZWord (C.enc ab.1 ab.2) z1 * ∏ j : rest, W.probZ x₀ (z2 j) := by
      intro z2
      unfold DMBC.probZWord
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i.1 < m)]
      congr 1
      · symm
        refine Finset.prod_bij (fun (i : Fin m) _ => ⟨i.1, lt_of_lt_of_le i.2 hmn⟩) ?_ ?_ ?_ ?_
        · intro i _; simp [i.2]
        · intro i1 _ i2 _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨⟨j.1, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro i _; simp [pad, e, i.2]
      · rw [Finset.prod_subtype (Finset.univ.filter (fun i : Fin n => ¬ i.1 < m))
          (p := fun i : Fin n => ¬ i.1 < m) (fun i => by simp)]
        apply Finset.prod_congr rfl; intro ⟨i, hi⟩ _
        simp [pad, e, hi]
    simp_rw [hdec, hprob]
    by_cases h2 : C.decZ z1 = ab.2
    · simp only [if_pos h2, ← Finset.mul_sum, ← Fintype.prod_sum (fun (_ : rest) z => W.probZ x₀ z)]
      simp [W.probZ_sum_one]
    · simp [h2]
  rw [hY, hZ]

end Code

/-- Operational capacity region of a two-receiver DMBC (private messages, average joint error). -/
def InCapacityRegion {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (W : DMBC X Y Z) (R : ℝ × ℝ) : Prop :=
  0 ≤ R.1 ∧ 0 ≤ R.2 ∧
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → 0 < n →
    ∃ (A B : ℕ) (C : Code W n A B),
      0 < A ∧ 0 < B ∧
      R.1 - ε ≤ Real.logb 2 (A : ℝ) / (n : ℝ) ∧
      R.2 - ε ≤ Real.logb 2 (B : ℝ) / (n : ℝ) ∧
      C.avgJointError ≤ ε

/-- Sum capacity `C_Σ(W) = sup { R₁ + R₂ | (R₁, R₂) ∈ C(W) }`. -/
noncomputable def SumCapacity {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (W : DMBC X Y Z) : ℝ :=
  sSup { s : ℝ | ∃ R : ℝ × ℝ, InCapacityRegion W R ∧ s = R.1 + R.2 }

theorem inCapacityRegion_zero {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty X] (W : DMBC X Y Z) : InCapacityRegion W (0, 0) := by
  refine ⟨le_rfl, le_rfl, fun ε hε => ⟨1, fun n _ _ => ?_⟩⟩
  let x0 : X := Classical.arbitrary X
  let C : Code W n 1 1 :=
    { enc := fun _ _ _ => x0
      decY := fun _ => ⟨0, by omega⟩
      decZ := fun _ => ⟨0, by omega⟩ }
  refine ⟨1, 1, C, by omega, by omega, ?_, ?_, ?_⟩
  · simp; linarith
  · simp; linarith
  · have h0 : C.avgJointError = 0 :=
      C.avgJointError_eq_zero_of_zero_error (by omega) (by omega)
        (fun m _ _ => Subsingleton.elim _ _) (fun m _ _ => Subsingleton.elim _ _)
    linarith

/-- Step-padding helper: if superletter codes exist at all multiples `L * j₀` (`L ≥ L₀`),
padding by `< j₀` coordinates achieves the same rate pair at ALL sufficiently large `n`. -/
theorem inCapacityRegion_of_step {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty X] (W : DMBC X Y Z) (R : ℝ × ℝ) (hR1 : 0 ≤ R.1) (hR2 : 0 ≤ R.2)
    (j₀ : ℕ) (hj₀ : 0 < j₀)
    (hstep : ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → 0 < L →
      ∃ (A B : ℕ) (C : Code W (L * j₀) A B),
        0 < A ∧ 0 < B ∧
        R.1 - ε ≤ Real.logb 2 (A : ℝ) / ((L * j₀ : ℕ) : ℝ) ∧
        R.2 - ε ≤ Real.logb 2 (B : ℝ) / ((L * j₀ : ℕ) : ℝ) ∧
        C.avgJointError ≤ ε) :
    InCapacityRegion W R := by
  refine ⟨hR1, hR2, fun ε hε => ?_⟩
  let M : ℝ := max R.1 R.2 + 1
  have hM : 0 < M := by positivity
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := by positivity
  obtain ⟨L₀, hL₀⟩ := hstep δ hδ
  let L₁ : ℕ := max (max L₀ 1) (Nat.ceil (2 * M / ε) + 1)
  refine ⟨L₁ * j₀, fun n hn _ => ?_⟩
  let L : ℕ := n / j₀
  have hL_ge : L₁ ≤ L := (Nat.le_div_iff_mul_le hj₀).2 hn
  have hL₀_le : L₀ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL_ge
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity)
    (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL_ge)
  have hL_big : (2 * M / ε : ℝ) ≤ (L : ℝ) := by
    have h1 : Nat.ceil (2 * M / ε) + 1 ≤ L := le_trans (le_max_right _ _) hL_ge
    have h2 : (2 * M / ε : ℝ) ≤ (Nat.ceil (2 * M / ε) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (2 * M / ε) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (Nat.le_succ _).trans h1
    linarith
  obtain ⟨A, B, C, hA, hB, hAR, hBR, herr⟩ := hL₀ L hL₀_le hL_pos
  have hmn : L * j₀ ≤ n := Nat.div_mul_le_self n j₀
  have hn_lt : n < (L + 1) * j₀ := by
    have h := Nat.lt_div_mul_add hj₀ (a := n)
    rw [add_mul, one_mul]
    exact h
  let x0 : X := Classical.arbitrary X
  refine ⟨A, B, C.pad hmn x0, hA, hB, ?_, ?_, ?_⟩
  · have hm_pos : (0 : ℝ) < ((L * j₀ : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.mul_pos hL_pos hj₀)
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hm_pos (by exact_mod_cast hmn)
    have hlogA_nn : 0 ≤ Real.logb 2 (A : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hA)
    have hratio : ((L * j₀ : ℕ) : ℝ) / (n : ℝ) ≥ 1 - 1 / (L : ℝ) := by
      have hn_le : (n : ℝ) ≤ ((L + 1 : ℕ) : ℝ) * (j₀ : ℝ) := by
        exact_mod_cast (Nat.le_of_lt hn_lt)
      have hL_r : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 hL_pos
      have hj_r : (0 : ℝ) < (j₀ : ℝ) := Nat.cast_pos.2 hj₀
      rw [ge_iff_le, le_div_iff₀ hn_pos]
      have hcalc : (1 - 1 / (L : ℝ)) * (n : ℝ) ≤ (1 - 1 / (L : ℝ)) * (((L : ℝ) + 1) * (j₀ : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ ?_
        · exact_mod_cast (by push_cast at hn_le ⊢; linarith)
        · have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
          have : 1 / (L : ℝ) ≤ 1 := by rw [div_le_one hL_r]; exact this
          linarith
      have hid : (1 - 1 / (L : ℝ)) * (((L : ℝ) + 1) * (j₀ : ℝ)) =
          ((L : ℝ) - 1 / (L : ℝ)) * (j₀ : ℝ) := by
        field_simp [hL_r.ne']; ring
      have hstep1 : ((L : ℝ) - 1 / (L : ℝ)) * (j₀ : ℝ) ≤ (L : ℝ) * (j₀ : ℝ) := by
        nlinarith [div_pos zero_lt_one hL_r]
      push_cast
      linarith
    have hM_bound : (R.1 - δ) * (1 / (L : ℝ)) ≤ ε / 2 := by
      have hL_r : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 hL_pos
      have h1 : (R.1 - δ) ≤ M := by
        have : R.1 ≤ max R.1 R.2 := le_max_left _ _
        dsimp only [M, δ]; linarith
      have h2 : M / (L : ℝ) ≤ ε / 2 := by
        rw [div_le_iff₀ hL_r]
        have h3 := (div_le_iff₀ hε).1 hL_big
        linarith
      calc (R.1 - δ) * (1 / (L : ℝ)) = (R.1 - δ) / (L : ℝ) := by ring
        _ ≤ M / (L : ℝ) := div_le_div_of_nonneg_right h1 hL_r.le
        _ ≤ ε / 2 := h2
    by_cases hRd : 0 ≤ R.1 - δ
    · calc R.1 - ε = (R.1 - δ) - ε / 2 := by dsimp [δ]; ring
        _ ≤ (R.1 - δ) - (R.1 - δ) * (1 / (L : ℝ)) := by linarith
        _ = (R.1 - δ) * (1 - 1 / (L : ℝ)) := by ring
        _ ≤ (Real.logb 2 (A : ℝ) / ((L * j₀ : ℕ) : ℝ)) * (((L * j₀ : ℕ) : ℝ) / (n : ℝ)) := by
              refine mul_le_mul hAR hratio ?_ (div_nonneg hlogA_nn hm_pos.le)
              have hL_r : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 hL_pos
              have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
              have : 1 / (L : ℝ) ≤ 1 := by rw [div_le_one hL_r]; exact this
              linarith
        _ = Real.logb 2 (A : ℝ) / (n : ℝ) := by field_simp [hm_pos.ne', hn_pos.ne']
    · push_neg at hRd
      have : R.1 - ε ≤ 0 := by dsimp [δ] at hRd; linarith
      exact le_trans this (div_nonneg hlogA_nn hn_pos.le)
  · have hm_pos : (0 : ℝ) < ((L * j₀ : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.mul_pos hL_pos hj₀)
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hm_pos (by exact_mod_cast hmn)
    have hlogB_nn : 0 ≤ Real.logb 2 (B : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hB)
    have hratio : ((L * j₀ : ℕ) : ℝ) / (n : ℝ) ≥ 1 - 1 / (L : ℝ) := by
      have hn_le : (n : ℝ) ≤ ((L + 1 : ℕ) : ℝ) * (j₀ : ℝ) := by
        exact_mod_cast (Nat.le_of_lt hn_lt)
      have hL_r : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 hL_pos
      have hj_r : (0 : ℝ) < (j₀ : ℝ) := Nat.cast_pos.2 hj₀
      rw [ge_iff_le, le_div_iff₀ hn_pos]
      have hcalc : (1 - 1 / (L : ℝ)) * (n : ℝ) ≤ (1 - 1 / (L : ℝ)) * (((L : ℝ) + 1) * (j₀ : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ ?_
        · exact_mod_cast (by push_cast at hn_le ⊢; linarith)
        · have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
          have : 1 / (L : ℝ) ≤ 1 := by rw [div_le_one hL_r]; exact this
          linarith
      have hid : (1 - 1 / (L : ℝ)) * (((L : ℝ) + 1) * (j₀ : ℝ)) =
          ((L : ℝ) - 1 / (L : ℝ)) * (j₀ : ℝ) := by
        field_simp [hL_r.ne']; ring
      have hstep1 : ((L : ℝ) - 1 / (L : ℝ)) * (j₀ : ℝ) ≤ (L : ℝ) * (j₀ : ℝ) := by
        nlinarith [div_pos zero_lt_one hL_r]
      push_cast
      linarith
    have hM_bound : (R.2 - δ) * (1 / (L : ℝ)) ≤ ε / 2 := by
      have hL_r : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 hL_pos
      have h1 : (R.2 - δ) ≤ M := by
        have : R.2 ≤ max R.1 R.2 := le_max_right _ _
        dsimp only [M, δ]; linarith
      have h2 : M / (L : ℝ) ≤ ε / 2 := by
        rw [div_le_iff₀ hL_r]
        have h3 := (div_le_iff₀ hε).1 hL_big
        linarith
      calc (R.2 - δ) * (1 / (L : ℝ)) = (R.2 - δ) / (L : ℝ) := by ring
        _ ≤ M / (L : ℝ) := div_le_div_of_nonneg_right h1 hL_r.le
        _ ≤ ε / 2 := h2
    by_cases hRd : 0 ≤ R.2 - δ
    · calc R.2 - ε = (R.2 - δ) - ε / 2 := by dsimp [δ]; ring
        _ ≤ (R.2 - δ) - (R.2 - δ) * (1 / (L : ℝ)) := by linarith
        _ = (R.2 - δ) * (1 - 1 / (L : ℝ)) := by ring
        _ ≤ (Real.logb 2 (B : ℝ) / ((L * j₀ : ℕ) : ℝ)) * (((L * j₀ : ℕ) : ℝ) / (n : ℝ)) := by
              refine mul_le_mul hBR hratio ?_ (div_nonneg hlogB_nn hm_pos.le)
              have hL_r : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 hL_pos
              have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
              have : 1 / (L : ℝ) ≤ 1 := by rw [div_le_one hL_r]; exact this
              linarith
        _ = Real.logb 2 (B : ℝ) / (n : ℝ) := by field_simp [hm_pos.ne', hn_pos.ne']
    · push_neg at hRd
      have : R.2 - ε ≤ 0 := by dsimp [δ] at hRd; linarith
      exact le_trans this (div_nonneg hlogB_nn hn_pos.le)
  · rw [C.pad_avgJointError]; dsimp [δ] at herr; linarith

/-- Helper: proving `SumCapacity W ≤ U` from an upper bound on every achievable rate pair. -/
theorem sumCapacity_le_of_forall {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty X] (W : DMBC X Y Z) (U : ℝ)
    (hU : ∀ R : ℝ × ℝ, InCapacityRegion W R → R.1 + R.2 ≤ U) :
    SumCapacity W ≤ U := by
  unfold SumCapacity
  apply csSup_le
  · exact ⟨0, (0, 0), inCapacityRegion_zero W, by norm_num⟩
  · rintro s ⟨R, hR, rfl⟩
    exact hU R hR

/-- Helper: proving `L ≤ SumCapacity W` from a single achievable rate pair (assuming `SumCapacity`
is bounded above). -/
theorem le_sumCapacity_of_achievable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (W : DMBC X Y Z) (R : ℝ × ℝ) (hR : InCapacityRegion W R)
    (hbdd : BddAbove { s : ℝ | ∃ R' : ℝ × ℝ, InCapacityRegion W R' ∧ s = R'.1 + R'.2 }) :
    R.1 + R.2 ≤ SumCapacity W :=
  le_csSup hbdd ⟨R, hR, rfl⟩

/-- Any DMBC has sum capacity bounded above by `log₂ |Y| + log₂ |Z|` (needed for `BddAbove`). -/
theorem inCapacityRegion_sum_le_log_outputs {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq Y] [DecidableEq Z]
    (W : DMBC X Y Z) (R : ℝ × ℝ) (hR : InCapacityRegion W R) :
    R.1 + R.2 ≤ Real.logb 2 (Fintype.card Y : ℝ) + Real.logb 2 (Fintype.card Z : ℝ) := by
  let U : ℝ := Real.logb 2 (Fintype.card Y : ℝ) + Real.logb 2 (Fintype.card Z : ℝ)
  by_contra hgt
  push_neg at hgt
  let δ : ℝ := R.1 + R.2 - U
  have hδ : 0 < δ := sub_pos.2 hgt
  let M : ℝ := R.1 + R.2 + 4
  have hM : 0 < M := by linarith [hR.1, hR.2.1]
  let ε : ℝ := min (1 / 2) (δ / (2 * M))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  have hεM : ε * M ≤ δ / 2 := by
    have hle : ε ≤ δ / (2 * M) := min_le_right _ _
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * M)).1 hle
    linarith
  obtain ⟨N₀, hN₀⟩ := hR.2.2 ε hε_pos
  let n : ℕ := max (max N₀ 1) (Nat.ceil (2 / ε) + 1)
  have hn_N₀ : N₀ ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hn_pos : 0 < n := lt_of_lt_of_le (by omega) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn_pos
  have h2n_le : 2 / (n : ℝ) ≤ ε := by
    have h1 : (2 / ε : ℝ) ≤ (n : ℝ) := by
      have ha : (2 / ε : ℝ) ≤ (Nat.ceil (2 / ε) : ℝ) := Nat.le_ceil _
      have hb : (Nat.ceil (2 / ε) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Nat.le_succ _).trans (le_max_right _ _)
      linarith
    rw [div_le_iff₀ hn_r]
    have := (div_le_iff₀ hε_pos).1 h1
    linarith
  obtain ⟨A, B, C, hA, hB, hAR, hBR, herr⟩ := hN₀ n hn_N₀ hn_pos
  haveI : Nonempty (Fin A) := ⟨⟨0, hA⟩⟩
  haveI : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
  -- Build joint laws `(M₁, Y^n)` and `(M₂, Z^n)` under uniform independent messages.
  let μY : FinDist (Fin A × (Fin n → Y)) :=
    { p := fun my => (1 / ((A : ℝ) * (B : ℝ))) * ∑ b : Fin B, W.probYWord (C.enc my.1 b) my.2
      nonneg := fun my => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => W.probYWord_nonneg _ _)
      sum_eq_one := by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum]
        have hinner : ∀ a : Fin A, (∑ y : Fin n → Y, ∑ b : Fin B, W.probYWord (C.enc a b) y) = (B : ℝ) := by
          intro a
          rw [Finset.sum_comm]
          simp_rw [W.probYWord_sum_one]
          simp
        simp_rw [hinner]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hAB : (A : ℝ) * (B : ℝ) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 hA.ne') (Nat.cast_ne_zero.2 hB.ne')
        field_simp [hAB] }
  let μZ : FinDist (Fin B × (Fin n → Z)) :=
    { p := fun mz => (1 / ((A : ℝ) * (B : ℝ))) * ∑ a : Fin A, W.probZWord (C.enc a mz.1) mz.2
      nonneg := fun mz => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => W.probZWord_nonneg _ _)
      sum_eq_one := by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum]
        have hinner : ∀ b : Fin B, (∑ z : Fin n → Z, ∑ a : Fin A, W.probZWord (C.enc a b) z) = (A : ℝ) := by
          intro b
          rw [Finset.sum_comm]
          simp_rw [W.probZWord_sum_one]
          simp
        simp_rw [hinner]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hAB : (A : ℝ) * (B : ℝ) ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 hA.ne') (Nat.cast_ne_zero.2 hB.ne')
        field_simp [hAB] }
  have hμY_fst : μY.fst = FinDist.uniform (Fin A) := by
    ext a
    simp only [FinDist.fst, FinDist.uniform, μY, Fintype.card_fin]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [W.probYWord_sum_one]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hB.ne'
    field_simp [hBne]
  have hμZ_fst : μZ.fst = FinDist.uniform (Fin B) := by
    ext b
    simp only [FinDist.fst, FinDist.uniform, μZ, Fintype.card_fin]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [W.probZWord_sum_one]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hAne : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hA.ne'
    field_simp [hAne]
  have hpY_eq : (∑ x : Fin A × (Fin n → Y), if C.decY x.2 ≠ x.1 then μY.p x else 0) = C.avgErrorY := by
    unfold Code.avgErrorY
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y _
    by_cases h : C.decY y ≠ a
    · simp only [if_pos h, μY, Finset.mul_sum]
    · simp [h]
  have hpZ_eq : (∑ x : Fin B × (Fin n → Z), if C.decZ x.2 ≠ x.1 then μZ.p x else 0) = C.avgErrorZ := by
    unfold Code.avgErrorZ
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    conv_rhs => rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro z _
    by_cases h : C.decZ z ≠ b
    · simp only [if_pos h, μZ, Finset.mul_sum]
    · simp [h]
  have hfanoY := fano_ineq μY C.decY
  have hfanoZ := fano_ineq μZ C.decZ
  dsimp only at hfanoY hfanoZ
  rw [hpY_eq, Fintype.card_fin] at hfanoY
  rw [hpZ_eq, Fintype.card_fin] at hfanoZ
  -- `MI μY ≤ H μY.snd ≤ n * log₂ |Y|` and similarly for `Z`.
  have hMI_Y : MI μY ≤ (n : ℝ) * Real.logb 2 (Fintype.card Y : ℝ) := by
    have h1 : MI μY ≤ H μY.snd := by
      unfold MI
      have hc := Hcond_nonneg μY.swap
      unfold Hcond at hc
      rw [H_swap] at hc
      change 0 ≤ H μY - H μY.fst at hc
      linarith
    have h2 : H μY.snd ≤ Real.logb 2 (Fintype.card (Fin n → Y) : ℝ) := H_le_logb_card_univ _
    have h3 : Real.logb 2 (Fintype.card (Fin n → Y) : ℝ) = (n : ℝ) * Real.logb 2 (Fintype.card Y : ℝ) := by
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.logb_pow]
    linarith
  have hMI_Z : MI μZ ≤ (n : ℝ) * Real.logb 2 (Fintype.card Z : ℝ) := by
    have h1 : MI μZ ≤ H μZ.snd := by
      unfold MI
      have hc := Hcond_nonneg μZ.swap
      unfold Hcond at hc
      rw [H_swap] at hc
      change 0 ≤ H μZ - H μZ.fst at hc
      linarith
    have h2 : H μZ.snd ≤ Real.logb 2 (Fintype.card (Fin n → Z) : ℝ) := H_le_logb_card_univ _
    have h3 : Real.logb 2 (Fintype.card (Fin n → Z) : ℝ) = (n : ℝ) * Real.logb 2 (Fintype.card Z : ℝ) := by
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.logb_pow]
    linarith
  have hHY : H μY.fst = Real.logb 2 (A : ℝ) := by rw [hμY_fst, H_uniform, Fintype.card_fin]
  have hHZ : H μZ.fst = Real.logb 2 (B : ℝ) := by rw [hμZ_fst, H_uniform, Fintype.card_fin]
  have heY_le : C.avgErrorY ≤ ε := (C.avgErrorY_le_avgJointError hA hB).trans herr
  have heZ_le : C.avgErrorZ ≤ ε := (C.avgErrorZ_le_avgJointError hA hB).trans herr
  have heY_nn : 0 ≤ C.avgErrorY := by
    unfold Code.avgErrorY
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact W.probYWord_nonneg _ _; exact le_rfl])
  have heZ_nn : 0 ≤ C.avgErrorZ := by
    unfold Code.avgErrorZ
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact W.probZWord_nonneg _ _; exact le_rfl])
  have h2Y : h2 C.avgErrorY ≤ 1 := h2_le_one heY_nn (by linarith)
  have h2Z : h2 C.avgErrorZ ≤ 1 := h2_le_one heZ_nn (by linarith)
  have hlogA_nn : 0 ≤ Real.logb 2 (A : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hA)
  have hlogB_nn : 0 ≤ Real.logb 2 (B : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hB)
  have hcombY : (1 - ε) * Real.logb 2 (A : ℝ) ≤ (n : ℝ) * Real.logb 2 (Fintype.card Y : ℝ) + 1 := by
    have hmi := MI_eq_H_fst_sub_Hcond μY
    rw [hHY] at hmi
    nlinarith
  have hcombZ : (1 - ε) * Real.logb 2 (B : ℝ) ≤ (n : ℝ) * Real.logb 2 (Fintype.card Z : ℝ) + 1 := by
    have hmi := MI_eq_H_fst_sub_Hcond μZ
    rw [hHZ] at hmi
    nlinarith
  have hsum_div :
      (1 - ε) * (Real.logb 2 (A : ℝ) / (n : ℝ) + Real.logb 2 (B : ℝ) / (n : ℝ)) ≤ U + 2 / (n : ℝ) := by
    have htot : (1 - ε) * (Real.logb 2 (A : ℝ) + Real.logb 2 (B : ℝ)) ≤ (n : ℝ) * U + 2 := by
      dsimp [U]; linarith
    have hdiv := div_le_div_of_nonneg_right htot hn_r.le
    have hlhs : (1 - ε) * (Real.logb 2 (A : ℝ) + Real.logb 2 (B : ℝ)) / (n : ℝ) =
        (1 - ε) * (Real.logb 2 (A : ℝ) / (n : ℝ) + Real.logb 2 (B : ℝ) / (n : ℝ)) := by
      field_simp [hn_r.ne']
    have hrhs : ((n : ℝ) * U + 2) / (n : ℝ) = U + 2 / (n : ℝ) := by
      field_simp [hn_r.ne']
    linarith
  have hlower : (1 - ε) * (R.1 + R.2 - 2 * ε) ≤ U + ε := by
    have h1 : (1 - ε) * (R.1 + R.2 - 2 * ε) ≤
        (1 - ε) * (Real.logb 2 (A : ℝ) / (n : ℝ) + Real.logb 2 (B : ℝ) / (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  -- Contradiction: `R.1 + R.2 - ε * (R.1 + R.2 + 3) ≤ U`, whereas `ε * M ≤ δ / 2`.
  have hcontra : R.1 + R.2 - ε * (R.1 + R.2 + 3) ≤ U := by
    have : (1 - ε) * (R.1 + R.2 - 2 * ε) = R.1 + R.2 - ε * (R.1 + R.2 + 2) + 2 * ε ^ 2 := by ring
    nlinarith [sq_nonneg ε]
  dsimp [M, δ] at hεM
  nlinarith

theorem sumCapacity_bddAbove {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    [DecidableEq Y] [DecidableEq Z] (W : DMBC X Y Z) :
    BddAbove { s : ℝ | ∃ R : ℝ × ℝ, InCapacityRegion W R ∧ s = R.1 + R.2 } :=
  ⟨Real.logb 2 (Fintype.card Y : ℝ) + Real.logb 2 (Fintype.card Z : ℝ),
    fun _ ⟨R, hR, h⟩ => h ▸ inCapacityRegion_sum_le_log_outputs W R hR⟩

/-- Constant single-letter DMBC used for the detectably-NO empty-win branch. -/
def constDMBC : DMBC (Fin 1) (Fin 1) (Fin 1) where
  W_Y _ _ := 1
  W_Z _ _ := 1
  W_Y_nonneg _ _ := by norm_num
  W_Z_nonneg _ _ := by norm_num
  W_Y_sum_one _ := by simp
  W_Z_sum_one _ := by simp

theorem sumCapacity_constDMBC : SumCapacity constDMBC = 0 := by
  apply le_antisymm
  · apply sumCapacity_le_of_forall constDMBC 0
    intro R hR
    have hle := inCapacityRegion_sum_le_log_outputs constDMBC R hR
    simpa using hle
  · simpa using le_sumCapacity_of_achievable constDMBC (0, 0) (inCapacityRegion_zero constDMBC)
      (sumCapacity_bddAbove constDMBC)

/-- Channel isomorphism preserves `InCapacityRegion`. -/
theorem inCapacityRegion_of_equiv {X Y Z X' Y' Z' : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype X'] [Fintype Y'] [Fintype Z']
    (W : DMBC X Y Z) (W' : DMBC X' Y' Z')
    (eX : X ≃ X') (eY : Y ≃ Y') (eZ : Z ≃ Z')
    (hY : ∀ x y, W'.W_Y (eX x) (eY y) = W.W_Y x y)
    (hZ : ∀ x z, W'.W_Z (eX x) (eZ z) = W.W_Z x z)
    (R : ℝ × ℝ) (hR : InCapacityRegion W R) :
    InCapacityRegion W' R := by
  refine ⟨hR.1, hR.2.1, fun ε hε => ?_⟩
  obtain ⟨N₀, hN₀⟩ := hR.2.2 ε hε
  refine ⟨N₀, fun n hn hnpos => ?_⟩
  obtain ⟨A, B, C, hA, hB, hAR, hBR, herr⟩ := hN₀ n hn hnpos
  let C' : Code W' n A B :=
    { enc := fun a b i => eX (C.enc a b i)
      decY := fun y' => C.decY (fun i => eY.symm (y' i))
      decZ := fun z' => C.decZ (fun i => eZ.symm (z' i)) }
  have herr' : C'.avgJointError = C.avgJointError := by
    unfold Code.avgJointError
    rw [Code.avgJointSuccess_eq_mul, Code.avgJointSuccess_eq_mul]
    congr 1; congr 1
    apply Finset.sum_congr rfl; intro m _
    have hYsum :
        (∑ y' : Fin n → Y', if C'.decY y' = m.1 then W'.probYWord (C'.enc m.1 m.2) y' else 0) =
        ∑ y : Fin n → Y, if C.decY y = m.1 then W.probYWord (C.enc m.1 m.2) y else 0 := by
      let eYn : (Fin n → Y) ≃ (Fin n → Y') := Equiv.piCongrRight (fun _ => eY)
      rw [← Equiv.sum_comp eYn]
      apply Finset.sum_congr rfl; intro y _
      have hd : C'.decY (eYn y) = C.decY y := by
        simp [C', eYn]
      have hp : W'.probYWord (C'.enc m.1 m.2) (eYn y) = W.probYWord (C.enc m.1 m.2) y := by
        unfold DMBC.probYWord DMBC.probY
        apply Finset.prod_congr rfl; intro i _
        simp only [C', eYn, Equiv.piCongrRight_apply]
        exact_mod_cast hY (C.enc m.1 m.2 i) (y i)
      rw [hd, hp]
    have hZsum :
        (∑ z' : Fin n → Z', if C'.decZ z' = m.2 then W'.probZWord (C'.enc m.1 m.2) z' else 0) =
        ∑ z : Fin n → Z, if C.decZ z = m.2 then W.probZWord (C.enc m.1 m.2) z else 0 := by
      let eZn : (Fin n → Z) ≃ (Fin n → Z') := Equiv.piCongrRight (fun _ => eZ)
      rw [← Equiv.sum_comp eZn]
      apply Finset.sum_congr rfl; intro z _
      have hd : C'.decZ (eZn z) = C.decZ z := by
        simp [C', eZn]
      have hp : W'.probZWord (C'.enc m.1 m.2) (eZn z) = W.probZWord (C.enc m.1 m.2) z := by
        unfold DMBC.probZWord DMBC.probZ
        apply Finset.prod_congr rfl; intro i _
        simp only [C', eZn, Equiv.piCongrRight_apply]
        exact_mod_cast hZ (C.enc m.1 m.2 i) (z i)
      rw [hd, hp]
    rw [hYsum, hZsum]
  exact ⟨A, B, C', hA, hB, hAR, hBR, herr' ▸ herr⟩

theorem sumCapacity_eq_of_equiv {X Y Z X' Y' Z' : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Fintype X'] [Fintype Y'] [Fintype Z']
    (W : DMBC X Y Z) (W' : DMBC X' Y' Z')
    (eX : X ≃ X') (eY : Y ≃ Y') (eZ : Z ≃ Z')
    (hY : ∀ x y, W'.W_Y (eX x) (eY y) = W.W_Y x y)
    (hZ : ∀ x z, W'.W_Z (eX x) (eZ z) = W.W_Z x z) :
    SumCapacity W = SumCapacity W' := by
  unfold SumCapacity
  congr 1; ext s
  constructor
  · rintro ⟨R, hR, rfl⟩
    exact ⟨R, inCapacityRegion_of_equiv W W' eX eY eZ hY hZ R hR, rfl⟩
  · rintro ⟨R, hR, rfl⟩
    have hY' : ∀ x' y', W.W_Y (eX.symm x') (eY.symm y') = W'.W_Y x' y' := by
      intro x' y'
      have := hY (eX.symm x') (eY.symm y')
      simpa using this.symm
    have hZ' : ∀ x' z', W.W_Z (eX.symm x') (eZ.symm z') = W'.W_Z x' z' := by
      intro x' z'
      have := hZ (eX.symm x') (eZ.symm z')
      simpa using this.symm
    exact ⟨R, inCapacityRegion_of_equiv W' W eX.symm eY.symm eZ.symm hY' hZ' R hR, rfl⟩

/-! ### Hash-Mask Broadcast Channel Construction -/

/-- `b`-bit binary payload (XOR = addition in `Fin b → ZMod 2`). -/
abbrev Pad (b : ℕ) : Type := Fin b → ZMod 2

/-- Uniform visible hash function from target alphabet `T` to `b`-bit payloads. -/
abbrev Hash (T : Type*) (b : ℕ) : Type _ := T → Pad b

theorem card_pad (b : ℕ) : Fintype.card (Pad b) = 2 ^ b := by
  simp [Pad, Fintype.card_fun, ZMod.card]

theorem card_hash (T : Type*) [Fintype T] [DecidableEq T] (b : ℕ) :
    Fintype.card (Hash T b) = (2 ^ b) ^ (Fintype.card T) := by
  simp [Hash, Fintype.card_fun, card_pad]

abbrev HMInput (H : BoolFreeGame) (b₁ b₂ : ℕ) : Type := WinQuad H × Pad b₁ × Pad b₂
abbrev HMOutY (H : BoolFreeGame) (b₁ : ℕ) : Type := Fin H.qA × Hash (Fin H.aA) b₁ × Pad b₁
abbrev HMOutZ (H : BoolFreeGame) (b₂ : ℕ) : Type := Fin H.qB × Hash (Fin H.aB) b₂ × Pad b₂

/-- The finite rational hash-mask broadcast channel `hashMaskDMBC H b₁ b₂` from broadcast core §6 /
hash-mask reduction §6. -/
def hashMaskDMBC (H : BoolFreeGame) (b₁ b₂ : ℕ) :
    DMBC (HMInput H b₁ b₂) (HMOutY H b₁) (HMOutZ H b₂) where
  W_Y x y :=
    if y.1 = x.1.qA ∧ y.2.2 = x.2.1 + y.2.1 x.1.aA
    then ((Fintype.card (Hash (Fin H.aA) b₁) : ℚ)⁻¹)
    else 0
  W_Z x z :=
    if z.1 = x.1.qB ∧ z.2.2 = x.2.2 + z.2.1 x.1.aB
    then ((Fintype.card (Hash (Fin H.aB) b₂) : ℚ)⁻¹)
    else 0
  W_Y_nonneg x y := by split_ifs <;> positivity
  W_Z_nonneg x z := by split_ifs <;> positivity
  W_Y_sum_one x := by
    rw [Fintype.sum_prod_type]
    have hq : ∀ q : Fin H.qA,
        (∑ fb : Hash (Fin H.aA) b₁ × Pad b₁,
          if q = x.1.qA ∧ fb.2 = x.2.1 + fb.1 x.1.aA
          then ((Fintype.card (Hash (Fin H.aA) b₁) : ℚ)⁻¹) else 0) =
        if q = x.1.qA then 1 else 0 := by
      intro q
      by_cases hq : q = x.1.qA
      · subst hq
        rw [if_pos rfl, Fintype.sum_prod_type]
        have hf : ∀ f : Hash (Fin H.aA) b₁,
            (∑ p : Pad b₁, if True ∧ p = x.2.1 + f x.1.aA
              then ((Fintype.card (Hash (Fin H.aA) b₁) : ℚ)⁻¹) else 0) =
            ((Fintype.card (Hash (Fin H.aA) b₁) : ℚ)⁻¹) := by
          intro f; simp
        simp_rw [true_and]
        have hf' : ∀ f : Hash (Fin H.aA) b₁,
            (∑ p : Pad b₁, if p = x.2.1 + f x.1.aA
              then ((Fintype.card (Hash (Fin H.aA) b₁) : ℚ)⁻¹) else 0) =
            ((Fintype.card (Hash (Fin H.aA) b₁) : ℚ)⁻¹) := fun f => by simp
        simp_rw [hf']
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hpos : (Fintype.card (Hash (Fin H.aA) b₁) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.2 Fintype.card_ne_zero
        exact mul_inv_cancel₀ hpos
      · rw [if_neg hq]
        exact Finset.sum_eq_zero (fun _ _ => by simp [hq])
    simp_rw [hq]
    simp
  W_Z_sum_one x := by
    rw [Fintype.sum_prod_type]
    have hq : ∀ q : Fin H.qB,
        (∑ fb : Hash (Fin H.aB) b₂ × Pad b₂,
          if q = x.1.qB ∧ fb.2 = x.2.2 + fb.1 x.1.aB
          then ((Fintype.card (Hash (Fin H.aB) b₂) : ℚ)⁻¹) else 0) =
        if q = x.1.qB then 1 else 0 := by
      intro q
      by_cases hq : q = x.1.qB
      · subst hq
        rw [if_pos rfl, Fintype.sum_prod_type]
        simp_rw [true_and]
        have hf' : ∀ f : Hash (Fin H.aB) b₂,
            (∑ p : Pad b₂, if p = x.2.2 + f x.1.aB
              then ((Fintype.card (Hash (Fin H.aB) b₂) : ℚ)⁻¹) else 0) =
            ((Fintype.card (Hash (Fin H.aB) b₂) : ℚ)⁻¹) := fun f => by simp
        simp_rw [hf']
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hpos : (Fintype.card (Hash (Fin H.aB) b₂) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.2 Fintype.card_ne_zero
        exact mul_inv_cancel₀ hpos
      · rw [if_neg hq]
        exact Finset.sum_eq_zero (fun _ _ => by simp [hq])
    simp_rw [hq]
    simp

/-- Hash collision slack `κ(|T|, b) = log₂ (1 + (|T| - 1) * 2^{-b})`. -/
noncomputable def hashSlack (Tsize b : ℕ) : ℝ :=
  Real.logb 2 (1 + ((Tsize : ℝ) - 1) * (2 : ℝ) ^ (-(b : ℤ)))

theorem hashSlack_nonneg {Tsize b : ℕ} (hT : 1 ≤ Tsize) : 0 ≤ hashSlack Tsize b := by
  unfold hashSlack
  apply Real.logb_nonneg (by norm_num)
  have h1 : (0 : ℝ) ≤ (Tsize : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (Tsize : ℝ) := by exact_mod_cast hT
    linarith
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(b : ℤ)) := by positivity
  nlinarith

/-! ### Single-Cell Lookup-Table Hash-Mask Equivocation Lemma (§6.1) -/

/-- Exact single-coordinate hash collision count: for `t' ≠ t` and any pads `z', z`,
exactly `|Hash T b| / 2^b` hash functions satisfy `z' + f t' = z + f t`. -/
theorem hash_collision_card {T : Type*} [Fintype T] [DecidableEq T] {b : ℕ}
    {t' t : T} (ht : t' ≠ t) (z' z : Pad b) :
    (Finset.univ.filter (fun f : Hash T b => z' + f t' = z + f t)).card * (2 ^ b) =
      Fintype.card (Hash T b) := by
  let rest := {x : T // x ≠ t'}
  let Δ : Pad b := z - z'
  let e : Hash T b ≃ (rest → Pad b) × Pad b :=
    { toFun := fun f => (fun x => f x.1, f t' - (f t + Δ))
      invFun := fun gr x =>
        if h : x = t' then gr.1 ⟨t, ht.symm⟩ + Δ + gr.2 else gr.1 ⟨x, h⟩
      left_inv := fun f => by
        funext x
        by_cases h : x = t'
        · subst h; simp only [↓reduceDIte]; abel
        · simp [h]
      right_inv := fun ⟨g, r⟩ => by
        apply Prod.ext
        · funext x; simp [x.2]
        · simp only [↓reduceDIte, dif_neg ht.symm]
          abel }
  have hiff : ∀ f : Hash T b, z' + f t' = z + f t ↔ (e f).2 = 0 := by
    intro f
    simp only [e, Equiv.coe_fn_mk, sub_eq_zero, Δ]
    constructor
    · intro h
      have h1 := congrArg (fun u => u - z') h
      calc f t' = (z' + f t') - z' := by abel
        _ = (z + f t) - z' := h1
        _ = f t + (z - z') := by abel
    · intro h
      rw [h]; abel
  have hcard1 :
      (Finset.univ.filter (fun f : Hash T b => z' + f t' = z + f t)).card =
        Fintype.card (rest → Pad b) := by
    let e2 : {f : Hash T b // z' + f t' = z + f t} ≃ (rest → Pad b) :=
      { toFun := fun f => (e f.1).1
        invFun := fun g => ⟨e.symm (g, 0), (hiff _).2 (by simp)⟩
        left_inv := fun ⟨f, hf⟩ => by
          apply Subtype.ext
          dsimp only
          have h0 : (e f).2 = 0 := (hiff f).1 hf
          have : ((e f).1, (0 : Pad b)) = e f := by rw [← h0]
          rw [this, e.symm_apply_apply]
        right_inv := fun g => by simp }
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr e2
  rw [hcard1, ← card_pad b, ← Fintype.card_prod]
  exact (Fintype.card_congr e).symm

/-- Word-level hash collision probability bound for fixed targets `t', t` and pads `z', z`. -/
theorem hash_word_collision_prob_le {T : Type*} [Fintype T] [DecidableEq T] {b n : ℕ}
    (t' t : Fin n → T) (z' z : Fin n → Pad b) :
    (∑ f : Fin n → Hash T b, (FinDist.uniform (Fin n → Hash T b)).p f *
        (if (fun i => z' i + f i (t' i)) = (fun i => z i + f i (t i)) then (1 : ℝ) else 0)) ≤
      ∏ i : Fin n, (if t' i = t i then (1 : ℝ) else (2 : ℝ) ^ (-(b : ℤ))) := by
  have hterm : ∀ f : Fin n → Hash T b,
      (FinDist.uniform (Fin n → Hash T b)).p f *
        (if (fun i => z' i + f i (t' i)) = (fun i => z i + f i (t i)) then (1 : ℝ) else 0) =
      ∏ i : Fin n,
        (if z' i + f i (t' i) = z i + f i (t i)
         then ((Fintype.card (Hash T b) : ℝ)⁻¹) else 0) := by
    intro f
    have hunif : (FinDist.uniform (Fin n → Hash T b)).p f =
        ∏ _i : Fin n, ((Fintype.card (Hash T b) : ℝ)⁻¹) := by
      simp [FinDist.uniform, Fintype.card_fun]
    rw [hunif]
    by_cases heq : (fun i => z' i + f i (t' i)) = (fun i => z i + f i (t i))
    · rw [if_pos heq, mul_one]
      apply Finset.prod_congr rfl; intro i _
      rw [if_pos (congrFun heq i)]
    · rw [if_neg heq, mul_zero]
      have hne : ∃ i : Fin n, z' i + f i (t' i) ≠ z i + f i (t i) := by
        by_contra hall
        push_neg at hall
        exact heq (funext hall)
      rcases hne with ⟨i₀, hi₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg hi₀)).symm
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun i (fi : Hash T b) =>
    if z' i + fi (t' i) = z i + fi (t i) then ((Fintype.card (Hash T b) : ℝ)⁻¹) else 0)]
  have hprod_le : ∀ (s : Finset (Fin n)) (a b' : Fin n → ℝ),
      (∀ i ∈ s, 0 ≤ a i) → (∀ i ∈ s, a i ≤ b' i) → ∏ i ∈ s, a i ≤ ∏ i ∈ s, b' i := by
    intro s a b' ha hab
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
        rw [Finset.prod_insert hx, Finset.prod_insert hx]
        have hx0 := ha x (Finset.mem_insert_self x s)
        have hxs := hab x (Finset.mem_insert_self x s)
        have hs0 : 0 ≤ ∏ i ∈ s, a i :=
          Finset.prod_nonneg (fun i hi => ha i (Finset.mem_insert_of_mem hi))
        have hss := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
          (fun i hi => hab i (Finset.mem_insert_of_mem hi))
        exact mul_le_mul hxs hss hs0 (le_trans hx0 hxs)
  apply hprod_le
  · intro i _
    exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> positivity)
  · intro i _
    by_cases hti : t' i = t i
    · rw [if_pos hti]
      calc (∑ fi : Hash T b, if z' i + fi (t' i) = z i + fi (t i)
              then ((Fintype.card (Hash T b) : ℝ)⁻¹) else 0)
          ≤ ∑ _fi : Hash T b, ((Fintype.card (Hash T b) : ℝ)⁻¹) := by
              apply Finset.sum_le_sum; intro fi _
              split_ifs <;> [exact le_rfl; positivity]
        _ = 1 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    · rw [if_neg hti]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcol := hash_collision_card (b := b) hti (z' i) (z i)
      have hcol_r : ((Finset.univ.filter (fun fi : Hash T b => z' i + fi (t' i) = z i + fi (t i))).card : ℝ) *
          ((2 : ℝ) ^ b) = (Fintype.card (Hash T b) : ℝ) := by
        exact_mod_cast hcol
      have hHpos : (Fintype.card (Hash T b) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
      have h2pos : (2 : ℝ) ^ b ≠ 0 := by positivity
      rw [zpow_neg, zpow_natCast]
      have hcalc : ((Finset.univ.filter (fun fi : Hash T b => z' i + fi (t' i) = z i + fi (t i))).card : ℝ) *
          (Fintype.card (Hash T b) : ℝ)⁻¹ = ((2 : ℝ) ^ b)⁻¹ := by
        have hcard_ne : ((Finset.univ.filter (fun fi : Hash T b => z' i + fi (t' i) = z i + fi (t i))).card : ℝ) ≠ 0 := by
          intro h0; rw [h0, zero_mul] at hcol_r; exact hHpos hcol_r.symm
        rw [← hcol_r]
        field_simp [h2pos, hcard_ne]
      exact hcalc.le

/-- Expected compatible-list size bound for ANY fixed target `t` and lookup table `k`. -/
theorem hash_expected_list_le {T : Type*} [Fintype T] [DecidableEq T] [Nonempty T] {b n : ℕ}
    (t : Fin n → T) (k : (Fin n → T) → (Fin n → Pad b)) :
    (∑ f : Fin n → Hash T b, (FinDist.uniform (Fin n → Hash T b)).p f *
        ((Finset.univ.filter (fun t' : Fin n → T =>
          (fun i => k t' i + f i (t' i)) = (fun i => k t i + f i (t i)))).card : ℝ)) ≤
      (1 + ((Fintype.card T : ℝ) - 1) * (2 : ℝ) ^ (-(b : ℤ))) ^ n := by
  have hrewrite :
      (∑ f : Fin n → Hash T b, (FinDist.uniform (Fin n → Hash T b)).p f *
        ((Finset.univ.filter (fun t' : Fin n → T =>
          (fun i => k t' i + f i (t' i)) = (fun i => k t i + f i (t i)))).card : ℝ)) =
      ∑ t' : Fin n → T, ∑ f : Fin n → Hash T b, (FinDist.uniform (Fin n → Hash T b)).p f *
        (if (fun i => k t' i + f i (t' i)) = (fun i => k t i + f i (t i)) then (1 : ℝ) else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro f _
    rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hrewrite]
  calc
    (∑ t' : Fin n → T, ∑ f : Fin n → Hash T b, (FinDist.uniform (Fin n → Hash T b)).p f *
        (if (fun i => k t' i + f i (t' i)) = (fun i => k t i + f i (t i)) then (1 : ℝ) else 0))
      ≤ ∑ t' : Fin n → T, ∏ i : Fin n, (if t' i = t i then (1 : ℝ) else (2 : ℝ) ^ (-(b : ℤ))) :=
        Finset.sum_le_sum (fun t' _ => hash_word_collision_prob_le t' t (k t') (k t))
    _ = ∏ i : Fin n, ∑ x : T, (if x = t i then (1 : ℝ) else (2 : ℝ) ^ (-(b : ℤ))) := by
        rw [Fintype.prod_sum]
    _ = ∏ _i : Fin n, (1 + ((Fintype.card T : ℝ) - 1) * (2 : ℝ) ^ (-(b : ℤ))) := by
        apply Finset.prod_congr rfl; intro i _
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (t i)), if_pos rfl]
        have herase :
            (∑ x ∈ Finset.univ.erase (t i), if x = t i then (1 : ℝ) else (2 : ℝ) ^ (-(b : ℤ))) =
            ((Fintype.card T : ℝ) - 1) * (2 : ℝ) ^ (-(b : ℤ)) := by
          have hcongr : ∀ x ∈ Finset.univ.erase (t i),
              (if x = t i then (1 : ℝ) else (2 : ℝ) ^ (-(b : ℤ))) = (2 : ℝ) ^ (-(b : ℤ)) := by
            intro x hx; rw [if_neg (Finset.ne_of_mem_erase hx)]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
          have hpos : 1 ≤ Fintype.card T := Fintype.card_pos
          rw [Nat.cast_sub hpos, Nat.cast_one]
        rw [herase]
    _ = (1 + ((Fintype.card T : ℝ) - 1) * (2 : ℝ) ^ (-(b : ℤ))) ^ n := by
        simp [Finset.prod_const]

/-- **Single-Cell Hash-Mask Equivocation Lemma** (§6.1):
for ANY joint distribution `μ` of `(T_w, Z_w)` on `(Fin n → T) × (Fin n → Pad b)` and fresh
independent uniform hash seeds `F ~ Unif(Fin n → Hash T b)` with masked word
`B_w i = Z_w i + F i (T_w i)`,
`H(T_w) - H(B_w | F) ≤ n * log₂ (1 + (|T| - 1) * 2^{-b})`. -/
theorem hash_mask_cell_equivocation {T : Type*} [Fintype T] [DecidableEq T] [Nonempty T]
    (b n : ℕ) (μ : FinDist ((Fin n → T) × (Fin n → Pad b))) :
    let νBF : FinDist ((Fin n → Pad b) × (Fin n → Hash T b)) :=
      (μ.prod (FinDist.uniform (Fin n → Hash T b))).map
        (fun x => ((fun i => x.1.2 i + x.2 i (x.1.1 i)), x.2))
    H μ.fst - Hcond νBF ≤ (n : ℝ) * hashSlack (Fintype.card T) b := by
  intro νBF
  let Fset := Fin n → Hash T b
  let Tset := Fin n → T
  let Zset := Fin n → Pad b
  let Kset := Tset → Zset
  -- Conditional pad law `q_t` given `T_w = t`.
  let q : Tset → FinDist Zset := fun t =>
    if h : 0 < μ.fst.p t then μ.swap.condGivenSnd t h else FinDist.uniform Zset
  let ρK : FinDist Kset := FinDist.pi q
  let ρF : FinDist Fset := FinDist.uniform Fset
  -- Coupled law `ω` of `(T_w, (F, K))` with independent `T_w`, `F`, `K`.
  let ω : FinDist (Tset × Fset × Kset) := μ.fst.prod (ρF.prod ρK)
  let Bw : Tset × Fset × Kset → Zset := fun x i => x.2.2 x.1 i + x.2.1 i (x.1 i)
  -- Step 1: The coupled `(B_w, F)` marginal equals `νBF`.
  have hBF_eq : ω.map (fun x => (Bw x, x.2.1)) = νBF := by
    ext ⟨y, f⟩
    simp only [FinDist.map, ω, νBF, FinDist.prod, Bw]
    -- Compute LHS by summing over `t` then `k` (with `k t = y - f(t)`).
    have hlhs :
        (∑ x ∈ Finset.univ.filter (fun x : Tset × Fset × Kset =>
            ((fun i => x.2.2 x.1 i + x.2.1 i (x.1 i)), x.2.1) = (y, f)),
          μ.fst.p x.1 * (ρF.p x.2.1 * ρK.p x.2.2)) =
        ∑ t : Tset, μ.p (t, fun i => y i - f i (t i)) * ρF.p f := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro t _
      rw [Fintype.sum_prod_type]
      have hf_only : ∀ f' : Fset,
          (∑ k : Kset, if ((fun i => k t i + f' i (t i)), f') = (y, f)
            then μ.fst.p t * (ρF.p f' * ρK.p k) else 0) =
          if f' = f then μ.fst.p t * ρF.p f * (q t).p (fun i => y i - f i (t i)) else 0 := by
        intro f'
        by_cases hff : f' = f
        · subst hff
          rw [if_pos rfl]
          have hcond : ∀ k : Kset,
              (((fun i => k t i + f' i (t i)), f') = (y, f')) ↔
              (k t = fun i => y i - f' i (t i)) := by
            intro k
            simp only [Prod.mk.injEq, and_true]
            constructor
            · intro h; funext i; have hi := congrFun h i; rw [← hi]; abel
            · intro h; funext i; have hi := congrFun h i; rw [hi]; abel
          have hsum_k :
              (∑ k : Kset, if ((fun i => k t i + f' i (t i)), f') = (y, f')
                then μ.fst.p t * (ρF.p f' * ρK.p k) else 0) =
              μ.fst.p t * ρF.p f' *
                ∑ k ∈ Finset.univ.filter (fun k : Kset => k t = fun i => y i - f' i (t i)), ρK.p k := by
            rw [Finset.mul_sum, Finset.sum_filter]
            apply Finset.sum_congr rfl; intro k _
            by_cases hk : k t = fun i => y i - f' i (t i)
            · rw [if_pos ((hcond k).2 hk), if_pos hk]; ring
            · rw [if_neg (mt (hcond k).1 hk), if_neg hk]
          rw [hsum_k]
          congr 1
          convert FinDist.pi_eval_margin q t (fun i => y i - f' i (t i))
        · rw [if_neg hff]
          exact Finset.sum_eq_zero (fun k _ => by simp [hff])
      simp_rw [hf_only]
      rw [sum_ite_eq_any f (fun _ => _)]
      by_cases ht : 0 < μ.fst.p t
      · have hsnd_eq : μ.swap.snd.p t = μ.fst.p t := rfl
        simp only [q, dif_pos ht, FinDist.condGivenSnd]
        rw [hsnd_eq]
        simp only [FinDist.swap, FinDist.mapEquiv,
          Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk]
        field_simp [ht.ne']
      · have ht0 : μ.fst.p t = 0 := le_antisymm (not_lt.1 ht) (μ.fst.nonneg t)
        have hp0 : μ.p (t, fun i => y i - f i (t i)) = 0 := by
          have hle : μ.p (t, fun i => y i - f i (t i)) ≤ μ.fst.p t :=
            Finset.single_le_sum (fun z _ => μ.nonneg (t, z)) (Finset.mem_univ _)
          linarith [μ.nonneg (t, fun i => y i - f i (t i))]
        simp [ht0, hp0]
    -- Compute RHS similarly.
    have hrhs :
        (∑ x ∈ Finset.univ.filter (fun x : (Tset × Zset) × Fset =>
            ((fun i => x.1.2 i + x.2 i (x.1.1 i)), x.2) = (y, f)),
          μ.p x.1 * ρF.p x.2) =
        ∑ t : Tset, μ.p (t, fun i => y i - f i (t i)) * ρF.p f := by
      rw [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro t _
      have hz_only : ∀ z : Zset,
          (∑ f' : Fset, if ((fun i => z i + f' i (t i)), f') = (y, f) then μ.p (t, z) * ρF.p f' else 0) =
          if z = (fun i => y i - f i (t i)) then μ.p (t, z) * ρF.p f else 0 := by
        intro z
        by_cases hz : z = fun i => y i - f i (t i)
        · subst hz
          rw [if_pos rfl]
          have hcongr : ∀ f' : Fset,
              (if ((fun i => (y i - f i (t i)) + f' i (t i)), f') = (y, f)
                then μ.p (t, fun i => y i - f i (t i)) * ρF.p f' else 0) =
              if f' = f then μ.p (t, fun i => y i - f i (t i)) * ρF.p f else 0 := by
            intro f'
            by_cases hff : f' = f
            · subst hff
              have heq : (fun i => (y i - f' i (t i)) + f' i (t i)) = y := by
                funext i; abel
              have hp : ((fun i => (y i - f' i (t i)) + f' i (t i)), f') = (y, f') := Prod.ext heq rfl
              rw [if_pos hp, if_pos rfl]
            · simp [hff]
          simp_rw [hcongr]
          exact sum_ite_eq_any f (fun _ => _)
        · rw [if_neg hz]
          apply Finset.sum_eq_zero; intro f' _
          split_ifs with hcond
          · exfalso
            simp only [Prod.mk.injEq] at hcond
            rcases hcond with ⟨h1, h2⟩
            subst h2
            apply hz
            funext i
            have := congrFun h1 i
            rw [← this]; abel
          · rfl
      simp_rw [hz_only]
      exact sum_ite_eq_any (fun i => y i - f i (t i)) (fun z => μ.p (t, z) * ρF.p f)
    rw [hlhs, hrhs]
  -- Step 2: `H μ.fst - H(B_w | F, K) = H(T_w | B_w, F, K)` and `H(B_w | F, K) ≤ H(B_w | F)`.
  let τ : FinDist (Tset × Zset × Fset × Kset) :=
    ω.map (fun x => (x.1, (Bw x, (x.2.1, x.2.2))))
  let μBFK : FinDist (Zset × Fset × Kset) :=
    ω.map (fun x => (Bw x, (x.2.1, x.2.2)))
  have hτ_snd : τ.snd = μBFK := by
    rw [← FinDist.map_snd_eq_snd, FinDist.map_map]; rfl
  have hBFK_snd : μBFK.snd = ρF.prod ρK := by
    have h1 : μBFK.snd = ω.snd := by
      rw [← FinDist.map_snd_eq_snd, ← FinDist.map_snd_eq_snd, FinDist.map_map]
      rfl
    have h2 : ω.snd = ρF.prod ρK := by
      ext fk
      simp only [ω, FinDist.prod, FinDist.snd, ← Finset.sum_mul]
      rw [μ.fst.sum_eq_one, one_mul]
    rw [h1, h2]
  have hHτ : H τ = H μ.fst + H (ρF.prod ρK) := by
    have hmap : τ = (ω.map (fun x => (x, Bw x))).mapEquiv
        ((Equiv.prodComm (Tset × Fset × Kset) Zset).trans
          ((Equiv.prodCongr (Equiv.refl Zset) (Equiv.prodComm Tset (Fset × Kset))).trans
            ((Equiv.prodAssoc Zset (Fset × Kset) Tset).symm.trans
              (Equiv.prodComm (Zset × Fset × Kset) Tset)))) := by
      rw [← FinDist.map_equiv_eq_mapEquiv, FinDist.map_map]; rfl
    rw [hmap, H_mapEquiv, H_pair_det, H_prod]
  have hdiff_eq : H μ.fst - Hcond μBFK = Hcond τ := by
    unfold Hcond
    rw [hHτ, hτ_snd, hBFK_snd]
    ring
  have hcond_red : Hcond μBFK ≤ Hcond νBF := by
    rw [← hBF_eq]
    have := Hcond_map_le_of_more_cond ω Bw (fun x => x.2.2) (fun x => x.2.1)
    have heq : ω.map (fun x => (Bw x, (x.2.2, x.2.1))) =
        μBFK.mapEquiv (Equiv.prodCongr (Equiv.refl Zset) (Equiv.prodComm Fset Kset)) := by
      rw [← FinDist.map_equiv_eq_mapEquiv, FinDist.map_map]; rfl
    have hHcond_swap : Hcond (ω.map (fun x => (Bw x, (x.2.2, x.2.1)))) = Hcond μBFK := by
      unfold Hcond
      rw [heq, H_mapEquiv]
      have hsnd : (μBFK.mapEquiv (Equiv.prodCongr (Equiv.refl Zset) (Equiv.prodComm Fset Kset))).snd =
          μBFK.snd.swap := by
        ext ⟨k, f⟩; rfl
      rw [hsnd, H_swap]
    rw [← hHcond_swap]
    convert this
  -- Step 3: Bound `Hcond τ ≤ log₂ E_ω[|L|] ≤ n * hashSlack |T| b`.
  let L : Zset × Fset × Kset → Finset Tset := fun yfk =>
    Finset.univ.filter (fun t' : Tset => (fun i => yfk.2.2 t' i + yfk.2.1 i (t' i)) = yfk.1)
  have hHτ_le_sum :
      Hcond τ ≤ ∑ yfk : Zset × Fset × Kset,
        if 0 < τ.snd.p yfk then τ.snd.p yfk * Real.logb 2 ((L yfk).card : ℝ) else 0 := by
    rw [Hcond_eq_sum_condGivenSnd τ]
    apply Finset.sum_le_sum; intro ⟨y, f, k⟩ _
    by_cases hp : 0 < τ.snd.p (y, (f, k))
    · rw [dif_pos hp, if_pos hp]
      refine mul_le_mul_of_nonneg_left ?_ hp.le
      refine H_le_logb_card_support (τ.condGivenSnd (y, (f, k)) hp) (L (y, (f, k))) ?_
      intro t' ht'
      simp only [FinDist.condGivenSnd] at ht'
      have hnum : 0 < τ.p (t', (y, (f, k))) := (div_pos_iff_of_pos_right hp).1 ht'
      simp only [τ, FinDist.map] at hnum
      have hne : (Finset.univ.filter (fun x : Tset × Fset × Kset =>
          (x.1, (Bw x, (x.2.1, x.2.2))) = (t', (y, (f, k))))).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        rw [hemp, Finset.sum_empty] at hnum
        exact lt_irrefl 0 hnum
      rcases hne with ⟨x, hx⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Bw] at hx
      rcases hx with ⟨hx1, hxB, hxF, hxK⟩
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hx1, ← hxF, ← hxK, ← hxB]
    · rw [dif_neg hp, if_neg hp]
  -- Re-express `∑_{p > 0} τ.snd.p yfk * log₂ |L yfk|` via Jensen on `τ.snd`.
  have hL_pos : ∀ yfk, 0 < τ.snd.p yfk → 0 < ((L yfk).card : ℝ) := by
    rintro ⟨y, f, k⟩ hp
    rw [hτ_snd] at hp
    simp only [μBFK, FinDist.map] at hp
    have hne : (Finset.univ.filter (fun x : Tset × Fset × Kset =>
        (Bw x, (x.2.1, x.2.2)) = (y, (f, k)))).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.sum_empty] at hp
      exact lt_irrefl 0 hp
    rcases hne with ⟨x, hx⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Bw] at hx
    rcases hx with ⟨hxB, hxF, hxK⟩
    exact Nat.cast_pos.2 (Finset.card_pos.2 ⟨x.1, by
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← hxF, ← hxK, ← hxB]⟩)
  have hjensen := jensen_logb τ.snd (fun yfk => ((L yfk).card : ℝ)) hL_pos
  have hsum_L_eq :
      (∑ yfk : Zset × Fset × Kset, τ.snd.p yfk * ((L yfk).card : ℝ)) =
      ∑ x : Tset × Fset × Kset, ω.p x * ((L (Bw x, (x.2.1, x.2.2))).card : ℝ) := by
    rw [hτ_snd]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun x : Tset × Fset × Kset => (Bw x, (x.2.1, x.2.2)))
      (fun _ _ => Finset.mem_univ _)
      (f := fun x => ω.p x * ((L (Bw x, (x.2.1, x.2.2))).card : ℝ))
    rw [← hfib]
    apply Finset.sum_congr rfl; intro yfk _
    simp only [μBFK, FinDist.map, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro x hx
    rw [(Finset.mem_filter.1 hx).2]
  have hE_L_le :
      (∑ x : Tset × Fset × Kset, ω.p x * ((L (Bw x, (x.2.1, x.2.2))).card : ℝ)) ≤
      (1 + ((Fintype.card T : ℝ) - 1) * (2 : ℝ) ^ (-(b : ℤ))) ^ n := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ t : Tset,
        (∑ fk : Fset × Kset, ω.p (t, fk) * ((L (Bw (t, fk), fk)).card : ℝ)) ≤
          μ.fst.p t * (1 + ((Fintype.card T : ℝ) - 1) * (2 : ℝ) ^ (-(b : ℤ))) ^ n := by
      intro t
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hk_bound : ∀ k : Kset,
          (∑ f : Fset, ω.p (t, (f, k)) * ((L (Bw (t, (f, k)), (f, k))).card : ℝ)) ≤
            μ.fst.p t * ρK.p k * (1 + ((Fintype.card T : ℝ) - 1) * (2 : ℝ) ^ (-(b : ℤ))) ^ n := by
        intro k
        have hpull :
            (∑ f : Fset, ω.p (t, (f, k)) * ((L (Bw (t, (f, k)), (f, k))).card : ℝ)) =
            μ.fst.p t * ρK.p k *
              (∑ f : Fset, ρF.p f * ((Finset.univ.filter (fun t' : Tset =>
                (fun i => k t' i + f i (t' i)) = (fun i => k t i + f i (t i)))).card : ℝ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro f _
          simp only [ω, FinDist.prod, L, Bw]; ring
        rw [hpull]
        exact mul_le_mul_of_nonneg_left (hash_expected_list_le t k)
          (mul_nonneg (μ.fst.nonneg t) (ρK.nonneg k))
      calc
        (∑ k : Kset, ∑ f : Fset, ω.p (t, (f, k)) * ((L (Bw (t, (f, k)), (f, k))).card : ℝ))
          ≤ ∑ k : Kset, μ.fst.p t * ρK.p k *
              (1 + ((Fintype.card T : ℝ) - 1) * (2 : ℝ) ^ (-(b : ℤ))) ^ n :=
            Finset.sum_le_sum (fun k _ => hk_bound k)
        _ = μ.fst.p t * (∑ k : Kset, ρK.p k) *
              (1 + ((Fintype.card T : ℝ) - 1) * (2 : ℝ) ^ (-(b : ℤ))) ^ n := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ = μ.fst.p t * (1 + ((Fintype.card T : ℝ) - 1) * (2 : ℝ) ^ (-(b : ℤ))) ^ n := by
            rw [ρK.sum_eq_one, mul_one]
    calc
      (∑ t : Tset, ∑ fk : Fset × Kset, ω.p (t, fk) * ((L (Bw (t, fk), fk)).card : ℝ))
        ≤ ∑ t : Tset, μ.fst.p t * (1 + ((Fintype.card T : ℝ) - 1) * (2 : ℝ) ^ (-(b : ℤ))) ^ n :=
          Finset.sum_le_sum (fun t _ => hinner t)
      _ = (∑ t : Tset, μ.fst.p t) * (1 + ((Fintype.card T : ℝ) - 1) * (2 : ℝ) ^ (-(b : ℤ))) ^ n := by
          rw [← Finset.sum_mul]
      _ = (1 + ((Fintype.card T : ℝ) - 1) * (2 : ℝ) ^ (-(b : ℤ))) ^ n := by
          rw [μ.fst.sum_eq_one, one_mul]
  have hsum_L_pos : 0 < ∑ yfk : Zset × Fset × Kset, τ.snd.p yfk * ((L yfk).card : ℝ) := by
    have hne : (Finset.univ.filter (fun yfk => 0 < τ.snd.p yfk)).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : ∑ yfk, τ.snd.p yfk = 0 := Finset.sum_eq_zero fun yfk _ => by
        by_contra hne0
        have hp : 0 < τ.snd.p yfk := lt_of_le_of_ne (τ.snd.nonneg yfk) (Ne.symm hne0)
        have : yfk ∈ Finset.univ.filter (fun yfk => 0 < τ.snd.p yfk) := by simp [hp]
        rw [hemp] at this; exact Finset.notMem_empty _ this
      linarith [τ.snd.sum_eq_one]
    rcases hne with ⟨yfk0, hy0⟩
    have hp0 : 0 < τ.snd.p yfk0 := (Finset.mem_filter.1 hy0).2
    exact lt_of_lt_of_le (mul_pos hp0 (hL_pos yfk0 hp0))
      (Finset.single_le_sum (f := fun yfk => τ.snd.p yfk * ((L yfk).card : ℝ))
        (fun yfk _ => mul_nonneg (τ.snd.nonneg yfk) (Nat.cast_nonneg _))
        (Finset.mem_univ yfk0))
  have hlog_le :
      Real.logb 2 (∑ yfk : Zset × Fset × Kset, τ.snd.p yfk * ((L yfk).card : ℝ)) ≤
        (n : ℝ) * hashSlack (Fintype.card T) b := by
    unfold hashSlack
    rw [← Real.logb_pow]
    exact Real.logb_le_logb_of_le (by norm_num) hsum_L_pos (hsum_L_eq ▸ hE_L_le)
  have hfilt_eq :
      (∑ yfk : Zset × Fset × Kset,
        if 0 < τ.snd.p yfk then τ.snd.p yfk * Real.logb 2 ((L yfk).card : ℝ) else 0) =
      ∑ yfk ∈ Finset.univ.filter (fun yfk => 0 < τ.snd.p yfk),
        τ.snd.p yfk * Real.logb 2 ((L yfk).card : ℝ) := by
    rw [Finset.sum_filter]
  have hsub_L :
      (∑ yfk ∈ Finset.univ.filter (fun yfk => 0 < τ.snd.p yfk), τ.snd.p yfk * ((L yfk).card : ℝ)) =
      ∑ yfk : Zset × Fset × Kset, τ.snd.p yfk * ((L yfk).card : ℝ) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro yfk _ hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hy
    rw [le_antisymm hy (τ.snd.nonneg yfk), zero_mul]
  rw [hsub_L] at hjensen
  linarith [hdiff_eq, hcond_red, hHτ_le_sum, hfilt_eq, hjensen, hlog_le]

/-- **Multi-cell Hash-Mask Equivocation Lemma**:
summing `hash_mask_cell_equivocation` over all cells `C = c` gives
`H(T_w | C) - H(B_w | F, C) ≤ n * hashSlack |T| b` whenever `F` is uniform independent of `(C, T_w, Z_w)`. -/
theorem hash_mask_cond_equivocation {C T : Type*}
    [Fintype C] [DecidableEq C] [Fintype T] [DecidableEq T] [Nonempty T]
    (b n : ℕ) (μ : FinDist (C × (Fin n → T) × (Fin n → Pad b))) :
    let νCT : FinDist ((Fin n → T) × C) := μ.map (fun x => (x.2.1, x.1))
    let νBFC : FinDist ((Fin n → Pad b) × (Fin n → Hash T b) × C) :=
      (μ.prod (FinDist.uniform (Fin n → Hash T b))).map
        (fun x => ((fun i => x.1.2.2 i + x.2 i (x.1.2.1 i)), (x.2, x.1.1)))
    Hcond νCT - Hcond νBFC ≤ (n : ℝ) * hashSlack (Fintype.card T) b := by
  intro νCT νBFC
  let Fset := Fin n → Hash T b
  let Tset := Fin n → T
  let Zset := Fin n → Pad b
  let ρF : FinDist Fset := FinDist.uniform Fset
  -- Express `Hcond νCT` and `Hcond νBFC` as expectations over `c : C` weighted by `μ.fst.p c`.
  have hνCT_snd : νCT.snd = μ.fst := by
    rw [← FinDist.map_snd_eq_snd, ← FinDist.map_fst_eq_fst, FinDist.map_map]; rfl
  have hνBFC_snd : νBFC.snd = ρF.prod μ.fst := by
    ext ⟨f, c⟩
    simp only [FinDist.snd, νBFC, FinDist.map, FinDist.prod]
    have hsum :
        (∑ y : Zset, ∑ x ∈ Finset.univ.filter
            (fun x : (C × Tset × Zset) × Fset =>
              ((fun i => x.1.2.2 i + x.2 i (x.1.2.1 i)), (x.2, x.1.1)) = (y, (f, c))),
            μ.p x.1 * ρF.p x.2) =
        ∑ x ∈ Finset.univ.filter (fun x : (C × Tset × Zset) × Fset => x.2 = f ∧ x.1.1 = c),
          μ.p x.1 * ρF.p x.2 := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Prod.mk.injEq]
        constructor
        · rintro ⟨_, _, hf, hc⟩; exact ⟨hf, hc⟩
        · rintro ⟨hf, hc⟩; exact ⟨fun i => x.1.2.2 i + x.2 i (x.1.2.1 i), rfl, hf, hc⟩
      · intro y₁ _ y₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hx1 hx2
        exact hne (hx1.1.symm.trans hx2.1)
    rw [hsum, Finset.sum_filter, Fintype.sum_prod_type]
    have hinner : ∀ x1 : C × Tset × Zset,
        (∑ f' : Fset, if f' = f ∧ x1.1 = c then μ.p x1 * ρF.p f' else 0) =
        if x1.1 = c then μ.p x1 * ρF.p f else 0 := by
      intro x1
      by_cases hc : x1.1 = c
      · simp only [hc, and_true, ↓reduceIte]
        exact sum_ite_eq_any f (fun f' => μ.p x1 * ρF.p f')
      · simp [hc]
    simp_rw [hinner, Fintype.sum_prod_type]
    trans (∑ c' : C, if c' = c then μ.fst.p c * ρF.p f else 0)
    · apply Finset.sum_congr rfl; intro c' _
      by_cases hc : c' = c
      · subst hc
        rw [if_pos rfl,
          Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => if_pos rfl))]
        simp only [FinDist.fst, Fintype.sum_prod_type, Finset.sum_mul]
        rfl
      · rw [if_neg hc]
        exact Finset.sum_eq_zero (fun _ _ => Finset.sum_eq_zero (fun _ _ => if_neg hc))
    · rw [sum_ite_eq_any c (fun _ => _), mul_comm]
  -- Expand `Hcond νBFC` over `(f, c)` grouped by `c`.
  have hBFC_split :
      Hcond νBFC = ∑ c : C, if h : 0 < μ.fst.p c then
        μ.fst.p c * Hcond
          (((μ.swap.condGivenSnd c h).prod ρF).map
            (fun x => ((fun i => x.1.2 i + x.2 i (x.1.1 i)), x.2))) else 0 := by
    rw [Hcond_eq_sum_condGivenSnd νBFC, Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl; intro c _
    by_cases hc : 0 < μ.fst.p c
    · rw [dif_pos hc]
      have hρF_pos : ∀ f : Fset, 0 < ρF.p f := fun _ => by
        simp [ρF, FinDist.uniform, Fintype.card_pos]
      have hν_pos : ∀ f : Fset, 0 < νBFC.snd.p (f, c) := fun f => by
        rw [hνBFC_snd]; exact mul_pos (hρF_pos f) hc
      let μc : FinDist (Tset × Zset) := μ.swap.condGivenSnd c hc
      let νc : FinDist (Zset × Fset) :=
        (μc.prod ρF).map (fun x => ((fun i => x.1.2 i + x.2 i (x.1.1 i)), x.2))
      have hνc_snd : νc.snd = ρF := by
        ext f
        simp only [FinDist.snd, νc, FinDist.map, FinDist.prod]
        have hsum :
            (∑ y : Zset, ∑ x ∈ Finset.univ.filter
                (fun x : (Tset × Zset) × Fset =>
                  ((fun i => x.1.2 i + x.2 i (x.1.1 i)), x.2) = (y, f)),
                μc.p x.1 * ρF.p x.2) =
            ∑ x ∈ Finset.univ.filter (fun x : (Tset × Zset) × Fset => x.2 = f),
              μc.p x.1 * ρF.p x.2 := by
          rw [← Finset.sum_biUnion]
          · congr 1; ext x
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Prod.mk.injEq]
            constructor
            · rintro ⟨_, _, hf⟩; exact hf
            · intro hf; exact ⟨fun i => x.1.2 i + x.2 i (x.1.1 i), rfl, hf⟩
          · intro y₁ _ y₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hx1 hx2
            exact hne (hx1.1.symm.trans hx2.1)
        rw [hsum, Finset.sum_filter, Fintype.sum_prod_type]
        simp_rw [sum_ite_eq_any f (fun f' => μc.p _ * ρF.p f')]
        rw [← Finset.sum_mul, μc.sum_eq_one, one_mul]
      rw [Hcond_eq_sum_condGivenSnd νc, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro f _
      have hfpos : 0 < νc.snd.p f := hνc_snd ▸ hρF_pos f
      rw [dif_pos (hν_pos f), dif_pos hfpos]
      have hcoeff : νBFC.snd.p (f, c) = μ.fst.p c * νc.snd.p f := by
        rw [hνBFC_snd, hνc_snd]; simp [FinDist.prod, mul_comm]
      rw [hcoeff, mul_assoc]
      congr 2
      congr 1
      -- Show `νBFC.condGivenSnd (f, c) _ = νc.condGivenSnd f _`.
      ext y
      simp only [FinDist.condGivenSnd]
      rw [hcoeff]
      have hnum : νBFC.p (y, (f, c)) = μ.fst.p c * νc.p (y, f) := by
        simp only [νBFC, νc, FinDist.map, FinDist.prod, μc, FinDist.condGivenSnd]
        have hsnd_eq : μ.swap.snd.p c = μ.fst.p c := rfl
        rw [hsnd_eq]
        simp only [FinDist.swap, FinDist.mapEquiv, Equiv.prodComm_symm, Equiv.prodComm_apply,
          Prod.swap_prod_mk]
        rw [Finset.mul_sum]
        -- Both sides sum `μ.p (c, tz) * ρF.p f` over `tz` with `tz.2 + f(tz.1) = y`.
        rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
        have hl : ∀ c' : C,
            (∑ tz : Tset × Zset, ∑ f' : Fset,
              if ((fun i => tz.2 i + f' i (tz.1 i)), (f', c')) = (y, (f, c))
              then μ.p (c', tz) * ρF.p f' else 0) =
            if c' = c then ∑ tz : Tset × Zset,
              if (fun i => tz.2 i + f i (tz.1 i)) = y then μ.p (c, tz) * ρF.p f else 0 else 0 := by
          intro c'
          by_cases hcc : c' = c
          · subst hcc
            rw [if_pos rfl]
            apply Finset.sum_congr rfl; intro tz _
            have hcongr : ∀ f' : Fset,
                (if ((fun i => tz.2 i + f' i (tz.1 i)), (f', c')) = (y, (f, c'))
                  then μ.p (c', tz) * ρF.p f' else 0) =
                if f' = f then (if (fun i => tz.2 i + f i (tz.1 i)) = y
                  then μ.p (c', tz) * ρF.p f else 0) else 0 := by
              intro f'
              by_cases hff : f' = f
              · subst hff; simp
              · simp [hff]
            simp_rw [hcongr]
            exact sum_ite_eq_any f (fun _ => _)
          · rw [if_neg hcc]
            exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hcc]
        have hstepL :
            (∑ c' : C, ∑ tz : Tset × Zset, ∑ f' : Fset,
              if ((fun i => tz.2 i + f' i (tz.1 i)), (f', c')) = (y, (f, c))
              then μ.p (c', tz) * ρF.p f' else 0) =
            ∑ tz : Tset × Zset,
              if (fun i => tz.2 i + f i (tz.1 i)) = y then μ.p (c, tz) * ρF.p f else 0 := by
          simp_rw [hl]
          exact sum_ite_eq_any c (fun _ => _)
        have hstepR :
            (∑ tz : Tset × Zset, ∑ f' : Fset,
              μ.fst.p c * (if ((fun i => tz.2 i + f' i (tz.1 i)), f') = (y, f)
                then μ.p (c, tz) / μ.fst.p c * ρF.p f' else 0)) =
            ∑ tz : Tset × Zset,
              if (fun i => tz.2 i + f i (tz.1 i)) = y then μ.p (c, tz) * ρF.p f else 0 := by
          apply Finset.sum_congr rfl; intro tz _
          have hcongr : ∀ f' : Fset,
              μ.fst.p c * (if ((fun i => tz.2 i + f' i (tz.1 i)), f') = (y, f)
                then μ.p (c, tz) / μ.fst.p c * ρF.p f' else 0) =
              if f' = f then (if (fun i => tz.2 i + f i (tz.1 i)) = y
                then μ.p (c, tz) * ρF.p f else 0) else 0 := by
            intro f'
            by_cases hff : f' = f
            · subst hff
              by_cases hy : (fun i => tz.2 i + f' i (tz.1 i)) = y
              · simp only [Prod.mk.injEq, and_true, if_pos hy, ↓reduceIte]
                field_simp [hc.ne']
              · simp [hy]
            · simp [hff]
          simp_rw [hcongr]
          exact sum_ite_eq_any f (fun _ => _)
        -- Match the nested `Fintype.sum_prod_type` form.
        calc _ = ∑ c' : C, ∑ tz : Tset × Zset, ∑ f' : Fset,
                  if ((fun i => tz.2 i + f' i (tz.1 i)), (f', c')) = (y, (f, c))
                  then μ.p (c', tz) * ρF.p f' else 0 := rfl
          _ = ∑ tz : Tset × Zset,
                if (fun i => tz.2 i + f i (tz.1 i)) = y then μ.p (c, tz) * ρF.p f else 0 := hstepL
          _ = ∑ tz : Tset × Zset, ∑ f' : Fset,
                μ.fst.p c * (if ((fun i => tz.2 i + f' i (tz.1 i)), f') = (y, f)
                  then μ.p (c, tz) / μ.fst.p c * ρF.p f' else 0) := hstepR.symm
          _ = _ := by
                conv_rhs => rw [Fintype.sum_prod_type]
                apply Finset.sum_congr rfl; intro tz _
                apply Finset.sum_congr rfl; intro f' _
                split_ifs <;> ring
      rw [hnum]
      field_simp [hc.ne', hfpos.ne']
    · rw [dif_neg hc]
      apply Finset.sum_eq_zero; intro f _
      have h0 : ¬ 0 < νBFC.snd.p (f, c) := by
        rw [hνBFC_snd]
        simp only [FinDist.prod]
        have hc0 : μ.fst.p c = 0 := le_antisymm (not_lt.1 hc) (μ.fst.nonneg c)
        simp [hc0]
      rw [dif_neg h0]
  -- Expand `Hcond νCT` over `c` and apply `hash_mask_cell_equivocation` on each positive cell.
  rw [Hcond_eq_sum_condGivenSnd νCT, hBFC_split, ← Finset.sum_sub_distrib]
  have hsum_bound :
      (∑ c : C,
        ((if h : 0 < νCT.snd.p c then νCT.snd.p c * H (νCT.condGivenSnd c h) else 0) -
        (if h : 0 < μ.fst.p c then μ.fst.p c * Hcond
          (((μ.swap.condGivenSnd c h).prod ρF).map
            (fun x => ((fun i => x.1.2 i + x.2 i (x.1.1 i)), x.2))) else 0))) ≤
      ∑ c : C, μ.fst.p c * ((n : ℝ) * hashSlack (Fintype.card T) b) := by
    apply Finset.sum_le_sum; intro c _
    have hsnd : νCT.snd.p c = μ.fst.p c := congrFun (congrArg FinDist.p hνCT_snd) c
    by_cases hc : 0 < μ.fst.p c
    · have hc1 : 0 < νCT.snd.p c := hsnd ▸ hc
      rw [dif_pos hc1, dif_pos hc, hsnd, ← mul_sub]
      let μc : FinDist (Tset × Zset) := μ.swap.condGivenSnd c hc
      have hcond_eq : νCT.condGivenSnd c hc1 = μc.fst := by
        ext t
        simp only [FinDist.condGivenSnd, FinDist.fst, μc]
        rw [hsnd]
        have hsnd_eq : μ.swap.snd.p c = μ.fst.p c := rfl
        rw [hsnd_eq, ← Finset.sum_div]
        congr 1
        simp only [νCT, FinDist.map, FinDist.swap, FinDist.mapEquiv,
          Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk]
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        trans (∑ c' : C, if c' = c then ∑ z : Zset, μ.p (c, (t, z)) else 0)
        · apply Finset.sum_congr rfl; intro c' _
          by_cases hcc : c' = c
          · subst hcc
            rw [if_pos rfl, Fintype.sum_prod_type]
            trans (∑ t' : Tset, if t' = t then ∑ z : Zset, μ.p (c', (t, z)) else 0)
            · apply Finset.sum_congr rfl; intro t' _
              by_cases htt : t' = t
              · subst htt
                rw [if_pos rfl]
                exact Finset.sum_congr rfl (fun _ _ => if_pos rfl)
              · rw [if_neg htt]
                exact Finset.sum_eq_zero (fun _ _ => if_neg (fun h => htt (congrArg Prod.fst h)))
            · exact sum_ite_eq_any t (fun _ => _)
          · rw [if_neg hcc]
            exact Finset.sum_eq_zero (fun _ _ => if_neg (fun h => hcc (congrArg Prod.snd h)))
        · exact sum_ite_eq_any c (fun _ => _)
      rw [hcond_eq]
      exact mul_le_mul_of_nonneg_left (hash_mask_cell_equivocation b n μc) hc.le
    · have hc1 : ¬ 0 < νCT.snd.p c := hsnd ▸ hc
      rw [dif_neg hc1, dif_neg hc, sub_self]
      exact mul_nonneg (μ.fst.nonneg c)
        (mul_nonneg (Nat.cast_nonneg n) (hashSlack_nonneg Fintype.card_pos))
  calc _ ≤ ∑ c : C, μ.fst.p c * ((n : ℝ) * hashSlack (Fintype.card T) b) := hsum_bound
    _ = (∑ c : C, μ.fst.p c) * ((n : ℝ) * hashSlack (Fintype.card T) b) := by rw [← Finset.sum_mul]
    _ = (n : ℝ) * hashSlack (Fintype.card T) b := by rw [μ.fst.sum_eq_one, one_mul]

/-! ### Whole-Word Hash-Mask Converse Theorem -/

/-- One-arm information bound for `hashMaskDMBC` (§6.1):
given any `n`-use code with uniform independent messages, Receiver 1's mutual information satisfies
`I(M₁; O₁) ≤ n * (b₁ + κ₁) + I(M₁; V₁, T₁) - H(T₁ | V₁)`. -/
theorem hashMask_arm_info_bound {M1 V T : Type*}
    [Fintype M1] [DecidableEq M1] [Fintype V] [DecidableEq V]
    [Fintype T] [DecidableEq T] [Nonempty T]
    (b n : ℕ) (μ : FinDist (M1 × (Fin n → V) × (Fin n → T) × (Fin n → Pad b))) :
    let Fset := Fin n → Hash T b
    let νO : FinDist (M1 × (Fin n → V) × Fset × (Fin n → Pad b)) :=
      (μ.prod (FinDist.uniform Fset)).map
        (fun x => (x.1.1, (x.1.2.1, (x.2, fun i => x.1.2.2.2 i + x.2 i (x.1.2.2.1 i)))))
    let μMVT : FinDist (M1 × (Fin n → V) × (Fin n → T)) :=
      μ.map (fun x => (x.1, (x.2.1, x.2.2.1)))
    let μTV : FinDist ((Fin n → T) × (Fin n → V)) :=
      μ.map (fun x => (x.2.2.1, x.2.1))
    MI νO ≤ (n : ℝ) * ((b : ℝ) + hashSlack (Fintype.card T) b) + MI μMVT - Hcond μTV := by
  intro Fset νO μMVT μTV
  let ρF : FinDist Fset := FinDist.uniform Fset
  let ω := μ.prod ρF
  let Bw : (M1 × (Fin n → V) × (Fin n → T) × (Fin n → Pad b)) × Fset → (Fin n → Pad b) :=
    fun x i => x.1.2.2.2 i + x.2 i (x.1.2.2.1 i)
  -- Marginal distributions extracted from `ω`.
  let μMV : FinDist (M1 × (Fin n → V)) := μ.map (fun x => (x.1, x.2.1))
  let μV : FinDist (Fin n → V) := μ.map (fun x => x.2.1)
  let μM : FinDist M1 := μ.map (fun x => x.1)
  let μVF : FinDist ((Fin n → V) × Fset) := μV.prod ρF
  let μMVF : FinDist ((M1 × (Fin n → V)) × Fset) := μMV.prod ρF
  let μBVF : FinDist ((Fin n → Pad b) × (Fin n → V) × Fset) :=
    ω.map (fun x => (Bw x, (x.1.2.1, x.2)))
  let μBMVF : FinDist ((Fin n → Pad b) × Fset × (M1 × (Fin n → V))) :=
    ω.map (fun x => (Bw x, (x.2, (x.1.1, x.1.2.1))))
  let μTMV : FinDist ((Fin n → T) × (M1 × (Fin n → V))) :=
    μ.map (fun x => (x.2.2.1, (x.1, x.2.1)))
  -- Key entropy identifications.
  have hO_fst : νO.fst = μM := by
    rw [← FinDist.map_fst_eq_fst, FinDist.map_map]
    have : μ.map Prod.fst = ω.map (fun x => x.1.1) := by
      ext m
      simp only [FinDist.map, ω, FinDist.prod, Finset.sum_filter]
      conv_rhs => rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro x _
      by_cases hm : x.1 = m
      · simp [hm, ← Finset.mul_sum, ρF.sum_eq_one]
      · simp [hm]
    exact this.symm
  have hO_snd : H νO.snd = H μBVF := by
    have hmap : νO.snd = μBVF.mapEquiv
        ((Equiv.prodAssoc (Fin n → Pad b) (Fin n → V) Fset).symm.trans
          ((Equiv.prodCongr (Equiv.prodComm (Fin n → Pad b) (Fin n → V)) (Equiv.refl Fset)).trans
            ((Equiv.prodAssoc (Fin n → V) (Fin n → Pad b) Fset).trans
              (Equiv.prodCongr (Equiv.refl (Fin n → V)) (Equiv.prodComm (Fin n → Pad b) Fset))))) := by
      rw [← FinDist.map_snd_eq_snd, ← FinDist.map_equiv_eq_mapEquiv, FinDist.map_map, FinDist.map_map]
      rfl
    rw [hmap, H_mapEquiv]
  have hO_full : H νO = H μBMVF := by
    have hmap : νO = μBMVF.mapEquiv
        (((Equiv.prodComm (Fin n → Pad b) (Fset × M1 × (Fin n → V))).trans
          ((Equiv.prodAssoc Fset (M1 × (Fin n → V)) (Fin n → Pad b)).trans
            ((Equiv.prodCongr (Equiv.refl Fset) (Equiv.prodAssoc M1 (Fin n → V) (Fin n → Pad b))).trans
              ((Equiv.prodAssoc Fset M1 ((Fin n → V) × (Fin n → Pad b))).symm.trans
                ((Equiv.prodCongr (Equiv.prodComm Fset M1) (Equiv.refl _)).trans
                  ((Equiv.prodAssoc M1 Fset ((Fin n → V) × (Fin n → Pad b))).trans
                    (Equiv.prodCongr (Equiv.refl M1)
                      ((Equiv.prodAssoc Fset (Fin n → V) (Fin n → Pad b)).symm.trans
                        ((Equiv.prodCongr (Equiv.prodComm Fset (Fin n → V)) (Equiv.refl _)).trans
                          (Equiv.prodAssoc (Fin n → V) Fset (Fin n → Pad b)))))))))))) := by
      rw [← FinDist.map_equiv_eq_mapEquiv, FinDist.map_map]; rfl
    rw [hmap, H_mapEquiv]
  have hBVF_snd : μBVF.snd = μVF := by
    ext ⟨v, f⟩
    simp only [FinDist.snd, μBVF, μVF, μV, FinDist.map, FinDist.prod, ω]
    have hsum :
        (∑ y : Fin n → Pad b, ∑ x ∈ Finset.univ.filter
            (fun x : (M1 × (Fin n → V) × (Fin n → T) × (Fin n → Pad b)) × Fset =>
              (Bw x, (x.1.2.1, x.2)) = (y, (v, f))),
            μ.p x.1 * ρF.p x.2) =
        ∑ x ∈ Finset.univ.filter
            (fun x : (M1 × (Fin n → V) × (Fin n → T) × (Fin n → Pad b)) × Fset =>
              x.1.2.1 = v ∧ x.2 = f),
            μ.p x.1 * ρF.p x.2 := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Prod.mk.injEq]
        constructor
        · rintro ⟨_, _, hv, hf⟩; exact ⟨hv, hf⟩
        · rintro ⟨hv, hf⟩; exact ⟨Bw x, rfl, hv, hf⟩
      · intro y₁ _ y₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hx1 hx2
        exact hne (hx1.1.symm.trans hx2.1)
    rw [hsum, Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro x _
    by_cases hv : x.2.1 = v
    · simp only [hv, true_and, ↓reduceIte]
      exact sum_ite_eq_any f (fun f' => μ.p x * ρF.p f')
    · simp [hv]
  have hBMVF_snd : H μBMVF.snd = H μMVF := by
    have hswap : μBMVF.snd = μMVF.swap := by
      ext ⟨f, mv⟩
      simp only [FinDist.snd, FinDist.swap, FinDist.mapEquiv, Equiv.prodComm_symm,
        Equiv.prodComm_apply, Prod.swap_prod_mk, μBMVF, μMVF, μMV, FinDist.map, FinDist.prod, ω]
      have hsum :
          (∑ y : Fin n → Pad b, ∑ x ∈ Finset.univ.filter
              (fun x : (M1 × (Fin n → V) × (Fin n → T) × (Fin n → Pad b)) × Fset =>
                (Bw x, (x.2, (x.1.1, x.1.2.1))) = (y, (f, mv))),
              μ.p x.1 * ρF.p x.2) =
          ∑ x ∈ Finset.univ.filter
              (fun x : (M1 × (Fin n → V) × (Fin n → T) × (Fin n → Pad b)) × Fset =>
                x.2 = f ∧ (x.1.1, x.1.2.1) = mv),
              μ.p x.1 * ρF.p x.2 := by
        rw [← Finset.sum_biUnion]
        · congr 1; ext x
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Prod.mk.injEq]
          constructor
          · rintro ⟨_, _, hf, hmv⟩; exact ⟨hf, hmv⟩
          · rintro ⟨hf, hmv⟩; exact ⟨Bw x, rfl, hf, hmv⟩
        · intro y₁ _ y₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hx1 hx2
          exact hne (hx1.1.symm.trans hx2.1)
      rw [hsum, Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro x _
      by_cases hmv : (x.1, x.2.1) = mv
      · simp only [hmv, and_true, ↓reduceIte]
        exact sum_ite_eq_any f (fun f' => μ.p x * ρF.p f')
      · simp [hmv]
    rw [hswap, H_swap]
  -- Algebraic expansion:
  -- `MI νO = (H μM + H μV - H μMV) + Hcond μBVF - Hcond μBMVF`.
  have hMI_expand : MI νO = (H μM + H μV - H μMV) + Hcond μBVF - Hcond μBMVF := by
    unfold MI Hcond
    rw [hO_fst, hO_snd, hO_full, hBVF_snd, hBMVF_snd, H_prod, H_prod]
    ring
  -- Bound 1: `Hcond μBVF ≤ H μBVF.fst ≤ n * b`.
  have h1 : Hcond μBVF ≤ (n : ℝ) * (b : ℝ) := by
    calc Hcond μBVF ≤ H μBVF.fst := Hcond_le_H_fst μBVF
      _ ≤ Real.logb 2 (Fintype.card (Fin n → Pad b) : ℝ) := H_le_logb_card_univ _
      _ = (n : ℝ) * (b : ℝ) := by
            rw [Fintype.card_fun, Fintype.card_fin, card_pad, ← pow_mul, Nat.cast_pow,
              Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
              Nat.cast_mul, mul_comm]
  -- Bound 2: `Hcond μTMV - Hcond μBMVF ≤ n * hashSlack |T| b`.
  have h2 : Hcond μTMV - Hcond μBMVF ≤ (n : ℝ) * hashSlack (Fintype.card T) b := by
    let μ' : FinDist ((M1 × (Fin n → V)) × (Fin n → T) × (Fin n → Pad b)) :=
      μ.map (fun x => ((x.1, x.2.1), (x.2.2.1, x.2.2.2)))
    have hcell := hash_mask_cond_equivocation b n μ'
    dsimp only at hcell
    have hCT_eq : μ'.map (fun x => (x.2.1, x.1)) = μTMV := by
      rw [FinDist.map_map]; rfl
    have hBFC_eq :
        (μ'.prod ρF).map (fun x => ((fun i => x.1.2.2 i + x.2 i (x.1.2.1 i)), (x.2, x.1.1))) =
          μBMVF := by
      ext ⟨y, f, mv⟩
      simp only [FinDist.map, FinDist.prod, μ', μBMVF, ω, Bw]
      rw [Finset.sum_filter, Finset.sum_filter]
      conv_lhs => rw [Fintype.sum_prod_type]
      conv_rhs => rw [Fintype.sum_prod_type]
      dsimp only
      -- Push the fiberwise sum over `μ'`.
      conv_rhs =>
        rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
          (g := fun x : M1 × (Fin n → V) × (Fin n → T) × (Fin n → Pad b) =>
            ((x.1, x.2.1), (x.2.2.1, x.2.2.2)))
          (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl; intro x' _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro f' _
      by_cases hcond : ((fun i => x'.2.2 i + f' i (x'.2.1 i)), (f', x'.1)) = (y, (f, mv))
      · rw [if_pos hcond, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro x hx
        have hxeq := (Finset.mem_filter.1 hx).2
        have hcondx : ((fun i => x.2.2.2 i + f' i (x.2.2.1 i)), (f', (x.1, x.2.1))) = (y, (f, mv)) := by
          have h1 : (x.1, x.2.1) = x'.1 := congrArg Prod.fst hxeq
          have h2 : x.2.2.1 = x'.2.1 := congrArg (fun p => p.2.1) hxeq
          have h3 : x.2.2.2 = x'.2.2 := congrArg (fun p => p.2.2) hxeq
          rw [h1, h2, h3]; exact hcond
        rw [if_pos hcondx]
      · rw [if_neg hcond]
        apply Eq.symm
        apply Finset.sum_eq_zero; intro x hx
        have hxeq := (Finset.mem_filter.1 hx).2
        have h1 : (x.1, x.2.1) = x'.1 := congrArg Prod.fst hxeq
        have h2 : x.2.2.1 = x'.2.1 := congrArg (fun p => p.2.1) hxeq
        have h3 : x.2.2.2 = x'.2.2 := congrArg (fun p => p.2.2) hxeq
        rw [h1, h2, h3, if_neg hcond]
    dsimp only [ρF, Fset] at hBFC_eq
    rw [← hCT_eq, ← hBFC_eq]
    convert hcell
  -- Exact identity: `(H μM + H μV - H μMV) - Hcond μTMV = MI μMVT - Hcond μTV`.
  have hid : (H μM + H μV - H μMV) - Hcond μTMV = MI μMVT - Hcond μTV := by
    unfold MI Hcond
    have hTMV_H : H μTMV = H μMVT := by
      have hmap : μTMV = μMVT.mapEquiv
          ((Equiv.prodAssoc M1 (Fin n → V) (Fin n → T)).symm.trans
            (Equiv.prodComm (M1 × (Fin n → V)) (Fin n → T))) := by
        rw [← FinDist.map_equiv_eq_mapEquiv, FinDist.map_map]; rfl
      rw [hmap, H_mapEquiv]
    have hTMV_snd : μTMV.snd = μMV := by
      rw [← FinDist.map_snd_eq_snd, FinDist.map_map]; rfl
    have hMVT_fst : μMVT.fst = μM := by
      rw [← FinDist.map_fst_eq_fst, FinDist.map_map]; rfl
    have hMVT_snd : H μMVT.snd = H μTV := by
      have hmap : μMVT.snd = μTV.swap := by
        rw [FinDist.swap, ← FinDist.map_snd_eq_snd, ← FinDist.map_equiv_eq_mapEquiv,
          FinDist.map_map, FinDist.map_map]
        rfl
      rw [hmap, H_swap]
    have hTV_snd : μTV.snd = μV := by
      rw [← FinDist.map_snd_eq_snd, FinDist.map_map]; rfl
    rw [hTMV_H, hTMV_snd, hMVT_fst, hMVT_snd, hTV_snd]
    ring
  linarith

/-- **Whole-Word Hash-Mask Converse** (§6.1 / broadcast core §6):
for any Boolean free game `H` with `Nonempty (WinQuad H)` and pad widths `b₁, b₂ : ℕ`,
`SumCapacity (hashMaskDMBC H b₁ b₂) ≤ (b₁ + b₂) + log₂ (H.qA * H.qB) + log₂ (boolRoot H) + κ₁ + κ₂`. -/
theorem hashMaskDMBC_sumCapacity_le (H : BoolFreeGame) [Nonempty (WinQuad H)] (b₁ b₂ : ℕ) :
    SumCapacity (hashMaskDMBC H b₁ b₂) ≤
      ((b₁ + b₂ : ℕ) : ℝ) + Real.logb 2 ((H.qA * H.qB : ℕ) : ℝ) +
        Real.logb 2 (boolRoot H) + hashSlack H.aA b₁ + hashSlack H.aB b₂ := by
  haveI : Nonempty (Fin H.aA) := ⟨⟨0, H.haA⟩⟩
  haveI : Nonempty (Fin H.aB) := ⟨⟨0, H.haB⟩⟩
  haveI : Nonempty (HMInput H b₁ b₂) := ⟨(Classical.arbitrary _, 0, 0)⟩
  let W := hashMaskDMBC H b₁ b₂
  let U : ℝ := ((b₁ + b₂ : ℕ) : ℝ) + Real.logb 2 ((H.qA * H.qB : ℕ) : ℝ) +
    Real.logb 2 (boolRoot H) + hashSlack H.aA b₁ + hashSlack H.aB b₂
  apply sumCapacity_le_of_forall W U
  intro R hR
  by_contra hgt
  push_neg at hgt
  let δ : ℝ := R.1 + R.2 - U
  have hδ : 0 < δ := sub_pos.2 hgt
  let M : ℝ := R.1 + R.2 + 4
  have hM : 0 < M := by linarith [hR.1, hR.2.1]
  let ε : ℝ := min (1 / 2) (δ / (2 * M))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  have hεM : ε * M ≤ δ / 2 := by
    have hle : ε ≤ δ / (2 * M) := min_le_right _ _
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * M)).1 hle
    linarith
  obtain ⟨N₀, hN₀⟩ := hR.2.2 ε hε_pos
  let n : ℕ := max (max N₀ 1) (Nat.ceil (2 / ε) + 1)
  have hn_N₀ : N₀ ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hn_pos : 0 < n := lt_of_lt_of_le (by omega) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn_pos
  have h2n_le : 2 / (n : ℝ) ≤ ε := by
    have h1 : (2 / ε : ℝ) ≤ (n : ℝ) := by
      have ha : (2 / ε : ℝ) ≤ (Nat.ceil (2 / ε) : ℝ) := Nat.le_ceil _
      have hb : (Nat.ceil (2 / ε) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Nat.le_succ _).trans (le_max_right _ _)
      linarith
    rw [div_le_iff₀ hn_r]
    have := (div_le_iff₀ hε_pos).1 h1
    linarith
  obtain ⟨A, B, C, hA, hB, hAR, hBR, herr⟩ := hN₀ n hn_N₀ hn_pos
  haveI : Nonempty (Fin A) := ⟨⟨0, hA⟩⟩
  haveI : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
  -- Uniform independent message law `(M₁, M₂) ~ Unif(Fin A × Fin B)`.
  let μMsg : FinDist (Fin A × Fin B) := (FinDist.uniform (Fin A)).prod (FinDist.uniform (Fin B))
  let encG0 : Fin A × Fin B → (Fin n → WinQuad H) := fun m i => (C.enc m.1 m.2 i).1
  let encZ1 : Fin A × Fin B → (Fin n → Pad b₁) := fun m i => (C.enc m.1 m.2 i).2.1
  let encZ2 : Fin A × Fin B → (Fin n → Pad b₂) := fun m i => (C.enc m.1 m.2 i).2.2
  -- Joint laws for Arm 1 and Arm 2.
  let μ1 : FinDist (Fin A × (Fin n → Fin H.qA) × (Fin n → Fin H.aA) × (Fin n → Pad b₁)) :=
    μMsg.map (fun m => (m.1, (wordVA (encG0 m), (wordTA (encG0 m), encZ1 m))))
  let μ2 : FinDist (Fin B × (Fin n → Fin H.qB) × (Fin n → Fin H.aB) × (Fin n → Pad b₂)) :=
    μMsg.map (fun m => (m.2, (wordVB (encG0 m), (wordTB (encG0 m), encZ2 m))))
  let Fset1 := Fin n → Hash (Fin H.aA) b₁
  let Fset2 := Fin n → Hash (Fin H.aB) b₂
  let νO1 : FinDist (Fin A × (Fin n → Fin H.qA) × Fset1 × (Fin n → Pad b₁)) :=
    (μ1.prod (FinDist.uniform Fset1)).map
      (fun x => (x.1.1, (x.1.2.1, (x.2, fun i => x.1.2.2.2 i + x.2 i (x.1.2.2.1 i)))))
  let νO2 : FinDist (Fin B × (Fin n → Fin H.qB) × Fset2 × (Fin n → Pad b₂)) :=
    (μ2.prod (FinDist.uniform Fset2)).map
      (fun x => (x.1.1, (x.1.2.1, (x.2, fun i => x.1.2.2.2 i + x.2 i (x.1.2.2.1 i)))))
  -- Apply `hashMask_arm_info_bound` to both arms.
  have harm1 := hashMask_arm_info_bound b₁ n μ1
  have harm2 := hashMask_arm_info_bound b₂ n μ2
  dsimp only at harm1 harm2
  rw [Fintype.card_fin] at harm1 harm2
  -- Relate `νO1` and `νO2` to the code's actual decoding error via equivalences on `Fin n → HMOutY/Z`.
  let eOut1 : ((Fin n → Fin H.qA) × Fset1 × (Fin n → Pad b₁)) ≃ (Fin n → HMOutY H b₁) :=
    { toFun := fun o i => (o.1 i, (o.2.1 i, o.2.2 i))
      invFun := fun y => (fun i => (y i).1, (fun i => (y i).2.1, fun i => (y i).2.2))
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun y => by funext i; rfl }
  let eOut2 : ((Fin n → Fin H.qB) × Fset2 × (Fin n → Pad b₂)) ≃ (Fin n → HMOutZ H b₂) :=
    { toFun := fun o i => (o.1 i, (o.2.1 i, o.2.2 i))
      invFun := fun z => (fun i => (z i).1, (fun i => (z i).2.1, fun i => (z i).2.2))
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun z => by funext i; rfl }
  -- Verify that `νO1.p (a, o)` matches `(1/(A*B)) * ∑ b, W.probYWord (C.enc a b) (eOut1 o)`.
  have hνO1_p : ∀ a o,
      νO1.p (a, o) = (1 / ((A : ℝ) * (B : ℝ))) * ∑ b : Fin B, W.probYWord (C.enc a b) (eOut1 o) := by
    intro a o
    simp only [νO1, μ1, FinDist.map, FinDist.prod, μMsg, FinDist.uniform, Fintype.card_fin]
    -- Collapse the pushforward through `μ1`.
    have hcollapse :
        (∑ x ∈ Finset.univ.filter (fun x :
            (Fin A × (Fin n → Fin H.qA) × (Fin n → Fin H.aA) × (Fin n → Pad b₁)) × Fset1 =>
            (x.1.1, (x.1.2.1, (x.2, fun i => x.1.2.2.2 i + x.2 i (x.1.2.2.1 i)))) = (a, o)),
          (∑ m ∈ Finset.univ.filter (fun m : Fin A × Fin B =>
              (m.1, (wordVA (encG0 m), (wordTA (encG0 m), encZ1 m))) = x.1),
            ((A : ℝ)⁻¹ * (B : ℝ)⁻¹)) * (Fintype.card Fset1 : ℝ)⁻¹) =
        ∑ m : Fin A × Fin B,
          if m.1 = a ∧ wordVA (encG0 m) = o.1 ∧
             (fun i => encZ1 m i + o.2.1 i (wordTA (encG0 m) i)) = o.2.2
          then ((A : ℝ)⁻¹ * (B : ℝ)⁻¹) * (Fintype.card Fset1 : ℝ)⁻¹ else 0 := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun m : Fin A × Fin B => (m.1, (wordVA (encG0 m), (wordTA (encG0 m), encZ1 m))))
        (fun _ _ => Finset.mem_univ _)
        (f := fun m =>
          if m.1 = a ∧ wordVA (encG0 m) = o.1 ∧
             (fun i => encZ1 m i + o.2.1 i (wordTA (encG0 m) i)) = o.2.2
          then ((A : ℝ)⁻¹ * (B : ℝ)⁻¹) * (Fintype.card Fset1 : ℝ)⁻¹ else 0)
      rw [← hfib]
      apply Finset.sum_congr rfl; intro x1 _
      have hsum_f :
          (∑ f : Fset1,
            if (x1.1, (x1.2.1, (f, fun i => x1.2.2.2 i + f i (x1.2.2.1 i)))) = (a, o)
            then (∑ m ∈ Finset.univ.filter (fun m : Fin A × Fin B =>
                (m.1, (wordVA (encG0 m), (wordTA (encG0 m), encZ1 m))) = x1),
              ((A : ℝ)⁻¹ * (B : ℝ)⁻¹)) * (Fintype.card Fset1 : ℝ)⁻¹ else 0) =
          if x1.1 = a ∧ x1.2.1 = o.1 ∧ (fun i => x1.2.2.2 i + o.2.1 i (x1.2.2.1 i)) = o.2.2
          then (∑ m ∈ Finset.univ.filter (fun m : Fin A × Fin B =>
              (m.1, (wordVA (encG0 m), (wordTA (encG0 m), encZ1 m))) = x1),
            ((A : ℝ)⁻¹ * (B : ℝ)⁻¹)) * (Fintype.card Fset1 : ℝ)⁻¹ else 0 := by
        have hcongr : ∀ f : Fset1,
            (if (x1.1, (x1.2.1, (f, fun i => x1.2.2.2 i + f i (x1.2.2.1 i)))) = (a, o)
              then (∑ m ∈ Finset.univ.filter (fun m : Fin A × Fin B =>
                  (m.1, (wordVA (encG0 m), (wordTA (encG0 m), encZ1 m))) = x1),
                ((A : ℝ)⁻¹ * (B : ℝ)⁻¹)) * (Fintype.card Fset1 : ℝ)⁻¹ else 0) =
            if f = o.2.1 then
              (if x1.1 = a ∧ x1.2.1 = o.1 ∧ (fun i => x1.2.2.2 i + o.2.1 i (x1.2.2.1 i)) = o.2.2
                then (∑ m ∈ Finset.univ.filter (fun m : Fin A × Fin B =>
                    (m.1, (wordVA (encG0 m), (wordTA (encG0 m), encZ1 m))) = x1),
                  ((A : ℝ)⁻¹ * (B : ℝ)⁻¹)) * (Fintype.card Fset1 : ℝ)⁻¹ else 0)
            else 0 := by
          intro f
          by_cases hf : f = o.2.1
          · subst hf
            rcases o with ⟨ov, of, oy⟩
            simp only [Prod.mk.injEq, true_and, ↓reduceIte]
          · rcases o with ⟨ov, of, oy⟩
            simp [hf]
        simp_rw [hcongr]
        exact sum_ite_eq_any o.2.1 (fun _ => _)
      rw [hsum_f]
      by_cases hc : x1.1 = a ∧ x1.2.1 = o.1 ∧ (fun i => x1.2.2.2 i + o.2.1 i (x1.2.2.1 i)) = o.2.2
      · rw [if_pos hc, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro m hm
        have hm' := (Finset.mem_filter.1 hm).2
        have h1 : m.1 = x1.1 := congrArg Prod.fst hm'
        have h2 : wordVA (encG0 m) = x1.2.1 := congrArg (fun p => p.2.1) hm'
        have h3 : wordTA (encG0 m) = x1.2.2.1 := congrArg (fun p => p.2.2.1) hm'
        have h4 : encZ1 m = x1.2.2.2 := congrArg (fun p => p.2.2.2) hm'
        rw [h1, h2, h3, h4, if_pos hc]
      · rw [if_neg hc]
        apply Eq.symm
        apply Finset.sum_eq_zero; intro m hm
        have hm' := (Finset.mem_filter.1 hm).2
        have h1 : m.1 = x1.1 := congrArg Prod.fst hm'
        have h2 : wordVA (encG0 m) = x1.2.1 := congrArg (fun p => p.2.1) hm'
        have h3 : wordTA (encG0 m) = x1.2.2.1 := congrArg (fun p => p.2.2.1) hm'
        have h4 : encZ1 m = x1.2.2.2 := congrArg (fun p => p.2.2.2) hm'
        rw [h1, h2, h3, h4, if_neg hc]
    rw [hcollapse, Fintype.sum_prod_type]
    have ha_only : ∀ a' : Fin A,
        (∑ b : Fin B,
          if a' = a ∧ wordVA (encG0 (a', b)) = o.1 ∧
             (fun i => encZ1 (a', b) i + o.2.1 i (wordTA (encG0 (a', b)) i)) = o.2.2
          then ((A : ℝ)⁻¹ * (B : ℝ)⁻¹) * (Fintype.card Fset1 : ℝ)⁻¹ else 0) =
        if a' = a then
          (1 / ((A : ℝ) * (B : ℝ))) * ∑ b : Fin B, W.probYWord (C.enc a b) (eOut1 o) else 0 := by
      intro a'
      by_cases haa : a' = a
      · subst haa
        rw [if_pos rfl, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b _
        have hW : W.probYWord (C.enc a' b) (eOut1 o) =
            if wordVA (encG0 (a', b)) = o.1 ∧
               (fun i => encZ1 (a', b) i + o.2.1 i (wordTA (encG0 (a', b)) i)) = o.2.2
            then (Fintype.card Fset1 : ℝ)⁻¹ else 0 := by
          change (∏ i : Fin n, ((hashMaskDMBC H b₁ b₂).W_Y (C.enc a' b i) (eOut1 o i) : ℝ)) = _
          dsimp only [hashMaskDMBC, eOut1, Equiv.coe_fn_mk]
          by_cases hcond : wordVA (encG0 (a', b)) = o.1 ∧
              (fun i => encZ1 (a', b) i + o.2.1 i (wordTA (encG0 (a', b)) i)) = o.2.2
          · rw [if_pos hcond]
            trans (∏ _i : Fin n, (Fintype.card (Hash (Fin H.aA) b₁) : ℝ)⁻¹)
            · apply Finset.prod_congr rfl; intro i _
              have h1 : o.1 i = (C.enc a' b i).1.qA := (congrFun hcond.1 i).symm
              have h2 : o.2.2 i = (C.enc a' b i).2.1 + o.2.1 i (C.enc a' b i).1.aA :=
                (congrFun hcond.2 i).symm
              rw [if_pos ⟨h1, h2⟩]; push_cast; rfl
            · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
              congr 1; norm_cast
              simp only [Fset1, Fintype.card_fun, Fintype.card_fin]
          · rw [if_neg hcond]
            have hne : ∃ i : Fin n,
                ¬ (o.1 i = (C.enc a' b i).1.qA ∧ o.2.2 i = (C.enc a' b i).2.1 + o.2.1 i (C.enc a' b i).1.aA) := by
              by_contra hall
              push_neg at hall
              apply hcond
              exact ⟨funext fun i => (hall i).1.symm, funext fun i => (hall i).2.symm⟩
            rcases hne with ⟨i₀, hi₀⟩
            exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [if_neg hi₀]; norm_num)
        rw [hW]
        by_cases hcond : wordVA (encG0 (a', b)) = o.1 ∧
            (fun i => encZ1 (a', b) i + o.2.1 i (wordTA (encG0 (a', b)) i)) = o.2.2
        · simp only [true_and, if_pos hcond]; ring
        · simp [hcond]
      · rw [if_neg haa]
        exact Finset.sum_eq_zero (fun _ _ => by simp [haa])
    simp_rw [ha_only]; simp
  have hνO2_p : ∀ b o,
      νO2.p (b, o) = (1 / ((A : ℝ) * (B : ℝ))) * ∑ a : Fin A, W.probZWord (C.enc a b) (eOut2 o) := by
    intro b o
    simp only [νO2, μ2, FinDist.map, FinDist.prod, μMsg, FinDist.uniform, Fintype.card_fin]
    have hcollapse :
        (∑ x ∈ Finset.univ.filter (fun x :
            (Fin B × (Fin n → Fin H.qB) × (Fin n → Fin H.aB) × (Fin n → Pad b₂)) × Fset2 =>
            (x.1.1, (x.1.2.1, (x.2, fun i => x.1.2.2.2 i + x.2 i (x.1.2.2.1 i)))) = (b, o)),
          (∑ m ∈ Finset.univ.filter (fun m : Fin A × Fin B =>
              (m.2, (wordVB (encG0 m), (wordTB (encG0 m), encZ2 m))) = x.1),
            ((A : ℝ)⁻¹ * (B : ℝ)⁻¹)) * (Fintype.card Fset2 : ℝ)⁻¹) =
        ∑ m : Fin A × Fin B,
          if m.2 = b ∧ wordVB (encG0 m) = o.1 ∧
             (fun i => encZ2 m i + o.2.1 i (wordTB (encG0 m) i)) = o.2.2
          then ((A : ℝ)⁻¹ * (B : ℝ)⁻¹) * (Fintype.card Fset2 : ℝ)⁻¹ else 0 := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := fun m : Fin A × Fin B => (m.2, (wordVB (encG0 m), (wordTB (encG0 m), encZ2 m))))
        (fun _ _ => Finset.mem_univ _)
        (f := fun m =>
          if m.2 = b ∧ wordVB (encG0 m) = o.1 ∧
             (fun i => encZ2 m i + o.2.1 i (wordTB (encG0 m) i)) = o.2.2
          then ((A : ℝ)⁻¹ * (B : ℝ)⁻¹) * (Fintype.card Fset2 : ℝ)⁻¹ else 0)
      rw [← hfib]
      apply Finset.sum_congr rfl; intro x1 _
      have hsum_f :
          (∑ f : Fset2,
            if (x1.1, (x1.2.1, (f, fun i => x1.2.2.2 i + f i (x1.2.2.1 i)))) = (b, o)
            then (∑ m ∈ Finset.univ.filter (fun m : Fin A × Fin B =>
                (m.2, (wordVB (encG0 m), (wordTB (encG0 m), encZ2 m))) = x1),
              ((A : ℝ)⁻¹ * (B : ℝ)⁻¹)) * (Fintype.card Fset2 : ℝ)⁻¹ else 0) =
          if x1.1 = b ∧ x1.2.1 = o.1 ∧ (fun i => x1.2.2.2 i + o.2.1 i (x1.2.2.1 i)) = o.2.2
          then (∑ m ∈ Finset.univ.filter (fun m : Fin A × Fin B =>
              (m.2, (wordVB (encG0 m), (wordTB (encG0 m), encZ2 m))) = x1),
            ((A : ℝ)⁻¹ * (B : ℝ)⁻¹)) * (Fintype.card Fset2 : ℝ)⁻¹ else 0 := by
        have hcongr : ∀ f : Fset2,
            (if (x1.1, (x1.2.1, (f, fun i => x1.2.2.2 i + f i (x1.2.2.1 i)))) = (b, o)
              then (∑ m ∈ Finset.univ.filter (fun m : Fin A × Fin B =>
                  (m.2, (wordVB (encG0 m), (wordTB (encG0 m), encZ2 m))) = x1),
                ((A : ℝ)⁻¹ * (B : ℝ)⁻¹)) * (Fintype.card Fset2 : ℝ)⁻¹ else 0) =
            if f = o.2.1 then
              (if x1.1 = b ∧ x1.2.1 = o.1 ∧ (fun i => x1.2.2.2 i + o.2.1 i (x1.2.2.1 i)) = o.2.2
                then (∑ m ∈ Finset.univ.filter (fun m : Fin A × Fin B =>
                    (m.2, (wordVB (encG0 m), (wordTB (encG0 m), encZ2 m))) = x1),
                  ((A : ℝ)⁻¹ * (B : ℝ)⁻¹)) * (Fintype.card Fset2 : ℝ)⁻¹ else 0)
            else 0 := by
          intro f
          by_cases hf : f = o.2.1
          · subst hf
            rcases o with ⟨ov, of, oy⟩
            simp only [Prod.mk.injEq, true_and, ↓reduceIte]
          · rcases o with ⟨ov, of, oy⟩
            simp [hf]
        simp_rw [hcongr]
        exact sum_ite_eq_any o.2.1 (fun _ => _)
      rw [hsum_f]
      by_cases hc : x1.1 = b ∧ x1.2.1 = o.1 ∧ (fun i => x1.2.2.2 i + o.2.1 i (x1.2.2.1 i)) = o.2.2
      · rw [if_pos hc, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro m hm
        have hm' := (Finset.mem_filter.1 hm).2
        have h1 : m.2 = x1.1 := congrArg Prod.fst hm'
        have h2 : wordVB (encG0 m) = x1.2.1 := congrArg (fun p => p.2.1) hm'
        have h3 : wordTB (encG0 m) = x1.2.2.1 := congrArg (fun p => p.2.2.1) hm'
        have h4 : encZ2 m = x1.2.2.2 := congrArg (fun p => p.2.2.2) hm'
        rw [h1, h2, h3, h4, if_pos hc]
      · rw [if_neg hc]
        apply Eq.symm
        apply Finset.sum_eq_zero; intro m hm
        have hm' := (Finset.mem_filter.1 hm).2
        have h1 : m.2 = x1.1 := congrArg Prod.fst hm'
        have h2 : wordVB (encG0 m) = x1.2.1 := congrArg (fun p => p.2.1) hm'
        have h3 : wordTB (encG0 m) = x1.2.2.1 := congrArg (fun p => p.2.2.1) hm'
        have h4 : encZ2 m = x1.2.2.2 := congrArg (fun p => p.2.2.2) hm'
        rw [h1, h2, h3, h4, if_neg hc]
    rw [hcollapse, Fintype.sum_prod_type_right]
    have hb_only : ∀ b' : Fin B,
        (∑ a : Fin A,
          if b' = b ∧ wordVB (encG0 (a, b')) = o.1 ∧
             (fun i => encZ2 (a, b') i + o.2.1 i (wordTB (encG0 (a, b')) i)) = o.2.2
          then ((A : ℝ)⁻¹ * (B : ℝ)⁻¹) * (Fintype.card Fset2 : ℝ)⁻¹ else 0) =
        if b' = b then
          (1 / ((A : ℝ) * (B : ℝ))) * ∑ a : Fin A, W.probZWord (C.enc a b) (eOut2 o) else 0 := by
      intro b'
      by_cases hbb : b' = b
      · subst hbb
        rw [if_pos rfl, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _
        have hW : W.probZWord (C.enc a b') (eOut2 o) =
            if wordVB (encG0 (a, b')) = o.1 ∧
               (fun i => encZ2 (a, b') i + o.2.1 i (wordTB (encG0 (a, b')) i)) = o.2.2
            then (Fintype.card Fset2 : ℝ)⁻¹ else 0 := by
          change (∏ i : Fin n, ((hashMaskDMBC H b₁ b₂).W_Z (C.enc a b' i) (eOut2 o i) : ℝ)) = _
          dsimp only [hashMaskDMBC, eOut2, Equiv.coe_fn_mk]
          by_cases hcond : wordVB (encG0 (a, b')) = o.1 ∧
              (fun i => encZ2 (a, b') i + o.2.1 i (wordTB (encG0 (a, b')) i)) = o.2.2
          · rw [if_pos hcond]
            trans (∏ _i : Fin n, (Fintype.card (Hash (Fin H.aB) b₂) : ℝ)⁻¹)
            · apply Finset.prod_congr rfl; intro i _
              have h1 : o.1 i = (C.enc a b' i).1.qB := (congrFun hcond.1 i).symm
              have h2 : o.2.2 i = (C.enc a b' i).2.2 + o.2.1 i (C.enc a b' i).1.aB :=
                (congrFun hcond.2 i).symm
              rw [if_pos ⟨h1, h2⟩]; push_cast; rfl
            · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
              congr 1; norm_cast
              simp only [Fset2, Fintype.card_fun, Fintype.card_fin]
          · rw [if_neg hcond]
            have hne : ∃ i : Fin n,
                ¬ (o.1 i = (C.enc a b' i).1.qB ∧ o.2.2 i = (C.enc a b' i).2.2 + o.2.1 i (C.enc a b' i).1.aB) := by
              by_contra hall
              push_neg at hall
              apply hcond
              exact ⟨funext fun i => (hall i).1.symm, funext fun i => (hall i).2.symm⟩
            rcases hne with ⟨i₀, hi₀⟩
            exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [if_neg hi₀]; norm_num)
        rw [hW]
        by_cases hcond : wordVB (encG0 (a, b')) = o.1 ∧
            (fun i => encZ2 (a, b') i + o.2.1 i (wordTB (encG0 (a, b')) i)) = o.2.2
        · simp only [true_and, if_pos hcond]; ring
        · simp [hcond]
      · rw [if_neg hbb]
        exact Finset.sum_eq_zero (fun _ _ => by simp [hbb])
    simp_rw [hb_only]; simp
  -- Sharp Fano on both arms gives `(1 - ε) * log₂ A - 1 ≤ MI νO1` and `(1 - ε) * log₂ B - 1 ≤ MI νO2`.
  have hp1_eq : (∑ x : Fin A × ((Fin n → Fin H.qA) × Fset1 × (Fin n → Pad b₁)),
      if C.decY (eOut1 x.2) ≠ x.1 then νO1.p x else 0) = C.avgErrorY := by
    unfold Code.avgErrorY
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.sum_comm, ← Equiv.sum_comp eOut1]
    apply Finset.sum_congr rfl; intro o _
    rw [hνO1_p a o]
    by_cases h : C.decY (eOut1 o) ≠ a
    · simp only [if_pos h, Finset.mul_sum]
    · simp [h]
  have hp2_eq : (∑ x : Fin B × ((Fin n → Fin H.qB) × Fset2 × (Fin n → Pad b₂)),
      if C.decZ (eOut2 x.2) ≠ x.1 then νO2.p x else 0) = C.avgErrorZ := by
    unfold Code.avgErrorZ
    rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_comm, ← Equiv.sum_comp eOut2]
    apply Finset.sum_congr rfl; intro o _
    rw [hνO2_p b o]
    by_cases h : C.decZ (eOut2 o) ≠ b
    · simp only [if_pos h, Finset.mul_sum]
    · simp [h]
  have hfano1 := fano_ineq νO1 (fun o => C.decY (eOut1 o))
  have hfano2 := fano_ineq νO2 (fun o => C.decZ (eOut2 o))
  dsimp only at hfano1 hfano2
  rw [hp1_eq, Fintype.card_fin] at hfano1
  rw [hp2_eq, Fintype.card_fin] at hfano2
  have hνO1_fst : νO1.fst = FinDist.uniform (Fin A) := by
    ext a
    simp only [FinDist.fst, hνO1_p, ← Finset.mul_sum, Finset.sum_comm, Equiv.sum_comp eOut1,
      W.probYWord_sum_one]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      FinDist.uniform]
    have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hB.ne'
    field_simp [hBne]
  have hνO2_fst : νO2.fst = FinDist.uniform (Fin B) := by
    ext b
    simp only [FinDist.fst, hνO2_p, ← Finset.mul_sum, Finset.sum_comm, Equiv.sum_comp eOut2,
      W.probZWord_sum_one]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      FinDist.uniform]
    have hAne : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hA.ne'
    field_simp [hAne]
  have heY_le : C.avgErrorY ≤ ε := (C.avgErrorY_le_avgJointError hA hB).trans herr
  have heZ_le : C.avgErrorZ ≤ ε := (C.avgErrorZ_le_avgJointError hA hB).trans herr
  have heY_nn : 0 ≤ C.avgErrorY := by
    unfold Code.avgErrorY
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact W.probYWord_nonneg _ _; exact le_rfl])
  have heZ_nn : 0 ≤ C.avgErrorZ := by
    unfold Code.avgErrorZ
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact W.probZWord_nonneg _ _; exact le_rfl])
  have hlogA_nn : 0 ≤ Real.logb 2 (A : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hA)
  have hlogB_nn : 0 ≤ Real.logb 2 (B : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hB)
  have hlow1 : (1 - ε) * Real.logb 2 (A : ℝ) - 1 ≤ MI νO1 := by
    have hmi := MI_eq_H_fst_sub_Hcond νO1
    rw [hνO1_fst, H_uniform, Fintype.card_fin] at hmi
    have h2Y : h2 C.avgErrorY ≤ 1 := h2_le_one heY_nn (by linarith)
    nlinarith
  have hlow2 : (1 - ε) * Real.logb 2 (B : ℝ) - 1 ≤ MI νO2 := by
    have hmi := MI_eq_H_fst_sub_Hcond νO2
    rw [hνO2_fst, H_uniform, Fintype.card_fin] at hmi
    have h2Z : h2 C.avgErrorZ ≤ 1 := h2_le_one heZ_nn (by linarith)
    nlinarith
  -- Data processing + message independence:
  -- `I(M₁; V₁, T₁) + I(M₂; V₂, T₂) ≤ I(M₁; G₀) + I(M₂; G₀) ≤ H(G₀)`.
  let μMG : FinDist ((Fin A × Fin B) × (Fin n → WinQuad H)) :=
    μMsg.map (fun m => (m, encG0 m))
  have hMG_fst : μMG.fst = (FinDist.uniform (Fin A)).prod (FinDist.uniform (Fin B)) := by
    rw [← FinDist.map_fst_eq_fst, FinDist.map_map]
    change μMsg.map id = μMsg
    ext m; simp [FinDist.map, Finset.sum_filter]
  have hMG_snd : μMG.snd = μMsg.map encG0 := by
    rw [← FinDist.map_snd_eq_snd, FinDist.map_map]; rfl
  have hdp1 :
      MI (μ1.map (fun x => (x.1, (x.2.1, x.2.2.1)))) ≤ MI μMG.dropSnd := by
    have hdrop1 : μMG.dropSnd = μMsg.map (fun m => (m.1, encG0 m)) := by
      ext ⟨a, g⟩
      simp only [FinDist.dropSnd, μMG, FinDist.map]
      rw [← Finset.sum_biUnion]
      · congr 1; ext ⟨m1, m2⟩
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Prod.mk.injEq]
        constructor
        · rintro ⟨_, ⟨ha, _⟩, hg⟩; exact ⟨ha, hg⟩
        · rintro ⟨ha, hg⟩; exact ⟨m2, ⟨ha, rfl⟩, hg⟩
      · intro b₁ _ b₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro ⟨m1, m2⟩ hm1 hm2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hm1 hm2
        exact hne (hm1.1.2.symm.trans hm2.1.2)
    have hmap1 : μ1.map (fun x => (x.1, (x.2.1, x.2.2.1))) =
        μMG.dropSnd.map (fun x => (x.1, (wordVA x.2, wordTA x.2))) := by
      rw [hdrop1, FinDist.map_map, FinDist.map_map]; rfl
    rw [hmap1]
    exact MI_map_snd_le μMG.dropSnd (fun g => (wordVA g, wordTA g))
  have hdp2 :
      MI (μ2.map (fun x => (x.1, (x.2.1, x.2.2.1)))) ≤ MI μMG.dropFst := by
    have hdrop2 : μMG.dropFst = μMsg.map (fun m => (m.2, encG0 m)) := by
      ext ⟨b, g⟩
      simp only [FinDist.dropFst, μMG, FinDist.map]
      rw [← Finset.sum_biUnion]
      · congr 1; ext ⟨m1, m2⟩
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Prod.mk.injEq]
        constructor
        · rintro ⟨_, ⟨_, hb⟩, hg⟩; exact ⟨hb, hg⟩
        · rintro ⟨hb, hg⟩; exact ⟨m1, ⟨rfl, hb⟩, hg⟩
      · intro a₁ _ a₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro ⟨m1, m2⟩ hm1 hm2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hm1 hm2
        exact hne (hm1.1.1.symm.trans hm2.1.1)
    have hmap2 : μ2.map (fun x => (x.1, (x.2.1, x.2.2.1))) =
        μMG.dropFst.map (fun x => (x.1, (wordVB x.2, wordTB x.2))) := by
      rw [hdrop2, FinDist.map_map, FinDist.map_map]; rfl
    rw [hmap2]
    exact MI_map_snd_le μMG.dropFst (fun g => (wordVB g, wordTB g))
  have hind := MI_indep_pair_add_le μMG (FinDist.uniform (Fin A)) (FinDist.uniform (Fin B)) hMG_fst
  rw [hMG_snd] at hind
  -- Matching-table entropy bound on `p := μMsg.map encG0`.
  let pG0 : FinDist (Fin n → WinQuad H) := μMsg.map encG0
  have hmt := matching_table_entropy_bound H n pG0
  dsimp only at hmt
  have hTV1 : μ1.map (fun x => (x.2.2.1, x.2.1)) = pG0.map (fun w => (wordTA w, wordVA w)) := by
    rw [FinDist.map_map, FinDist.map_map]; rfl
  have hTV2 : μ2.map (fun x => (x.2.2.1, x.2.1)) = pG0.map (fun w => (wordTB w, wordVB w)) := by
    rw [FinDist.map_map, FinDist.map_map]; rfl
  rw [← hTV1, ← hTV2] at hmt
  -- Upper bound `log₂ (maxGoodCard H n) ≤ n * (log₂ |Q| + log₂ (boolRoot H))`.
  have hlogA_n : Real.logb 2 (maxGoodCard H n : ℝ) ≤
      (n : ℝ) * (Real.logb 2 ((H.qA * H.qB : ℕ) : ℝ) + Real.logb 2 (boolRoot H)) := by
    rw [maxGoodCard_eq_mul_boolVal]
    have hQpos : (0 : ℝ) < ((H.qA * H.qB : ℕ) : ℝ) :=
      Nat.cast_pos.2 (Nat.mul_pos H.hqA H.hqB)
    have hv_pos : 0 < boolVal H n := by
      have hmpos : (0 : ℝ) < (maxGoodCard H n : ℝ) :=
        Nat.cast_pos.2 (maxGoodCard_pos_of_nonempty H n)
      rw [maxGoodCard_eq_mul_boolVal] at hmpos
      exact (mul_pos_iff_of_pos_left (pow_pos hQpos n)).1 hmpos
    rw [Real.logb_mul (pow_pos hQpos n).ne' hv_pos.ne', Real.logb_pow]
    have hroot_le : Real.logb 2 (boolVal H n) ≤ (n : ℝ) * Real.logb 2 (boolRoot H) := by
      rw [← Real.logb_pow]
      exact Real.logb_le_logb_of_le (by norm_num) hv_pos (boolVal_le_pow_boolRoot H hn_pos)
    linarith
  -- Combine everything and derive the contradiction `R.1 + R.2 ≤ U`.
  have htot : (1 - ε) * (Real.logb 2 (A : ℝ) + Real.logb 2 (B : ℝ)) ≤ (n : ℝ) * U + 2 := by
    have hU : (n : ℝ) * U =
        (n : ℝ) * ((b₁ : ℝ) + hashSlack H.aA b₁) + (n : ℝ) * ((b₂ : ℝ) + hashSlack H.aB b₂) +
        (n : ℝ) * (Real.logb 2 ((H.qA * H.qB : ℕ) : ℝ) + Real.logb 2 (boolRoot H)) := by
      dsimp only [U]
      rw [Nat.cast_add]
      ring
    linarith [hlow1, hlow2, harm1, harm2, hdp1, hdp2, hind, hmt, hlogA_n, hU]
  have hsum_div :
      (1 - ε) * (Real.logb 2 (A : ℝ) / (n : ℝ) + Real.logb 2 (B : ℝ) / (n : ℝ)) ≤ U + 2 / (n : ℝ) := by
    have hdiv := div_le_div_of_nonneg_right htot hn_r.le
    have hlhs : (1 - ε) * (Real.logb 2 (A : ℝ) + Real.logb 2 (B : ℝ)) / (n : ℝ) =
        (1 - ε) * (Real.logb 2 (A : ℝ) / (n : ℝ) + Real.logb 2 (B : ℝ) / (n : ℝ)) := by
      field_simp [hn_r.ne']
    have hrhs : ((n : ℝ) * U + 2) / (n : ℝ) = U + 2 / (n : ℝ) := by
      field_simp [hn_r.ne']
    linarith
  have hlower : (1 - ε) * (R.1 + R.2 - 2 * ε) ≤ U + ε := by
    have h1 : (1 - ε) * (R.1 + R.2 - 2 * ε) ≤
        (1 - ε) * (Real.logb 2 (A : ℝ) / (n : ℝ) + Real.logb 2 (B : ℝ) / (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hcontra : R.1 + R.2 - ε * (R.1 + R.2 + 3) ≤ U := by
    have hident : (1 - ε) * (R.1 + R.2 - 2 * ε) = R.1 + R.2 - ε * (R.1 + R.2 + 2) + 2 * ε ^ 2 := by ring
    have hsq : 0 ≤ ε ^ 2 := sq_nonneg ε
    linarith [hlower, hident, hsq]
  dsimp [M, δ] at hεM
  linarith [hcontra, hεM, hδ, hε_pos]

end DMBCAndConverse


end K2.BoolAndTransfer

end
