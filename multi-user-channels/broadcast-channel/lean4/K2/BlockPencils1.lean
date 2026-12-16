module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Broadcast core, §3.1: rounding coordinate subspaces and completing disjoint cuts. -/

noncomputable section

open Module Finset
open scoped symmDiff

namespace K2.Block

section SubspaceDistance

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Subspace distance, in units of one dimension. -/
def subspaceDist (U V' : Submodule F V) : ℕ :=
  finrank F U + finrank F V' - 2 * finrank F (U ⊓ V' : Submodule F V)

theorem subspaceDist_add (U W : Submodule F V) :
    subspaceDist U W + 2 * finrank F (U ⊓ W : Submodule F V) =
      finrank F U + finrank F W := by
  have hU := Submodule.finrank_mono (inf_le_left : U ⊓ W ≤ U)
  have hW := Submodule.finrank_mono (inf_le_right : U ⊓ W ≤ W)
  unfold subspaceDist
  omega

omit [FiniteDimensional F V] in
theorem subspaceDist_comm (U W : Submodule F V) :
    subspaceDist U W = subspaceDist W U := by
  unfold subspaceDist
  rw [inf_comm W U, add_comm (finrank F W)]

theorem subspaceDist_triangle (U W T : Submodule F V) :
    subspaceDist U T ≤ subspaceDist U W + subspaceDist W T := by
  have h₁ := Submodule.finrank_mono
    (show (U ⊓ W) ⊔ (W ⊓ T) ≤ W from sup_le inf_le_right inf_le_left)
  have h₂ := Submodule.finrank_mono
    (show (U ⊓ W) ⊓ (W ⊓ T) ≤ U ⊓ T from inf_le_inf inf_le_left inf_le_right)
  have h₃ := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ W) (W ⊓ T)
  have := subspaceDist_add U T
  have := subspaceDist_add U W
  have := subspaceDist_add W T
  omega

theorem subspaceDist_inf (U W T : Submodule F V) :
    subspaceDist (U ⊓ T) (W ⊓ T) ≤ subspaceDist U W := by
  have step (A B : Submodule F V) :
      finrank F (A ⊓ T : Submodule F V) + finrank F (A ⊓ B : Submodule F V) ≤
        finrank F A + finrank F ((A ⊓ T) ⊓ (B ⊓ T) : Submodule F V) := by
    have h₁ := Submodule.finrank_mono
      (show (A ⊓ T) ⊔ (A ⊓ B) ≤ A from sup_le inf_le_left inf_le_left)
    have h₂ := Submodule.finrank_sup_add_finrank_inf_eq (A ⊓ T) (A ⊓ B)
    have h₃ := Submodule.finrank_mono
      (show (A ⊓ T) ⊓ (A ⊓ B) ≤ (A ⊓ T) ⊓ (B ⊓ T) from
        le_inf inf_le_left (le_inf (inf_le_right.trans inf_le_right)
          (inf_le_left.trans inf_le_right)))
    omega
  have h := step W U
  rw [inf_comm W U, inf_comm (W ⊓ T) (U ⊓ T)] at h
  have := step U W
  have := subspaceDist_add (U ⊓ T) (W ⊓ T)
  have := subspaceDist_add U W
  omega

theorem subspaceDist_sup (U W T : Submodule F V) :
    subspaceDist (U ⊔ T) (W ⊔ T) ≤ subspaceDist U W := by
  have h := Submodule.finrank_mono
    (show (U ⊓ W) ⊔ T ≤ (U ⊔ T) ⊓ (W ⊔ T) from
      le_inf (sup_le_sup_right inf_le_left _) (sup_le_sup_right inf_le_right _))
  have h₁ := Submodule.finrank_mono
    (show (U ⊓ W) ⊓ T ≤ U ⊓ T from inf_le_inf inf_le_left le_rfl)
  have h₂ := Submodule.finrank_mono
    (show (U ⊓ W) ⊓ T ≤ W ⊓ T from inf_le_inf inf_le_right le_rfl)
  have := Submodule.finrank_sup_add_finrank_inf_eq U T
  have := Submodule.finrank_sup_add_finrank_inf_eq W T
  have := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ W) T
  have := subspaceDist_add (U ⊔ T) (W ⊔ T)
  have := subspaceDist_add U W
  omega

end SubspaceDistance

section Averages

variable {X Y : Type*} [Fintype X] [Fintype Y]

def avg (f : X → ℝ) : ℝ := (∑ x, f x) / Fintype.card X

theorem avg_mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ ↦ h x) (by positivity)

theorem avg_congr {f g : X → ℝ} (h : ∀ x, f x = g x) : avg f = avg g :=
  congrArg avg (funext h)

@[simp] theorem avg_const [Nonempty X] (c : ℝ) : avg (fun _ : X ↦ c) = c := by
  have hc : (Fintype.card X : ℝ) ≠ 0 := by positivity
  simp [avg, mul_div_cancel_left₀ _ hc]

theorem avg_add (f g : X → ℝ) :
    avg (fun x ↦ f x + g x) = avg f + avg g := by simp [avg, sum_add_distrib, add_div]

theorem avg_sub (f g : X → ℝ) :
    avg (fun x ↦ f x - g x) = avg f - avg g := by simp [avg, sum_sub_distrib, sub_div]

theorem avg_mul (f : X → ℝ) (c : ℝ) :
    avg (fun x ↦ f x * c) = avg f * c := by rw [avg, avg, ← sum_mul, div_mul_eq_mul_div]

theorem mul_avg (c : ℝ) (f : X → ℝ) :
    avg (fun x ↦ c * f x) = c * avg f := by rw [avg, avg, ← mul_sum, mul_div_assoc]

theorem avg_sum (f : X → Y → ℝ) :
    avg (fun x ↦ ∑ y, f x y) = ∑ y, avg (fun x ↦ f x y) := by
  simp only [avg, ← sum_div]
  rw [sum_comm]

theorem avg_translate [AddGroup X] (a : X) (f : X → ℝ) :
    avg (fun x ↦ f (a + x)) = avg f := by
  unfold avg
  exact congrArg (· / (Fintype.card X : ℝ)) (Equiv.sum_comp (Equiv.addLeft a) f)

theorem avg_single [Nonempty X] [DecidableEq X] (a : X) (f : X → ℝ) :
    avg (fun x ↦ if x = a then f x * Fintype.card X else 0) = f a := by
  have hc : (Fintype.card X : ℝ) ≠ 0 := by positivity
  simp [avg, hc]

end Averages

section Walsh

abbrev Bit := ZMod 2
abbrev Bits (ι : Type*) := ι → Bit

def err (x y : Bit) : ℝ := if x = y then 0 else 1
def sgn (x : Bit) : ℝ := if x = 0 then 1 else -1

theorem bit_cases (x : Bit) : x = 0 ∨ x = 1 := by
  fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem bit_double (x : Bit) : x + x = 0 := by
  rcases bit_cases x with rfl | rfl <;> decide

theorem sgn_add (x y : Bit) : sgn (x + y) = sgn x * sgn y := by
  rcases bit_cases x with rfl | rfl <;> rcases bit_cases y with rfl | rfl <;>
    simp [sgn, show (1 : Bit) + 1 = 0 by decide]

theorem sgn_mul (x y : Bit) : sgn x * sgn y = 1 - 2 * err x y := by
  rcases bit_cases x with rfl | rfl <;> rcases bit_cases y with rfl | rfl <;>
    norm_num [sgn, err]

variable {ι : Type*} [Fintype ι]

def parity (l x : Bits ι) : Bit := ∑ i, l i * x i
def walsh (l x : Bits ι) : ℝ := sgn (parity l x)
def hat [DecidableEq ι] (f : Bits ι → Bit) (l : Bits ι) : ℝ :=
  avg fun x ↦ sgn (f x) * walsh l x

theorem parity_comm (l x : Bits ι) : parity l x = parity x l := by
  simp only [parity, mul_comm]

theorem parity_add (l x y : Bits ι) : parity l (x + y) = parity l x + parity l y := by
  simp [parity, mul_add, sum_add_distrib]

theorem parity_single [DecidableEq ι] (l : Bits ι) (i : ι) :
    parity l (Pi.single i 1) = l i := by simp [parity, Pi.single_apply]

theorem walsh_add (l x y : Bits ι) : walsh l (x + y) = walsh l x * walsh l y := by
  rw [walsh, parity_add, sgn_add]; rfl

variable [DecidableEq ι]

theorem walsh_orthogonal (x : Bits ι) :
    (∑ l, walsh l x) = if x = 0 then (Fintype.card (Bits ι) : ℝ) else 0 := by
  classical
  by_cases hx : x = 0
  · simp [hx, walsh, parity, sgn]
  rw [ite_eq_right hx]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hxi : x i = 1 := (bit_cases _).resolve_left hi
  let e : Bits ι := Pi.single i 1
  have h (l : Bits ι) : walsh (e + l) x = -walsh l x := by
    unfold walsh
    rw [parity_comm, parity_add, parity_single, hxi, sgn_add, parity_comm x l]
    rw [show sgn 1 = -1 by simp [sgn], neg_one_mul]
  have hsum : (∑ l, walsh (e + l) x) = ∑ l, walsh l x :=
    Equiv.sum_comp (Equiv.addLeft e) (fun l ↦ walsh l x)
  simp_rw [h, sum_neg_distrib] at hsum
  linarith

theorem walsh_inversion (f : Bits ι → Bit) (x : Bits ι) :
    (∑ l, hat f l * walsh l x) = sgn (f x) := by
  classical
  simp only [hat, ← avg_mul, ← avg_sum]
  refine Eq.trans (avg_congr (g := fun y ↦
    if y = x then sgn (f y) * Fintype.card (Bits ι) else 0) ?_) (avg_single x _)
  intro y
  simp only [mul_assoc, ← walsh_add, ← mul_sum, walsh_orthogonal]
  have h : y + x = 0 ↔ y = x := by
    have hh : x + x = 0 := funext fun i ↦ bit_double (x i)
    rw [← hh, add_left_inj]
  simp [h, mul_ite]

theorem walsh_parseval (f : Bits ι → Bit) : (∑ l, hat f l ^ 2) = 1 := by
  calc
    _ = ∑ l, avg (fun x ↦ sgn (f x) * (hat f l * walsh l x)) := by
      apply sum_congr rfl
      intro l _
      rw [sq, show hat f l * hat f l = avg (fun x ↦ sgn (f x) * walsh l x) * hat f l
        from rfl, ← avg_mul]
      exact avg_congr fun x ↦ by ring
    _ = avg (fun _ : Bits ι ↦ (1 : ℝ)) := by
      rw [← avg_sum]
      exact avg_congr fun x ↦ by rw [← mul_sum, walsh_inversion, sgn_mul]; simp [err]
    _ = 1 := avg_const _

def linearityError (f : Bits ι → Bit) : ℝ :=
  avg fun x ↦ avg fun y ↦ err (f (x + y)) (f x + f y)

theorem walsh_cubic (f : Bits ι → Bit) :
    1 - 2 * linearityError f = ∑ l, hat f l ^ 3 := by
  calc
    _ = avg fun x ↦ avg fun y ↦ sgn (f (x + y)) * sgn (f x + f y) := by
      simp only [sgn_mul, avg_sub, avg_const, mul_avg, linearityError]
    _ = avg fun x ↦ avg fun y ↦ ∑ l, hat f l *
          (sgn (f x) * walsh l x) * (sgn (f y) * walsh l y) := by
      refine avg_congr fun x ↦ avg_congr fun y ↦ ?_
      rw [← walsh_inversion f (x + y), sgn_add, sum_mul]
      exact sum_congr rfl fun l _ ↦ by rw [walsh_add]; ring
    _ = _ := by
      simp only [avg_sum, mul_avg, avg_mul]
      exact sum_congr rfl fun l _ ↦ by unfold hat; ring

theorem binary_linearity (f : Bits ι → Bit) :
    ∃ l, (1 - 2 * linearityError f = ∑ u, hat f u ^ 3) ∧
      (∑ u, hat f u ^ 3) ≤ hat f l ∧ (∀ u, hat f u ≤ hat f l) ∧
      avg (fun x ↦ err (f x) (parity l x)) ≤ linearityError f := by
  obtain ⟨l, _, hl⟩ := exists_max_image (univ : Finset (Bits ι)) (hat f) univ_nonempty
  have hb : (∑ u, hat f u ^ 3) ≤ hat f l := by
    calc
      _ ≤ ∑ u, hat f u ^ 2 * hat f l := sum_le_sum fun u hu ↦ by
        rw [pow_succ]; exact mul_le_mul_of_nonneg_left (hl u hu) (sq_nonneg _)
      _ = hat f l := by rw [← sum_mul, walsh_parseval, one_mul]
  refine ⟨l, walsh_cubic f, hb, fun u ↦ hl u (mem_univ _), ?_⟩
  rw [← walsh_cubic, hat] at hb
  simp only [walsh, sgn_mul, avg_sub, avg_const, mul_avg] at hb
  linarith

end Walsh

section ParityTest

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def meetError (f : Bits ι → Bit) : ℝ :=
  avg fun x ↦ avg fun y ↦ err (f (x * y)) (f x * f y)

theorem err_nonneg (x y : Bit) : 0 ≤ err x y := by unfold err; split <;> norm_num

theorem err_le_one (x y : Bit) : err x y ≤ 1 := by unfold err; split <;> norm_num

theorem err_comm (x y : Bit) : err x y = err y x := by simp [err, eq_comm]

theorem err_triangle (x y z : Bit) : err x z ≤ err x y + err y z := by
  by_cases h : x = y
  · simp [h, err]
  rw [show err x y = 1 from ite_eq_right h]
  exact (err_le_one x z).trans (le_add_of_nonneg_right (err_nonneg _ _))

/-- On a rectangle with nonzero mixed difference, one of the four corners is an error. -/
theorem parity_intersection_error (l : Bits ι) {i j : ι} (hne : i ≠ j)
    (hi : l i = 1) (hj : l j = 1) : 1 / 4 ≤ meetError (parity l) := by
  classical
  let a : Bits ι := Pi.single i 1
  let b : Bits ι := Pi.single j 1
  let D (x y : Bits ι) := parity l (x * y) - parity l x * parity l y
  let e (x y : Bits ι) := err (parity l (x * y)) (parity l x * parity l y)
  have h₁ (x y z) : D (x + y) z = D x z + D y z := by
    simp only [D, add_mul, parity_add]
    ring
  have h₂ (x y z) : D x (y + z) = D x y + D x z := by
    simp only [D, mul_add, parity_add]
    ring
  have hab : D a b ≠ 0 := by
    have hz : a * b = 0 := by
      funext t
      by_cases h : t = i
      · simp [h, a, b, hne]
      · simp [h, a]
    change parity l (a * b) - parity l a * parity l b ≠ 0
    rw [hz, parity_single, parity_single, hi, hj]
    simp [parity]
  have corner (x y) : 1 ≤ e x y + e (a + x) y + e x (b + y) + e (a + x) (b + y) := by
    have en (u v) : 0 ≤ e u v := err_nonneg _ _
    have eo (u v) (h : D u v ≠ 0) : e u v = 1 :=
      ite_eq_right (fun he ↦ h (sub_eq_zero.mpr he))
    by_cases hxy : D x y = 0
    · by_cases hax : D (a + x) y = 0
      · by_cases hby : D x (b + y) = 0
        · have h : D (a + x) (b + y) ≠ 0 := by
            rw [h₁, hxy, add_zero] at hax
            rwa [h₁, hby, add_zero, h₂, hax, add_zero]
          linarith [eo _ _ h, en x y, en (a + x) y, en x (b + y)]
        · linarith [eo _ _ hby, en x y, en (a + x) y, en (a + x) (b + y)]
      · linarith [eo _ _ hax, en x y, en x (b + y), en (a + x) (b + y)]
    · linarith [eo _ _ hxy, en (a + x) y, en x (b + y), en (a + x) (b + y)]
  have h := avg_mono fun x ↦ avg_mono (corner x)
  simp only [avg_const, avg_add, avg_translate b (e _),
    avg_translate a (fun x ↦ avg (e x))] at h
  change 1 / 4 ≤ avg (fun x ↦ avg (e x))
  linarith

theorem parity_intersection_error_of_not_singleton (l : Bits ι)
    (h0 : l ≠ 0) (hs : ∀ i, l ≠ Pi.single i 1) : 1 / 4 ≤ meetError (parity l) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h0
  have hi' : l i = 1 := (bit_cases _).resolve_left hi
  obtain ⟨j, hj⟩ := Function.ne_iff.mp (hs i)
  have hij : i ≠ j := by rintro rfl; simp [hi'] at hj
  have hj' : l j ≠ 0 := by simpa [hij.symm] using hj
  exact parity_intersection_error l hij hi' ((bit_cases _).resolve_left hj')

omit [DecidableEq ι] in
theorem zero_parity_complement (x : Bits ι) :
    err (parity 0 (1 + x)) (1 + parity 0 x) = 1 := by simp [err, parity]

end ParityTest

section Hamming

variable {ι : Type*} [Fintype ι]

def ham (x y : Bits ι) : ℝ := ∑ i, err (x i) (y i)
def joinBits (x y : Bits ι) : Bits ι := x + y + x * y

theorem ham_comm (x y : Bits ι) : ham x y = ham y x :=
  sum_congr rfl fun _ _ ↦ err_comm _ _

theorem ham_triangle (x y z : Bits ι) : ham x z ≤ ham x y + ham y z := by
  simp only [ham, ← sum_add_distrib]
  exact sum_le_sum fun _ _ ↦ err_triangle _ _ _

theorem ham_op (f : Bit → Bit → Bit) (x y u v : Bits ι) :
    ham (fun i ↦ f (x i) (y i)) (fun i ↦ f (u i) (v i)) ≤ ham x u + ham y v := by
  simp only [ham, ← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  by_cases hx : x i = u i
  · by_cases hy : y i = v i
    · simp [hx, hy, err]
    simpa [hx, err, hy] using err_le_one (f (x i) (y i)) (f (u i) (v i))
  exact (err_le_one _ _).trans (by simp [err, hx]; split <;> norm_num)

theorem ham_translate (x y u : Bits ι) : ham (x + u) (y + u) = ham x y := by
  simp [ham, err]

theorem ham_meet (x y : Bits ι) :
    ham x y + 2 * ham (x * y) 0 = ham x 0 + ham y 0 := by
  simp only [ham, mul_sum, ← sum_add_distrib, Pi.mul_apply, Pi.zero_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  rcases bit_cases (x i) with h | h <;> rcases bit_cases (y i) with k | k <;>
    norm_num [h, k, err]

theorem ham_compl (x y : Bits ι) :
    ham (1 + x) y + ham x 0 + ham y 0 =
      ham (1 : Bits ι) 0 + 2 * ham (x * y) 0 := by
  simp only [ham, mul_sum, ← sum_add_distrib, Pi.mul_apply, Pi.zero_apply,
    Pi.add_apply, Pi.one_apply]
  refine sum_congr rfl fun i _ ↦ ?_
  rcases bit_cases (x i) with h | h <;> rcases bit_cases (y i) with k | k <;>
    norm_num [h, k, err, bit_double]

omit [Fintype ι] in
theorem xor_as_meet (x y : Bits ι) : x + y = joinBits x y * (1 + x * y) := by
  funext i
  simp only [joinBits, Pi.mul_apply, Pi.add_apply, Pi.one_apply]
  rcases bit_cases (x i) with h | h <;> rcases bit_cases (y i) with k | k <;>
    rw [h, k] <;> decide

/-- A complement error is either a double inclusion or a double omission. -/
theorem complement_defect (K : Bits ι → Bits ι) {d r : ℝ} (hd : 0 ≤ d)
    (size : ∀ x, |d * ham (K x) 0 - d * ham x 0| ≤ r)
    (meet : ∀ x y, d * ham (K (x * y)) (K x * K y) ≤ 15 * r)
    (join : ∀ x y, d * ham (K (joinBits x y)) (joinBits (K x) (K y)) ≤ 15 * r)
    (x : Bits ι) : d * ham (K (1 + x)) (1 + K x) ≤ 32 * r := by
  have count (u v : Bits ι) : ham (1 + u) v + ham (joinBits u v) 0 =
      ham (1 : Bits ι) 0 + ham (u * v) 0 := by
    simp only [ham, joinBits, ← sum_add_distrib, Pi.mul_apply, Pi.zero_apply,
      Pi.add_apply, Pi.one_apply]
    refine sum_congr rfl fun i _ ↦ ?_
    rcases bit_cases (u i) with h | h <;> rcases bit_cases (v i) with k | k <;>
      norm_num [h, k, err, bit_double]
  have hz : x * (1 + x) = 0 := by
    funext i
    simp only [Pi.mul_apply, Pi.add_apply, Pi.one_apply, Pi.zero_apply]
    rcases bit_cases (x i) with h | h <;> rw [h] <;> decide
  have hj : joinBits x (1 + x) = 1 := by
    rw [joinBits, hz, add_zero, add_comm 1 x, ← add_assoc,
      show x + x = 0 from funext fun i ↦ bit_double (x i), zero_add]
  have hm := meet x (1 + x)
  have hu := join x (1 + x)
  rw [hz, ham_comm] at hm
  rw [hj] at hu
  have h0 := (abs_le.mp (size 0)).2
  rw [show ham (0 : Bits ι) 0 = 0 by simp [ham, err]] at h0
  rw [ham_comm]
  linarith only [hm, hu, h0, (abs_le.mp (size 1)).1, congrArg (d * ·) (count (K x) (K (1 + x))),
    mul_le_mul_of_nonneg_left (ham_triangle (K x * K (1 + x)) (K 0) 0) hd,
    mul_le_mul_of_nonneg_left (ham_triangle (K 1) (joinBits (K x) (K (1 + x))) 0) hd]

theorem xor_defect (K : Bits ι → Bits ι) {d r : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r)
    (size : ∀ x, |d * ham (K x) 0 - d * ham x 0| ≤ r)
    (meet : ∀ x y, d * ham (K (x * y)) (K x * K y) ≤ 15 * r)
    (join : ∀ x y, d * ham (K (joinBits x y)) (joinBits (K x) (K y)) ≤ 15 * r)
    (x y : Bits ι) : d * ham (K (x + y)) (K x + K y) ≤ 80 * r := by
  have hc : d * ham (K (1 + x * y)) (1 + K x * K y) ≤ 47 * r := by
    have hh := mul_le_mul_of_nonneg_left
      (ham_triangle (K (1 + x * y)) (1 + K (x * y)) (1 + K x * K y)) hd
    rw [add_comm 1 (K (x * y)), add_comm 1 (K x * K y), ham_translate] at hh
    have he := complement_defect K hd size meet join (x * y)
    rw [add_comm 1 (K (x * y))] at he
    rw [add_comm 1 (K x * K y)]
    linarith only [hh, he, meet x y]
  rw [xor_as_meet x y, xor_as_meet (K x) (K y)]
  have hh := mul_le_mul_of_nonneg_left
    (ham_triangle (K (joinBits x y * (1 + x * y)))
      (K (joinBits x y) * K (1 + x * y)) (joinBits (K x) (K y) * (1 + K x * K y))) hd
  have hb : ham (K (joinBits x y) * K (1 + x * y)) (joinBits (K x) (K y) * (1 + K x * K y)) ≤
      ham (K (joinBits x y)) (joinBits (K x) (K y)) + ham (K (1 + x * y)) (1 + K x * K y) :=
    ham_op (· * ·) _ _ _ _
  linarith only [hr, hh, mul_le_mul_of_nonneg_left hb hd, meet (joinBits x y) (1 + x * y),
    join x y, hc]

def parities (L : ι → Bits ι) (x : Bits ι) : Bits ι := fun i ↦ parity (L i) x

variable [DecidableEq ι]

theorem avg_bound {X : Type*} [Fintype X] [Nonempty X] {c : ℝ} {f : X → ℝ}
    (h : ∀ x, f x ≤ c) : avg f ≤ c := (avg_mono h).trans_eq (avg_const c)

/-- Upgrade the coordinatewise average guarantee by translating the second test input. -/
theorem round_parities (K : Bits ι → Bits ι) {d r : ℝ} (hd : 0 ≤ d)
    (hxor : ∀ x y, d * ham (K (x + y)) (K x + K y) ≤ 80 * r) :
    ∃ L : ι → Bits ι, ∀ x, d * ham (K x) (parities L x) ≤ 240 * r := by
  choose L hL using fun i ↦ binary_linearity (fun x ↦ K x i)
  let P := parities L
  have hu : avg (fun x ↦ d * ham (K x) (P x)) ≤ 80 * r := by
    have hb := avg_bound fun x ↦ avg_bound (hxor x)
    simp only [ham, mul_avg, avg_sum, Pi.add_apply] at hb ⊢
    exact le_trans (mul_le_mul_of_nonneg_left
      (sum_le_sum (fun i _ ↦ (hL i).2.2.2)) hd) hb
  refine ⟨L, fun x ↦ ?_⟩
  have hp (y : Bits ι) : P (x + y) = P x + P y := funext fun i ↦ parity_add (L i) x y
  have step (y : Bits ι) : d * ham (K x) (P x) ≤
      80 * r + d * ham (K (x + y)) (P (x + y)) + d * ham (K y) (P y) := by
    have ht := ham_triangle (K x + K y) (K (x + y)) (P x + K y)
    rw [ham_translate, ham_comm (K x + K y)] at ht
    have hs := ham_triangle (K (x + y)) (P (x + y)) (P x + K y)
    rw [hp, add_comm (P x) (P y), add_comm (P x) (K y), ham_translate,
      ham_comm (P y), add_comm (K y) (P x), add_comm (P y) (P x), ← hp] at hs
    linarith only [hxor x y, mul_le_mul_of_nonneg_left ht hd, mul_le_mul_of_nonneg_left hs hd]
  have h := avg_mono step
  simp only [avg_const, avg_add,
    avg_translate x (fun y ↦ d * ham (K y) (P y))] at h
  change d * ham (K x) (P x) ≤ 240 * r
  linarith

theorem parities_meet (K : Bits ι → Bits ι) (L : ι → Bits ι) {d r : ℝ} (hd : 0 ≤ d)
    (meet : ∀ x y, d * ham (K (x * y)) (K x * K y) ≤ 15 * r)
    (close : ∀ x, d * ham (K x) (parities L x) ≤ 240 * r) :
    d * (∑ i, meetError (parity (L i))) ≤ 735 * r := by
  let P := parities L
  have step (x y : Bits ι) : d * ham (P (x * y)) (P x * P y) ≤ 735 * r := by
    have ht := ham_triangle (P (x * y)) (K (x * y)) (P x * P y)
    rw [ham_comm (P (x * y)) (K (x * y))] at ht
    have hs := ham_triangle (K (x * y)) (K x * K y) (P x * P y)
    have hp : ham (K x * K y) (P x * P y) ≤ ham (K x) (P x) + ham (K y) (P y) :=
      ham_op (· * ·) _ _ _ _
    dsimp [P] at *
    linarith only [meet x y, close x, close y, close (x * y), mul_le_mul_of_nonneg_left ht hd,
      mul_le_mul_of_nonneg_left hs hd, mul_le_mul_of_nonneg_left hp hd]
  have hh := avg_bound fun x ↦ avg_bound (step x)
  simpa only [P, parities, ham, mul_avg, avg_sum, Pi.mul_apply, meetError] using hh

def indicator (s : Finset ι) : Bits ι := fun i ↦ if i ∈ s then 1 else 0

def ones (x : Bits ι) : Finset ι := univ.filter fun i ↦ x i = 1

omit [DecidableEq ι] in
@[simp] theorem mem_ones (x : Bits ι) (i : ι) : i ∈ ones x ↔ x i = 1 := by simp [ones]

@[simp] theorem indicator_ones (x : Bits ι) : indicator (ones x) = x := by
  funext i
  rcases bit_cases (x i) with h | h <;> simp [indicator, h]

@[simp] theorem ones_indicator (s : Finset ι) : ones (indicator s) = s := by
  ext i; simp [indicator]

theorem ham_indicator (s : Finset ι) : ham (indicator s) 0 = s.card := by
  simp [ham, indicator, err]

theorem ham_symmDiff (s t : Finset ι) :
    ham (indicator s) (indicator t) = ((s ∆ t).card : ℝ) := by
  rw [← ham_indicator]
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [err, indicator, mem_symmDiff, hs, ht]

theorem ham_ones (x : Bits ι) : ham x 0 = (ones x).card := by
  simpa using ham_indicator (ones x)

theorem ones_meet (x y : Bits ι) : ones (x * y) = ones x ∩ ones y := by
  ext i
  rcases bit_cases (x i) with h | h <;> rcases bit_cases (y i) with k | k <;>
    simp [h, k]

theorem ones_join (x y : Bits ι) : ones (joinBits x y) = ones x ∪ ones y := by
  ext i
  simp only [mem_ones, mem_union, joinBits, Pi.add_apply, Pi.mul_apply]
  rcases bit_cases (x i) with h | h <;> rcases bit_cases (y i) with k | k <;>
    rw [h, k] <;> decide

def used (L : ι → Bits ι) : Finset ι :=
  univ.filter (fun j ↦ ∃ i, L i = Pi.single j 1)

omit [Fintype ι] in
theorem single_unique {i j : ι}
    (h : (Pi.single i 1 : Bits ι) = Pi.single j 1) : i = j := by
  by_contra hn
  have he := congrFun h i
  simp [hn] at he

theorem match_used (L : ι → Bits ι) (s : Finset ι) (hs : s ⊆ used L) :
    ∃ σ : Equiv.Perm ι, ∀ i ∈ s, L (σ i) = Pi.single i 1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨σ, hσ⟩ := ih ((subset_insert a s).trans hs)
    obtain ⟨b, hb⟩ := (mem_filter.mp (hs (mem_insert_self a s))).2
    refine ⟨σ.trans (Equiv.swap (σ a) b), ?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · simp [hb]
    have ha' : i ≠ a := ne_of_mem_of_not_mem hi ha
    have hb' : σ i ≠ b := fun h ↦ ha' (single_unique ((hσ i hi).symm.trans (h ▸ hb)))
    rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (σ.injective.ne ha') hb']
    exact hσ i hi

theorem unused_parities (L : ι → Bits ι) :
    ham (parities L (indicator (used L)ᶜ)) 0 ≤ 4 * ∑ i, meetError (parity (L i)) := by
  rw [ham, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  have hnn : 0 ≤ meetError (parity (L i)) := by
    have h := avg_mono fun x : Bits ι ↦ avg_mono fun y : Bits ι ↦
      err_nonneg (parity (L i) (x * y)) (parity (L i) x * parity (L i) y)
    simpa only [avg_const, meetError] using h
  change err (parity (L i) (indicator (used L)ᶜ)) 0 ≤ _
  have hz (h : parity (L i) (indicator (used L)ᶜ) = 0) :
      err (parity (L i) (indicator (used L)ᶜ)) 0 ≤ 4 * meetError (parity (L i)) := by
    rw [h, show err 0 0 = 0 by simp [err]]
    exact mul_nonneg (by norm_num) hnn
  by_cases h0 : L i = 0
  · exact hz (by simp [h0, parity])
  by_cases h : ∃ j, L i = Pi.single j 1
  · obtain ⟨j, he⟩ := h
    have hjm : j ∈ used L := mem_filter.mpr ⟨mem_univ _, i, he⟩
    apply hz
    rw [he, parity_comm, parity_single]
    simp [indicator, hjm]
  have bad := parity_intersection_error_of_not_singleton (L i) h0 (not_exists.mp h)
  exact (err_le_one _ _).trans (by linarith only [bad])

/-- Run all tests on output bits but complete a matching on the *input* support.
The single test on the unused set also deals with zero and duplicate parities. -/
theorem round_singletons (K : Bits ι → Bits ι) {d r : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r)
    (size : ∀ x, |d * ham (K x) 0 - d * ham x 0| ≤ r)
    (meet : ∀ x y, d * ham (K (x * y)) (K x * K y) ≤ 15 * r)
    (join : ∀ x y, d * ham (K (joinBits x y)) (joinBits (K x) (K y)) ≤ 15 * r) :
    ∃ (L : ι → Bits ι) (σ : Equiv.Perm ι),
      (∀ x, d * ham (K x) (parities L x) ≤ 240 * r) ∧
      d * ((used L)ᶜ).card ≤ 3181 * r ∧ ∀ i ∈ used L, L (σ i) = Pi.single i 1 := by
  obtain ⟨L, close⟩ := round_parities K hd (xor_defect K hd hr size meet join)
  obtain ⟨σ, hσ⟩ := match_used L (used L) (Subset.refl _)
  refine ⟨L, σ, close, ?_, hσ⟩
  rw [← ham_indicator]
  let u := indicator (used L)ᶜ
  have ht := mul_le_mul_of_nonneg_left (ham_triangle (K u) (parities L u) 0) hd
  have hp := mul_le_mul_of_nonneg_left (unused_parities L) hd
  have hq := parities_meet K L hd meet close
  change d * ham (parities L u) 0 ≤ _ at hp
  change d * ham u 0 ≤ _
  linarith only [ht, hp, hq, (abs_le.mp (size u)).1, close u]

theorem round_boolean (K : Bits ι → Bits ι) {d r : ℝ} (hd : 0 ≤ d) (hr : 0 ≤ r)
    (size : ∀ x, |d * ham (K x) 0 - d * ham x 0| ≤ r)
    (meet : ∀ x y, d * ham (K (x * y)) (K x * K y) ≤ 15 * r)
    (join : ∀ x y, d * ham (K (joinBits x y)) (joinBits (K x) (K y)) ≤ 15 * r) :
    ∃ σ : Equiv.Perm ι, ∀ s : Finset ι,
      d * ham (K (indicator s)) (indicator (s.image σ)) ≤ 3421 * r := by
  obtain ⟨L, σ, close, hu, hσ⟩ := round_singletons K hd hr size meet join
  rw [← ham_indicator] at hu
  let u := indicator (used L)ᶜ
  change d * ham u 0 ≤ _ at hu
  refine ⟨σ, fun s ↦ ?_⟩
  have hb : ham (parities L (indicator s)) (indicator (s.image σ)) ≤ ham u 0 := by
    unfold ham
    rw [← Equiv.sum_comp σ (fun i ↦ err (parities L (indicator s) i) (indicator (s.image σ) i))]
    refine sum_le_sum fun j _ ↦ ?_
    by_cases hj : j ∈ used L
    · rw [parities, hσ _ hj, parity_comm, parity_single]
      have him : σ j ∈ s.image σ ↔ j ∈ s := by simp [mem_image, σ.injective.eq_iff]
      simp [u, indicator, him, hj, err]
    · exact (err_le_one _ _).trans (by simp [u, indicator, hj, err])
  linarith only [mul_le_mul_of_nonneg_left (ham_triangle (K (indicator s))
    (parities L (indicator s)) (indicator (s.image σ))) hd, close (indicator s), hu,
    mul_le_mul_of_nonneg_left hb hd]

end Hamming

section Rank

variable {F V W U : Type*} [Field F]
  [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup W] [Module F W] [FiniteDimensional F W]
  [AddCommGroup U] [Module F U] [FiniteDimensional F U]

def dim (S : Submodule F V) : ℝ := finrank F S
def rk (f : V →ₗ[F] W) : ℝ := dim (LinearMap.range f)

theorem dim_mono {P Q : Submodule F V} (h : P ≤ Q) : dim P ≤ dim Q :=
  Nat.cast_le.mpr (Submodule.finrank_mono h)

theorem dim_sup (P Q : Submodule F V) : dim (P ⊔ Q) + dim (P ⊓ Q) = dim P + dim Q := by
  unfold dim
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq P Q

theorem dim_dist (P Q : Submodule F V) :
    (subspaceDist P Q : ℝ) + 2 * dim (P ⊓ Q) = dim P + dim Q := by
  unfold dim
  exact_mod_cast subspaceDist_add P Q

omit [FiniteDimensional F W] in
theorem dim_map (f : V →ₗ[F] W) (P : Submodule F V) :
    dim (P.map f) + dim (P ⊓ LinearMap.ker f) = dim P := by
  have h := (f.comp P.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp, Submodule.range_subtype, LinearMap.ker_comp,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype] at h
  unfold dim
  exact_mod_cast h

omit [FiniteDimensional F W] in
theorem rk_nullity (f : V →ₗ[F] W) :
    rk f + dim (LinearMap.ker f) = (finrank F V : ℝ) := by
  unfold rk dim
  exact_mod_cast f.finrank_range_add_finrank_ker

theorem rk_add (f g : V →ₗ[F] W) : rk (f + g) ≤ rk f + rk g := by
  have h : LinearMap.range (f + g) ≤ LinearMap.range f ⊔ LinearMap.range g := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.mem_sup.mpr ⟨f x, ⟨x, rfl⟩, g x, ⟨x, rfl⟩, rfl⟩
  refine (dim_mono h).trans ?_
  unfold rk dim
  exact_mod_cast Submodule.finrank_add_le_finrank_add_finrank _ _

theorem rk_diff (f g h : V →ₗ[F] W) : rk (f - h) ≤ rk (f - g) + rk (g - h) := by
  simpa only [sub_add_sub_cancel] using rk_add (f - g) (g - h)

omit [FiniteDimensional F V] [FiniteDimensional F W] in
theorem rk_sub_comm (f g : V →ₗ[F] W) : rk (f - g) = rk (g - f) := by
  unfold rk
  rw [← neg_sub g f, LinearMap.range_neg]

omit [FiniteDimensional F W] [FiniteDimensional F U] in
theorem rk_comp_left (f : V →ₗ[F] W) (g : W →ₗ[F] U) : rk (g.comp f) ≤ rk f := by
  rw [rk, LinearMap.range_comp]
  exact Nat.cast_le.mpr (Submodule.finrank_map_le _ _)

omit [FiniteDimensional F V] [FiniteDimensional F W] in
theorem rk_comp_right (f : V →ₗ[F] W) (g : W →ₗ[F] U) : rk (g.comp f) ≤ rk g :=
  dim_mono (LinearMap.range_comp_le_range f g)

/-- The invertible repair agrees on a complement to the kernel. -/
theorem invertible_repair (A : V →ₗ[F] V) :
    ∃ B : V ≃ₗ[F] V, LinearMap.ker A ⊔ LinearMap.ker (A - B.toLinearMap) = ⊤ := by
  obtain ⟨P, hP⟩ := Submodule.exists_isCompl (LinearMap.ker A)
  have hin : Function.Injective (A.comp P.subtype) := by
    apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    intro x hx
    have hx' : (x : V) ∈ LinearMap.ker A ⊓ P := ⟨hx, x.property⟩
    rw [hP.disjoint.eq_bot, Submodule.mem_bot] at hx'
    exact (Submodule.mem_bot F).mpr (Subtype.ext hx')
  obtain ⟨B, hB⟩ := Submodule.exists_linearEquiv_restrict_eq
    (LinearEquiv.ofInjective (A.comp P.subtype) hin)
  refine ⟨B, top_unique ?_⟩
  rw [← hP.sup_eq_top]
  refine sup_le_sup le_rfl ?_
  intro x hx
  exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hB ⟨x, hx⟩))

theorem repair_cost (A B : V →ₗ[F] V)
    (h : LinearMap.ker A ⊔ LinearMap.ker (A - B) = ⊤) :
    rk (A - B) ≤ dim (LinearMap.ker A) := by
  have he := dim_sup (LinearMap.ker A) (LinearMap.ker (A - B))
  rw [h, show dim (⊤ : Submodule F V) = finrank F V by simp [dim]] at he
  have hn : 0 ≤ dim (LinearMap.ker A ⊓ LinearMap.ker (A - B)) := Nat.cast_nonneg _
  linarith only [he, hn, rk_nullity (A - B)]

theorem subspaceDist_inf_two (P Q S T : Submodule F V) :
    (subspaceDist (P ⊓ Q) (S ⊓ T) : ℝ) ≤ subspaceDist P S + (subspaceDist Q T : ℝ) := by
  have h : subspaceDist (S ⊓ Q) (S ⊓ T) ≤ subspaceDist Q T := by
    rw [inf_comm S Q, inf_comm S T]
    exact subspaceDist_inf Q T S
  exact_mod_cast (subspaceDist_triangle (P ⊓ Q) (S ⊓ Q) (S ⊓ T)).trans
    (Nat.add_le_add (subspaceDist_inf P S Q) h)

theorem subspaceDist_sup_two (P Q S T : Submodule F V) :
    (subspaceDist (P ⊔ Q) (S ⊔ T) : ℝ) ≤ subspaceDist P S + (subspaceDist Q T : ℝ) := by
  have h : subspaceDist (S ⊔ Q) (S ⊔ T) ≤ subspaceDist Q T := by
    rw [sup_comm S Q, sup_comm S T]
    exact subspaceDist_sup Q T S
  exact_mod_cast (subspaceDist_triangle (P ⊔ Q) (S ⊔ Q) (S ⊔ T)).trans
    (Nat.add_le_add (subspaceDist_sup P S Q) h)

theorem dist_triangle (P Q S : Submodule F V) :
    (subspaceDist P S : ℝ) ≤ subspaceDist P Q + (subspaceDist Q S : ℝ) := by
  exact_mod_cast subspaceDist_triangle P Q S

end Rank

section Coordinates

variable {F E ι : Type*} [Field F] [AddCommGroup E] [Module F E] [DecidableEq ι]

def mask (s : Finset ι) : (ι → E) →ₗ[F] (ι → E) :=
  LinearMap.pi fun i ↦
    (if i ∈ s then LinearMap.id else (0 : E →ₗ[F] E)).comp (LinearMap.proj i)

@[simp] theorem mask_apply (s : Finset ι) (x : ι → E) (i : ι) :
    mask (F := F) s x i = if i ∈ s then x i else 0 := by
  by_cases h : i ∈ s <;> simp [mask, h]

def coord (F E : Type*) [Field F] [AddCommGroup E] [Module F E] (s : Finset ι) :
    Submodule F (ι → E) := LinearMap.range (mask s)

def cutRank (A : (ι → E) →ₗ[F] (ι → E)) (I J : Finset ι) : ℕ :=
  finrank F (LinearMap.range (mask I ∘ₗ A ∘ₗ mask J))

def diag (T : ι → E ≃ₗ[F] E) : (ι → E) →ₗ[F] (ι → E) :=
  LinearMap.pi fun i ↦ (T i).toLinearMap.comp (LinearMap.proj i)

omit [DecidableEq ι] in
@[simp] theorem diag_apply (T : ι → E ≃ₗ[F] E) (x : ι → E) (i : ι) :
    diag T x i = T i (x i) := rfl

theorem mem_coord {s : Finset ι} {x : ι → E} :
    x ∈ coord F E s ↔ ∀ i ∉ s, x i = 0 := by
  constructor
  · rintro ⟨y, rfl⟩ i hi
    simp [hi]
  · intro h
    refine ⟨x, ?_⟩
    funext i
    by_cases hi : i ∈ s
    · simp [hi]
    · simp [hi, h i hi]

theorem coord_mono {s t : Finset ι} (h : s ⊆ t) : coord F E s ≤ coord F E t :=
  fun _ hx ↦ mem_coord.mpr fun i hi ↦ mem_coord.mp hx i (mt (@h i) hi)

theorem coord_empty : coord F E (∅ : Finset ι) = ⊥ := by
  ext x
  simp [mem_coord, funext_iff]

theorem coord_union (s t : Finset ι) :
    coord F E (s ∪ t) = coord F E s ⊔ coord F E t := by
  refine le_antisymm ?_ (sup_le (coord_mono subset_union_left) (coord_mono subset_union_right))
  intro x hx
  refine Submodule.mem_sup.mpr
    ⟨mask (F := F) s x, ⟨x, rfl⟩, x - mask (F := F) s x, mem_coord.mpr ?_, by abel⟩
  intro i hi
  by_cases h : i ∈ s
  · simp [h]
  · simp [h, mem_coord.mp hx i (by simp [h, hi])]

theorem coord_inter (s t : Finset ι) :
    coord F E (s ∩ t) = coord F E s ⊓ coord F E t := by
  refine le_antisymm (le_inf (coord_mono inter_subset_left) (coord_mono inter_subset_right)) ?_
  intro x hx
  refine mem_coord.mpr fun i hi ↦ ?_
  by_cases h : i ∈ s
  · exact mem_coord.mp hx.2 i (fun hit ↦ hi (mem_inter.mpr ⟨h, hit⟩))
  · exact mem_coord.mp hx.1 i h

def unitBlock (F E : Type*) [Field F] [AddCommGroup E] [Module F E] (i : ι) :
    E →ₗ[F] (ι → E) := LinearMap.single F (fun _ : ι ↦ E) i

@[simp] theorem unitBlock_apply (i : ι) (x : E) :
    unitBlock F E i x = Pi.single i x := rfl

theorem unitBlock_range (i : ι) :
    LinearMap.range (unitBlock F E i) = coord F E {i} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact mem_coord.mpr fun j hj ↦ by simp [show j ≠ i by simpa using hj]
  · intro hx
    refine ⟨x i, ?_⟩
    funext j
    by_cases h : j = i
    · simp [h]
    · simp [h, mem_coord.mp hx j (by simpa using h)]

variable [Fintype ι]

theorem coord_univ : coord F E (univ : Finset ι) = ⊤ := by
  ext x; simp [mem_coord]

theorem mask_ker (s : Finset ι) : LinearMap.ker (mask (F := F) (E := E) s) = coord F E sᶜ := by
  ext x
  simp [mem_coord, LinearMap.mem_ker, funext_iff]

variable [FiniteDimensional F E]

theorem dim_coord (s : Finset ι) : dim (coord F E s) = (finrank F E : ℝ) * s.card := by
  induction s using Finset.induction_on with
  | empty => simp [dim, coord_empty]
  | @insert i s hi ih =>
    have hd : dim (coord F E ({i} : Finset ι)) = (finrank F E : ℝ) := by
      rw [← unitBlock_range, dim, LinearMap.finrank_range_of_inj]
      intro x y h
      simpa using congrFun h i
    have h := dim_sup (coord F E ({i} : Finset ι)) (coord F E s)
    have hc : ({i} : Finset ι) ∩ s = ∅ := by simp [hi]
    rw [← coord_union, ← coord_inter, hc, coord_empty, hd, ih, singleton_union] at h
    rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    have hz : dim (⊥ : Submodule F (ι → E)) = 0 := by simp [dim]
    linarith

omit [DecidableEq ι] in
theorem dim_blocks :
    (finrank F (ι → E) : ℝ) = (finrank F E : ℝ) * Fintype.card ι := by
  simp [Module.finrank_pi_fintype, mul_comm]

theorem dim_outside (s : Finset ι) :
    dim (coord F E sᶜ) = (finrank F E : ℝ) * Fintype.card ι - (finrank F E : ℝ) * s.card := by
  rw [dim_coord, card_compl, Nat.cast_sub (card_le_univ _), mul_sub]

theorem cut_rank_eq (A : (ι → E) →ₗ[F] (ι → E)) (s t : Finset ι) :
    (cutRank A s t : ℝ) + dim ((coord F E t).map A ⊓ coord F E sᶜ) =
      dim ((coord F E t).map A) := by
  have h := dim_map (mask (F := F) (E := E) s) ((coord F E t).map A)
  rw [mask_ker] at h
  rw [cutRank, LinearMap.range_comp, LinearMap.range_comp]
  exact h

theorem cut_rank_perturb (A B : (ι → E) →ₗ[F] (ι → E)) (s t : Finset ι) :
    (cutRank A s t : ℝ) ≤ cutRank B s t + rk (A - B) := by
  have h := rk_add (mask s ∘ₗ B ∘ₗ mask t) (mask s ∘ₗ (A - B) ∘ₗ mask t)
  rw [← LinearMap.comp_add, ← LinearMap.add_comp, show B + (A - B) = A by abel] at h
  refine h.trans (add_le_add_right ?_ _)
  exact (rk_comp_left _ _).trans (rk_comp_right _ _)

theorem outside_dist (s t : Finset ι) :
    (subspaceDist (coord F E sᶜ) (coord F E tᶜ) : ℝ) =
      (finrank F E : ℝ) * ham (indicator s) (indicator t) := by
  have h := dim_dist (coord F E sᶜ) (coord F E tᶜ)
  rw [← coord_inter, ← Finset.compl_union, dim_outside, dim_outside, dim_outside] at h
  have he := ham_meet (indicator s) (indicator t)
  rw [ham_indicator, ham_indicator, ham_ones (indicator s * indicator t), ones_meet,
    ones_indicator, ones_indicator] at he
  have hcard : ((s ∪ t).card : ℝ) + (s ∩ t).card = (s.card : ℝ) + t.card := by
    exact_mod_cast card_union_add_card_inter s t
  linarith only [h, congrArg ((finrank F E : ℝ) * ·) he,
    congrArg ((finrank F E : ℝ) * ·) hcard]

end Coordinates

section Rounding

variable {F E ι : Type*} [Field F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]
  [Fintype ι] [DecidableEq ι]

theorem indicator_meet (s t : Finset ι) :
    indicator s * indicator t = indicator (s ∩ t) := by
  simpa using (congrArg indicator (ones_meet (indicator s) (indicator t)))

theorem indicator_join (s t : Finset ι) :
    joinBits (indicator s) (indicator t) = indicator (s ∪ t) := by
  simpa using (congrArg indicator (ones_join (indicator s) (indicator t)))

theorem cut_dist (B : (ι → E) ≃ₗ[F] (ι → E)) (s t : Finset ι) :
    (subspaceDist ((coord F E tᶜ).map B.toLinearMap) (coord F E sᶜ) : ℝ) =
      2 * cutRank B.toLinearMap s tᶜ + (finrank F E : ℝ) * t.card -
        (finrank F E : ℝ) * s.card := by
  have h := dim_dist ((coord F E tᶜ).map B.toLinearMap) (coord F E sᶜ)
  have hc := cut_rank_eq B.toLinearMap s tᶜ
  have he : dim ((coord F E tᶜ).map B.toLinearMap) = dim (coord F E tᶜ) := by
    simp [dim, LinearEquiv.finrank_map_eq]
  rw [he, dim_outside, dim_outside] at h
  rw [he, dim_outside] at hc
  linarith only [h, hc]

theorem round_spaces (B : (ι → E) ≃ₗ[F] (ι → E)) (K : Finset ι → Finset ι)
    {r : ℝ} (hr : 0 ≤ r)
    (size : ∀ J, |(finrank F E : ℝ) * (K J).card - (finrank F E : ℝ) * J.card| ≤ r)
    (close : ∀ J, (subspaceDist ((coord F E Jᶜ).map B.toLinearMap) (coord F E (K J)ᶜ) : ℝ)
      ≤ 5 * r) :
    ∃ σ : Equiv.Perm ι, ∀ J, (subspaceDist (coord F E (K J)ᶜ) (coord F E (J.image σ)ᶜ) : ℝ)
      ≤ 3421 * r := by
  let f : Bits ι → Bits ι := fun x ↦ indicator (K (ones x))
  let Y (s : Finset ι) := (coord F E sᶜ).map B.toLinearMap
  let Z (s : Finset ι) := coord F E (K s)ᶜ
  have hsize (x : Bits ι) :
      |(finrank F E : ℝ) * ham (f x) 0 - (finrank F E : ℝ) * ham x 0| ≤ r := by
    unfold f
    rw [ham_indicator, ham_ones]
    exact size _
  have hmeet (x y : Bits ι) : (finrank F E : ℝ) * ham (f (x * y)) (f x * f y) ≤ 15 * r := by
    unfold f
    rw [ones_meet, indicator_meet, ← outside_dist (F := F) (E := E), Finset.compl_inter,
      coord_union]
    let s := ones x
    let t := ones y
    change (subspaceDist (Z (s ∩ t)) (Z s ⊔ Z t) : ℝ) ≤ _
    have he : Y (s ∩ t) = Y s ⊔ Y t := by
      simp only [Y, Finset.compl_inter, coord_union, Submodule.map_sup]
    have h := dist_triangle (Z (s ∩ t)) (Y (s ∩ t)) (Z s ⊔ Z t)
    rw [subspaceDist_comm (Z (s ∩ t)) (Y (s ∩ t)), he] at h
    have hst : (subspaceDist (Y (s ∩ t)) (Z (s ∩ t)) : ℝ) ≤ 5 * r := close _
    rw [he] at hst
    have hs : (subspaceDist (Y s) (Z s) : ℝ) ≤ 5 * r := close _
    have ht : (subspaceDist (Y t) (Z t) : ℝ) ≤ 5 * r := close _
    linarith only [h, hst, hs, ht, subspaceDist_sup_two (Y s) (Y t) (Z s) (Z t)]
  have hjoin (x y : Bits ι) :
      (finrank F E : ℝ) * ham (f (joinBits x y)) (joinBits (f x) (f y)) ≤ 15 * r := by
    unfold f
    rw [ones_join, indicator_join, ← outside_dist (F := F) (E := E), Finset.compl_union,
      coord_inter]
    let s := ones x
    let t := ones y
    change (subspaceDist (Z (s ∪ t)) (Z s ⊓ Z t) : ℝ) ≤ _
    have he : Y (s ∪ t) = Y s ⊓ Y t := by
      unfold Y
      rw [Finset.compl_union, coord_inter, Submodule.map_inf _ B.injective]
    have h := dist_triangle (Z (s ∪ t)) (Y (s ∪ t)) (Z s ⊓ Z t)
    rw [subspaceDist_comm (Z (s ∪ t)) (Y (s ∪ t)), he] at h
    have hst : (subspaceDist (Y (s ∪ t)) (Z (s ∪ t)) : ℝ) ≤ 5 * r := close _
    rw [he] at hst
    have hs : (subspaceDist (Y s) (Z s) : ℝ) ≤ 5 * r := close _
    have ht : (subspaceDist (Y t) (Z t) : ℝ) ≤ 5 * r := close _
    linarith only [h, hst, hs, ht, subspaceDist_inf_two (Y s) (Y t) (Z s) (Z t)]
  obtain ⟨σ, hσ⟩ := round_boolean f (Nat.cast_nonneg _) hr hsize hmeet hjoin
  exact ⟨σ, fun s ↦ by simpa only [f, ones_indicator, outside_dist] using hσ s⟩

/-- broadcast core (5). The same permutation works for every cut, prior to any diagonal completion. -/
theorem round_cuts_and_distance (A : (ι → E) →ₗ[F] (ι → E)) (K : Finset ι → Finset ι)
    {r : ℝ} (hr : 0 ≤ r)
    (deficiency : (finrank F E : ℝ) * Fintype.card ι ≤ (finrank F (LinearMap.range A) : ℝ) + r)
    (size : ∀ J, |(finrank F E : ℝ) * (K J).card - (finrank F E : ℝ) * J.card| ≤ r)
    (cuts : ∀ J, (cutRank A (K J) Jᶜ : ℝ) ≤ r) :
    ∃ σ : Equiv.Perm ι, ∀ J : Finset ι,
      (finrank F E : ℝ) * (K J ∆ J.image σ).card ≤ 3421 * r ∧
      (cutRank A (J.image σ) Jᶜ : ℝ) ≤ 2 ^ 14 * r := by
  obtain ⟨B, hB⟩ := invertible_repair A
  have cost : rk (A - B.toLinearMap) ≤ r := by
    have h := rk_nullity A
    rw [dim_blocks] at h
    change _ ≤ rk A + r at deficiency
    exact (repair_cost A B.toLinearMap hB).trans (by linarith)
  have close (J : Finset ι) :
      (subspaceDist ((coord F E Jᶜ).map B.toLinearMap) (coord F E (K J)ᶜ) : ℝ) ≤ 5 * r := by
    rw [cut_dist]
    have hp := cut_rank_perturb B.toLinearMap A (K J) Jᶜ
    rw [rk_sub_comm] at hp
    linarith only [hp, cost, cuts J, (abs_le.mp (size J)).1]
  obtain ⟨σ, hσ⟩ := round_spaces B K hr size close
  refine ⟨σ, fun J ↦ ⟨?_, ?_⟩⟩
  · simpa only [outside_dist, ham_symmDiff] using hσ J
  have h := dist_triangle ((coord F E Jᶜ).map B.toLinearMap)
    (coord F E (K J)ᶜ) (coord F E (J.image σ)ᶜ)
  rw [cut_dist, card_image_of_injective _ σ.injective] at h
  linarith only [h, hσ J, close J, cost, hr, cut_rank_perturb A B.toLinearMap (J.image σ) Jᶜ]

theorem round_cuts (A : (ι → E) →ₗ[F] (ι → E)) (K : Finset ι → Finset ι)
    {r : ℝ} (hr : 0 ≤ r)
    (deficiency : (finrank F E : ℝ) * Fintype.card ι ≤ (finrank F (LinearMap.range A) : ℝ) + r)
    (size : ∀ J, |(finrank F E : ℝ) * (K J).card - (finrank F E : ℝ) * J.card| ≤ r)
    (cuts : ∀ J, (cutRank A (K J) Jᶜ : ℝ) ≤ r) :
    ∃ σ : Equiv.Perm ι, ∀ J : Finset ι, (cutRank A (J.image σ) Jᶜ : ℝ) ≤ 2 ^ 14 * r := by
  obtain ⟨σ, hσ⟩ := round_cuts_and_distance A K hr deficiency size cuts
  exact ⟨σ, fun J ↦ (hσ J).2⟩

end Rounding

section Bernoulli

variable {ι : Type*}

def bern (s : Finset ι) (f : Finset ι → ℝ) (u : ℝ) : ℝ :=
  ∑ J ∈ s.powerset, u ^ J.card * (1 - u) ^ (s.card - J.card) * f J

def flux [DecidableEq ι] (s : Finset ι) (f : Finset ι → ℝ) (J : Finset ι) : ℝ :=
  ∑ i ∈ s, (f (insert i J) - f J)

theorem bern_insert [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∉ s) (f : Finset ι → ℝ) (u : ℝ) :
    bern (insert i s) f u = (1 - u) * bern s f u + u * bern s (fun J ↦ f (insert i J)) u := by
  simp only [bern, sum_powerset_insert hi, card_insert_of_notMem hi, mul_sum]
  congr 1
  · refine sum_congr rfl fun J hJ ↦ ?_
    have hle := card_le_card (mem_powerset.mp hJ)
    rw [show s.card + 1 - J.card = s.card - J.card + 1 by omega, pow_succ]
    ring
  · refine sum_congr rfl fun J hJ ↦ ?_
    rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp hJ) hi), Nat.add_sub_add_right,
      pow_succ]
    ring

@[simp] theorem bern_empty (f : Finset ι → ℝ) (u : ℝ) : bern ∅ f u = f ∅ := by
  simp [bern]

theorem bern_const (s : Finset ι) (c u : ℝ) : bern s (fun _ ↦ c) u = c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [bern_insert hi, ih]; ring

theorem bern_add (s : Finset ι) (f g : Finset ι → ℝ) (u : ℝ) :
    bern s (fun J ↦ f J + g J) u = bern s f u + bern s g u := by
  simp [bern, mul_add, sum_add_distrib]

theorem bern_sub (s : Finset ι) (f g : Finset ι → ℝ) (u : ℝ) :
    bern s (fun J ↦ f J - g J) u = bern s f u - bern s g u := by
  simp only [bern, mul_sub, sum_sub_distrib]

theorem bern_mul (s : Finset ι) (c : ℝ) (f : Finset ι → ℝ) (u : ℝ) :
    bern s (fun J ↦ c * f J) u = c * bern s f u := by
  simp only [bern, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

theorem bern_congr (s : Finset ι) {f g : Finset ι → ℝ} (u : ℝ)
    (h : ∀ J ⊆ s, f J = g J) : bern s f u = bern s g u :=
  sum_congr rfl fun J hJ ↦ by rw [h J (mem_powerset.mp hJ)]

theorem bern_mono (s : Finset ι) {f g : Finset ι → ℝ} {u : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 1) (h : ∀ J, f J ≤ g J) : bern s f u ≤ bern s g u := by
  have h1 : 0 ≤ 1 - u := sub_nonneg.mpr hu'
  exact sum_le_sum fun J _ ↦ mul_le_mul_of_nonneg_left (h J) (by positivity)

variable [DecidableEq ι]

theorem bern_card (s : Finset ι) (u : ℝ) :
    bern s (fun J ↦ (J.card : ℝ)) u = u * s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have h : bern s (fun J ↦ ((insert i J).card : ℝ)) u =
        bern s (fun J ↦ (J.card : ℝ) + 1) u := by
      exact bern_congr s u fun J hJ ↦ by simp [card_insert_of_notMem (notMem_mono hJ hi)]
    rw [bern_insert hi, h, bern_add, bern_const, ih, card_insert_of_notMem hi]
    push_cast
    ring

/-- Finite Russo--Margulis formula. Summing increments on *absent* sites contributes
the factor `1 - u`. The identity also holds at the endpoints, without division. -/
theorem russo_margulis (s : Finset ι) (f : Finset ι → ℝ) (u : ℝ) :
    ∃ v, HasDerivAt (bern s f) v u ∧ (1 - u) * v = bern s (flux s f) u := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    refine ⟨0, ?_, by simp [flux]⟩
    simpa only [show bern (∅ : Finset ι) f = fun _ ↦ f ∅ by funext; simp] using
      (hasDerivAt_const u (f ∅))
  | @insert i s hi ih =>
    let g := fun J : Finset ι ↦ f (insert i J)
    obtain ⟨a, ha, ea⟩ := ih f
    obtain ⟨b, hb, eb⟩ := ih g
    have hf : bern (insert i s) f = fun t ↦ (1 - t) * bern s f t + t * bern s g t :=
      funext (bern_insert hi f)
    rw [hf]
    refine ⟨_, ((((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).mul ha).add
      ((hasDerivAt_id' u).mul hb)), ?_⟩
    have h₀ : flux (insert i s) f = fun J ↦ (g J - f J) + flux s f J := by
      funext J; simp only [flux, sum_insert hi, g]
    have h₁ : (fun J ↦ flux (insert i s) f (insert i J)) = flux s g := by
      funext J
      simp only [flux, sum_insert hi, insert_idem, sub_self, zero_add]
      exact sum_congr rfl fun j _ ↦ by simp only [g, insert_comm j i]
    rw [bern_insert hi, h₁, h₀, bern_add, bern_sub, ← ea, ← eb]
    simp only [Pi.sub_apply]
    ring

theorem bern_select [Fintype ι] (R : Finset ι → ℝ) {r d θ : ℝ} (hr : 0 ≤ r)
    (hd : 0 ≤ d) (hθ : 0 < θ) (hθ' : θ ≤ 1) (bounds : ∀ J, 0 ≤ R J ∧ R J ≤ r) :
    ∃ J : Finset ι, d * J.card + flux univ R J ≤ θ * d * Fintype.card ι + r / θ := by
  choose v hv he using russo_margulis univ R
  have hc : Continuous (bern univ R) := continuous_iff_continuousAt.mpr fun u ↦
    (hv u).continuousAt
  obtain ⟨u, hu, hvu⟩ := exists_hasDerivAt_eq_slope (bern univ R) v hθ hc.continuousOn
    (fun t _ ↦ hv t)
  have hu' := hu.2.le.trans hθ'
  have hbound : v u ≤ r / θ := by
    have h₀ := bern_mono univ (u := 0) le_rfl zero_le_one (fun J ↦ (bounds J).1)
    have h₁ := bern_mono univ hθ.le hθ' (fun J ↦ (bounds J).2)
    rw [bern_const] at h₀ h₁
    rw [hvu, sub_zero]
    exact div_le_div_of_nonneg_right (by linarith) hθ.le
  have hf : bern univ (flux univ R) u ≤ r / θ := by
    rw [← he]
    exact (mul_le_mul_of_nonneg_left hbound (sub_nonneg.mpr hu')).trans
      (mul_le_of_le_one_left (div_nonneg hr hθ.le) (by linarith [hu.1]))
  let score (J : Finset ι) := d * J.card + flux univ R J
  obtain ⟨J, _, hJ⟩ := exists_min_image univ score univ_nonempty
  have hm := bern_mono univ hu.1.le hu' (fun J' ↦ hJ J' (mem_univ _))
  change bern univ (fun _ ↦ score J) u ≤ bern univ score u at hm
  rw [bern_const, show score = fun S ↦ d * S.card + flux univ R S by rfl,
    bern_add, bern_mul, bern_card, card_univ] at hm
  refine ⟨J, hm.trans (add_le_add ?_ hf)⟩
  rw [← mul_assoc, mul_comm d]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu.2.le hd) (Nat.cast_nonneg _)

end Bernoulli

section CutGeometry

variable {F E ι : Type*} [Field F] [AddCommGroup E] [Module F E]

def diagMap (D : ι → E →ₗ[F] E) : (ι → E) →ₗ[F] (ι → E) where
  toFun x i := D i (x i)
  map_add' x y := by funext i; simp
  map_smul' c x := by funext i; simp

@[simp] theorem diagMap_apply (D : ι → E →ₗ[F] E) (x : ι → E) (i : ι) :
    diagMap D x i = D i (x i) := rfl

theorem diagMap_unit [DecidableEq ι] (D : ι → E →ₗ[F] E) (i : ι) (x : E) :
    diagMap D (unitBlock F E i x) = unitBlock F E i (D i x) := by
  funext j
  by_cases h : j = i <;> simp [h]

variable [FiniteDimensional F E] [Fintype ι]

theorem diag_repair (D : ι → E →ₗ[F] E) :
    ∃ T : ι → E ≃ₗ[F] E, rk (diagMap D - diag T) ≤ dim (LinearMap.ker (diagMap D)) := by
  choose T hT using fun i ↦ invertible_repair (D i)
  refine ⟨T, repair_cost _ _ (top_unique ?_)⟩
  intro x _
  have hw (i : ι) : ∃ y ∈ LinearMap.ker (D i),
      ∃ z ∈ LinearMap.ker (D i - (T i).toLinearMap), y + z = x i := by
    rw [← Submodule.mem_sup, hT]
    exact Submodule.mem_top
  choose y hy z hz he using hw
  refine Submodule.mem_sup.mpr ⟨y, ?_, z, ?_, funext he⟩
  · exact LinearMap.mem_ker.mpr (funext fun i ↦ LinearMap.mem_ker.mp (hy i))
  · exact LinearMap.mem_ker.mpr (funext fun i ↦ LinearMap.mem_ker.mp (hz i))

variable [DecidableEq ι] (A : (ι → E) →ₗ[F] (ι → E))

/-- The tested coordinate space together with its image. -/
def shadow (J : Finset ι) := coord F E J ⊔ (coord F E J).map A
def excess (J : Finset ι) : ℝ := cutRank A Jᶜ J

theorem shadow_dim (J : Finset ι) :
    dim (shadow A J) = (finrank F E : ℝ) * J.card + excess A J := by
  have h := dim_sup (coord F E J) ((coord F E J).map A)
  have hc := cut_rank_eq A Jᶜ J
  rw [compl_compl, inf_comm] at hc
  rw [dim_coord] at h
  unfold shadow excess
  linarith only [h, hc]

omit [FiniteDimensional F E] [Fintype ι] in
theorem shadow_insert (J : Finset ι) (i : ι) :
    shadow A (insert i J) = (shadow A J ⊔ coord F E {i}) ⊔ (coord F E {i}).map A := by
  unfold shadow
  rw [← singleton_union, coord_union, Submodule.map_sup]
  ac_rfl

def gain (J : Finset ι) (i : ι) : ℝ :=
  dim (shadow A (insert i J)) - dim (shadow A J ⊔ coord F E {i})

theorem gain_identity (J : Finset ι) (i : ι) :
    gain A J i = (excess A (insert i J) - excess A J) +
      dim (shadow A J ⊓ coord F E {i}) - (if i ∈ J then (finrank F E : ℝ) else 0) := by
  have h := dim_sup (shadow A J) (coord F E {i})
  rw [shadow_dim, dim_coord, card_singleton, Nat.cast_one] at h
  rw [gain, shadow_dim]
  by_cases hi : i ∈ J
  · rw [ite_eq_left hi, insert_eq_of_mem hi]
    linarith only [h]
  · rw [ite_eq_right hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    linarith only [h]

theorem sum_inter_blocks (Z : Submodule F (ι → E)) (s : Finset ι) :
    (∑ i ∈ s, dim (Z ⊓ coord F E {i})) ≤ dim (Z ⊓ coord F E s) := by
  induction s using Finset.induction_on with
  | empty => simp [dim]
  | @insert i s hi ih =>
    let P := Z ⊓ coord F E ({i} : Finset ι)
    let Q := Z ⊓ coord F E s
    have hdis : P ⊓ Q = ⊥ := by
      refine bot_unique (le_trans (inf_le_inf (show P ≤ coord F E {i} from inf_le_right)
        (show Q ≤ coord F E s from inf_le_right)) ?_)
      rw [← coord_inter, show ({i} : Finset ι) ∩ s = ∅ by simp [hi], coord_empty]
    have hsup : P ⊔ Q ≤ Z ⊓ coord F E (insert i s) := by
      rw [← singleton_union, coord_union]
      exact sup_le (inf_le_inf le_rfl le_sup_left) (inf_le_inf le_rfl le_sup_right)
    have he := dim_sup P Q
    rw [hdis, show dim (⊥ : Submodule F (ι → E)) = 0 by simp [dim], add_zero] at he
    rw [sum_insert hi]
    exact (add_le_add le_rfl ih).trans (he.ge.trans (dim_mono hsup))

/-- This is the correction term in Russo--Margulis: already occupied parts
of blocks outside `J` cost at most the cut rank, not `d` per block. -/
theorem gain_sum (J : Finset ι) :
    (∑ i, gain A J i) ≤ flux univ (excess A) J + excess A J := by
  have h := sum_inter_blocks (shadow A J) univ
  rw [coord_univ, inf_top_eq, shadow_dim] at h
  have he : (∑ i, if i ∈ J then (finrank F E : ℝ) else 0) = (finrank F E : ℝ) * J.card := by
    rw [← sum_filter]
    simp [mul_comm]
  simp only [gain_identity, sum_sub_distrib, sum_add_distrib, flux] at *
  linarith

/-- broadcast core §3.1: expected new directions from absent blocks, including the cut correction. -/
theorem russo_margulis_cut {u r : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (cuts : ∀ J : Finset ι, (cutRank A J Jᶜ : ℝ) ≤ r) :
    bern univ (fun J ↦ ∑ i ∈ Jᶜ, gain A J i) u ≤
      (1 - u) * deriv (bern univ (excess A)) u + r := by
  obtain ⟨v, hv, he⟩ := russo_margulis univ (excess A) u
  rw [hv.deriv, he, ← bern_const (univ : Finset ι) r u, ← bern_add]
  refine bern_mono univ hu hu' fun J ↦ ?_
  have hsum : (∑ i ∈ Jᶜ, gain A J i) = ∑ i, gain A J i := by
    refine sum_subset (subset_univ _) fun i _ hi ↦ ?_
    have hi' : i ∈ J := by simpa using hi
    have hle : coord F E {i} ≤ shadow A J :=
      (coord_mono (singleton_subset_iff.mpr hi')).trans le_sup_left
    rw [gain, insert_eq_of_mem hi', sup_eq_left.mpr hle, sub_self]
  rw [hsum]
  exact (gain_sum A J).trans (add_le_add le_rfl (by
    simpa only [excess, compl_compl] using cuts Jᶜ))

theorem sum_image_dim (Z : Submodule F (ι → E)) (s : Finset ι) :
    dim (Z ⊔ (coord F E s).map A) - dim Z ≤
      ∑ i ∈ s, (dim (Z ⊔ (coord F E {i}).map A) - dim Z) := by
  induction s using Finset.induction_on with
  | empty => simp [coord_empty]
  | @insert i s hi ih =>
    let P := Z ⊔ (coord F E ({i} : Finset ι)).map A
    let Q := Z ⊔ (coord F E s).map A
    have hh : Z ≤ P ⊓ Q := le_inf le_sup_left le_sup_left
    have he : Z ⊔ (coord F E (insert i s)).map A = P ⊔ Q := by
      rw [← singleton_union, coord_union, Submodule.map_sup]
      simp [P, Q, sup_assoc, sup_left_comm, sup_comm]
    rw [he, sum_insert hi]
    change dim (P ⊔ Q) - dim Z ≤ dim P - dim Z + _
    change dim Q - dim Z ≤ _ at ih
    linarith only [ih, dim_mono hh, dim_sup P Q]

omit [FiniteDimensional F E] in
/-- Split off the coordinate part of every column modulo `Z`. A complement
to `Z + E_i` makes the remaining directions independent from `E_i` modulo `Z`. -/
theorem local_lift (Z : Submodule F (ι → E)) (i : ι) :
    ∃ (P : Submodule F (ι → E)) (D : E →ₗ[F] E),
      IsCompl (Z ⊔ coord F E {i}) P ∧
      ∀ x, A (unitBlock F E i x) - unitBlock F E i (D x) ∈ Z ⊔ P := by
  obtain ⟨P, hp⟩ := Submodule.exists_isCompl (Z ⊔ coord F E {i})
  let R := Z ⊔ P
  let q := (unitBlock F E i).coprod R.subtype
  have hq : LinearMap.range q = ⊤ := by
    rw [show q = (unitBlock F E i).coprod R.subtype by rfl, LinearMap.range_coprod,
      unitBlock_range, Submodule.range_subtype, ← hp.sup_eq_top]
    unfold R
    ac_rfl
  obtain ⟨g, hg⟩ := q.exists_rightInverse_of_surjective hq
  let D := (LinearMap.fst F E R) ∘ₗ g ∘ₗ A ∘ₗ unitBlock F E i
  refine ⟨P, D, hp, fun x ↦ ?_⟩
  let v := A (unitBlock F E i x)
  have h : unitBlock F E i (D x) + ((g v).2 : ι → E) = v := LinearMap.congr_fun hg v
  have he : v - unitBlock F E i (D x) = ((g v).2 : ι → E) := by
    exact sub_eq_iff_eq_add.mpr (h.symm.trans (add_comm _ _))
  change v - unitBlock F E i (D x) ∈ R
  rw [he]
  exact (g v).2.property

theorem local_cost (J : Finset ι) (D : ι → E →ₗ[F] E) (i : ι)
    (P : Submodule F (ι → E)) (hp : IsCompl (shadow A J ⊔ coord F E {i}) P)
    (hd : ∀ x, A (unitBlock F E i x) - unitBlock F E i (D i x) ∈ shadow A J ⊔ P) :
    dim (shadow A J ⊔ (coord F E {i}).map (A - diagMap D)) - dim (shadow A J) ≤ gain A J i := by
  let Z := shadow A J
  let U := Z ⊔ coord F E ({i} : Finset ι)
  let W := Z ⊔ (coord F E ({i} : Finset ι)).map (A - diagMap D)
  have hw : W ≤ Z ⊔ P := by
    refine sup_le le_sup_left ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [← unitBlock_range] at hx
    obtain ⟨y, rfl⟩ := hx
    rw [LinearMap.sub_apply, diagMap_unit]
    exact hd y
  have hinter : W ⊓ U ≤ Z := by
    intro x hx
    obtain ⟨z, hz, p, hpm, he⟩ := Submodule.mem_sup.mp (hw hx.1)
    have hp' : p ∈ U ⊓ P := by
      refine ⟨?_, hpm⟩
      have h : p = x - z := by rw [← he]; abel
      rw [h]
      exact U.sub_mem hx.2 (Submodule.mem_sup_left hz)
    have hbot : U ⊓ P = ⊥ := hp.disjoint.eq_bot
    rw [hbot, Submodule.mem_bot] at hp'
    simpa [← he, hp'] using hz
  have hsum : W ⊔ U ≤ shadow A (insert i J) := by
    rw [shadow_insert]
    have hu : U ≤ (shadow A J ⊔ coord F E {i}) ⊔ (coord F E {i}).map A := le_sup_left
    refine sup_le (sup_le (le_trans le_sup_left hu) ?_) hu
    rintro _ ⟨x, hx, rfl⟩
    rw [LinearMap.sub_apply]
    refine Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.mem_map_of_mem hx)) (hu ?_)
    apply Submodule.mem_sup_right
    rw [← unitBlock_range] at hx ⊢
    obtain ⟨y, rfl⟩ := hx
    exact ⟨D i y, (diagMap_unit D i y).symm⟩
  change dim W - dim Z ≤ dim (shadow A (insert i J)) - dim U
  linarith only [dim_mono hinter, dim_mono hsum, dim_sup W U]

theorem diagonal_at_cut (J : Finset ι) :
    ∃ D : ι → E →ₗ[F] E, rk (A - diagMap D) ≤
      (finrank F E : ℝ) * J.card + flux univ (excess A) J + 2 * excess A J := by
  choose P D hp hd using local_lift A (shadow A J)
  have h := sum_image_dim (A - diagMap D) (shadow A J) univ
  rw [coord_univ, Submodule.map_top] at h
  have hb := h.trans ((sum_le_sum fun i _ ↦ local_cost A J D i (P i) (hp i) (hd i)).trans
    (gain_sum A J))
  have hr := dim_mono (le_sup_right : LinearMap.range (A - diagMap D) ≤
    shadow A J ⊔ LinearMap.range (A - diagMap D))
  refine ⟨D, ?_⟩
  unfold rk
  linarith only [hr, hb, shadow_dim A J]

end CutGeometry

section Approximation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem choose_small_cut (R : Finset ι → ℝ) {m : ℕ} {d r : ℝ}
    (hm : Fintype.card ι ≤ m) (hd : 0 ≤ d) (hr : 0 ≤ r) (hsmall : r ≤ d * m)
    (bounds : ∀ J, 0 ≤ R J ∧ R J ≤ r) :
    ∃ J, d * J.card + flux univ R J + 2 * R J ≤ 4 * Real.sqrt (r * d * m) := by
  rcases hr.eq_or_lt with hz | hr'
  · have hR (J) : R J = 0 := le_antisymm ((bounds J).2.trans_eq hz.symm) (bounds J).1
    exact ⟨∅, by simp [flux, hR, ← hz]⟩
  let S := Real.sqrt (r * d * m)
  have hrs : r ≤ S := Real.le_sqrt_of_sq_le (by
    rw [sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left hsmall hr)
  have hs : 0 < S := hr'.trans_le hrs
  let θ := r / S
  have ht : 0 < θ := div_pos hr' hs
  have ht' : θ ≤ 1 := (div_le_one hs).mpr hrs
  obtain ⟨J, hJ⟩ := bern_select R hr hd ht ht' bounds
  have hdθ : θ * d * m = S := by
    change r / S * d * m = S
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff hs.ne', ← sq]
    exact (Real.sq_sqrt (by positivity : 0 ≤ r * d * m)).symm
  have hb : r / θ = S := by
    rw [div_eq_iff ht.ne']
    exact (mul_div_cancel₀ r hs.ne').symm
  have hm' : θ * d * Fintype.card ι ≤ S :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (mul_nonneg ht.le hd)).trans_eq hdθ
  refine ⟨J, ?_⟩
  change _ ≤ 4 * S
  linarith only [hJ, hb, hm', (bounds J).2, hrs]

variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]
  (A : (ι → E) →ₗ[F] (ι → E)) {m : ℕ} {r : ℝ}

omit [DecidableEq ι] in
theorem ambient_rank (hm : Fintype.card ι ≤ m) :
    rk A ≤ (finrank F E : ℝ) * m := by
  have h : rk A ≤ (finrank F (ι → E) : ℝ) := Nat.cast_le.mpr A.finrank_range_le
  rw [dim_blocks] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (Nat.cast_nonneg _))

omit [FiniteDimensional F E] in
theorem large_budget (h : (finrank F E : ℝ) * m ≤ r) :
    (finrank F E : ℝ) * m ≤ Real.sqrt (r * finrank F E * m) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq, mul_assoc r]
  exact mul_le_mul_of_nonneg_right h (by positivity)

/-- Without a deficiency assumption the diagonal blocks need not be invertible. -/
theorem block_diagonal_approx (hr : 0 ≤ r) (hm : Fintype.card ι ≤ m)
    (cuts : ∀ J : Finset ι, (cutRank A J Jᶜ : ℝ) ≤ r) :
    ∃ D : ι → E →ₗ[F] E, (finrank F (LinearMap.range (A - diagMap D)) : ℝ)
      ≤ 4 * Real.sqrt (r * finrank F E * m) := by
  rcases le_total r ((finrank F E : ℝ) * m) with hsmall | hlarge
  · have bounds (J) : 0 ≤ excess A J ∧ excess A J ≤ r := by
      exact ⟨Nat.cast_nonneg _, by simpa only [excess, compl_compl] using cuts Jᶜ⟩
    obtain ⟨J, hJ⟩ := choose_small_cut (excess A) hm (Nat.cast_nonneg _) hr hsmall bounds
    obtain ⟨D, hD⟩ := diagonal_at_cut A J
    exact ⟨D, hD.trans hJ⟩
  · refine ⟨0, (ambient_rank (A - diagMap 0) hm).trans ?_⟩
    linarith only [large_budget hlarge, Real.sqrt_nonneg (r * finrank F E * m)]

theorem diagonal_approx_of_disjoint (hr : 0 ≤ r) (hm : Fintype.card ι ≤ m)
    (cuts : ∀ I J : Finset ι, Disjoint I J → (cutRank A I J : ℝ) ≤ r) :
    ∃ D : ι → E →ₗ[F] E, (finrank F (LinearMap.range (A - diagMap D)) : ℝ)
      ≤ 4 * Real.sqrt (r * finrank F E * m) :=
  block_diagonal_approx A hr hm fun J ↦ cuts J Jᶜ disjoint_compl_right

/-- With small deficiency, the diagonal approximation can be taken blockwise invertible. -/
theorem diagonal_approx (hr : 0 ≤ r) (hm : Fintype.card ι ≤ m)
    (deficiency : (finrank F E : ℝ) * Fintype.card ι ≤ (finrank F (LinearMap.range A) : ℝ) + r)
    (cuts : ∀ J : Finset ι, (cutRank A J Jᶜ : ℝ) ≤ r) :
    ∃ T : ι → E ≃ₗ[F] E, (finrank F (LinearMap.range (A - diag T)) : ℝ)
      ≤ 9 * Real.sqrt (r * finrank F E * m) := by
  rcases le_total r ((finrank F E : ℝ) * m) with hsmall | hlarge
  · obtain ⟨D, hD⟩ := block_diagonal_approx A hr hm cuts
    obtain ⟨T, hT⟩ := diag_repair D
    have he := rk_nullity (diagMap D)
    rw [dim_blocks] at he
    have hb := rk_add (A - diagMap D) (diagMap D)
    rw [sub_add_cancel] at hb
    have hs : r ≤ Real.sqrt (r * finrank F E * m) := Real.le_sqrt_of_sq_le (by
      rw [sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left hsmall hr)
    change _ ≤ rk A + r at deficiency
    change rk (A - diagMap D) ≤ _ at hD
    refine ⟨T, (rk_diff A (diagMap D) (diag T)).trans ?_⟩
    linarith only [hb, he, hT, deficiency, hD, hs]
  · let T := fun _ : ι ↦ LinearEquiv.refl F E
    refine ⟨T, (ambient_rank (A - diag T) hm).trans ?_⟩
    linarith only [large_budget hlarge, Real.sqrt_nonneg (r * finrank F E * m)]

end Approximation

section Matrices

variable {F α ι : Type*} [Field F]

/-- The second coordinate indexes blocks, as in `Matrix.blockDiagonal`. -/
def blockCut (A : Matrix (α × ι) (α × ι) F) (I J : Finset ι) :
    Matrix (α × ↥I) (α × ↥J) F :=
  A.submatrix (fun p ↦ (p.1, p.2.val)) (fun p ↦ (p.1, p.2.val))

variable [Fintype α] [Fintype ι] [DecidableEq ι] [DecidableEq α]

def asBlocks : Matrix (α × ι) (α × ι) F ≃ₗ[F] Module.End F (ι → α → F) :=
  Matrix.toLin'.trans ((LinearEquiv.funCongrLeft F F (Equiv.prodComm ι α)).trans
    (LinearEquiv.curry F F ι α)).conj

variable (A : Matrix (α × ι) (α × ι) F)

theorem asBlocks_rank : finrank F (LinearMap.range (asBlocks A)) = A.rank := by
  rw [asBlocks, LinearEquiv.trans_apply, LinearEquiv.conj_apply,
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _),
    LinearMap.range_comp, LinearEquiv.finrank_map_eq]
  rfl

/-- Dropping the zero rows and columns of a masked map preserves its rank. -/
theorem cutRank_asBlocks (I J : Finset ι) :
    cutRank (asBlocks A) I J = (blockCut A I J).rank := by
  let pick (s : Finset ι) : (ι → α → F) →ₗ[F] (α × ↥s → F) :=
    { toFun := fun x p ↦ x p.2.val p.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let B := mask I ∘ₗ asBlocks A ∘ₗ mask J
  have hJ : LinearMap.range (pick J) = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro y
    refine ⟨fun j a ↦ if h : j ∈ J then y (a, ⟨j, h⟩) else 0, ?_⟩
    funext p
    simp [pick, p.2.property]
  have hI : LinearMap.range B ⊓ LinearMap.ker (pick I) = ⊥ := by
    apply bot_unique
    rintro _ ⟨⟨x, rfl⟩, hx⟩
    apply (Submodule.mem_bot F).mpr
    funext i a
    by_cases hi : i ∈ I
    · exact congrFun (LinearMap.mem_ker.mp hx) (a, ⟨i, hi⟩)
    · simp [B, hi]
  have he : pick I ∘ₗ B = (blockCut A I J).mulVecLin ∘ₗ pick J := by
    refine LinearMap.ext fun x ↦ funext ?_
    rintro ⟨a, i⟩
    change mask (F := F) I (asBlocks A (mask (F := F) J x)) i a =
      (blockCut A I J).mulVec (fun p ↦ x p.2.val p.1) (a, i)
    rw [mask_apply, ite_eq_left i.property]
    change A.mulVec (fun p ↦ mask (F := F) J x p.2 p.1) (a, i.val) = _
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockCut, Matrix.submatrix_apply]
    simp only [mask_apply, ite_apply, Pi.zero_apply, mul_ite, mul_zero, ← sum_filter,
      filter_mem_eq_inter, univ_inter]
    exact sum_congr rfl fun b _ ↦ sum_subtype J (p := (· ∈ J)) (fun _ ↦ Iff.rfl)
      (fun j ↦ A (a, i.val) (b, j) * x j b)
  have h := dim_map (pick I) (LinearMap.range B)
  rw [← LinearMap.range_comp, he, LinearMap.range_comp_of_range_eq_top _ hJ,
    hI, show dim (⊥ : Submodule F (ι → α → F)) = 0 by simp [dim], add_zero] at h
  exact Nat.cast_injective (R := ℝ) h.symm

theorem asBlocks_blockDiagonal (D : ι → (α → F) →ₗ[F] (α → F)) :
    asBlocks (Matrix.blockDiagonal fun i ↦ (D i).toMatrix') = diagMap D := by
  refine LinearMap.ext fun x ↦ ?_
  funext i a
  change (Matrix.blockDiagonal fun i ↦ (D i).toMatrix').mulVec
    (fun p ↦ x p.2 p.1) (a, i) = D i (x i) a
  rw [← LinearMap.toMatrix'_mulVec (D i)]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, ite_mul]

variable {m : ℕ} {r : ℝ}

omit [DecidableEq α] in
theorem matrix_round_cuts (K : Finset ι → Finset ι) (hr : 0 ≤ r)
    (deficiency : (Fintype.card α : ℝ) * Fintype.card ι ≤ (A.rank : ℝ) + r)
    (size : ∀ J, |(Fintype.card α : ℝ) * (K J).card - (Fintype.card α : ℝ) * J.card| ≤ r)
    (cuts : ∀ J, ((blockCut A (K J) Jᶜ).rank : ℝ) ≤ r) :
    ∃ σ : Equiv.Perm ι, ∀ J : Finset ι,
      (Fintype.card α : ℝ) * (K J ∆ J.image σ).card ≤ 3421 * r ∧
      ((blockCut A (J.image σ) Jᶜ).rank : ℝ) ≤ 2 ^ 14 * r := by
  classical
  have h := round_cuts_and_distance (asBlocks A) K hr
  simp only [finrank_pi, asBlocks_rank, cutRank_asBlocks] at h
  exact h deficiency size cuts

omit [DecidableEq α] in
theorem matrix_diagonal_approx_of_disjoint (hr : 0 ≤ r) (hm : Fintype.card ι ≤ m)
    (cuts : ∀ I J : Finset ι, Disjoint I J → ((blockCut A I J).rank : ℝ) ≤ r) :
    ∃ D : ι → Matrix α α F, ((A - Matrix.blockDiagonal D).rank : ℝ) ≤
      4 * Real.sqrt (r * Fintype.card α * m) := by
  classical
  obtain ⟨D, hD⟩ := diagonal_approx_of_disjoint (asBlocks A) hr hm
    (fun I J h ↦ by rw [cutRank_asBlocks]; exact cuts I J h)
  refine ⟨fun i ↦ (D i).toMatrix', ?_⟩
  rw [← asBlocks_rank, map_sub, asBlocks_blockDiagonal]
  simpa only [finrank_pi] using hD

omit [DecidableEq α] in
theorem matrix_diagonal_approx (hr : 0 ≤ r) (hm : Fintype.card ι ≤ m)
    (deficiency : (Fintype.card α : ℝ) * Fintype.card ι ≤ (A.rank : ℝ) + r)
    (cuts : ∀ I J : Finset ι, Disjoint I J → ((blockCut A I J).rank : ℝ) ≤ r) :
    ∃ D : ι → Matrix α α F, (∀ i, Function.Bijective (D i).mulVec) ∧
      ((A - Matrix.blockDiagonal D).rank : ℝ) ≤ 9 * Real.sqrt (r * Fintype.card α * m) := by
  classical
  obtain ⟨T, hT⟩ := diagonal_approx (asBlocks A) hr hm
    (by rwa [finrank_pi, asBlocks_rank])
    (fun J ↦ by rw [cutRank_asBlocks]; exact cuts J Jᶜ disjoint_compl_right)
  refine ⟨fun i ↦ (T i).toLinearMap.toMatrix', fun i ↦ ?_, ?_⟩
  · rw [show (T i).toLinearMap.toMatrix'.mulVec = ⇑(T i) from
      funext (LinearMap.toMatrix'_mulVec _)]
    exact (T i).bijective
  · rw [← asBlocks_rank, map_sub, asBlocks_blockDiagonal]
    rw [finrank_pi] at hT
    exact hT

end Matrices

#print axioms cutRank_asBlocks
#print axioms matrix_round_cuts
#print axioms matrix_diagonal_approx_of_disjoint
#print axioms matrix_diagonal_approx
#print axioms diagonal_approx_of_disjoint
#print axioms block_diagonal_approx
#print axioms diagonal_approx
#print axioms russo_margulis
#print axioms russo_margulis_cut
#print axioms round_cuts_and_distance
#print axioms round_cuts
#print axioms round_singletons
#print axioms complement_defect
#print axioms subspaceDist_inf
#print axioms subspaceDist_sup
#print axioms walsh_parseval
#print axioms walsh_cubic
#print axioms binary_linearity
#print axioms parity_intersection_error
#print axioms parity_intersection_error_of_not_singleton
#print axioms zero_parity_complement

end K2.Block
