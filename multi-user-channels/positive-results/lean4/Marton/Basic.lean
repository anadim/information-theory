import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite probabilities. Information is measured in nats throughout. -/

noncomputable section
open Finset Real
namespace Marton

structure Dist (X : Type) [Fintype X] where
  mass : X → ℝ
  nn : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

namespace Dist
variable {X Y : Type} [Fintype X] [Fintype Y]
instance : CoeFun (Dist X) fun _ => X → ℝ := ⟨mass⟩
@[ext] theorem ext {p q : Dist X} (h : ∀ x, p x = q x) : p = q := by
  cases p; cases q; congr; exact funext h

def E (p : Dist X) (f : X → ℝ) : ℝ := ∑ x, p x * f x

theorem E_mono (p : Dist X) {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
    p.E f ≤ p.E g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (p.nn i)

theorem E_nonneg (p : Dist X) {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ p.E f :=
  sum_nonneg fun i _ => mul_nonneg (p.nn i) (h i)

theorem E_congr (p : Dist X) {f g : X → ℝ} (h : ∀ x, p x ≠ 0 → f x = g x) :
    p.E f = p.E g := by
  apply sum_congr rfl
  intro i _
  by_cases hi : p i = 0
  · simp [hi]
  · rw [h i hi]

@[simp] theorem E_const (p : Dist X) (c : ℝ) : p.E (fun _ => c) = c := by
  rw [E, ← sum_mul, p.total, one_mul]

theorem E_add (p : Dist X) (f g : X → ℝ) :
    p.E (fun x => f x + g x) = p.E f + p.E g := by
  simp only [E, mul_add, sum_add_distrib]

theorem E_sub (p : Dist X) (f g : X → ℝ) :
    p.E (fun x => f x - g x) = p.E f - p.E g := by
  simp only [E, mul_sub, sum_sub_distrib]

theorem E_mul (p : Dist X) (c : ℝ) (f : X → ℝ) :
    p.E (fun x => c * f x) = c * p.E f := by
  simp only [E, mul_sum, mul_left_comm c]

theorem E_sum (p : Dist X) (f : Y → X → ℝ) :
    p.E (fun x => ∑ y, f y x) = ∑ y, p.E (f y) := by
  simp only [E, mul_sum]; exact sum_comm

theorem E_eq_zero (p : Dist X) {f : X → ℝ} (h : ∀ x, 0 ≤ f x) :
    p.E f = 0 ↔ ∀ x, p x ≠ 0 → f x = 0 := by
  rw [E, sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (p.nn i) (h i))]
  simp only [mem_univ, forall_const, mul_eq_zero, ← not_imp_comm, Ne]
  grind

theorem le_one (p : Dist X) (x : X) : p x ≤ 1 :=
  (single_le_sum (f := p.mass) (fun i _ => p.nn i) (mem_univ x)).trans_eq p.total

def H (p : Dist X) : ℝ := ∑ x, negMulLog (p x)

theorem H_nn (p : Dist X) : 0 ≤ p.H :=
  sum_nonneg fun i _ => negMulLog_nonneg (p.nn i) (p.le_one i)

theorem H_card (p : Dist X) : p.H ≤ Fintype.card X := by
  calc
    p.H ≤ ∑ _x : X, (1 : ℝ) := sum_le_sum fun i _ =>
      (negMulLog_le_one_sub_self (p.nn i)).trans (sub_le_self _ (p.nn i))
    _ = _ := by simp

open scoped Classical in
def pure (x : X) : Dist X where
  mass y := if y = x then 1 else 0
  nn y := by split <;> norm_num
  total := by simp

@[simp] theorem pure_E (x : X) (f : X → ℝ) : (pure x).E f = f x := by
  classical
  simp [pure, E, ite_mul]

@[simp] theorem pure_H (x : X) : (pure x).H = 0 := by
  apply sum_eq_zero
  intro i _
  simp only [pure]; split <;> simp

def bind (p : Dist X) (f : X → Dist Y) : Dist Y where
  mass y := p.E fun x => f x y
  nn y := p.E_nonneg fun x => (f x).nn y
  total := by
    rw [← E_sum p (fun y x => f x y)]
    simp only [total, E_const]

theorem bind_E (p : Dist X) (f : X → Dist Y) (g : Y → ℝ) :
    (p.bind f).E g = p.E fun x => (f x).E g := by
  simp only [bind, E, sum_mul, mul_sum, mul_assoc]
  exact sum_comm

def map (p : Dist X) (f : X → Y) : Dist Y := p.bind fun x => pure (f x)

@[simp] theorem map_E (p : Dist X) (f : X → Y) (g : Y → ℝ) :
    (p.map f).E g = p.E fun x => g (f x) := by simp [map, bind_E]

theorem bind_H (p : Dist X) (f : X → Dist Y) :
    p.E (fun x => (f x).H) ≤ (p.bind f).H := by
  unfold H
  rw [E_sum p (fun y x => negMulLog (f x y))]
  apply sum_le_sum
  intro y _
  exact Real.concaveOn_negMulLog.le_map_sum (p := fun x => f x y)
    (fun i _ => p.nn i) p.total (fun i _ => (f i).nn y)

theorem bind_H_eq (p : Dist X) (f : X → Dist Y) :
    (p.bind f).H = p.E (fun x => (f x).H) ↔
    ∀ x, p x ≠ 0 → ∀ z, p z ≠ 0 → f x = f z := by
  unfold H
  rw [E_sum p (fun y x => negMulLog (f x y)), eq_comm]
  have h (y : Y) (_ : y ∈ univ) :
      p.E (fun x => negMulLog (f x y)) ≤ negMulLog (p.bind f y) :=
    Real.concaveOn_negMulLog.le_map_sum (p := fun x => f x y)
      (fun i _ => p.nn i) p.total (fun i _ => (f i).nn y)
  rw [sum_eq_sum_iff_of_le h]
  have hh (y : Y) :
      negMulLog (p.bind f y) = p.E (fun x => negMulLog (f x y)) ↔
        ∀ ⦃i⦄, i ∈ univ → p i ≠ 0 → ∀ ⦃j⦄, j ∈ univ → p j ≠ 0 → f i y = f j y :=
    Real.strictConcaveOn_negMulLog.map_sum_eq_iff_of_nonneg (p := fun x => f x y)
      (fun i _ => p.nn i) p.total (fun i _ => (f i).nn y)
  constructor
  · intro he i hi j hj
    exact ext fun y => (hh y).mp (he y (mem_univ y)).symm (mem_univ i) hi (mem_univ j) hj
  · intro he y _
    exact ((hh y).mpr fun i _ hi j _ hj => by rw [he i hi j hj]).symm

def joint (p : Dist X) (f : X → Dist Y) : Dist (X × Y) where
  mass xy := p xy.1 * f xy.1 xy.2
  nn xy := mul_nonneg (p.nn _) ((f _).nn _)
  total := by simp only [Fintype.sum_prod_type, ← mul_sum, total, mul_one]

theorem joint_E (p : Dist X) (f : X → Dist Y) (g : X × Y → ℝ) :
    (p.joint f).E g = p.E fun x => (f x).E fun y => g (x, y) := by
  simp only [joint, E, Fintype.sum_prod_type, mul_sum, mul_assoc]

theorem joint_H (p : Dist X) (f : X → Dist Y) :
    (p.joint f).H = p.H + p.E fun x => (f x).H := by
  simp only [H, E, joint, Fintype.sum_prod_type, negMulLog_mul, sum_add_distrib, ← sum_mul,
    ← mul_sum, total, one_mul]

end Dist
end Marton
