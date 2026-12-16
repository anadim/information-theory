import BDCFormal.ThinningConverse

/-! The channel, its finite output alphabet, and block codes are Soysal's actual
definitions. No numerical certificate, including Howard26, is imported. -/

namespace BdcUpper
open BDCFormal Finset

structure Anchor where
  d : ℝ
  pos : 0 < d
  lt_one : d < 1

abbrev Anchor.s (p : Anchor) := 1 - p.d

theorem Anchor.spos (p : Anchor) : 0 < p.s := sub_pos.mpr p.lt_one

structure BinaryCode where
  prob : Bool → ℝ
  pos : ∀ b, 0 < prob b
  kraft : prob false + prob true ≤ 1

noncomputable def BinaryCode.cost (K : BinaryCode) (b : Bool) := -Real.log (K.prob b)

structure Observer (I : Type*) where
  pad : I
  put : Bool → I → I
  pad_zero : put false pad = pad

def Observer.read {I : Type*} (o : Observer I) : List Bool → I
  | [] => o.pad
  | a :: x => o.put a (o.read x)

noncomputable def expect {I : Type*} [Fintype I] (P : Law I) (f : I → ℝ) :=
  ∑ i, P.mass i * f i

theorem expect_const {I : Type*} [Fintype I] (P : Law I) (a : ℝ) :
    expect P (fun _ => a) = a := by simp [expect, ← sum_mul, P.total]

theorem expect_add {I : Type*} [Fintype I] (P : Law I) (f g : I → ℝ) :
    expect P (fun x => f x + g x) = expect P f + expect P g := by
  simp [expect, mul_add, sum_add_distrib]

theorem expect_sub {I : Type*} [Fintype I] (P : Law I) (f g : I → ℝ) :
    expect P (fun x => f x - g x) = expect P f - expect P g := by
  simp [expect, mul_sub, sum_sub_distrib]

theorem expect_mul {I : Type*} [Fintype I] (P : Law I) (a : ℝ) (f : I → ℝ) :
    expect P (fun x => a * f x) = a * expect P f := by
  simp only [expect, mul_sum]; apply sum_congr rfl; intro i _; ring

theorem expect_mono {I : Type*} [Fintype I] (P : Law I) {f g : I → ℝ}
    (h : ∀ i, f i ≤ g i) : expect P f ≤ expect P g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (P.nonneg i)

noncomputable def traceLaw (p : Anchor) (x : List Bool) :=
  deletionChannel x.length p.d p.pos.le p.lt_one.le (listWord x)

noncomputable def mean (p : Anchor) (x : List Bool) (f : List Bool → ℝ) :=
  expect (traceLaw p x) (fun y => f y.val)

theorem mean_cons (p : Anchor) (a : Bool) (x : List Bool) (f : List Bool → ℝ) :
    mean p (a :: x) f = p.d * mean p x f + p.s * mean p x (fun y => f (a :: y)) := by
  unfold mean traceLaw expect
  rw [listWord_cons]
  change (∑ i : Output (x.length+1), (deletionChannel (x.length+1) p.d p.pos.le p.lt_one.le
    (Fin.cons a (listWord x))).mass i * f i.val) = _
  rw [deletionChannel_cons a (listWord x) p.d p.pos.le p.lt_one.le,
    Law.blend_expectation, Law.map_expectation, Law.map_expectation]
  rfl

theorem mean_nil (p : Anchor) (f : List Bool → ℝ) : mean p [] f = f [] := by
  have hw (y : Output 0) : f y.val = f [] :=
    congrArg f (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero y.property))
  exact (congrArg (expect (traceLaw p [])) (funext hw)).trans (expect_const _ _)

noncomputable def operator {I : Type*} (p : Anchor) (o : Observer I) (a : Bool)
    (f : I → ℝ) (z : I) := p.d * f z + p.s * f (o.put a z)

noncomputable def see {I : Type*} (p : Anchor) (o : Observer I) (x : List Bool) (f : I → ℝ) :=
  mean p x (fun y => f (o.read y))

theorem see_cons {I : Type*} (p : Anchor) (o : Observer I) (a : Bool)
    (x : List Bool) (f : I → ℝ) :
    see p o (a :: x) f = see p o x (operator p o a f) := by
  unfold see
  rw [mean_cons]
  simp only [mean, operator, Observer.read, expect_add, expect_mul]

theorem see_nil (p : Anchor) {I : Type*} (o : Observer I) (f : I → ℝ) :
    see p o [] f = f o.pad := mean_nil p _

noncomputable def outputCost {I : Type*} (o : Observer I) (q : I → BinaryCode) :
    List Bool → ℝ
  | [] => 0
  | a :: y => (q (o.read y)).cost a + outputCost o q y

noncomputable def scoreAt {I : Type*} (p : Anchor) (o : Observer I) (q : I → BinaryCode)
    (x : List Bool) := mean p x (outputCost o q) - (traceLaw p x).entropy

end BdcUpper
