module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Computability.Halting
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Basic

/-!
# K = 2 Broadcast Channel Capacity Uncomputability: Challenge Statements

This module defines the Palomar-auditable, Mathlib-only statements for the
uncomputability of the two-receiver discrete memoryless broadcast channel
(DMBC) capacity region `CapacityRegion W` and sum capacity `SumCapacity W`.

It imports **only** Mathlib (zero imports from `MIPRE` or `PFR`) and contains
no proof holes and zero custom axioms.

## Main Definitions

* `K2.RatRep`: explicit computable rational representation `(neg, num, denPred)`.
* `K2.RationalDMBC`: a finite rational two-receiver DMBC `(W_Y, W_Z)` on alphabets
  `Fin a → Fin b`, `Fin a → Fin c`, together with a `Primcodable` instance via
  canonical reduced row-major rational tables.
* `K2.Code`: a length-`n` independent-message broadcast code `(enc, decY, decZ)`
  and its joint average error `Code.avgJointError` under the product joint law
  (matching the textbook same-marginals property of the two-receiver DMBC).
* `K2.InCapacityRegion`, `K2.CapacityRegion`, `K2.SumCapacity`: the two-receiver
  broadcast capacity region and sum capacity `C_Σ(W)`.
* `K2.MartonOneUse` (alias `K2.Marton1`): the single-letter Marton inner bound
  `M_1(W)` on sum capacity.
* `K2.ApproximatesCapacityRegion`, `K2.SumCapacityUncomputable`,
  `K2.CapacityRegionUncomputable`, `K2.NoComputableAlphabetAlgorithmFamily`,
  `K2.NoComputableSumCapacityAlgorithmFamily`: the exact uncomputability theorems
  and their proved reductions from `K2.HaltingGapReduction`.
* `K2.RatFreeGame`, `K2.BoolFreeGame`: shared Mathlib-only finite free-game
  interfaces and parallel-repetition root values `val`, `root`.
-/

@[expose] public section

namespace K2

open scoped BigOperators

lemma primrec_decide {α : Type*} [Primcodable α] {p : α → Prop} [DecidablePred p]
    (hp : PrimrecPred p) : Primrec (fun a => decide (p a)) :=
  (Primrec.ite hp (Primrec.const true) (Primrec.const false)).of_eq fun a => by
    by_cases h : p a <;> simp [h]

private lemma finset_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
         (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

/-! ## Section 1: Explicit Computable Rationals (`RatRep`) -/

/-- Explicit computable representation of rational numbers as
`± num / (denPred + 1)`. Every rational number has a `RatRep`, and arithmetic
and comparisons are directly primitive recursive. -/
structure RatRep where
  neg : Bool
  num : ℕ
  denPred : ℕ
  deriving DecidableEq, Repr

namespace RatRep

/-- Positive denominator `denPred + 1`. -/
def den (q : RatRep) : ℕ := q.denPred + 1

lemma den_pos (q : RatRep) : 0 < q.den := Nat.succ_pos _

lemma den_cast_pos (q : RatRep) : (0 : ℝ) < (q.den : ℝ) :=
  Nat.cast_pos.mpr q.den_pos

lemma den_cast_ne_zero (q : RatRep) : (q.den : ℝ) ≠ 0 :=
  ne_of_gt q.den_cast_pos

/-- Canonical embedding of `RatRep` into `ℚ`. -/
def toRat (q : RatRep) : ℚ :=
  if q.neg then -((q.num : ℚ) / (q.den : ℚ)) else (q.num : ℚ) / (q.den : ℚ)

/-- Canonical embedding of `RatRep` into `ℝ`. -/
def toReal (q : RatRep) : ℝ := (q.toRat : ℝ)

lemma toReal_of_false {q : RatRep} (h : q.neg = false) :
    q.toReal = (q.num : ℝ) / (q.den : ℝ) := by
  simp [toReal, toRat, h]

lemma toReal_of_true {q : RatRep} (h : q.neg = true) :
    q.toReal = -((q.num : ℝ) / (q.den : ℝ)) := by
  simp [toReal, toRat, h]

/-- Nonnegative natural number as a `RatRep`. -/
def ofNat (n : ℕ) : RatRep := ⟨false, n, 0⟩

/-- Zero as a `RatRep`. -/
def zero : RatRep := ofNat 0

@[simp] lemma toReal_ofNat (n : ℕ) : (ofNat n).toReal = (n : ℝ) := by
  simp [ofNat, toReal, toRat, den]

@[simp] lemma toReal_zero : zero.toReal = 0 := by
  simp [zero]

/-- Equivalence with `Bool × ℕ × ℕ` giving a `Primcodable` instance. -/
def equivTriple : RatRep ≃ Bool × ℕ × ℕ where
  toFun q := (q.neg, q.num, q.denPred)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv q := by cases q; rfl
  right_inv t := by rcases t with ⟨b, n, d⟩; rfl

instance : Primcodable RatRep := Primcodable.ofEquiv _ equivTriple

lemma primrec_mk :
    Primrec fun t : Bool × ℕ × ℕ => RatRep.mk t.1 t.2.1 t.2.2 := by
  have h : Primrec (equivTriple.symm) := Primrec.of_equiv_symm
  exact h

lemma primrec_neg : Primrec RatRep.neg :=
  Primrec.fst.comp Primrec.of_equiv

lemma primrec_num : Primrec RatRep.num :=
  Primrec.fst.comp (Primrec.snd.comp Primrec.of_equiv)

lemma primrec_denPred : Primrec RatRep.denPred :=
  Primrec.snd.comp (Primrec.snd.comp Primrec.of_equiv)

lemma primrec_den : Primrec RatRep.den :=
  Primrec.nat_add.comp primrec_denPred (Primrec.const 1)

lemma primrec_ofNat : Primrec RatRep.ofNat :=
  primrec_mk.comp ((Primrec.const false).pair (Primrec.id.pair (Primrec.const 0)))

/-- Addition on `RatRep`. -/
def add (p q : RatRep) : RatRep :=
  let d := p.den * q.den - 1
  if p.neg = q.neg then
    ⟨p.neg, p.num * q.den + q.num * p.den, d⟩
  else if q.num * p.den ≤ p.num * q.den then
    ⟨p.neg, p.num * q.den - q.num * p.den, d⟩
  else
    ⟨q.neg, q.num * p.den - p.num * q.den, d⟩

lemma den_mul_pred_succ (p q : RatRep) : p.den * q.den - 1 + 1 = p.den * q.den :=
  Nat.sub_add_cancel (Nat.mul_pos p.den_pos q.den_pos)

@[simp] lemma toReal_add (p q : RatRep) : (p.add q).toReal = p.toReal + q.toReal := by
  have hp : (p.den : ℝ) ≠ 0 := p.den_cast_ne_zero
  have hq : (q.den : ℝ) ≠ 0 := q.den_cast_ne_zero
  have hden : ((p.den * q.den - 1 + 1 : ℕ) : ℝ) = (p.den : ℝ) * (q.den : ℝ) := by
    rw [den_mul_pred_succ]; push_cast; rfl
  rcases p with ⟨pn, pa, pd⟩
  rcases q with ⟨qn, qa, qd⟩
  cases pn <;> cases qn
  · simp only [add, toReal, toRat, den, Bool.false_eq_true, ↓reduceIte,
      Rat.cast_div, Rat.cast_natCast] at *
    rw [hden]; field_simp; push_cast; ring
  · simp only [add, Bool.false_eq_true, ↓reduceIte]
    split_ifs with hle
    · simp only [toReal, toRat, den, Bool.false_eq_true, ↓reduceIte,
        Rat.cast_div, Rat.cast_natCast, Rat.cast_neg] at *
      rw [hden, Nat.cast_sub hle]; field_simp; push_cast; ring
    · have hle' : pa * (qd + 1) ≤ qa * (pd + 1) := le_of_not_ge hle
      simp only [toReal, toRat, den, Bool.false_eq_true, ↓reduceIte,
        Rat.cast_div, Rat.cast_natCast, Rat.cast_neg] at *
      rw [hden, Nat.cast_sub hle']; field_simp; push_cast; ring
  · simp only [add, Bool.true_eq_false, ↓reduceIte]
    split_ifs with hle
    · simp only [toReal, toRat, den, Bool.false_eq_true, ↓reduceIte,
        Rat.cast_div, Rat.cast_natCast, Rat.cast_neg] at *
      rw [hden, Nat.cast_sub hle]; field_simp; push_cast; ring
    · have hle' : pa * (qd + 1) ≤ qa * (pd + 1) := le_of_not_ge hle
      simp only [toReal, toRat, den, Bool.false_eq_true, ↓reduceIte,
        Rat.cast_div, Rat.cast_natCast, Rat.cast_neg] at *
      rw [hden, Nat.cast_sub hle']; field_simp; push_cast; ring
  · simp only [add, toReal, toRat, den, ↓reduceIte,
      Rat.cast_div, Rat.cast_natCast, Rat.cast_neg] at *
    rw [hden]; field_simp; push_cast; ring

lemma primrec₂_add : Primrec₂ RatRep.add := by
  have hpNeg : Primrec (fun x : RatRep × RatRep => x.1.neg) := primrec_neg.comp Primrec.fst
  have hqNeg : Primrec (fun x : RatRep × RatRep => x.2.neg) := primrec_neg.comp Primrec.snd
  have hpNum : Primrec (fun x : RatRep × RatRep => x.1.num) := primrec_num.comp Primrec.fst
  have hqNum : Primrec (fun x : RatRep × RatRep => x.2.num) := primrec_num.comp Primrec.snd
  have hpDen : Primrec (fun x : RatRep × RatRep => x.1.den) := primrec_den.comp Primrec.fst
  have hqDen : Primrec (fun x : RatRep × RatRep => x.2.den) := primrec_den.comp Primrec.snd
  have hA : Primrec (fun x : RatRep × RatRep => x.1.num * x.2.den) :=
    Primrec.nat_mul.comp hpNum hqDen
  have hB : Primrec (fun x : RatRep × RatRep => x.2.num * x.1.den) :=
    Primrec.nat_mul.comp hqNum hpDen
  have hD : Primrec (fun x : RatRep × RatRep => x.1.den * x.2.den - 1) :=
    Primrec.nat_sub.comp (Primrec.nat_mul.comp hpDen hqDen) (Primrec.const 1)
  refine Primrec.ite (Primrec.eq.comp hpNeg hqNeg)
    (primrec_mk.comp (hpNeg.pair ((Primrec.nat_add.comp hA hB).pair hD)))
    (Primrec.ite (Primrec.nat_le.comp hB hA)
      (primrec_mk.comp (hpNeg.pair ((Primrec.nat_sub.comp hA hB).pair hD)))
      (primrec_mk.comp (hqNeg.pair ((Primrec.nat_sub.comp hB hA).pair hD))))

/-- Decidable exact comparison `p.toReal ≤ q.toReal`. -/
def leBool (p q : RatRep) : Bool :=
  if p.neg then
    if q.neg then decide (q.num * p.den ≤ p.num * q.den)
    else true
  else
    if q.neg then decide (p.num = 0 ∧ q.num = 0)
    else decide (p.num * q.den ≤ q.num * p.den)

lemma leBool_eq_true_iff (p q : RatRep) :
    p.leBool q = true ↔ p.toReal ≤ q.toReal := by
  have hp : (0 : ℝ) < (p.den : ℝ) := p.den_cast_pos
  have hq : (0 : ℝ) < (q.den : ℝ) := q.den_cast_pos
  rcases p with ⟨pn, pa, pd⟩
  rcases q with ⟨qn, qa, qd⟩
  cases pn <;> cases qn
  · simp only [leBool, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    simp only [toReal, toRat, den, Bool.false_eq_true, ↓reduceIte,
      Rat.cast_div, Rat.cast_natCast] at *
    rw [div_le_div_iff₀ hp hq]
    exact_mod_cast Iff.rfl
  · simp only [leBool, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    simp only [toReal, toRat, den, Bool.false_eq_true, ↓reduceIte,
      Rat.cast_div, Rat.cast_natCast, Rat.cast_neg] at *
    constructor
    · rintro ⟨rfl, rfl⟩; simp
    · intro h
      have h1 : (0 : ℝ) ≤ (pa : ℝ) / ((pd + 1 : ℕ) : ℝ) := by positivity
      have h2 : (0 : ℝ) ≤ (qa : ℝ) / ((qd + 1 : ℕ) : ℝ) := by positivity
      have hsum : (pa : ℝ) / ((pd + 1 : ℕ) : ℝ) + (qa : ℝ) / ((qd + 1 : ℕ) : ℝ) ≤ 0 := by linarith
      have ha0 : (pa : ℝ) / ((pd + 1 : ℕ) : ℝ) = 0 := by linarith
      have hb0 : (qa : ℝ) / ((qd + 1 : ℕ) : ℝ) = 0 := by linarith
      rw [div_eq_zero_iff] at ha0 hb0
      exact ⟨Nat.cast_eq_zero.mp (ha0.resolve_right (ne_of_gt hp)),
        Nat.cast_eq_zero.mp (hb0.resolve_right (ne_of_gt hq))⟩
  · simp only [leBool, toReal, toRat, den, Bool.false_eq_true, ↓reduceIte,
      true_iff, Rat.cast_div, Rat.cast_natCast, Rat.cast_neg] at *
    have h1 : (0 : ℝ) ≤ (pa : ℝ) / ((pd + 1 : ℕ) : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ (qa : ℝ) / ((qd + 1 : ℕ) : ℝ) := by positivity
    linarith
  · simp only [leBool, ↓reduceIte, decide_eq_true_eq]
    simp only [toReal, toRat, den, ↓reduceIte,
      Rat.cast_div, Rat.cast_natCast, Rat.cast_neg, neg_le_neg_iff] at *
    rw [div_le_div_iff₀ hq hp]
    exact_mod_cast Iff.rfl

lemma primrec₂_leBool : Primrec₂ RatRep.leBool := by
  have hpNeg : Primrec (fun x : RatRep × RatRep => x.1.neg) := primrec_neg.comp Primrec.fst
  have hqNeg : Primrec (fun x : RatRep × RatRep => x.2.neg) := primrec_neg.comp Primrec.snd
  have hpNum : Primrec (fun x : RatRep × RatRep => x.1.num) := primrec_num.comp Primrec.fst
  have hqNum : Primrec (fun x : RatRep × RatRep => x.2.num) := primrec_num.comp Primrec.snd
  have hpDen : Primrec (fun x : RatRep × RatRep => x.1.den) := primrec_den.comp Primrec.fst
  have hqDen : Primrec (fun x : RatRep × RatRep => x.2.den) := primrec_den.comp Primrec.snd
  have hA : Primrec (fun x : RatRep × RatRep => x.1.num * x.2.den) :=
    Primrec.nat_mul.comp hpNum hqDen
  have hB : Primrec (fun x : RatRep × RatRep => x.2.num * x.1.den) :=
    Primrec.nat_mul.comp hqNum hpDen
  have hBA : PrimrecPred (fun x : RatRep × RatRep => x.2.num * x.1.den ≤ x.1.num * x.2.den) :=
    Primrec.nat_le.comp hB hA
  have hAB : PrimrecPred (fun x : RatRep × RatRep => x.1.num * x.2.den ≤ x.2.num * x.1.den) :=
    Primrec.nat_le.comp hA hB
  have h00 : PrimrecPred (fun x : RatRep × RatRep => x.1.num = 0 ∧ x.2.num = 0) :=
    (Primrec.eq.comp hpNum (Primrec.const 0)).and (Primrec.eq.comp hqNum (Primrec.const 0))
  refine Primrec.ite (Primrec.eq.comp hpNeg (Primrec.const true))
    (Primrec.ite (Primrec.eq.comp hqNeg (Primrec.const true))
      (primrec_decide hBA)
      (Primrec.const true))
    (Primrec.ite (Primrec.eq.comp hqNeg (Primrec.const true))
      (primrec_decide h00)
      (primrec_decide hAB))

/-- Maximum of two `RatRep`s. -/
def maxRep (p q : RatRep) : RatRep := if p.leBool q then q else p

lemma toReal_maxRep (p q : RatRep) : (maxRep p q).toReal = max p.toReal q.toReal := by
  unfold maxRep
  by_cases h : p.leBool q = true
  · simp [h, max_eq_right ((leBool_eq_true_iff p q).mp h)]
  · have hlt : q.toReal ≤ p.toReal := le_of_not_ge (fun hle => h ((leBool_eq_true_iff p q).mpr hle))
    simp [h, max_eq_left hlt]

lemma primrec₂_maxRep : Primrec₂ RatRep.maxRep :=
  Primrec.ite (Primrec.eq.comp primrec₂_leBool (Primrec.const true)) Primrec.snd Primrec.fst

/-- Decidable exact test `(r : ℝ) - 1 / 2 ≤ q.toReal`. -/
def geNatSubHalf (q : RatRep) (r : ℕ) : Bool :=
  if q.neg then
    decide (r = 0 ∧ 2 * q.num ≤ q.den)
  else
    decide (2 * r * q.den ≤ 2 * q.num + q.den)

lemma geNatSubHalf_eq_true_iff (q : RatRep) (r : ℕ) :
    q.geNatSubHalf r = true ↔ (r : ℝ) - 1 / 2 ≤ q.toReal := by
  have hd : (0 : ℝ) < (q.den : ℝ) := q.den_cast_pos
  rcases q with ⟨qn, qa, qd⟩
  cases qn
  · simp only [geNatSubHalf, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    simp only [toReal, toRat, den, Bool.false_eq_true, ↓reduceIte,
      Rat.cast_div, Rat.cast_natCast] at *
    have hmul : (r : ℝ) - 1 / 2 ≤ (qa : ℝ) / ((qd + 1 : ℕ) : ℝ) ↔
        ((r : ℝ) - 1 / 2) * (2 * ((qd + 1 : ℕ) : ℝ)) ≤
        ((qa : ℝ) / ((qd + 1 : ℕ) : ℝ)) * (2 * ((qd + 1 : ℕ) : ℝ)) := by
      constructor
      · intro h; exact mul_le_mul_of_nonneg_right h (by positivity)
      · intro h; exact le_of_mul_le_mul_right h (by positivity)
    rw [hmul]
    have hne : ((qd + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hd
    have hrhs : ((qa : ℝ) / ((qd + 1 : ℕ) : ℝ)) * (2 * ((qd + 1 : ℕ) : ℝ)) = 2 * (qa : ℝ) := by
      field_simp
    have hlhs : ((r : ℝ) - 1 / 2) * (2 * ((qd + 1 : ℕ) : ℝ)) =
        2 * (r : ℝ) * ((qd + 1 : ℕ) : ℝ) - ((qd + 1 : ℕ) : ℝ) := by ring
    rw [hrhs, hlhs]
    constructor
    · intro h
      have h' : ((2 * r * (qd + 1) : ℕ) : ℝ) ≤ ((2 * qa + (qd + 1) : ℕ) : ℝ) := by
        exact_mod_cast h
      push_cast at h' ⊢
      linarith
    · intro h
      have h' : ((2 * r * (qd + 1) : ℕ) : ℝ) ≤ ((2 * qa + (qd + 1) : ℕ) : ℝ) := by
        push_cast at h ⊢; linarith
      exact_mod_cast h'
  · simp only [geNatSubHalf, ↓reduceIte, decide_eq_true_eq]
    simp only [toReal, toRat, den, ↓reduceIte,
      Rat.cast_div, Rat.cast_natCast, Rat.cast_neg] at *
    have hmul : (r : ℝ) - 1 / 2 ≤ -((qa : ℝ) / ((qd + 1 : ℕ) : ℝ)) ↔
        ((r : ℝ) - 1 / 2) * (2 * ((qd + 1 : ℕ) : ℝ)) ≤
        (-((qa : ℝ) / ((qd + 1 : ℕ) : ℝ))) * (2 * ((qd + 1 : ℕ) : ℝ)) := by
      constructor
      · intro h; exact mul_le_mul_of_nonneg_right h (by positivity)
      · intro h; exact le_of_mul_le_mul_right h (by positivity)
    rw [hmul]
    have hne : ((qd + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hd
    have hrhs : (-((qa : ℝ) / ((qd + 1 : ℕ) : ℝ))) * (2 * ((qd + 1 : ℕ) : ℝ)) = -(2 * (qa : ℝ)) := by
      field_simp
    have hlhs : ((r : ℝ) - 1 / 2) * (2 * ((qd + 1 : ℕ) : ℝ)) =
        2 * (r : ℝ) * ((qd + 1 : ℕ) : ℝ) - ((qd + 1 : ℕ) : ℝ) := by ring
    rw [hrhs, hlhs]
    constructor
    · rintro ⟨rfl, h⟩
      have h' : ((2 * qa : ℕ) : ℝ) ≤ ((qd + 1 : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at h' ⊢
      linarith
    · intro h
      have h' : 2 * (r : ℝ) * ((qd + 1 : ℕ) : ℝ) + 2 * (qa : ℝ) ≤ ((qd + 1 : ℕ) : ℝ) := by linarith
      have hr0 : r = 0 := by
        by_contra hne0
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne0
        have hqa0 : (0 : ℝ) ≤ (qa : ℝ) := by positivity
        nlinarith
      subst hr0
      refine ⟨rfl, ?_⟩
      have h'' : ((2 * qa : ℕ) : ℝ) ≤ ((qd + 1 : ℕ) : ℝ) := by push_cast at h' ⊢; linarith
      exact_mod_cast h''

lemma primrec₂_geNatSubHalf : Primrec₂ RatRep.geNatSubHalf := by
  have hNeg : Primrec (fun x : RatRep × ℕ => x.1.neg) := primrec_neg.comp Primrec.fst
  have hNum : Primrec (fun x : RatRep × ℕ => x.1.num) := primrec_num.comp Primrec.fst
  have hDen : Primrec (fun x : RatRep × ℕ => x.1.den) := primrec_den.comp Primrec.fst
  have hR : Primrec (fun x : RatRep × ℕ => x.2) := Primrec.snd
  have h2Num : Primrec (fun x : RatRep × ℕ => 2 * x.1.num) :=
    Primrec.nat_mul.comp (Primrec.const 2) hNum
  have h2RDen : Primrec (fun x : RatRep × ℕ => 2 * x.2 * x.1.den) :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) hR) hDen
  have hCaseT : PrimrecPred (fun x : RatRep × ℕ => x.2 = 0 ∧ 2 * x.1.num ≤ x.1.den) :=
    (Primrec.eq.comp hR (Primrec.const 0)).and (Primrec.nat_le.comp h2Num hDen)
  have hCaseF : PrimrecPred (fun x : RatRep × ℕ => 2 * x.2 * x.1.den ≤ 2 * x.1.num + x.1.den) :=
    Primrec.nat_le.comp h2RDen (Primrec.nat_add.comp h2Num hDen)
  refine Primrec.ite (Primrec.eq.comp hNeg (Primrec.const true))
    (primrec_decide hCaseT)
    (primrec_decide hCaseF)

/-- Maximum coordinate sum `p.1 + p.2` over a list of rational pairs (or `0` if empty). -/
def maxPairSum (L : List (RatRep × RatRep)) : RatRep :=
  match L with
  | [] => RatRep.zero
  | p :: rest => rest.foldl (fun acc q => maxRep acc (q.1.add q.2)) (p.1.add p.2)

private lemma foldl_maxPairSum_spec (rest : List (RatRep × RatRep)) (init : RatRep) :
    init.toReal ≤ (rest.foldl (fun acc q => maxRep acc (q.1.add q.2)) init).toReal ∧
    (∀ q ∈ rest, q.1.toReal + q.2.toReal ≤
      (rest.foldl (fun acc q => maxRep acc (q.1.add q.2)) init).toReal) ∧
    ((rest.foldl (fun acc q => maxRep acc (q.1.add q.2)) init).toReal = init.toReal ∨
      ∃ q ∈ rest, (rest.foldl (fun acc q => maxRep acc (q.1.add q.2)) init).toReal =
        q.1.toReal + q.2.toReal) := by
  induction rest generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons]
    rcases ih (maxRep init (a.1.add a.2)) with ⟨hinit, hall, hatt⟩
    have hmax : (maxRep init (a.1.add a.2)).toReal = max init.toReal (a.1.toReal + a.2.toReal) := by
      rw [toReal_maxRep, toReal_add]
    refine ⟨le_trans (by rw [hmax]; exact le_max_left _ _) hinit, ?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | htl
      · exact le_trans (by rw [hmax]; exact le_max_right _ _) hinit
      · exact hall q htl
    · rcases hatt with heq | ⟨q, hq, heq⟩
      · rw [heq, hmax]
        rcases max_choice init.toReal (a.1.toReal + a.2.toReal) with hm | hm
        · exact Or.inl hm
        · exact Or.inr ⟨a, List.mem_cons_self, hm⟩
      · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, heq⟩

lemma le_toReal_maxPairSum {L : List (RatRep × RatRep)} {p : RatRep × RatRep} (hp : p ∈ L) :
    p.1.toReal + p.2.toReal ≤ (maxPairSum L).toReal := by
  cases L with
  | nil => cases hp
  | cons a rest =>
    rcases foldl_maxPairSum_spec rest (a.1.add a.2) with ⟨hinit, hall, _⟩
    rcases List.mem_cons.mp hp with rfl | hrest
    · simpa [maxPairSum] using hinit
    · simpa [maxPairSum] using hall p hrest

lemma exists_eq_toReal_maxPairSum {L : List (RatRep × RatRep)} (hne : L ≠ []) :
    ∃ p ∈ L, (maxPairSum L).toReal = p.1.toReal + p.2.toReal := by
  cases L with
  | nil => exact absurd rfl hne
  | cons a rest =>
    rcases foldl_maxPairSum_spec rest (a.1.add a.2) with ⟨_, _, hatt⟩
    rcases hatt with heq | ⟨q, hq, heq⟩
    · exact ⟨a, List.mem_cons_self, by simpa [maxPairSum] using heq⟩
    · exact ⟨q, List.mem_cons_of_mem _ hq, by simpa [maxPairSum] using heq⟩

lemma primrec_maxPairSum : Primrec maxPairSum := by
  have hpairSum : Primrec (fun p : RatRep × RatRep => p.1.add p.2) :=
    primrec₂_add.comp Primrec.fst Primrec.snd
  have hstep : Primrec₂ (fun (_ : (RatRep × RatRep) × List (RatRep × RatRep))
      (x : RatRep × (RatRep × RatRep)) => maxRep x.1 (x.2.1.add x.2.2)) :=
    primrec₂_maxRep.comp (Primrec.fst.comp Primrec.snd) (hpairSum.comp (Primrec.snd.comp Primrec.snd))
  have hfold : Primrec (fun t : (RatRep × RatRep) × List (RatRep × RatRep) =>
      t.2.foldl (fun acc q => maxRep acc (q.1.add q.2)) (t.1.1.add t.1.2)) :=
    Primrec.list_foldl Primrec.snd (hpairSum.comp Primrec.fst) hstep
  have hcons : Primrec₂ (fun (_ : List (RatRep × RatRep))
      (t : (RatRep × RatRep) × List (RatRep × RatRep)) =>
      t.2.foldl (fun acc q => maxRep acc (q.1.add q.2)) (t.1.1.add t.1.2)) :=
    hfold.comp Primrec.snd
  exact (Primrec.list_casesOn Primrec.id (Primrec.const RatRep.zero) hcons).of_eq fun L => by
    cases L <;> rfl

end RatRep

/-! ## Section 2: Finite Rational Two-Receiver DMBC (`RationalDMBC`) -/

/-- A finite rational two-receiver discrete memoryless broadcast channel (DMBC)
with input alphabet `Fin a`, receiver-`Y` output alphabet `Fin b`, and
receiver-`Z` output alphabet `Fin c`, given by its rational marginal transition
tables `W_Y` and `W_Z`.

By the classic same-marginals property of the two-receiver DMBC without common
message, the capacity region depends only on the marginal transition matrices
`W_Y` and `W_Z`. -/
structure RationalDMBC where
  a : ℕ
  b : ℕ
  c : ℕ
  a_pos : 0 < a
  b_pos : 0 < b
  c_pos : 0 < c
  W_Y : Fin a → Fin b → ℚ
  W_Z : Fin a → Fin c → ℚ
  W_Y_nonneg : ∀ x y, 0 ≤ W_Y x y
  W_Z_nonneg : ∀ x z, 0 ≤ W_Z x z
  W_Y_sum_one : ∀ x, ∑ y : Fin b, W_Y x y = 1
  W_Z_sum_one : ∀ x, ∑ z : Fin c, W_Z x z = 1

namespace RationalDMBC

/-- Real-valued marginal transition probability `W_Y(y | x)`. -/
def probY (W : RationalDMBC) (x : Fin W.a) (y : Fin W.b) : ℝ := (W.W_Y x y : ℝ)

/-- Real-valued marginal transition probability `W_Z(z | x)`. -/
def probZ (W : RationalDMBC) (x : Fin W.a) (z : Fin W.c) : ℝ := (W.W_Z x z : ℝ)

/-- Product joint transition probability `W(y, z | x) = W_Y(y | x) · W_Z(z | x)`. -/
def probJoint (W : RationalDMBC) (x : Fin W.a) (y : Fin W.b) (z : Fin W.c) : ℝ :=
  W.probY x y * W.probZ x z

lemma probY_nonneg (W : RationalDMBC) (x : Fin W.a) (y : Fin W.b) : 0 ≤ W.probY x y := by
  unfold probY; exact_mod_cast W.W_Y_nonneg x y

lemma probZ_nonneg (W : RationalDMBC) (x : Fin W.a) (z : Fin W.c) : 0 ≤ W.probZ x z := by
  unfold probZ; exact_mod_cast W.W_Z_nonneg x z

lemma probJoint_nonneg (W : RationalDMBC) (x : Fin W.a) (y : Fin W.b) (z : Fin W.c) :
    0 ≤ W.probJoint x y z :=
  mul_nonneg (W.probY_nonneg x y) (W.probZ_nonneg x z)

lemma sum_probY (W : RationalDMBC) (x : Fin W.a) : ∑ y : Fin W.b, W.probY x y = 1 := by
  unfold probY
  exact_mod_cast W.W_Y_sum_one x

lemma sum_probZ (W : RationalDMBC) (x : Fin W.a) : ∑ z : Fin W.c, W.probZ x z = 1 := by
  unfold probZ
  exact_mod_cast W.W_Z_sum_one x

lemma probY_le_one (W : RationalDMBC) (x : Fin W.a) (y : Fin W.b) : W.probY x y ≤ 1 := by
  calc W.probY x y
      ≤ ∑ y' : Fin W.b, W.probY x y' :=
        Finset.single_le_sum (fun y' _ => W.probY_nonneg x y') (Finset.mem_univ y)
    _ = 1 := W.sum_probY x

lemma probZ_le_one (W : RationalDMBC) (x : Fin W.a) (z : Fin W.c) : W.probZ x z ≤ 1 := by
  calc W.probZ x z
      ≤ ∑ z' : Fin W.c, W.probZ x z' :=
        Finset.single_le_sum (fun z' _ => W.probZ_nonneg x z') (Finset.mem_univ z)
    _ = 1 := W.sum_probZ x

lemma sum_probJoint_z (W : RationalDMBC) (x : Fin W.a) (y : Fin W.b) :
    ∑ z : Fin W.c, W.probJoint x y z = W.probY x y := by
  simp [probJoint, ← Finset.mul_sum, W.sum_probZ]

lemma sum_probJoint_y (W : RationalDMBC) (x : Fin W.a) (z : Fin W.c) :
    ∑ y : Fin W.b, W.probJoint x y z = W.probZ x z := by
  simp [probJoint, ← Finset.sum_mul, W.sum_probY]

lemma sum_probJoint (W : RationalDMBC) (x : Fin W.a) :
    ∑ y : Fin W.b, ∑ z : Fin W.c, W.probJoint x y z = 1 := by
  simp [sum_probJoint_z, W.sum_probY]

/-- Memoryless block marginal probability `W_Y^n(y^n | x^n)`. -/
def blockProbY (W : RationalDMBC) {n : ℕ}
    (x : Fin n → Fin W.a) (y : Fin n → Fin W.b) : ℝ :=
  ∏ i : Fin n, W.probY (x i) (y i)

/-- Memoryless block marginal probability `W_Z^n(z^n | x^n)`. -/
def blockProbZ (W : RationalDMBC) {n : ℕ}
    (x : Fin n → Fin W.a) (z : Fin n → Fin W.c) : ℝ :=
  ∏ i : Fin n, W.probZ (x i) (z i)

/-- Memoryless block joint probability `W^n(y^n, z^n | x^n)`. -/
def blockProbJoint (W : RationalDMBC) {n : ℕ}
    (x : Fin n → Fin W.a) (y : Fin n → Fin W.b) (z : Fin n → Fin W.c) : ℝ :=
  ∏ i : Fin n, W.probJoint (x i) (y i) (z i)

lemma blockProbJoint_eq_mul (W : RationalDMBC) {n : ℕ}
    (x : Fin n → Fin W.a) (y : Fin n → Fin W.b) (z : Fin n → Fin W.c) :
    W.blockProbJoint x y z = W.blockProbY x y * W.blockProbZ x z := by
  simp [blockProbJoint, blockProbY, blockProbZ, probJoint, Finset.prod_mul_distrib]

lemma blockProbY_nonneg (W : RationalDMBC) {n : ℕ}
    (x : Fin n → Fin W.a) (y : Fin n → Fin W.b) : 0 ≤ W.blockProbY x y :=
  Finset.prod_nonneg fun i _ => W.probY_nonneg (x i) (y i)

lemma blockProbZ_nonneg (W : RationalDMBC) {n : ℕ}
    (x : Fin n → Fin W.a) (z : Fin n → Fin W.c) : 0 ≤ W.blockProbZ x z :=
  Finset.prod_nonneg fun i _ => W.probZ_nonneg (x i) (z i)

lemma blockProbY_le_one (W : RationalDMBC) {n : ℕ}
    (x : Fin n → Fin W.a) (y : Fin n → Fin W.b) : W.blockProbY x y ≤ 1 :=
  finset_prod_le_one _ _ (fun i _ => W.probY_nonneg (x i) (y i)) (fun i _ => W.probY_le_one (x i) (y i))

lemma blockProbZ_le_one (W : RationalDMBC) {n : ℕ}
    (x : Fin n → Fin W.a) (z : Fin n → Fin W.c) : W.blockProbZ x z ≤ 1 :=
  finset_prod_le_one _ _ (fun i _ => W.probZ_nonneg (x i) (z i)) (fun i _ => W.probZ_le_one (x i) (z i))

lemma sum_blockProbY (W : RationalDMBC) {n : ℕ} (x : Fin n → Fin W.a) :
    ∑ y : Fin n → Fin W.b, W.blockProbY x y = 1 := by
  unfold blockProbY
  rw [← Fintype.prod_sum]
  simp [W.sum_probY]

lemma sum_blockProbZ (W : RationalDMBC) {n : ℕ} (x : Fin n → Fin W.a) :
    ∑ z : Fin n → Fin W.c, W.blockProbZ x z = 1 := by
  unfold blockProbZ
  rw [← Fintype.prod_sum]
  simp [W.sum_probZ]

end RationalDMBC

/-! ### Primcodable Infrastructure for Canonical Reduced Rational Tables -/

section RawEncoding

/-- Primitive recursive boolean check for `Nat.Coprime m n`. -/
def coprimeBool (m n : ℕ) : Bool :=
  decide (0 < m + n) &&
  (List.range (m + n + 1)).foldl
    (fun acc d => acc && (decide (d ≤ 1) || decide (m % d ≠ 0) || decide (n % d ≠ 0))) true

private lemma foldl_and_true {α : Type*} (l : List α) (p : α → Bool) (init : Bool) :
    l.foldl (fun acc x => acc && p x) init = true ↔ init = true ∧ ∀ x ∈ l, p x = true := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, ih, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
    tauto

lemma coprimeBool_eq_true_iff (m n : ℕ) : coprimeBool m n = true ↔ Nat.Coprime m n := by
  unfold coprimeBool
  rw [Bool.and_eq_true, decide_eq_true_eq, foldl_and_true]
  simp only [true_and, Bool.or_eq_true, decide_eq_true_eq, List.mem_range]
  constructor
  · rintro ⟨hpos, hall⟩
    have hg_ne : Nat.gcd m n ≠ 0 := by
      intro hg0
      have hm0 : m = 0 := (Nat.gcd_eq_zero_iff.mp hg0).1
      have hn0 : n = 0 := (Nat.gcd_eq_zero_iff.mp hg0).2
      omega
    have hg_le : Nat.gcd m n ≤ m + n := by
      by_cases hm : m = 0
      · subst hm; simp
      · exact le_trans (Nat.gcd_le_left n (Nat.pos_of_ne_zero hm)) (Nat.le_add_right m n)
    have hspec := hall (Nat.gcd m n) (Nat.lt_succ_of_le hg_le)
    have hm_mod : m % Nat.gcd m n = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left m n)
    have hn_mod : n % Nat.gcd m n = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right m n)
    have hle1 : Nat.gcd m n ≤ 1 := by
      rcases hspec with (hle | hne) | hne
      · exact hle
      · exact absurd hm_mod hne
      · exact absurd hn_mod hne
    exact Nat.le_antisymm hle1 (Nat.pos_of_ne_zero hg_ne)
  · intro hcop
    refine ⟨?_, ?_⟩
    · by_contra h0
      have hm0 : m = 0 := by omega
      have hn0 : n = 0 := by omega
      subst hm0; subst hn0
      exact absurd hcop (by decide)
    · intro d _
      by_cases h1 : d ≤ 1
      · exact Or.inl (Or.inl h1)
      · by_cases hm : m % d = 0
        · by_cases hn : n % d = 0
          · have hd_dvd : d ∣ Nat.gcd m n :=
              Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hm) (Nat.dvd_of_mod_eq_zero hn)
            rw [hcop.gcd_eq_one] at hd_dvd
            exact absurd (Nat.le_of_dvd Nat.one_pos hd_dvd) h1
          · exact Or.inr hn
        · exact Or.inl (Or.inr hm)

lemma primrec₂_coprimeBool : Primrec₂ coprimeBool := by
  have hsum : Primrec (fun p : ℕ × ℕ => p.1 + p.2) :=
    Primrec.nat_add.comp Primrec.fst Primrec.snd
  have hpos : Primrec (fun p : ℕ × ℕ => decide (0 < p.1 + p.2)) :=
    primrec_decide (Primrec.nat_lt.comp (Primrec.const 0) hsum)
  have hrange : Primrec (fun p : ℕ × ℕ => List.range (p.1 + p.2 + 1)) :=
    Primrec.list_range.comp (Primrec.nat_add.comp hsum (Primrec.const 1))
  have hd : Primrec (fun x : (ℕ × ℕ) × Bool × ℕ => x.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hm : Primrec (fun x : (ℕ × ℕ) × Bool × ℕ => x.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hn : Primrec (fun x : (ℕ × ℕ) × Bool × ℕ => x.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hacc : Primrec (fun x : (ℕ × ℕ) × Bool × ℕ => x.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hstep1 : Primrec (fun x : (ℕ × ℕ) × Bool × ℕ => decide (x.2.2 ≤ 1)) :=
    primrec_decide (Primrec.nat_le.comp hd (Primrec.const 1))
  have hstep2 : Primrec (fun x : (ℕ × ℕ) × Bool × ℕ => decide (x.1.1 % x.2.2 ≠ 0)) :=
    primrec_decide (PrimrecPred.not (Primrec.eq.comp (Primrec.nat_mod.comp hm hd) (Primrec.const 0)))
  have hstep3 : Primrec (fun x : (ℕ × ℕ) × Bool × ℕ => decide (x.1.2 % x.2.2 ≠ 0)) :=
    primrec_decide (PrimrecPred.not (Primrec.eq.comp (Primrec.nat_mod.comp hn hd) (Primrec.const 0)))
  have hstep : Primrec₂ (fun (p : ℕ × ℕ) (x : Bool × ℕ) =>
      x.1 && (decide (x.2 ≤ 1) || decide (p.1 % x.2 ≠ 0) || decide (p.2 % x.2 ≠ 0))) :=
    Primrec.and.comp hacc (Primrec.or.comp (Primrec.or.comp hstep1 hstep2) hstep3)
  exact Primrec.and.comp hpos (Primrec.list_foldl hrange (Primrec.const true) hstep)

/-- Exact addition of nonnegative rational pairs `(num, den)`. -/
def addFrac (p q : ℕ × ℕ) : ℕ × ℕ :=
  (p.1 * q.2 + q.1 * p.2, p.2 * q.2)

/-- Sum of a list of nonnegative rational pairs `(num, den)`. -/
def sumFracList (l : List (ℕ × ℕ)) : ℕ × ℕ :=
  l.foldl addFrac (0, 1)

private lemma foldl_addFrac_spec (l : List (ℕ × ℕ)) (init : ℕ × ℕ)
    (hinit : 0 < init.2) (hl : ∀ p ∈ l, 0 < p.2) :
    0 < (l.foldl addFrac init).2 ∧
    ((l.foldl addFrac init).1 : ℚ) / ((l.foldl addFrac init).2 : ℚ) =
      (init.1 : ℚ) / (init.2 : ℚ) + (l.map fun p => (p.1 : ℚ) / (p.2 : ℚ)).sum := by
  induction l generalizing init with
  | nil => simp [hinit]
  | cons a tl ih =>
    have ha : 0 < a.2 := hl a List.mem_cons_self
    have htl : ∀ p ∈ tl, 0 < p.2 := fun p hp => hl p (List.mem_cons_of_mem _ hp)
    have hmul : 0 < (addFrac init a).2 := Nat.mul_pos hinit ha
    rcases ih (addFrac init a) hmul htl with ⟨hpos, heq⟩
    refine ⟨hpos, ?_⟩
    rw [List.foldl_cons, heq]
    simp only [addFrac, List.map_cons, List.sum_cons]
    have hi0 : (init.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hinit)
    have ha0 : (a.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt ha)
    push_cast
    field_simp
    ring

lemma sumFracList_eq_one_iff (l : List (ℕ × ℕ)) (hl : ∀ p ∈ l, 0 < p.2) :
    (sumFracList l).1 = (sumFracList l).2 ↔
      (l.map fun p => (p.1 : ℚ) / (p.2 : ℚ)).sum = 1 := by
  rcases foldl_addFrac_spec l (0, 1) Nat.one_pos hl with ⟨hpos, heq⟩
  unfold sumFracList
  have hne : ((l.foldl addFrac (0, 1)).2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hpos)
  simp only [Nat.cast_zero, Nat.cast_one, zero_div, zero_add] at heq
  rw [← heq, div_eq_one_iff_eq hne]
  exact_mod_cast Iff.rfl

lemma primrec_sumFracList : Primrec sumFracList := by
  have hadd : Primrec₂ (fun (_ : List (ℕ × ℕ)) (x : (ℕ × ℕ) × (ℕ × ℕ)) => addFrac x.1 x.2) := by
    have hp1 : Primrec (fun t : List (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) => t.2.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
    have hp2 : Primrec (fun t : List (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) => t.2.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
    have hq1 : Primrec (fun t : List (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) => t.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hq2 : Primrec (fun t : List (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) => t.2.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    exact (Primrec.nat_add.comp (Primrec.nat_mul.comp hp1 hq2) (Primrec.nat_mul.comp hq1 hp2)).pair
      (Primrec.nat_mul.comp hp2 hq2)
  exact Primrec.list_foldl Primrec.id (Primrec.const (0, 1)) hadd

/-- Check that every pair `(num, den)` in `l` is a canonical reduced nonnegative rational. -/
def allEntriesValidBool (l : List (ℕ × ℕ)) : Bool :=
  l.foldl (fun acc p => acc && (decide (0 < p.2) && coprimeBool p.1 p.2)) true

lemma allEntriesValidBool_eq_true_iff (l : List (ℕ × ℕ)) :
    allEntriesValidBool l = true ↔ ∀ p ∈ l, 0 < p.2 ∧ Nat.Coprime p.1 p.2 := by
  unfold allEntriesValidBool
  rw [foldl_and_true]
  simp only [true_and, Bool.and_eq_true, decide_eq_true_eq, coprimeBool_eq_true_iff]

lemma primrec_allEntriesValidBool : Primrec allEntriesValidBool := by
  have hacc : Primrec (fun x : List (ℕ × ℕ) × Bool × (ℕ × ℕ) => x.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hp1 : Primrec (fun x : List (ℕ × ℕ) × Bool × (ℕ × ℕ) => x.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hp2 : Primrec (fun x : List (ℕ × ℕ) × Bool × (ℕ × ℕ) => x.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hpos : Primrec (fun x : List (ℕ × ℕ) × Bool × (ℕ × ℕ) => decide (0 < x.2.2.2)) :=
    primrec_decide (Primrec.nat_lt.comp (Primrec.const 0) hp2)
  have hcop : Primrec (fun x : List (ℕ × ℕ) × Bool × (ℕ × ℕ) => coprimeBool x.2.2.1 x.2.2.2) :=
    primrec₂_coprimeBool.comp hp1 hp2
  have hstep : Primrec₂ (fun (_ : List (ℕ × ℕ)) (x : Bool × (ℕ × ℕ)) =>
      x.1 && (decide (0 < x.2.2) && coprimeBool x.2.1 x.2.2)) :=
    Primrec.and.comp hacc (Primrec.and.comp hpos hcop)
  exact Primrec.list_foldl Primrec.id (Primrec.const true) hstep

/-- Check that every pair `(num, den)` in `l` is a canonical reduced rational in `[0, 1]`. -/
def allEntriesUnitBool (l : List (ℕ × ℕ)) : Bool :=
  l.foldl (fun acc p => acc && (decide (0 < p.2) && coprimeBool p.1 p.2 && decide (p.1 ≤ p.2))) true

lemma allEntriesUnitBool_eq_true_iff (l : List (ℕ × ℕ)) :
    allEntriesUnitBool l = true ↔ ∀ p ∈ l, 0 < p.2 ∧ Nat.Coprime p.1 p.2 ∧ p.1 ≤ p.2 := by
  unfold allEntriesUnitBool
  rw [foldl_and_true]
  simp only [true_and, Bool.and_eq_true, decide_eq_true_eq, coprimeBool_eq_true_iff]
  constructor
  · intro h p hp; rcases h p hp with ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
  · intro h p hp; rcases h p hp with ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

lemma primrec_allEntriesUnitBool : Primrec allEntriesUnitBool := by
  have hacc : Primrec (fun x : List (ℕ × ℕ) × Bool × (ℕ × ℕ) => x.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hp1 : Primrec (fun x : List (ℕ × ℕ) × Bool × (ℕ × ℕ) => x.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hp2 : Primrec (fun x : List (ℕ × ℕ) × Bool × (ℕ × ℕ) => x.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hpos : Primrec (fun x : List (ℕ × ℕ) × Bool × (ℕ × ℕ) => decide (0 < x.2.2.2)) :=
    primrec_decide (Primrec.nat_lt.comp (Primrec.const 0) hp2)
  have hcop : Primrec (fun x : List (ℕ × ℕ) × Bool × (ℕ × ℕ) => coprimeBool x.2.2.1 x.2.2.2) :=
    primrec₂_coprimeBool.comp hp1 hp2
  have hle : Primrec (fun x : List (ℕ × ℕ) × Bool × (ℕ × ℕ) => decide (x.2.2.1 ≤ x.2.2.2)) :=
    primrec_decide (Primrec.nat_le.comp hp1 hp2)
  have hstep : Primrec₂ (fun (_ : List (ℕ × ℕ)) (x : Bool × (ℕ × ℕ)) =>
      x.1 && (decide (0 < x.2.2) && coprimeBool x.2.1 x.2.2 && decide (x.2.1 ≤ x.2.2))) :=
    Primrec.and.comp hacc (Primrec.and.comp (Primrec.and.comp hpos hcop) hle)
  exact Primrec.list_foldl Primrec.id (Primrec.const true) hstep

/-- Check that each of the `a` length-`b` row slices of `l` sums to `1`. -/
def allRowsSumOneBool (a b : ℕ) (l : List (ℕ × ℕ)) : Bool :=
  (List.range a).foldl (fun acc i =>
    let s := sumFracList ((l.drop (i * b)).take b)
    acc && decide (s.1 = s.2)) true

lemma allRowsSumOneBool_eq_true_iff (a b : ℕ) (l : List (ℕ × ℕ)) :
    allRowsSumOneBool a b l = true ↔
      ∀ i < a, (sumFracList ((l.drop (i * b)).take b)).1 =
               (sumFracList ((l.drop (i * b)).take b)).2 := by
  unfold allRowsSumOneBool
  rw [foldl_and_true]
  simp only [true_and, decide_eq_true_eq, List.mem_range]

lemma primrec_allRowsSumOneBool :
    Primrec fun t : ℕ × ℕ × List (ℕ × ℕ) => allRowsSumOneBool t.1 t.2.1 t.2.2 := by
  have ha : Primrec (fun t : ℕ × ℕ × List (ℕ × ℕ) => t.1) := Primrec.fst
  have hrange : Primrec (fun t : ℕ × ℕ × List (ℕ × ℕ) => List.range t.1) :=
    Primrec.list_range.comp ha
  have hb : Primrec (fun x : (ℕ × ℕ × List (ℕ × ℕ)) × Bool × ℕ => x.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hl : Primrec (fun x : (ℕ × ℕ × List (ℕ × ℕ)) × Bool × ℕ => x.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hacc : Primrec (fun x : (ℕ × ℕ × List (ℕ × ℕ)) × Bool × ℕ => x.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hi : Primrec (fun x : (ℕ × ℕ × List (ℕ × ℕ)) × Bool × ℕ => x.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hslice : Primrec (fun x : (ℕ × ℕ × List (ℕ × ℕ)) × Bool × ℕ =>
      (x.1.2.2.drop (x.2.2 * x.1.2.1)).take x.1.2.1) :=
    Primrec.list_take.comp hb (Primrec.list_drop.comp (Primrec.nat_mul.comp hi hb) hl)
  have hs : Primrec (fun x : (ℕ × ℕ × List (ℕ × ℕ)) × Bool × ℕ =>
      sumFracList ((x.1.2.2.drop (x.2.2 * x.1.2.1)).take x.1.2.1)) :=
    primrec_sumFracList.comp hslice
  have heq : Primrec (fun x : (ℕ × ℕ × List (ℕ × ℕ)) × Bool × ℕ =>
      decide ((sumFracList ((x.1.2.2.drop (x.2.2 * x.1.2.1)).take x.1.2.1)).1 =
              (sumFracList ((x.1.2.2.drop (x.2.2 * x.1.2.1)).take x.1.2.1)).2)) :=
    primrec_decide (Primrec.eq.comp (Primrec.fst.comp hs) (Primrec.snd.comp hs))
  have hstep : Primrec₂ (fun (t : ℕ × ℕ × List (ℕ × ℕ)) (x : Bool × ℕ) =>
      let s := sumFracList ((t.2.2.drop (x.2 * t.2.1)).take t.2.1)
      x.1 && decide (s.1 = s.2)) :=
    Primrec.and.comp hacc heq
  exact Primrec.list_foldl hrange (Primrec.const true) hstep

/-- Encode a nonnegative rational `q` as its canonical reduced `(num, den)` pair. -/
def ratToPair (q : ℚ) : ℕ × ℕ := (q.num.toNat, q.den)

/-- Decode a valid reduced pair `(num, den)` back to a nonnegative rational. -/
def pairToRat (p : ℕ × ℕ) (hd : 0 < p.2) (hcop : Nat.Coprime p.1 p.2) : ℚ :=
  ⟨(p.1 : ℤ), p.2, Nat.ne_of_gt hd, by simpa using hcop⟩

lemma pairToRat_nonneg (p : ℕ × ℕ) (hd : 0 < p.2) (hcop : Nat.Coprime p.1 p.2) :
    0 ≤ pairToRat p hd hcop := by
  exact Rat.num_nonneg.mp (Int.natCast_nonneg p.1)

lemma pairToRat_eq_div (p : ℕ × ℕ) (hd : 0 < p.2) (hcop : Nat.Coprime p.1 p.2) :
    pairToRat p hd hcop = (p.1 : ℚ) / (p.2 : ℚ) := by
  have h := (Rat.num_div_den (pairToRat p hd hcop)).symm
  simpa [pairToRat] using h

lemma pairToRat_le_one (p : ℕ × ℕ) (hd : 0 < p.2) (hcop : Nat.Coprime p.1 p.2) (hle : p.1 ≤ p.2) :
    pairToRat p hd hcop ≤ 1 := by
  rw [pairToRat_eq_div]
  have hdq : (0 : ℚ) < (p.2 : ℚ) := Nat.cast_pos.mpr hd
  rw [div_le_one hdq]
  exact_mod_cast hle

lemma ratToPair_pairToRat (p : ℕ × ℕ) (hd : 0 < p.2) (hcop : Nat.Coprime p.1 p.2) :
    ratToPair (pairToRat p hd hcop) = p := by
  rcases p with ⟨m, d⟩
  simp [ratToPair, pairToRat]

lemma pairToRat_ratToPair (q : ℚ) (hq : 0 ≤ q)
    (hd : 0 < (ratToPair q).2) (hcop : Nat.Coprime (ratToPair q).1 (ratToPair q).2) :
    pairToRat (ratToPair q) hd hcop = q := by
  apply Rat.ext
  · simp only [pairToRat, ratToPair]
    exact Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  · rfl

lemma ratToPair_valid (q : ℚ) (hq : 0 ≤ q) :
    0 < (ratToPair q).2 ∧ Nat.Coprime (ratToPair q).1 (ratToPair q).2 := by
  refine ⟨q.den_pos, ?_⟩
  have hnum : (q.num.toNat : ℕ) = q.num.natAbs := by
    have h0 : 0 ≤ q.num := Rat.num_nonneg.mpr hq
    omega
  simpa [ratToPair, hnum] using q.reduced

lemma ratToPair_le_of_le_one (q : ℚ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (ratToPair q).1 ≤ (ratToPair q).2 := by
  have hd : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr q.den_pos
  have hdiv : ((q.num.toNat : ℕ) : ℚ) / (q.den : ℚ) ≤ 1 := by
    have hnum : ((q.num.toNat : ℕ) : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq0)
    have hqeq : ((q.num.toNat : ℕ) : ℚ) / (q.den : ℚ) = q := by
      calc ((q.num.toNat : ℕ) : ℚ) / (q.den : ℚ)
          = (q.num : ℚ) / (q.den : ℚ) := by congr 1; exact_mod_cast hnum
        _ = q := Rat.num_div_den q
    rwa [hqeq]
  rw [div_le_one hd] at hdiv
  exact_mod_cast hdiv

lemma drop_take_ofFn_matrix {a b : ℕ} {α : Type*} (l : List α)
    (hlen : l.length = a * b) (i : Fin a) :
    ((l.drop (i.1 * b)).take b) =
      List.ofFn (fun j : Fin b =>
        l[(finProdFinEquiv (i, j)).1]'(by rw [hlen]; exact (finProdFinEquiv (i, j)).2)) := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, hlen, List.length_ofFn]
    have hle : i.1 * b + b ≤ a * b := by
      have hi : i.1 + 1 ≤ a := i.2
      calc i.1 * b + b = (i.1 + 1) * b := by ring
        _ ≤ a * b := Nat.mul_le_mul_right b hi
    omega
  · intro j h1 h2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    congr 1
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
    ring

lemma sum_map_ofFn_eq_finset_sum {n : ℕ} {α : Type*} (f : Fin n → α) (g : α → ℚ) :
    ((List.ofFn f).map g).sum = ∑ j : Fin n, g (f j) := by
  rw [List.map_ofFn, List.sum_ofFn]; rfl

/-- Raw row-major encoding of a `RationalDMBC`: `(a, b, c, flatW_Y, flatW_Z)`. -/
abbrev RawDMBC := ℕ × ℕ × ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)

/-- Primitive recursive validity predicate for `RawDMBC`. -/
def isValidRawDMBCBool (t : RawDMBC) : Bool :=
  let (a, b, c, lY, lZ) := t
  decide (0 < a) && decide (0 < b) && decide (0 < c) &&
  decide (lY.length = a * b) && decide (lZ.length = a * c) &&
  allEntriesValidBool lY && allEntriesValidBool lZ &&
  allRowsSumOneBool a b lY && allRowsSumOneBool a c lZ

/-- Valid raw DMBC predicate. -/
def IsValidRawDMBC (t : RawDMBC) : Prop := isValidRawDMBCBool t = true

instance : DecidablePred IsValidRawDMBC := fun t =>
  inferInstanceAs (Decidable (isValidRawDMBCBool t = true))

lemma primrec_isValidRawDMBCBool : Primrec isValidRawDMBCBool := by
  have ha : Primrec (fun t : RawDMBC => t.1) := Primrec.fst
  have hb : Primrec (fun t : RawDMBC => t.2.1) := Primrec.fst.comp Primrec.snd
  have hc : Primrec (fun t : RawDMBC => t.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hlY : Primrec (fun t : RawDMBC => t.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hlZ : Primrec (fun t : RawDMBC => t.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have pA : Primrec (fun t : RawDMBC => decide (0 < t.1)) :=
    primrec_decide (Primrec.nat_lt.comp (Primrec.const 0) ha)
  have pB : Primrec (fun t : RawDMBC => decide (0 < t.2.1)) :=
    primrec_decide (Primrec.nat_lt.comp (Primrec.const 0) hb)
  have pC : Primrec (fun t : RawDMBC => decide (0 < t.2.2.1)) :=
    primrec_decide (Primrec.nat_lt.comp (Primrec.const 0) hc)
  have pLY : Primrec (fun t : RawDMBC => decide (t.2.2.2.1.length = t.1 * t.2.1)) :=
    primrec_decide (Primrec.eq.comp (Primrec.list_length.comp hlY) (Primrec.nat_mul.comp ha hb))
  have pLZ : Primrec (fun t : RawDMBC => decide (t.2.2.2.2.length = t.1 * t.2.2.1)) :=
    primrec_decide (Primrec.eq.comp (Primrec.list_length.comp hlZ) (Primrec.nat_mul.comp ha hc))
  have pVY : Primrec (fun t : RawDMBC => allEntriesValidBool t.2.2.2.1) :=
    primrec_allEntriesValidBool.comp hlY
  have pVZ : Primrec (fun t : RawDMBC => allEntriesValidBool t.2.2.2.2) :=
    primrec_allEntriesValidBool.comp hlZ
  have pSY : Primrec (fun t : RawDMBC => allRowsSumOneBool t.1 t.2.1 t.2.2.2.1) :=
    primrec_allRowsSumOneBool.comp (ha.pair (hb.pair hlY))
  have pSZ : Primrec (fun t : RawDMBC => allRowsSumOneBool t.1 t.2.2.1 t.2.2.2.2) :=
    primrec_allRowsSumOneBool.comp (ha.pair (hc.pair hlZ))
  exact Primrec.and.comp
    (Primrec.and.comp
      (Primrec.and.comp
        (Primrec.and.comp
          (Primrec.and.comp
            (Primrec.and.comp
              (Primrec.and.comp (Primrec.and.comp pA pB) pC) pLY) pLZ) pVY) pVZ) pSY) pSZ

lemma primrecPred_isValidRawDMBC : PrimrecPred IsValidRawDMBC :=
  Primrec.eq.comp primrec_isValidRawDMBCBool (Primrec.const true)

/-- Canonical raw representation of a `RationalDMBC`. -/
def RationalDMBC.toRaw (W : RationalDMBC) : RawDMBC :=
  (W.a, W.b, W.c,
    List.ofFn (fun k : Fin (W.a * W.b) =>
      let p := finProdFinEquiv.symm k
      ratToPair (W.W_Y p.1 p.2)),
    List.ofFn (fun k : Fin (W.a * W.c) =>
      let p := finProdFinEquiv.symm k
      ratToPair (W.W_Z p.1 p.2)))

lemma RationalDMBC.isValid_toRaw (W : RationalDMBC) : IsValidRawDMBC W.toRaw := by
  unfold IsValidRawDMBC isValidRawDMBCBool RationalDMBC.toRaw
  let lY := List.ofFn (fun k : Fin (W.a * W.b) =>
    ratToPair (W.W_Y (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2))
  let lZ := List.ofFn (fun k : Fin (W.a * W.c) =>
    ratToPair (W.W_Z (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2))
  have hYlen : lY.length = W.a * W.b := List.length_ofFn
  have hZlen : lZ.length = W.a * W.c := List.length_ofFn
  have hYval : allEntriesValidBool lY = true := by
    rw [allEntriesValidBool_eq_true_iff]
    intro p hp
    rcases List.mem_ofFn.mp hp with ⟨k, rfl⟩
    exact ratToPair_valid _ (W.W_Y_nonneg _ _)
  have hZval : allEntriesValidBool lZ = true := by
    rw [allEntriesValidBool_eq_true_iff]
    intro p hp
    rcases List.mem_ofFn.mp hp with ⟨k, rfl⟩
    exact ratToPair_valid _ (W.W_Z_nonneg _ _)
  have hYsum : allRowsSumOneBool W.a W.b lY = true := by
    rw [allRowsSumOneBool_eq_true_iff]
    intro i hi
    have hslice : (lY.drop (i * W.b)).take W.b =
        List.ofFn (fun j : Fin W.b => ratToPair (W.W_Y ⟨i, hi⟩ j)) := by
      rw [drop_take_ofFn_matrix lY hYlen ⟨i, hi⟩]
      congr 1; funext j
      simp only [lY, List.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply]
    rw [hslice, sumFracList_eq_one_iff]
    · rw [sum_map_ofFn_eq_finset_sum]
      convert W.W_Y_sum_one ⟨i, hi⟩ using 2 with j
      have hv := ratToPair_valid (W.W_Y ⟨i, hi⟩ j) (W.W_Y_nonneg ⟨i, hi⟩ j)
      rw [← pairToRat_eq_div _ hv.1 hv.2, pairToRat_ratToPair _ (W.W_Y_nonneg _ _)]
    · intro p hp
      rcases List.mem_ofFn.mp hp with ⟨j, rfl⟩
      exact (ratToPair_valid _ (W.W_Y_nonneg _ _)).1
  have hZsum : allRowsSumOneBool W.a W.c lZ = true := by
    rw [allRowsSumOneBool_eq_true_iff]
    intro i hi
    have hslice : (lZ.drop (i * W.c)).take W.c =
        List.ofFn (fun j : Fin W.c => ratToPair (W.W_Z ⟨i, hi⟩ j)) := by
      rw [drop_take_ofFn_matrix lZ hZlen ⟨i, hi⟩]
      congr 1; funext j
      simp only [lZ, List.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply]
    rw [hslice, sumFracList_eq_one_iff]
    · rw [sum_map_ofFn_eq_finset_sum]
      convert W.W_Z_sum_one ⟨i, hi⟩ using 2 with j
      have hv := ratToPair_valid (W.W_Z ⟨i, hi⟩ j) (W.W_Z_nonneg ⟨i, hi⟩ j)
      rw [← pairToRat_eq_div _ hv.1 hv.2, pairToRat_ratToPair _ (W.W_Z_nonneg _ _)]
    · intro p hp
      rcases List.mem_ofFn.mp hp with ⟨j, rfl⟩
      exact (ratToPair_valid _ (W.W_Z_nonneg _ _)).1
  show decide (0 < W.a) && decide (0 < W.b) && decide (0 < W.c) &&
    decide (lY.length = W.a * W.b) && decide (lZ.length = W.a * W.c) &&
    allEntriesValidBool lY && allEntriesValidBool lZ &&
    allRowsSumOneBool W.a W.b lY && allRowsSumOneBool W.a W.c lZ = true
  simp only [W.a_pos, W.b_pos, W.c_pos, hYlen, hZlen, hYval, hZval, hYsum, hZsum,
    decide_true, Bool.and_self]

/-- Decode a valid raw tuple into a `RationalDMBC`. -/
def RationalDMBC.ofValidRaw (s : { t : RawDMBC // IsValidRawDMBC t }) : RationalDMBC := by
  rcases s with ⟨⟨a, b, c, lY, lZ⟩, hv⟩
  unfold IsValidRawDMBC isValidRawDMBCBool at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hlenY⟩, hlenZ⟩, hvalY⟩, hvalZ⟩, hsumY⟩, hsumZ⟩
  rw [allEntriesValidBool_eq_true_iff] at hvalY hvalZ
  rw [allRowsSumOneBool_eq_true_iff] at hsumY hsumZ
  refine
    { a := a
      b := b
      c := c
      a_pos := ha
      b_pos := hb
      c_pos := hc
      W_Y := fun x y =>
        let idx := finProdFinEquiv (x, y)
        have hlt : idx.1 < lY.length := by rw [hlenY]; exact idx.2
        have hp := hvalY lY[idx.1] (List.getElem_mem hlt)
        pairToRat lY[idx.1] hp.1 hp.2
      W_Z := fun x z =>
        let idx := finProdFinEquiv (x, z)
        have hlt : idx.1 < lZ.length := by rw [hlenZ]; exact idx.2
        have hp := hvalZ lZ[idx.1] (List.getElem_mem hlt)
        pairToRat lZ[idx.1] hp.1 hp.2
      W_Y_nonneg := fun x y => pairToRat_nonneg _ _ _
      W_Z_nonneg := fun x z => pairToRat_nonneg _ _ _
      W_Y_sum_one := fun x => ?_
      W_Z_sum_one := fun x => ?_ }
  · have hrow := hsumY x.1 x.2
    have hslice := drop_take_ofFn_matrix lY hlenY x
    rw [hslice, sumFracList_eq_one_iff] at hrow
    · rw [sum_map_ofFn_eq_finset_sum] at hrow
      convert hrow using 2 with y
      exact pairToRat_eq_div _ _ _
    · intro p hp
      rcases List.mem_ofFn.mp hp with ⟨y, rfl⟩
      exact (hvalY _ (List.getElem_mem _)).1
  · have hrow := hsumZ x.1 x.2
    have hslice := drop_take_ofFn_matrix lZ hlenZ x
    rw [hslice, sumFracList_eq_one_iff] at hrow
    · rw [sum_map_ofFn_eq_finset_sum] at hrow
      convert hrow using 2 with z
      exact pairToRat_eq_div _ _ _
    · intro p hp
      rcases List.mem_ofFn.mp hp with ⟨z, rfl⟩
      exact (hvalZ _ (List.getElem_mem _)).1

/-- Canonical equivalence between `RationalDMBC` and valid raw tuples. -/
def RationalDMBC.equivValidRaw : RationalDMBC ≃ { t : RawDMBC // IsValidRawDMBC t } where
  toFun W := ⟨W.toRaw, W.isValid_toRaw⟩
  invFun := RationalDMBC.ofValidRaw
  left_inv W := by
    rcases W with ⟨a, b, c, ha, hb, hc, WY, WZ, hYn, hZn, hYs, hZs⟩
    dsimp [RationalDMBC.ofValidRaw, RationalDMBC.toRaw]
    congr 1
    · funext x y
      simp only [List.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply]
      exact pairToRat_ratToPair _ (hYn x y) _ _
    · funext x z
      simp only [List.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply]
      exact pairToRat_ratToPair _ (hZn x z) _ _
  right_inv s := by
    rcases s with ⟨⟨a, b, c, lY, lZ⟩, hv⟩
    apply Subtype.ext
    have hv' := hv
    unfold IsValidRawDMBC isValidRawDMBCBool at hv'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv'
    rcases hv' with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hlenY⟩, hlenZ⟩, _⟩, _⟩, _⟩, _⟩
    dsimp [RationalDMBC.toRaw, RationalDMBC.ofValidRaw]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_)))
    · apply List.ext_getElem
      · simp [hlenY]
      · intro i h1 h2
        simp only [List.getElem_ofFn, Prod.mk.eta, Equiv.apply_symm_apply]
        exact ratToPair_pairToRat _ _ _
    · apply List.ext_getElem
      · simp [hlenZ]
      · intro i h1 h2
        simp only [List.getElem_ofFn, Prod.mk.eta, Equiv.apply_symm_apply]
        exact ratToPair_pairToRat _ _ _

instance instPrimcodableValidRawDMBC : Primcodable { t : RawDMBC // IsValidRawDMBC t } :=
  Primcodable.subtype primrecPred_isValidRawDMBC

instance : Primcodable RationalDMBC :=
  Primcodable.ofEquiv _ RationalDMBC.equivValidRaw

/-- A function into `RationalDMBC` is computable iff its canonical raw table is computable. -/
lemma RationalDMBC.computable_iff {α : Type*} [Primcodable α] (f : α → RationalDMBC) :
    Computable f ↔ Computable (fun x => (f x).toRaw) := by
  have henc : ∀ W : RationalDMBC, Encodable.encode W = Encodable.encode W.toRaw := fun _ => rfl
  rw [← Computable.encode_iff (f := f), ← Computable.encode_iff (f := fun x => (f x).toRaw)]
  simp only [henc]

/-- Extracting the canonical raw table from a `RationalDMBC` is primitive recursive. -/
lemma RationalDMBC.primrec_toRaw : Primrec RationalDMBC.toRaw :=
  Primrec.subtype_val.comp Primrec.of_equiv

/-- Extracting the alphabet dimensions `(W.a, W.b, W.c)` from a `RationalDMBC` is computable. -/
lemma RationalDMBC.computable_dims :
    Computable (fun W : RationalDMBC => (W.a, W.b, W.c)) := by
  have h : Primrec (fun W : RationalDMBC => (W.a, W.b, W.c)) := by
    have hr := RationalDMBC.primrec_toRaw
    exact (Primrec.fst.comp hr).pair
      ((Primrec.fst.comp (Primrec.snd.comp hr)).pair
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hr))))
  exact h.to_comp

/-- One Euclidean step for computing `Nat.gcd` primitive recursively. -/
def gcdStep (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.2 = 0 then p else (p.2, p.1 % p.2)

/-- Bounded Euclidean-step iteration computing `Nat.gcd` primitive recursively. -/
def gcdFold (k : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  gcdStep^[k] p

lemma gcdFold_eq_gcd : ∀ k m n : ℕ, n ≤ k → (gcdFold k (m, n)).1 = Nat.gcd m n
  | 0, m, n, hn => by
    have hn0 : n = 0 := Nat.le_zero.mp hn
    subst hn0; simp [gcdFold]
  | k + 1, m, n, hn => by
    have hstep : gcdStep (m, n) = if n = 0 then (m, n) else (n, m % n) := rfl
    unfold gcdFold
    rw [Function.iterate_succ_apply, hstep]
    by_cases h0 : n = 0
    · subst h0
      simp only [↓reduceIte]
      have hfix : ∀ j, gcdStep^[j] (m, 0) = (m, 0) := by
        intro j; induction j with
        | zero => rfl
        | succ j ih => rw [Function.iterate_succ_apply', ih]; rfl
      rw [hfix k]; simp
    · simp only [h0, ↓reduceIte]
      have hlt : m % n < n := Nat.mod_lt m (Nat.pos_of_ne_zero h0)
      have hle : m % n ≤ k := by omega
      change (gcdFold k (n, m % n)).1 = Nat.gcd m n
      rw [gcdFold_eq_gcd k n (m % n) hle, Nat.gcd_comm n (m % n), ← Nat.gcd_rec n m,
        Nat.gcd_comm]

/-- `Nat.gcd` is primitive recursive. -/
lemma primrec₂_nat_gcd : Primrec₂ Nat.gcd := by
  have hstep : Primrec gcdStep :=
    Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0))
      Primrec.id
      (Primrec.snd.pair (Primrec.nat_mod.comp Primrec.fst Primrec.snd))
  have hstep2 : Primrec₂ (fun (_ : ℕ × (ℕ × ℕ)) (ih : ℕ × (ℕ × ℕ)) => gcdStep ih.2) :=
    hstep.comp (Primrec.snd.comp Primrec.snd)
  have hfold : Primrec₂ gcdFold := by
    refine (Primrec.nat_rec' Primrec.fst Primrec.snd hstep2).of_eq fun p => ?_
    rcases p with ⟨k, q⟩
    induction k with
    | zero => rfl
    | succ k ih =>
      dsimp only [gcdFold] at ih ⊢
      rw [Function.iterate_succ_apply', ← ih]
  exact (Primrec.fst.comp (hfold.comp Primrec.snd (Primrec.fst.pair Primrec.snd))).of_eq
    fun p => gcdFold_eq_gcd p.2 p.1 p.2 le_rfl

/-- Reduce a nonnegative rational fraction `(m, d)` to canonical coprime pair `(m/g, d/g)`. -/
def reduceFrac (p : ℕ × ℕ) : ℕ × ℕ :=
  let g := Nat.gcd p.1 p.2
  if p.2 = 0 then (0, 1) else (p.1 / g, p.2 / g)

lemma primrec_reduceFrac : Primrec reduceFrac := by
  have hg : Primrec (fun p : ℕ × ℕ => Nat.gcd p.1 p.2) :=
    primrec₂_nat_gcd.comp Primrec.fst Primrec.snd
  exact Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0))
    (Primrec.const (0, 1))
    ((Primrec.nat_div.comp Primrec.fst hg).pair (Primrec.nat_div.comp Primrec.snd hg))

lemma reduceFrac_eq_ratToPair (m d : ℕ) (hd : 0 < d) :
    reduceFrac (m, d) = ratToPair ((m : ℚ) / (d : ℚ)) := by
  have hd0 : d ≠ 0 := ne_of_gt hd
  unfold reduceFrac ratToPair
  simp only [hd0, ↓reduceIte]
  set g := Nat.gcd m d
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right m hd
  have hgm : g ∣ m := Nat.gcd_dvd_left m d
  have hgd : g ∣ d := Nat.gcd_dvd_right m d
  set m' := m / g
  set d' := d / g
  have hd'_pos : 0 < d' := Nat.div_pos (Nat.le_of_dvd hd hgd) hg_pos
  have hcop : Nat.Coprime m' d' := Nat.coprime_div_gcd_div_gcd hg_pos
  let q : ℚ :=
    { num := (m' : ℤ)
      den := d'
      den_nz := ne_of_gt hd'_pos
      reduced := by simpa [Int.natAbs_natCast] using hcop }
  have hdiv : ((m : ℚ) / (d : ℚ)) = (m' : ℚ) / (d' : ℚ) := by
    have hm_eq : (m : ℚ) = (g : ℚ) * (m' : ℚ) := by
      exact_mod_cast (Nat.mul_div_cancel' hgm).symm
    have hd_eq : (d : ℚ) = (g : ℚ) * (d' : ℚ) := by
      exact_mod_cast (Nat.mul_div_cancel' hgd).symm
    have hgq : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hg_pos)
    rw [hm_eq, hd_eq, mul_div_mul_left _ _ hgq]
  have hq : (m' : ℚ) / (d' : ℚ) = q := by
    simpa [q] using Rat.num_div_den q
  rw [hdiv, hq]
  simp [q]

lemma primrec_list_map_reduceFrac :
    Primrec (fun l : List (ℕ × ℕ) => l.map reduceFrac) :=
  Primrec.list_map Primrec.id (primrec_reduceFrac.comp Primrec.snd)

/-- Ergonomic computability constructor for functions into `RationalDMBC`:
to prove `Computable f`, it suffices to produce *unreduced* numerator/denominator
pair lists `(a, b, c, lY, lZ)` whose entries have positive denominators and equal
`W_Y`, `W_Z` as rationals; fraction reduction is handled automatically. -/
lemma RationalDMBC.computable_of_unreduced {α : Type*} [Primcodable α]
    (f : α → RationalDMBC)
    (raw : α → RawDMBC)
    (hraw : Computable raw)
    (hdims : ∀ x, (raw x).1 = (f x).a ∧ (raw x).2.1 = (f x).b ∧ (raw x).2.2.1 = (f x).c)
    (hYlen : ∀ x, (raw x).2.2.2.1.length = (f x).a * (f x).b)
    (hY : ∀ x (k : Fin ((f x).a * (f x).b)),
      let p := (raw x).2.2.2.1[k.1]'(by rw [hYlen x]; exact k.2)
      0 < p.2 ∧ ((p.1 : ℚ) / (p.2 : ℚ)) =
        (f x).W_Y (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)
    (hZlen : ∀ x, (raw x).2.2.2.2.length = (f x).a * (f x).c)
    (hZ : ∀ x (k : Fin ((f x).a * (f x).c)),
      let p := (raw x).2.2.2.2[k.1]'(by rw [hZlen x]; exact k.2)
      0 < p.2 ∧ ((p.1 : ℚ) / (p.2 : ℚ)) =
        (f x).W_Z (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2) :
    Computable f := by
  rw [RationalDMBC.computable_iff]
  have hred : Primrec (fun t : RawDMBC =>
      (t.1, t.2.1, t.2.2.1, t.2.2.2.1.map reduceFrac, t.2.2.2.2.map reduceFrac)) :=
    Primrec.fst.pair
      ((Primrec.fst.comp Primrec.snd).pair
        ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
          ((primrec_list_map_reduceFrac.comp
              (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))).pair
            (primrec_list_map_reduceFrac.comp
              (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))))
  refine (hred.to_comp.comp hraw).of_eq fun x => ?_
  rcases hdims x with ⟨ha, hb, hc⟩
  refine Prod.ext ha (Prod.ext hb (Prod.ext hc (Prod.ext ?_ ?_)))
  · apply List.ext_getElem
    · simp [RationalDMBC.toRaw, hYlen x]
    · intro i hi1 hi2
      simp only [List.getElem_map, RationalDMBC.toRaw, List.getElem_ofFn]
      have hk : i < (f x).a * (f x).b := by simpa [hYlen x] using hi1
      rcases hY x ⟨i, hk⟩ with ⟨hpos, heq⟩
      rw [← heq]
      exact reduceFrac_eq_ratToPair ((raw x).2.2.2.1[i]'(by rw [hYlen x]; exact hk)).1
        ((raw x).2.2.2.1[i]'(by rw [hYlen x]; exact hk)).2 hpos
  · apply List.ext_getElem
    · simp [RationalDMBC.toRaw, hZlen x]
    · intro i hi1 hi2
      simp only [List.getElem_map, RationalDMBC.toRaw, List.getElem_ofFn]
      have hk : i < (f x).a * (f x).c := by simpa [hZlen x] using hi1
      rcases hZ x ⟨i, hk⟩ with ⟨hpos, heq⟩
      rw [← heq]
      exact reduceFrac_eq_ratToPair ((raw x).2.2.2.2[i]'(by rw [hZlen x]; exact hk)).1
        ((raw x).2.2.2.2[i]'(by rw [hZlen x]; exact hk)).2 hpos

end RawEncoding

/-! ## Section 3: Broadcast Codes, Capacity Region, and Sum Capacity -/

/-- A length-`n` independent-message broadcast code for `W` with message sets
`Fin A` (intended for receiver `Y`) and `Fin B` (intended for receiver `Z`). -/
structure Code (W : RationalDMBC) (n A B : ℕ) where
  enc : Fin A → Fin B → (Fin n → Fin W.a)
  decY : (Fin n → Fin W.b) → Fin A
  decZ : (Fin n → Fin W.c) → Fin B

namespace Code

variable {W : RationalDMBC} {n A B : ℕ}

/-- Probability that receiver `Y` correctly decodes `m₁` given message pair `(m₁, m₂)`. -/
def successProbY (C : Code W n A B) (m₁ : Fin A) (m₂ : Fin B) : ℝ :=
  ∑ y : Fin n → Fin W.b, if C.decY y = m₁ then W.blockProbY (C.enc m₁ m₂) y else 0

/-- Probability that receiver `Z` correctly decodes `m₂` given message pair `(m₁, m₂)`. -/
def successProbZ (C : Code W n A B) (m₁ : Fin A) (m₂ : Fin B) : ℝ :=
  ∑ z : Fin n → Fin W.c, if C.decZ z = m₂ then W.blockProbZ (C.enc m₁ m₂) z else 0

/-- Joint probability that both receivers simultaneously decode `(m₁, m₂)` correctly. -/
def jointSuccessProb (C : Code W n A B) (m₁ : Fin A) (m₂ : Fin B) : ℝ :=
  ∑ y : Fin n → Fin W.b, ∑ z : Fin n → Fin W.c,
    if C.decY y = m₁ ∧ C.decZ z = m₂ then W.blockProbJoint (C.enc m₁ m₂) y z else 0

lemma successProbY_nonneg (C : Code W n A B) (m₁ : Fin A) (m₂ : Fin B) :
    0 ≤ C.successProbY m₁ m₂ :=
  Finset.sum_nonneg fun y _ => by split_ifs; exact W.blockProbY_nonneg _ _; exact le_rfl

lemma successProbZ_nonneg (C : Code W n A B) (m₁ : Fin A) (m₂ : Fin B) :
    0 ≤ C.successProbZ m₁ m₂ :=
  Finset.sum_nonneg fun z _ => by split_ifs; exact W.blockProbZ_nonneg _ _; exact le_rfl

lemma successProbY_le_one (C : Code W n A B) (m₁ : Fin A) (m₂ : Fin B) :
    C.successProbY m₁ m₂ ≤ 1 := by
  calc C.successProbY m₁ m₂
      ≤ ∑ y : Fin n → Fin W.b, W.blockProbY (C.enc m₁ m₂) y :=
        Finset.sum_le_sum fun y _ => by split_ifs; exact le_rfl; exact W.blockProbY_nonneg _ _
    _ = 1 := W.sum_blockProbY _

lemma successProbZ_le_one (C : Code W n A B) (m₁ : Fin A) (m₂ : Fin B) :
    C.successProbZ m₁ m₂ ≤ 1 := by
  calc C.successProbZ m₁ m₂
      ≤ ∑ z : Fin n → Fin W.c, W.blockProbZ (C.enc m₁ m₂) z :=
        Finset.sum_le_sum fun z _ => by split_ifs; exact le_rfl; exact W.blockProbZ_nonneg _ _
    _ = 1 := W.sum_blockProbZ _

lemma jointSuccessProb_eq_mul (C : Code W n A B) (m₁ : Fin A) (m₂ : Fin B) :
    C.jointSuccessProb m₁ m₂ = C.successProbY m₁ m₂ * C.successProbZ m₁ m₂ := by
  unfold jointSuccessProb successProbY successProbZ
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  rw [W.blockProbJoint_eq_mul]
  by_cases hy : C.decY y = m₁ <;> by_cases hz : C.decZ z = m₂ <;> simp [hy, hz]

/-- Average success probability for receiver `Y`. -/
noncomputable def avgSuccessY (C : Code W n A B) : ℝ :=
  ((A * B : ℕ) : ℝ)⁻¹ * ∑ m₁ : Fin A, ∑ m₂ : Fin B, C.successProbY m₁ m₂

/-- Average success probability for receiver `Z`. -/
noncomputable def avgSuccessZ (C : Code W n A B) : ℝ :=
  ((A * B : ℕ) : ℝ)⁻¹ * ∑ m₁ : Fin A, ∑ m₂ : Fin B, C.successProbZ m₁ m₂

/-- Joint average success probability over uniform message pairs `(m₁, m₂)`. -/
noncomputable def avgJointSuccess (C : Code W n A B) : ℝ :=
  ((A * B : ℕ) : ℝ)⁻¹ * ∑ m₁ : Fin A, ∑ m₂ : Fin B, C.jointSuccessProb m₁ m₂

/-- Average decoding error probability for receiver `Y`. -/
noncomputable def avgErrorY (C : Code W n A B) : ℝ := 1 - C.avgSuccessY

/-- Average decoding error probability for receiver `Z`. -/
noncomputable def avgErrorZ (C : Code W n A B) : ℝ := 1 - C.avgSuccessZ

/-- Joint average decoding error probability `P_e^{(n)}(C)`. -/
noncomputable def avgJointError (C : Code W n A B) : ℝ := 1 - C.avgJointSuccess

lemma avgJointSuccess_nonneg (C : Code W n A B) : 0 ≤ C.avgJointSuccess := by
  unfold avgJointSuccess
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun m₁ _ => Finset.sum_nonneg fun m₂ _ => ?_)
  rw [C.jointSuccessProb_eq_mul]
  exact mul_nonneg (C.successProbY_nonneg m₁ m₂) (C.successProbZ_nonneg m₁ m₂)

lemma avgSuccessY_le_one (C : Code W n A B) : C.avgSuccessY ≤ 1 := by
  unfold avgSuccessY
  by_cases hAB : A * B = 0
  · simp [hAB]
  · have hpos : (0 : ℝ) < ((A * B : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hAB)
    calc ((A * B : ℕ) : ℝ)⁻¹ * ∑ m₁ : Fin A, ∑ m₂ : Fin B, C.successProbY m₁ m₂
        ≤ ((A * B : ℕ) : ℝ)⁻¹ * ∑ _m₁ : Fin A, ∑ _m₂ : Fin B, (1 : ℝ) := by
          gcongr with m₁ _ m₂ _
          exact C.successProbY_le_one m₁ m₂
      _ = 1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          rw [← Nat.cast_mul, inv_mul_cancel₀ (ne_of_gt hpos)]

lemma avgSuccessZ_le_one (C : Code W n A B) : C.avgSuccessZ ≤ 1 := by
  unfold avgSuccessZ
  by_cases hAB : A * B = 0
  · simp [hAB]
  · have hpos : (0 : ℝ) < ((A * B : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hAB)
    calc ((A * B : ℕ) : ℝ)⁻¹ * ∑ m₁ : Fin A, ∑ m₂ : Fin B, C.successProbZ m₁ m₂
        ≤ ((A * B : ℕ) : ℝ)⁻¹ * ∑ _m₁ : Fin A, ∑ _m₂ : Fin B, (1 : ℝ) := by
          gcongr with m₁ _ m₂ _
          exact C.successProbZ_le_one m₁ m₂
      _ = 1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          rw [← Nat.cast_mul, inv_mul_cancel₀ (ne_of_gt hpos)]

lemma avgJointSuccess_le_avgSuccessY (C : Code W n A B) :
    C.avgJointSuccess ≤ C.avgSuccessY := by
  unfold avgJointSuccess avgSuccessY
  gcongr with m₁ _ m₂ _
  rw [C.jointSuccessProb_eq_mul]
  exact mul_le_of_le_one_right (C.successProbY_nonneg m₁ m₂) (C.successProbZ_le_one m₁ m₂)

lemma avgJointSuccess_le_avgSuccessZ (C : Code W n A B) :
    C.avgJointSuccess ≤ C.avgSuccessZ := by
  unfold avgJointSuccess avgSuccessZ
  gcongr with m₁ _ m₂ _
  rw [C.jointSuccessProb_eq_mul]
  exact mul_le_of_le_one_left (C.successProbZ_nonneg m₁ m₂) (C.successProbY_le_one m₁ m₂)

lemma avgJointSuccess_le_one (C : Code W n A B) : C.avgJointSuccess ≤ 1 :=
  le_trans C.avgJointSuccess_le_avgSuccessY C.avgSuccessY_le_one

lemma avgJointError_nonneg (C : Code W n A B) : 0 ≤ C.avgJointError := by
  unfold avgJointError; linarith [C.avgJointSuccess_le_one]

lemma avgJointError_le_one (C : Code W n A B) : C.avgJointError ≤ 1 := by
  unfold avgJointError; linarith [C.avgJointSuccess_nonneg]

lemma avgErrorY_le_avgJointError (C : Code W n A B) : C.avgErrorY ≤ C.avgJointError := by
  unfold avgErrorY avgJointError; linarith [C.avgJointSuccess_le_avgSuccessY]

lemma avgErrorZ_le_avgJointError (C : Code W n A B) : C.avgErrorZ ≤ C.avgJointError := by
  unfold avgErrorZ avgJointError; linarith [C.avgJointSuccess_le_avgSuccessZ]

lemma avgJointError_le_add (C : Code W n A B) :
    C.avgJointError ≤ C.avgErrorY + C.avgErrorZ := by
  by_cases hAB : A * B = 0
  · unfold avgJointError avgErrorY avgErrorZ avgJointSuccess avgSuccessY avgSuccessZ
    simp [hAB]
  · have hpos : (0 : ℝ) < ((A * B : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hAB)
    have hsum :
        ∑ m₁ : Fin A, ∑ m₂ : Fin B, (1 - C.jointSuccessProb m₁ m₂) ≤
          ∑ m₁ : Fin A, ∑ m₂ : Fin B,
            ((1 - C.successProbY m₁ m₂) + (1 - C.successProbZ m₁ m₂)) := by
      refine Finset.sum_le_sum fun m₁ _ => Finset.sum_le_sum fun m₂ _ => ?_
      rw [C.jointSuccessProb_eq_mul]
      have hy0 := C.successProbY_nonneg m₁ m₂
      have hy1 := C.successProbY_le_one m₁ m₂
      have hz1 := C.successProbZ_le_one m₁ m₂
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (le_of_lt hpos))
    have hcard :
        ((A * B : ℕ) : ℝ)⁻¹ * ∑ _m₁ : Fin A, ∑ _m₂ : Fin B, (1 : ℝ) = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [← Nat.cast_mul, inv_mul_cancel₀ (ne_of_gt hpos)]
    unfold avgJointError avgErrorY avgErrorZ avgJointSuccess avgSuccessY avgSuccessZ
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_sub, mul_add, hcard] at hmul
    linarith

/-- Elementary decoding-volume upper bound for receiver `Y`:
`avgSuccessY ≤ W.b ^ n / A`. -/
lemma avgSuccessY_le_volume (C : Code W n A B) (hA : 0 < A) (hB : 0 < B) :
    C.avgSuccessY ≤ (W.b : ℝ) ^ n / (A : ℝ) := by
  unfold avgSuccessY
  have hsum : ∀ m₂ : Fin B,
      ∑ m₁ : Fin A, C.successProbY m₁ m₂ ≤ (W.b : ℝ) ^ n := fun m₂ => by
    unfold successProbY
    rw [Finset.sum_comm]
    calc ∑ y : Fin n → Fin W.b, ∑ m₁ : Fin A,
            (if C.decY y = m₁ then W.blockProbY (C.enc m₁ m₂) y else 0)
        = ∑ y : Fin n → Fin W.b, W.blockProbY (C.enc (C.decY y) m₂) y := by
          refine Finset.sum_congr rfl fun y _ => ?_
          simp
      _ ≤ ∑ _y : Fin n → Fin W.b, (1 : ℝ) :=
          Finset.sum_le_sum fun y _ => W.blockProbY_le_one _ y
      _ = (W.b : ℝ) ^ n := by simp
  have hsum2 :
      ∑ m₁ : Fin A, ∑ m₂ : Fin B, C.successProbY m₁ m₂ ≤ (B : ℝ) * (W.b : ℝ) ^ n := by
    rw [Finset.sum_comm]
    calc ∑ m₂ : Fin B, ∑ m₁ : Fin A, C.successProbY m₁ m₂
        ≤ ∑ _m₂ : Fin B, (W.b : ℝ) ^ n := Finset.sum_le_sum fun m₂ _ => hsum m₂
      _ = (B : ℝ) * (W.b : ℝ) ^ n := by simp
  have hA0 : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hA)
  have hB0 : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hB)
  calc ((A * B : ℕ) : ℝ)⁻¹ * ∑ m₁ : Fin A, ∑ m₂ : Fin B, C.successProbY m₁ m₂
      ≤ ((A * B : ℕ) : ℝ)⁻¹ * ((B : ℝ) * (W.b : ℝ) ^ n) := by gcongr
    _ = (W.b : ℝ) ^ n / (A : ℝ) := by push_cast; field_simp

/-- Elementary decoding-volume upper bound for receiver `Z`:
`avgSuccessZ ≤ W.c ^ n / B`. -/
lemma avgSuccessZ_le_volume (C : Code W n A B) (hA : 0 < A) (hB : 0 < B) :
    C.avgSuccessZ ≤ (W.c : ℝ) ^ n / (B : ℝ) := by
  unfold avgSuccessZ
  have hsum : ∀ m₁ : Fin A,
      ∑ m₂ : Fin B, C.successProbZ m₁ m₂ ≤ (W.c : ℝ) ^ n := fun m₁ => by
    unfold successProbZ
    rw [Finset.sum_comm]
    calc ∑ z : Fin n → Fin W.c, ∑ m₂ : Fin B,
            (if C.decZ z = m₂ then W.blockProbZ (C.enc m₁ m₂) z else 0)
        = ∑ z : Fin n → Fin W.c, W.blockProbZ (C.enc m₁ (C.decZ z)) z := by
          refine Finset.sum_congr rfl fun z _ => ?_
          simp
      _ ≤ ∑ _z : Fin n → Fin W.c, (1 : ℝ) :=
          Finset.sum_le_sum fun z _ => W.blockProbZ_le_one _ z
      _ = (W.c : ℝ) ^ n := by simp
  have hsum2 :
      ∑ m₁ : Fin A, ∑ m₂ : Fin B, C.successProbZ m₁ m₂ ≤ (A : ℝ) * (W.c : ℝ) ^ n := by
    calc ∑ m₁ : Fin A, ∑ m₂ : Fin B, C.successProbZ m₁ m₂
        ≤ ∑ _m₁ : Fin A, (W.c : ℝ) ^ n := Finset.sum_le_sum fun m₁ _ => hsum m₁
      _ = (A : ℝ) * (W.c : ℝ) ^ n := by simp
  have hA0 : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hA)
  have hB0 : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hB)
  calc ((A * B : ℕ) : ℝ)⁻¹ * ∑ m₁ : Fin A, ∑ m₂ : Fin B, C.successProbZ m₁ m₂
      ≤ ((A * B : ℕ) : ℝ)⁻¹ * ((A : ℝ) * (W.c : ℝ) ^ n) := by gcongr
    _ = (W.c : ℝ) ^ n / (B : ℝ) := by push_cast; field_simp

/-- Pad a length-`m` code by one unused channel symbol. -/
def padStep (C : Code W n A B) : Code W (n + 1) A B where
  enc m₁ m₂ := Fin.snoc (C.enc m₁ m₂) ⟨0, W.a_pos⟩
  decY y := C.decY (Fin.init y)
  decZ z := C.decZ (Fin.init z)

private lemma blockProbY_snoc (x : Fin n → Fin W.a) (a₀ : Fin W.a) (y : Fin (n + 1) → Fin W.b) :
    W.blockProbY (Fin.snoc x a₀) y =
      W.blockProbY x (Fin.init y) * W.probY a₀ (y (Fin.last n)) := by
  unfold RationalDMBC.blockProbY
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [Fin.snoc_castSucc, Fin.init]
  · simp [Fin.snoc_last]

private lemma blockProbZ_snoc (x : Fin n → Fin W.a) (a₀ : Fin W.a) (z : Fin (n + 1) → Fin W.c) :
    W.blockProbZ (Fin.snoc x a₀) z =
      W.blockProbZ x (Fin.init z) * W.probZ a₀ (z (Fin.last n)) := by
  unfold RationalDMBC.blockProbZ
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [Fin.snoc_castSucc, Fin.init]
  · simp [Fin.snoc_last]

private def piFinSnocEquiv {β : Type*} (n : ℕ) :
    (Fin (n + 1) → β) ≃ β × (Fin n → β) where
  toFun y := (y (Fin.last n), Fin.init y)
  invFun p := Fin.snoc p.2 p.1
  left_inv y := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Fin.snoc_last]
    · simp [Fin.snoc_castSucc, Fin.init]
  right_inv p := by
    rcases p with ⟨b₀, y'⟩
    apply Prod.ext
    · simp [Fin.snoc_last]
    · funext i
      simp [Fin.init, Fin.snoc_castSucc]

lemma successProbY_padStep (C : Code W n A B) (m₁ : Fin A) (m₂ : Fin B) :
    C.padStep.successProbY m₁ m₂ = C.successProbY m₁ m₂ := by
  unfold successProbY padStep
  dsimp only
  let e : (Fin (n + 1) → Fin W.b) ≃ Fin W.b × (Fin n → Fin W.b) := piFinSnocEquiv n
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hterm : ∀ (b₀ : Fin W.b) (y' : Fin n → Fin W.b),
      (if C.decY (Fin.init (e.symm (b₀, y'))) = m₁ then
        W.blockProbY (Fin.snoc (C.enc m₁ m₂) ⟨0, W.a_pos⟩) (e.symm (b₀, y')) else 0) =
      W.probY ⟨0, W.a_pos⟩ b₀ *
        (if C.decY y' = m₁ then W.blockProbY (C.enc m₁ m₂) y' else 0) := by
    intro b₀ y'
    have hinit : Fin.init (e.symm (b₀, y')) = y' := by
      funext i; simp [e, piFinSnocEquiv, Fin.init, Fin.snoc_castSucc]
    have hlast : e.symm (b₀, y') (Fin.last n) = b₀ := by
      simp [e, piFinSnocEquiv, Fin.snoc_last]
    rw [blockProbY_snoc, hinit, hlast]
    split_ifs <;> ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, W.sum_probY, one_mul]

lemma successProbZ_padStep (C : Code W n A B) (m₁ : Fin A) (m₂ : Fin B) :
    C.padStep.successProbZ m₁ m₂ = C.successProbZ m₁ m₂ := by
  unfold successProbZ padStep
  dsimp only
  let e : (Fin (n + 1) → Fin W.c) ≃ Fin W.c × (Fin n → Fin W.c) := piFinSnocEquiv n
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hterm : ∀ (c₀ : Fin W.c) (z' : Fin n → Fin W.c),
      (if C.decZ (Fin.init (e.symm (c₀, z'))) = m₂ then
        W.blockProbZ (Fin.snoc (C.enc m₁ m₂) ⟨0, W.a_pos⟩) (e.symm (c₀, z')) else 0) =
      W.probZ ⟨0, W.a_pos⟩ c₀ *
        (if C.decZ z' = m₂ then W.blockProbZ (C.enc m₁ m₂) z' else 0) := by
    intro c₀ z'
    have hinit : Fin.init (e.symm (c₀, z')) = z' := by
      funext i; simp [e, piFinSnocEquiv, Fin.init, Fin.snoc_castSucc]
    have hlast : e.symm (c₀, z') (Fin.last n) = c₀ := by
      simp [e, piFinSnocEquiv, Fin.snoc_last]
    rw [blockProbZ_snoc, hinit, hlast]
    split_ifs <;> ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, W.sum_probZ, one_mul]

lemma avgJointError_padStep (C : Code W n A B) :
    C.padStep.avgJointError = C.avgJointError := by
  unfold avgJointError avgJointSuccess
  simp [jointSuccessProb_eq_mul, successProbY_padStep, successProbZ_padStep]

/-- Pad a length-`m` code by `d` unused channel symbols. -/
def padAdd {m : ℕ} (C : Code W m A B) : (d : ℕ) → Code W (m + d) A B
  | 0 => C
  | d + 1 => (C.padAdd d).padStep

lemma avgJointError_padAdd {m : ℕ} (C : Code W m A B) (d : ℕ) :
    (C.padAdd d).avgJointError = C.avgJointError := by
  induction d with
  | zero => rfl
  | succ d ih => simpa [padAdd, avgJointError_padStep] using ih

/-- Pad a length-`m` code to any larger blocklength `n ≥ m` while preserving
its exact joint average decoding error probability. -/
def pad {m n : ℕ} (C : Code W m A B) (h : m ≤ n) : Code W n A B :=
  (Nat.add_sub_of_le h) ▸ C.padAdd (n - m)

private lemma avgJointError_cast {m n : ℕ} (h : m = n) (C : Code W m A B) :
    (h ▸ C).avgJointError = C.avgJointError := by
  subst h; rfl

lemma avgJointError_pad {m n : ℕ} (C : Code W m A B) (h : m ≤ n) :
    (C.pad h).avgJointError = C.avgJointError := by
  unfold pad
  rw [avgJointError_cast, avgJointError_padAdd]

end Code

/-- A nonnegative rate pair `(R₁, R₂)` is achievable for the two-receiver DMBC `W`
(i.e. lies in the capacity region `C(W)`) if for every `ε > 0` and all sufficiently
large blocklengths `n`, there exists a length-`n` broadcast code with rates within `ε`
of `(R₁, R₂)` and joint average error at most `ε`. -/
def InCapacityRegion (W : RationalDMBC) (R : ℝ × ℝ) : Prop :=
  0 ≤ R.1 ∧ 0 ≤ R.2 ∧
  ∀ ε : ℝ, 0 < ε →
    ∃ N₀ : ℕ, ∀ n ≥ N₀, 0 < n →
      ∃ (A B : ℕ) (C : Code W n A B),
        0 < A ∧ 0 < B ∧
        R.1 - ε ≤ Real.logb 2 (A : ℝ) / (n : ℝ) ∧
        R.2 - ε ≤ Real.logb 2 (B : ℝ) / (n : ℝ) ∧
        C.avgJointError ≤ ε

/-- The capacity region `C(W) ⊆ ℝ × ℝ` of a rational two-receiver DMBC `W`. -/
def CapacityRegion (W : RationalDMBC) : Set (ℝ × ℝ) :=
  { R | InCapacityRegion W R }

/-- The sum capacity `C_Σ(W) = sup { R₁ + R₂ | (R₁, R₂) ∈ C(W) }`. -/
noncomputable def SumCapacity (W : RationalDMBC) : ℝ :=
  sSup { s : ℝ | ∃ R : ℝ × ℝ, InCapacityRegion W R ∧ s = R.1 + R.2 }

lemma zero_mem_capacityRegion (W : RationalDMBC) : InCapacityRegion W (0, 0) := by
  refine ⟨le_rfl, le_rfl, fun ε hε => ⟨1, fun n _ _ => ?_⟩⟩
  let C : Code W n 1 1 :=
    { enc := fun _ _ _ => ⟨0, W.a_pos⟩
      decY := fun _ => (0 : Fin 1)
      decZ := fun _ => (0 : Fin 1) }
  refine ⟨1, 1, C, Nat.one_pos, Nat.one_pos, ?_, ?_, ?_⟩
  · simp; linarith
  · simp; linarith
  · have hsuccY : C.successProbY (0 : Fin 1) (0 : Fin 1) = 1 := by
      unfold Code.successProbY
      simpa [C] using W.sum_blockProbY (fun _ : Fin n => ⟨0, W.a_pos⟩)
    have hsuccZ : C.successProbZ (0 : Fin 1) (0 : Fin 1) = 1 := by
      unfold Code.successProbZ
      simpa [C] using W.sum_blockProbZ (fun _ : Fin n => ⟨0, W.a_pos⟩)
    have herr : C.avgJointError = 0 := by
      unfold Code.avgJointError Code.avgJointSuccess
      simp [Code.jointSuccessProb_eq_mul, hsuccY, hsuccZ]
    linarith

lemma inCapacityRegion_downward {W : RationalDMBC} {R R' : ℝ × ℝ}
    (hR : InCapacityRegion W R) (h1 : 0 ≤ R'.1) (h2 : 0 ≤ R'.2)
    (hle1 : R'.1 ≤ R.1) (hle2 : R'.2 ≤ R.2) :
    InCapacityRegion W R' := by
  refine ⟨h1, h2, fun ε hε => ?_⟩
  rcases hR.2.2 ε hε with ⟨N₀, hN⟩
  refine ⟨N₀, fun n hn hpos => ?_⟩
  rcases hN n hn hpos with ⟨A, B, C, hA, hB, hr1, hr2, herr⟩
  exact ⟨A, B, C, hA, hB, by linarith, by linarith, herr⟩

lemma inCapacityRegion_le_logb_left {W : RationalDMBC} {R : ℝ × ℝ}
    (hR : InCapacityRegion W R) : R.1 ≤ Real.logb 2 (W.b : ℝ) := by
  by_contra hlt
  push Not at hlt
  set δ : ℝ := (R.1 - Real.logb 2 (W.b : ℝ)) / 3
  have hδ_def : δ = (R.1 - Real.logb 2 (W.b : ℝ)) / 3 := rfl
  have hδ : 0 < δ := by linarith
  set ε : ℝ := min δ (1 / 2)
  have hε : 0 < ε := lt_min hδ (by norm_num)
  rcases hR.2.2 ε hε with ⟨N₀, hN⟩
  set n : ℕ := max N₀ (Nat.ceil (1 / δ) + 1)
  have hnN : N₀ ≤ n := le_max_left _ _
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.succ_pos _) (le_max_right _ _)
  have hn_real : 1 / δ < (n : ℝ) := by
    have h1 : 1 / δ ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (1 / δ) : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast le_max_right N₀ (Nat.ceil (1 / δ) + 1)
    linarith
  rcases hN n hnN hn_pos with ⟨A, B, C, hA, hB, hr1, _, herr⟩
  have hsucc_ge : (1 / 2 : ℝ) ≤ C.avgJointSuccess := by
    have hε2 : ε ≤ 1 / 2 := min_le_right _ _
    unfold Code.avgJointError at herr
    linarith
  have hvol : C.avgJointSuccess ≤ (W.b : ℝ) ^ n / (A : ℝ) :=
    le_trans C.avgJointSuccess_le_avgSuccessY (C.avgSuccessY_le_volume hA hB)
  have hApos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA
  have hA_le : (A : ℝ) ≤ 2 * (W.b : ℝ) ^ n := by
    have h1 : (1 / 2 : ℝ) ≤ (W.b : ℝ) ^ n / (A : ℝ) := le_trans hsucc_ge hvol
    rw [le_div_iff₀ hApos] at h1
    linarith
  have hlog : Real.logb 2 (A : ℝ) ≤ 1 + (n : ℝ) * Real.logb 2 (W.b : ℝ) := by
    have h2 : (1 : ℝ) < 2 := by norm_num
    have hbn : (W.b : ℝ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (ne_of_gt W.b_pos))
    calc Real.logb 2 (A : ℝ)
        ≤ Real.logb 2 (2 * (W.b : ℝ) ^ n) := Real.logb_le_logb_of_le h2 hApos hA_le
      _ = Real.logb 2 2 + Real.logb 2 ((W.b : ℝ) ^ n) :=
          Real.logb_mul (by norm_num) hbn
      _ = 1 + (n : ℝ) * Real.logb 2 (W.b : ℝ) := by
          rw [Real.logb_self_eq_one h2, Real.logb_pow]
  have hn_cast_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hdiv : Real.logb 2 (A : ℝ) / (n : ℝ) ≤ 1 / (n : ℝ) + Real.logb 2 (W.b : ℝ) := by
    rw [div_le_iff₀ hn_cast_pos]
    have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_cast_pos
    calc Real.logb 2 (A : ℝ)
        ≤ 1 + (n : ℝ) * Real.logb 2 (W.b : ℝ) := hlog
      _ = (1 / (n : ℝ) + Real.logb 2 (W.b : ℝ)) * (n : ℝ) := by field_simp
  have hinv : 1 / (n : ℝ) < δ := by
    rw [div_lt_iff₀ hn_cast_pos]
    have := (div_lt_iff₀ hδ).mp hn_real
    linarith
  have hεδ : ε ≤ δ := min_le_left _ _
  linarith

lemma inCapacityRegion_le_logb_right {W : RationalDMBC} {R : ℝ × ℝ}
    (hR : InCapacityRegion W R) : R.2 ≤ Real.logb 2 (W.c : ℝ) := by
  by_contra hlt
  push Not at hlt
  set δ : ℝ := (R.2 - Real.logb 2 (W.c : ℝ)) / 3
  have hδ_def : δ = (R.2 - Real.logb 2 (W.c : ℝ)) / 3 := rfl
  have hδ : 0 < δ := by linarith
  set ε : ℝ := min δ (1 / 2)
  have hε : 0 < ε := lt_min hδ (by norm_num)
  rcases hR.2.2 ε hε with ⟨N₀, hN⟩
  set n : ℕ := max N₀ (Nat.ceil (1 / δ) + 1)
  have hnN : N₀ ≤ n := le_max_left _ _
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.succ_pos _) (le_max_right _ _)
  have hn_real : 1 / δ < (n : ℝ) := by
    have h1 : 1 / δ ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (1 / δ) : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast le_max_right N₀ (Nat.ceil (1 / δ) + 1)
    linarith
  rcases hN n hnN hn_pos with ⟨A, B, C, hA, hB, _, hr2, herr⟩
  have hsucc_ge : (1 / 2 : ℝ) ≤ C.avgJointSuccess := by
    have hε2 : ε ≤ 1 / 2 := min_le_right _ _
    unfold Code.avgJointError at herr
    linarith
  have hvol : C.avgJointSuccess ≤ (W.c : ℝ) ^ n / (B : ℝ) :=
    le_trans C.avgJointSuccess_le_avgSuccessZ (C.avgSuccessZ_le_volume hA hB)
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hB_le : (B : ℝ) ≤ 2 * (W.c : ℝ) ^ n := by
    have h1 : (1 / 2 : ℝ) ≤ (W.c : ℝ) ^ n / (B : ℝ) := le_trans hsucc_ge hvol
    rw [le_div_iff₀ hBpos] at h1
    linarith
  have hlog : Real.logb 2 (B : ℝ) ≤ 1 + (n : ℝ) * Real.logb 2 (W.c : ℝ) := by
    have h2 : (1 : ℝ) < 2 := by norm_num
    have hcn : (W.c : ℝ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (ne_of_gt W.c_pos))
    calc Real.logb 2 (B : ℝ)
        ≤ Real.logb 2 (2 * (W.c : ℝ) ^ n) := Real.logb_le_logb_of_le h2 hBpos hB_le
      _ = Real.logb 2 2 + Real.logb 2 ((W.c : ℝ) ^ n) :=
          Real.logb_mul (by norm_num) hcn
      _ = 1 + (n : ℝ) * Real.logb 2 (W.c : ℝ) := by
          rw [Real.logb_self_eq_one h2, Real.logb_pow]
  have hn_cast_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hdiv : Real.logb 2 (B : ℝ) / (n : ℝ) ≤ 1 / (n : ℝ) + Real.logb 2 (W.c : ℝ) := by
    rw [div_le_iff₀ hn_cast_pos]
    have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_cast_pos
    calc Real.logb 2 (B : ℝ)
        ≤ 1 + (n : ℝ) * Real.logb 2 (W.c : ℝ) := hlog
      _ = (1 / (n : ℝ) + Real.logb 2 (W.c : ℝ)) * (n : ℝ) := by field_simp
  have hinv : 1 / (n : ℝ) < δ := by
    rw [div_lt_iff₀ hn_cast_pos]
    have := (div_lt_iff₀ hδ).mp hn_real
    linarith
  have hεδ : ε ≤ δ := min_le_left _ _
  linarith

lemma sumCapacity_bddAbove (W : RationalDMBC) :
    BddAbove { s : ℝ | ∃ R : ℝ × ℝ, InCapacityRegion W R ∧ s = R.1 + R.2 } := by
  refine ⟨Real.logb 2 (W.b : ℝ) + Real.logb 2 (W.c : ℝ), ?_⟩
  rintro s ⟨R, hR, rfl⟩
  exact add_le_add (inCapacityRegion_le_logb_left hR) (inCapacityRegion_le_logb_right hR)

lemma sumCapacity_nonempty (W : RationalDMBC) :
    ({ s : ℝ | ∃ R : ℝ × ℝ, InCapacityRegion W R ∧ s = R.1 + R.2 }).Nonempty :=
  ⟨0, (0, 0), zero_mem_capacityRegion W, by norm_num⟩

lemma le_sumCapacity {W : RationalDMBC} {R : ℝ × ℝ} (hR : InCapacityRegion W R) :
    R.1 + R.2 ≤ SumCapacity W :=
  le_csSup (sumCapacity_bddAbove W) ⟨R, hR, rfl⟩

lemma sumCapacity_nonneg (W : RationalDMBC) : 0 ≤ SumCapacity W := by
  simpa using le_sumCapacity (zero_mem_capacityRegion W)

lemma sumCapacity_le (W : RationalDMBC) :
    SumCapacity W ≤ Real.logb 2 (W.b : ℝ) + Real.logb 2 (W.c : ℝ) := by
  refine csSup_le (sumCapacity_nonempty W) ?_
  rintro s ⟨R, hR, rfl⟩
  exact add_le_add (inCapacityRegion_le_logb_left hR) (inCapacityRegion_le_logb_right hR)

lemma isClosed_capacityRegion (W : RationalDMBC) : IsClosed (CapacityRegion W) := by
  rw [← closure_subset_iff_isClosed]
  intro R hlim
  rw [Metric.mem_closure_iff] at hlim
  have h1 : 0 ≤ R.1 := by
    by_contra hlt
    push Not at hlt
    rcases hlim (-R.1) (by linarith) with ⟨R', hR', hdist⟩
    have hd1 : |R.1 - R'.1| < -R.1 := lt_of_le_of_lt (le_max_left _ _) hdist
    have hR'1 : 0 ≤ R'.1 := hR'.1
    linarith [(abs_lt.mp hd1).1]
  have h2 : 0 ≤ R.2 := by
    by_contra hlt
    push Not at hlt
    rcases hlim (-R.2) (by linarith) with ⟨R', hR', hdist⟩
    have hd2 : |R.2 - R'.2| < -R.2 := lt_of_le_of_lt (le_max_right _ _) hdist
    have hR'2 : 0 ≤ R'.2 := hR'.2.1
    linarith [(abs_lt.mp hd2).1]
  refine ⟨h1, h2, fun ε hε => ?_⟩
  rcases hlim (ε / 2) (by linarith) with ⟨R', hR', hdist⟩
  have hd1 : |R.1 - R'.1| < ε / 2 := lt_of_le_of_lt (le_max_left _ _) hdist
  have hd2 : |R.2 - R'.2| < ε / 2 := lt_of_le_of_lt (le_max_right _ _) hdist
  rcases hR'.2.2 (ε / 2) (by linarith) with ⟨N₀, hN⟩
  refine ⟨N₀, fun n hn hpos => ?_⟩
  rcases hN n hn hpos with ⟨A, B, C, hA, hB, hr1, hr2, herr⟩
  refine ⟨A, B, C, hA, hB, ?_, ?_, by linarith⟩
  · linarith [(abs_lt.mp hd1).2]
  · linarith [(abs_lt.mp hd2).2]

/-- Superletter-block achievability helper: if codes of blocklength `L * m`
achieve rate pair `(R₁, R₂)` for all sufficiently large `m`, then padding to
arbitrary blocklengths `n` shows `InCapacityRegion W (R₁, R₂)`. -/
lemma inCapacityRegion_of_step {W : RationalDMBC} {R : ℝ × ℝ} {L : ℕ}
    (hL : 0 < L) (hR1 : 0 ≤ R.1) (hR2 : 0 ≤ R.2)
    (hstep : ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ m ≥ M₀, 0 < m →
      ∃ (A B : ℕ) (C : Code W (L * m) A B),
        0 < A ∧ 0 < B ∧
        R.1 - ε ≤ Real.logb 2 (A : ℝ) / ((L * m : ℕ) : ℝ) ∧
        R.2 - ε ≤ Real.logb 2 (B : ℝ) / ((L * m : ℕ) : ℝ) ∧
        C.avgJointError ≤ ε) :
    InCapacityRegion W R := by
  refine ⟨hR1, hR2, fun ε hε => ?_⟩
  rcases hstep (ε / 2) (by linarith) with ⟨M₀, hM⟩
  set K : ℕ := Nat.ceil ((L : ℝ) * (R.1 + R.2 + 1) / (ε / 2)) + 1
  set N₀ : ℕ := max (L * max M₀ 1) K
  refine ⟨N₀, fun n hn hn_pos => ?_⟩
  set m : ℕ := n / L
  have hm_ge_max : max M₀ 1 ≤ m := by
    have h1 : L * max M₀ 1 ≤ n := le_trans (le_max_left _ _) hn
    exact (Nat.le_div_iff_mul_le hL).mpr (by rwa [Nat.mul_comm])
  have hmM : M₀ ≤ m := le_trans (le_max_left _ _) hm_ge_max
  have hm_pos : 0 < m := lt_of_lt_of_le Nat.one_pos (le_trans (le_max_right _ _) hm_ge_max)
  have hLm_le : L * m ≤ n := Nat.mul_div_le n L
  have hn_lt : n < L * m + L := by
    have hmod : n % L < L := Nat.mod_lt n hL
    have hdiv : L * m + n % L = n := Nat.div_add_mod n L
    omega
  rcases hM m hmM hm_pos with ⟨A, B, C, hA, hB, hr1, hr2, herr⟩
  refine ⟨A, B, C.pad hLm_le, hA, hB, ?_, ?_, ?_⟩
  · have hLm_pos : (0 : ℝ) < ((L * m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hL hm_pos)
    have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hlogA_nn : 0 ≤ Real.logb 2 (A : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hA)
    have hfrac : (1 : ℝ) - (L : ℝ) / (n : ℝ) ≤ ((L * m : ℕ) : ℝ) / (n : ℝ) := by
      have hcast : (n : ℝ) - (L : ℝ) ≤ ((L * m : ℕ) : ℝ) := by
        have : n ≤ L * m + L := le_of_lt hn_lt
        have h' : (n : ℝ) ≤ ((L * m : ℕ) : ℝ) + (L : ℝ) := by exact_mod_cast this
        linarith
      rw [← div_self (ne_of_gt hn_rpos), ← sub_div]
      exact (div_le_div_iff_of_pos_right hn_rpos).mpr hcast
    have hKn : (L : ℝ) * (R.1 + R.2 + 1) / (ε / 2) ≤ (n : ℝ) := by
      have h1 : (L : ℝ) * (R.1 + R.2 + 1) / (ε / 2) ≤ (K : ℝ) := by
        have := Nat.le_ceil ((L : ℝ) * (R.1 + R.2 + 1) / (ε / 2))
        push_cast [K]; linarith
      exact le_trans h1 (by exact_mod_cast le_trans (le_max_right _ _) hn)
    have hLn_small : (L : ℝ) / (n : ℝ) * R.1 ≤ ε / 2 := by
      have h1 : (L : ℝ) * R.1 ≤ (n : ℝ) * (ε / 2) := by
        have h2 : (L : ℝ) * (R.1 + R.2 + 1) ≤ (n : ℝ) * (ε / 2) :=
          (div_le_iff₀ (by linarith : (0 : ℝ) < ε / 2)).mp hKn
        have h3 : (L : ℝ) * R.1 ≤ (L : ℝ) * (R.1 + R.2 + 1) := by
          gcongr; linarith
        exact le_trans h3 h2
      rw [div_mul_eq_mul_div, div_le_iff₀ hn_rpos]
      linarith
    have hstep1 : (R.1 - ε / 2) * (((L * m : ℕ) : ℝ) / (n : ℝ)) ≤
        Real.logb 2 (A : ℝ) / (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hr1 (div_nonneg (le_of_lt hLm_pos) (le_of_lt hn_rpos))
      have hEq : Real.logb 2 (A : ℝ) / ((L * m : ℕ) : ℝ) * (((L * m : ℕ) : ℝ) / (n : ℝ)) =
          Real.logb 2 (A : ℝ) / (n : ℝ) := by
        field_simp
      linarith
    by_cases hR1_big : R.1 - ε / 2 ≤ 0
    · have : 0 ≤ Real.logb 2 (A : ℝ) / (n : ℝ) := div_nonneg hlogA_nn (le_of_lt hn_rpos)
      linarith
    · push Not at hR1_big
      have hstep2 : (R.1 - ε / 2) * (1 - (L : ℝ) / (n : ℝ)) ≤
          (R.1 - ε / 2) * (((L * m : ℕ) : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hfrac (le_of_lt hR1_big)
      have hL_nn : 0 ≤ (L : ℝ) / (n : ℝ) := by positivity
      nlinarith
  · have hLm_pos : (0 : ℝ) < ((L * m : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hL hm_pos)
    have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hlogB_nn : 0 ≤ Real.logb 2 (B : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hB)
    have hfrac : (1 : ℝ) - (L : ℝ) / (n : ℝ) ≤ ((L * m : ℕ) : ℝ) / (n : ℝ) := by
      have hcast : (n : ℝ) - (L : ℝ) ≤ ((L * m : ℕ) : ℝ) := by
        have : n ≤ L * m + L := le_of_lt hn_lt
        have h' : (n : ℝ) ≤ ((L * m : ℕ) : ℝ) + (L : ℝ) := by exact_mod_cast this
        linarith
      rw [← div_self (ne_of_gt hn_rpos), ← sub_div]
      exact (div_le_div_iff_of_pos_right hn_rpos).mpr hcast
    have hKn : (L : ℝ) * (R.1 + R.2 + 1) / (ε / 2) ≤ (n : ℝ) := by
      have h1 : (L : ℝ) * (R.1 + R.2 + 1) / (ε / 2) ≤ (K : ℝ) := by
        have := Nat.le_ceil ((L : ℝ) * (R.1 + R.2 + 1) / (ε / 2))
        push_cast [K]; linarith
      exact le_trans h1 (by exact_mod_cast le_trans (le_max_right _ _) hn)
    have hLn_small : (L : ℝ) / (n : ℝ) * R.2 ≤ ε / 2 := by
      have h1 : (L : ℝ) * R.2 ≤ (n : ℝ) * (ε / 2) := by
        have h2 : (L : ℝ) * (R.1 + R.2 + 1) ≤ (n : ℝ) * (ε / 2) :=
          (div_le_iff₀ (by linarith : (0 : ℝ) < ε / 2)).mp hKn
        have h3 : (L : ℝ) * R.2 ≤ (L : ℝ) * (R.1 + R.2 + 1) := by
          gcongr; linarith
        exact le_trans h3 h2
      rw [div_mul_eq_mul_div, div_le_iff₀ hn_rpos]
      linarith
    have hstep1 : (R.2 - ε / 2) * (((L * m : ℕ) : ℝ) / (n : ℝ)) ≤
        Real.logb 2 (B : ℝ) / (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hr2 (div_nonneg (le_of_lt hLm_pos) (le_of_lt hn_rpos))
      have hEq : Real.logb 2 (B : ℝ) / ((L * m : ℕ) : ℝ) * (((L * m : ℕ) : ℝ) / (n : ℝ)) =
          Real.logb 2 (B : ℝ) / (n : ℝ) := by
        field_simp
      linarith
    by_cases hR2_big : R.2 - ε / 2 ≤ 0
    · have : 0 ≤ Real.logb 2 (B : ℝ) / (n : ℝ) := div_nonneg hlogB_nn (le_of_lt hn_rpos)
      linarith
    · push Not at hR2_big
      have hstep2 : (R.2 - ε / 2) * (1 - (L : ℝ) / (n : ℝ)) ≤
          (R.2 - ε / 2) * (((L * m : ℕ) : ℝ) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hfrac (le_of_lt hR2_big)
      have hL_nn : 0 ≤ (L : ℝ) / (n : ℝ) := by positivity
      nlinarith
  · rw [Code.avgJointError_pad]; linarith

/-- Equivalence between the joint-error and separate-marginal-error definitions
of the two-receiver broadcast capacity region `InCapacityRegion W R`. -/
theorem inCapacityRegion_iff_marginalError (W : RationalDMBC) (R : ℝ × ℝ) :
    InCapacityRegion W R ↔
      0 ≤ R.1 ∧ 0 ≤ R.2 ∧
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀, 0 < n →
        ∃ (A B : ℕ) (C : Code W n A B),
          0 < A ∧ 0 < B ∧
          R.1 - ε ≤ Real.logb 2 (A : ℝ) / (n : ℝ) ∧
          R.2 - ε ≤ Real.logb 2 (B : ℝ) / (n : ℝ) ∧
          C.avgErrorY ≤ ε ∧ C.avgErrorZ ≤ ε := by
  constructor
  · rintro ⟨h1, h2, h⟩
    refine ⟨h1, h2, fun ε hε => ?_⟩
    rcases h ε hε with ⟨N₀, hN⟩
    refine ⟨N₀, fun n hn hpos => ?_⟩
    rcases hN n hn hpos with ⟨A, B, C, hA, hB, hr1, hr2, herr⟩
    exact ⟨A, B, C, hA, hB, hr1, hr2,
      le_trans (Code.avgErrorY_le_avgJointError C) herr,
      le_trans (Code.avgErrorZ_le_avgJointError C) herr⟩
  · rintro ⟨h1, h2, h⟩
    refine ⟨h1, h2, fun ε hε => ?_⟩
    rcases h (ε / 2) (by linarith) with ⟨N₀, hN⟩
    refine ⟨N₀, fun n hn hpos => ?_⟩
    rcases hN n hn hpos with ⟨A, B, C, hA, hB, hr1, hr2, heY, heZ⟩
    refine ⟨A, B, C, hA, hB, by linarith, by linarith, ?_⟩
    have hle := Code.avgJointError_le_add C
    linarith

/-- Memoryless block transition probability under an arbitrary joint coupling
`W_YZ : Fin W.a → Fin W.b → Fin W.c → ℝ` on `W`. -/
def blockProbWith {W : RationalDMBC} (W_YZ : Fin W.a → Fin W.b → Fin W.c → ℝ)
    {n : ℕ} (x : Fin n → Fin W.a) (y : Fin n → Fin W.b) (z : Fin n → Fin W.c) : ℝ :=
  ∏ i : Fin n, W_YZ (x i) (y i) (z i)

/-- Joint average decoding error of `C` evaluated under an arbitrary joint channel
coupling `W_YZ` having the same single-letter marginals as `W`. -/
noncomputable def Code.avgJointErrorWith {W : RationalDMBC} {n A B : ℕ}
    (C : Code W n A B) (W_YZ : Fin W.a → Fin W.b → Fin W.c → ℝ) : ℝ :=
  1 - (∑ m₁ : Fin A, ∑ m₂ : Fin B,
    ∑ y : Fin n → Fin W.b, ∑ z : Fin n → Fin W.c,
      if C.decY y = m₁ ∧ C.decZ z = m₂ then blockProbWith W_YZ (C.enc m₁ m₂) y z else 0) /
    ((A : ℝ) * (B : ℝ))

lemma sum_blockProbWith_z {W : RationalDMBC}
    (W_YZ : Fin W.a → Fin W.b → Fin W.c → ℝ)
    (hmargY : ∀ x y, ∑ z : Fin W.c, W_YZ x y z = W.probY x y)
    {n : ℕ} (x : Fin n → Fin W.a) (y : Fin n → Fin W.b) :
    ∑ z : Fin n → Fin W.c, blockProbWith W_YZ x y z = W.blockProbY x y := by
  unfold blockProbWith RationalDMBC.blockProbY
  rw [(Fintype.prod_sum (fun i c => W_YZ (x i) (y i) c)).symm]
  exact Finset.prod_congr rfl fun i _ => hmargY (x i) (y i)

lemma sum_blockProbWith_y {W : RationalDMBC}
    (W_YZ : Fin W.a → Fin W.b → Fin W.c → ℝ)
    (hmargZ : ∀ x z, ∑ y : Fin W.b, W_YZ x y z = W.probZ x z)
    {n : ℕ} (x : Fin n → Fin W.a) (z : Fin n → Fin W.c) :
    ∑ y : Fin n → Fin W.b, blockProbWith W_YZ x y z = W.blockProbZ x z := by
  unfold blockProbWith RationalDMBC.blockProbZ
  rw [(Fintype.prod_sum (fun i b => W_YZ (x i) b (z i))).symm]
  exact Finset.prod_congr rfl fun i _ => hmargZ (x i) (z i)

/-- Under *any* valid joint coupling `W_YZ` with the same marginals `(W_Y, W_Z)`,
the joint average error of every code `C` satisfies the exact sandwich
`max(avgErrorY, avgErrorZ) ≤ avgJointErrorWith C W_YZ ≤ avgErrorY + avgErrorZ`. -/
lemma Code.avgJointErrorWith_bounds {W : RationalDMBC} {n A B : ℕ}
    (C : Code W n A B) (hA : 0 < A) (hB : 0 < B)
    (W_YZ : Fin W.a → Fin W.b → Fin W.c → ℝ)
    (hnn : ∀ x y z, 0 ≤ W_YZ x y z)
    (hmargY : ∀ x y, ∑ z : Fin W.c, W_YZ x y z = W.probY x y)
    (hmargZ : ∀ x z, ∑ y : Fin W.b, W_YZ x y z = W.probZ x z) :
    C.avgErrorY ≤ C.avgJointErrorWith W_YZ ∧
    C.avgErrorZ ≤ C.avgJointErrorWith W_YZ ∧
    C.avgJointErrorWith W_YZ ≤ C.avgErrorY + C.avgErrorZ := by
  have hAB : (0 : ℝ) < (A : ℝ) * (B : ℝ) := by positivity
  have hbp_nn : ∀ (x : Fin n → Fin W.a) (y : Fin n → Fin W.b) (z : Fin n → Fin W.c),
      0 ≤ blockProbWith W_YZ x y z :=
    fun x y z => Finset.prod_nonneg fun i _ => hnn _ _ _
  have hpair : ∀ m₁ m₂,
      let s := ∑ y : Fin n → Fin W.b, ∑ z : Fin n → Fin W.c,
        if C.decY y = m₁ ∧ C.decZ z = m₂ then blockProbWith W_YZ (C.enc m₁ m₂) y z else 0
      s ≤ C.successProbY m₁ m₂ ∧
      s ≤ C.successProbZ m₁ m₂ ∧
      C.successProbY m₁ m₂ + C.successProbZ m₁ m₂ - 1 ≤ s := by
    intro m₁ m₂
    dsimp only
    have hY : (∑ y, ∑ z, if C.decY y = m₁ ∧ C.decZ z = m₂
        then blockProbWith W_YZ (C.enc m₁ m₂) y z else 0) ≤ C.successProbY m₁ m₂ := by
      unfold Code.successProbY
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hy : C.decY y = m₁
      · simp only [hy, true_and, ↓reduceIte]
        calc ∑ z, (if C.decZ z = m₂ then blockProbWith W_YZ (C.enc m₁ m₂) y z else 0)
            ≤ ∑ z, blockProbWith W_YZ (C.enc m₁ m₂) y z :=
              Finset.sum_le_sum fun z _ => by split_ifs; exact le_rfl; exact hbp_nn _ _ _
          _ = W.blockProbY (C.enc m₁ m₂) y := sum_blockProbWith_z W_YZ hmargY _ _
      · simp [hy]
    have hZ : (∑ y, ∑ z, if C.decY y = m₁ ∧ C.decZ z = m₂
        then blockProbWith W_YZ (C.enc m₁ m₂) y z else 0) ≤ C.successProbZ m₁ m₂ := by
      unfold Code.successProbZ
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun z _ => ?_
      by_cases hz : C.decZ z = m₂
      · simp only [hz, and_true, ↓reduceIte]
        calc ∑ y, (if C.decY y = m₁ then blockProbWith W_YZ (C.enc m₁ m₂) y z else 0)
            ≤ ∑ y, blockProbWith W_YZ (C.enc m₁ m₂) y z :=
              Finset.sum_le_sum fun y _ => by split_ifs; exact le_rfl; exact hbp_nn _ _ _
          _ = W.blockProbZ (C.enc m₁ m₂) z := sum_blockProbWith_y W_YZ hmargZ _ _
      · simp [hz]
    have hlo : C.successProbY m₁ m₂ + C.successProbZ m₁ m₂ - 1 ≤
        ∑ y, ∑ z, if C.decY y = m₁ ∧ C.decZ z = m₂
          then blockProbWith W_YZ (C.enc m₁ m₂) y z else 0 := by
      have htot : ∑ y : Fin n → Fin W.b, ∑ z : Fin n → Fin W.c,
          blockProbWith W_YZ (C.enc m₁ m₂) y z = 1 := by
        simp_rw [sum_blockProbWith_z W_YZ hmargY]
        exact W.sum_blockProbY (C.enc m₁ m₂)
      have hsy : C.successProbY m₁ m₂ = ∑ y, ∑ z,
          if C.decY y = m₁ then blockProbWith W_YZ (C.enc m₁ m₂) y z else 0 := by
        unfold Code.successProbY
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : C.decY y = m₁
        · simp [hy, sum_blockProbWith_z W_YZ hmargY]
        · simp [hy]
      have hsz : C.successProbZ m₁ m₂ = ∑ y, ∑ z,
          if C.decZ z = m₂ then blockProbWith W_YZ (C.enc m₁ m₂) y z else 0 := by
        unfold Code.successProbZ
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hz : C.decZ z = m₂
        · simp [hz, sum_blockProbWith_y W_YZ hmargZ]
        · simp [hz]
      rw [hsy, hsz, ← htot]
      have hcomb : ∀ y z,
          (if C.decY y = m₁ then blockProbWith W_YZ (C.enc m₁ m₂) y z else 0) +
          (if C.decZ z = m₂ then blockProbWith W_YZ (C.enc m₁ m₂) y z else 0) -
          blockProbWith W_YZ (C.enc m₁ m₂) y z ≤
          (if C.decY y = m₁ ∧ C.decZ z = m₂ then blockProbWith W_YZ (C.enc m₁ m₂) y z else 0) := by
        intro y z
        by_cases hy : C.decY y = m₁ <;> by_cases hz : C.decZ z = m₂ <;>
          simp [hy, hz, hbp_nn]
      have hsum := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) =>
        Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) => hcomb y z
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
      exact hsum
    exact ⟨hY, hZ, hlo⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold Code.avgErrorY Code.avgSuccessY Code.avgJointErrorWith
    have hsum : (∑ m₁ : Fin A, ∑ m₂ : Fin B, ∑ y, ∑ z,
        if C.decY y = m₁ ∧ C.decZ z = m₂ then blockProbWith W_YZ (C.enc m₁ m₂) y z else 0) ≤
        ∑ m₁ : Fin A, ∑ m₂ : Fin B, C.successProbY m₁ m₂ :=
      Finset.sum_le_sum fun m₁ _ => Finset.sum_le_sum fun m₂ _ => (hpair m₁ m₂).1
    have := div_le_div_of_nonneg_right hsum (le_of_lt hAB)
    simp only [Nat.cast_mul, ← div_eq_inv_mul]
    linarith
  · unfold Code.avgErrorZ Code.avgSuccessZ Code.avgJointErrorWith
    have hsum : (∑ m₁ : Fin A, ∑ m₂ : Fin B, ∑ y, ∑ z,
        if C.decY y = m₁ ∧ C.decZ z = m₂ then blockProbWith W_YZ (C.enc m₁ m₂) y z else 0) ≤
        ∑ m₁ : Fin A, ∑ m₂ : Fin B, C.successProbZ m₁ m₂ :=
      Finset.sum_le_sum fun m₁ _ => Finset.sum_le_sum fun m₂ _ => (hpair m₁ m₂).2.1
    have := div_le_div_of_nonneg_right hsum (le_of_lt hAB)
    simp only [Nat.cast_mul, ← div_eq_inv_mul]
    linarith
  · unfold Code.avgErrorY Code.avgSuccessY Code.avgErrorZ Code.avgSuccessZ Code.avgJointErrorWith
    have hsum : (∑ m₁ : Fin A, ∑ m₂ : Fin B, C.successProbY m₁ m₂) +
        (∑ m₁ : Fin A, ∑ m₂ : Fin B, C.successProbZ m₁ m₂) - (A : ℝ) * (B : ℝ) ≤
        ∑ m₁ : Fin A, ∑ m₂ : Fin B, ∑ y, ∑ z,
          if C.decY y = m₁ ∧ C.decZ z = m₂ then blockProbWith W_YZ (C.enc m₁ m₂) y z else 0 := by
      have h1 := Finset.sum_le_sum fun m₁ (_ : m₁ ∈ Finset.univ) =>
        Finset.sum_le_sum fun m₂ (_ : m₂ ∈ Finset.univ) => (hpair m₁ m₂).2.2
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
      exact h1
    have hdiv := div_le_div_of_nonneg_right hsum (le_of_lt hAB)
    rw [sub_div, add_div, div_self (ne_of_gt hAB)] at hdiv
    simp only [Nat.cast_mul, ← div_eq_inv_mul]
    linarith

/-- **Textbook Same-Marginals Theorem** (Cover–Thomas / El Gamal–Kim):
for *any* joint transition law `W_YZ(y, z | x)` having the same marginals
`(W_Y, W_Z)` as `W`, the vanishing-joint-error capacity region under `W_YZ`
is identically equal to `InCapacityRegion W`. -/
theorem inCapacityRegion_iff_anyCoupling (W : RationalDMBC) (R : ℝ × ℝ)
    (W_YZ : Fin W.a → Fin W.b → Fin W.c → ℝ)
    (hnn : ∀ x y z, 0 ≤ W_YZ x y z)
    (hmargY : ∀ x y, ∑ z : Fin W.c, W_YZ x y z = W.probY x y)
    (hmargZ : ∀ x z, ∑ y : Fin W.b, W_YZ x y z = W.probZ x z) :
    InCapacityRegion W R ↔
      0 ≤ R.1 ∧ 0 ≤ R.2 ∧
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀, 0 < n →
        ∃ (A B : ℕ) (C : Code W n A B),
          0 < A ∧ 0 < B ∧
          R.1 - ε ≤ Real.logb 2 (A : ℝ) / (n : ℝ) ∧
          R.2 - ε ≤ Real.logb 2 (B : ℝ) / (n : ℝ) ∧
          C.avgJointErrorWith W_YZ ≤ ε := by
  rw [inCapacityRegion_iff_marginalError]
  constructor
  · rintro ⟨h1, h2, h⟩
    refine ⟨h1, h2, fun ε hε => ?_⟩
    rcases h (ε / 2) (by linarith) with ⟨N₀, hN⟩
    refine ⟨N₀, fun n hn hpos => ?_⟩
    rcases hN n hn hpos with ⟨A, B, C, hA, hB, hr1, hr2, heY, heZ⟩
    have hb := Code.avgJointErrorWith_bounds C hA hB W_YZ hnn hmargY hmargZ
    exact ⟨A, B, C, hA, hB, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h⟩
    refine ⟨h1, h2, fun ε hε => ?_⟩
    rcases h ε hε with ⟨N₀, hN⟩
    refine ⟨N₀, fun n hn hpos => ?_⟩
    rcases hN n hn hpos with ⟨A, B, C, hA, hB, hr1, hr2, herr⟩
    have hb := Code.avgJointErrorWith_bounds C hA hB W_YZ hnn hmargY hmargZ
    exact ⟨A, B, C, hA, hB, hr1, hr2, le_trans hb.1 herr, le_trans hb.2.1 herr⟩

/-- Relabeling invariance of `InCapacityRegion` under alphabet bijections. -/
lemma RationalDMBC.inCapacityRegion_of_equiv {W₁ W₂ : RationalDMBC}
    (eX : Fin W₁.a ≃ Fin W₂.a) (eY : Fin W₁.b ≃ Fin W₂.b) (eZ : Fin W₁.c ≃ Fin W₂.c)
    (hY : ∀ x y, W₁.W_Y x y = W₂.W_Y (eX x) (eY y))
    (hZ : ∀ x z, W₁.W_Z x z = W₂.W_Z (eX x) (eZ z))
    {R : ℝ × ℝ} (hR : InCapacityRegion W₁ R) :
    InCapacityRegion W₂ R := by
  rcases hR with ⟨h1, h2, h⟩
  refine ⟨h1, h2, fun ε hε => ?_⟩
  rcases h ε hε with ⟨N₀, hN⟩
  refine ⟨N₀, fun n hn hpos => ?_⟩
  rcases hN n hn hpos with ⟨A, B, C, hA, hB, hr1, hr2, herr⟩
  let C' : Code W₂ n A B :=
    { enc := fun m₁ m₂ i => eX (C.enc m₁ m₂ i)
      decY := fun y => C.decY (fun i => eY.symm (y i))
      decZ := fun z => C.decZ (fun i => eZ.symm (z i)) }
  have hEq : C'.avgJointError = C.avgJointError := by
    unfold Code.avgJointError Code.avgJointSuccess Code.jointSuccessProb
    congr 1; congr 1
    refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
    let eYn : (Fin n → Fin W₁.b) ≃ (Fin n → Fin W₂.b) := Equiv.piCongrRight fun _ => eY
    let eZn : (Fin n → Fin W₁.c) ≃ (Fin n → Fin W₂.c) := Equiv.piCongrRight fun _ => eZ
    rw [← Equiv.sum_comp eYn]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Equiv.sum_comp eZn]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hy' : (fun i => eY.symm (eYn y i)) = y := by funext i; simp [eYn]
    have hz' : (fun i => eZ.symm (eZn z i)) = z := by funext i; simp [eZn]
    simp only [C', hy', hz']
    split_ifs
    · unfold RationalDMBC.blockProbJoint RationalDMBC.probJoint
        RationalDMBC.probY RationalDMBC.probZ
      exact Finset.prod_congr rfl fun i _ => by simp [eYn, eZn, hY, hZ]
    · rfl
  exact ⟨A, B, C', hA, hB, hr1, hr2, hEq ▸ herr⟩

lemma RationalDMBC.inCapacityRegion_iff_of_equiv {W₁ W₂ : RationalDMBC}
    (eX : Fin W₁.a ≃ Fin W₂.a) (eY : Fin W₁.b ≃ Fin W₂.b) (eZ : Fin W₁.c ≃ Fin W₂.c)
    (hY : ∀ x y, W₁.W_Y x y = W₂.W_Y (eX x) (eY y))
    (hZ : ∀ x z, W₁.W_Z x z = W₂.W_Z (eX x) (eZ z))
    (R : ℝ × ℝ) :
    InCapacityRegion W₁ R ↔ InCapacityRegion W₂ R := by
  refine ⟨RationalDMBC.inCapacityRegion_of_equiv eX eY eZ hY hZ,
    RationalDMBC.inCapacityRegion_of_equiv eX.symm eY.symm eZ.symm ?_ ?_⟩
  · intro x y; simpa using (hY (eX.symm x) (eY.symm y)).symm
  · intro x z; simpa using (hZ (eX.symm x) (eZ.symm z)).symm

lemma RationalDMBC.sumCapacity_eq_of_equiv {W₁ W₂ : RationalDMBC}
    (eX : Fin W₁.a ≃ Fin W₂.a) (eY : Fin W₁.b ≃ Fin W₂.b) (eZ : Fin W₁.c ≃ Fin W₂.c)
    (hY : ∀ x y, W₁.W_Y x y = W₂.W_Y (eX x) (eY y))
    (hZ : ∀ x z, W₁.W_Z x z = W₂.W_Z (eX x) (eZ z)) :
    SumCapacity W₁ = SumCapacity W₂ := by
  unfold SumCapacity
  congr 1; ext s
  simp only [Set.mem_ofPred_eq]
  exact exists_congr fun R => and_congr_left fun _ =>
    RationalDMBC.inCapacityRegion_iff_of_equiv eX eY eZ hY hZ R

/-! ## Section 4: Single-Letter Marton Inner Bound (`MartonOneUse`) -/

/-- Base-2 Shannon entropy `H(p) = ∑ x, -p(x) log₂ p(x)` of a finite distribution.
Because `Real.logb 2 0 = 0`, zero-probability atoms contribute `0`. -/
noncomputable def shannonEntropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ x : α, -(p x * Real.logb 2 (p x))

/-- Base-2 mutual information `I(X; Y) = H(X) + H(Y) - H(X, Y)` for a joint
distribution `p` on `α × β`. -/
noncomputable def mutualInfo {α β : Type*} [Fintype α] [Fintype β] (p : α × β → ℝ) : ℝ :=
  shannonEntropy (fun a => ∑ b : β, p (a, b)) +
  shannonEntropy (fun b => ∑ a : α, p (a, b)) -
  shannonEntropy p

/-- Division-free base-2 conditional mutual information
`I(A; B | C) = H(A, C) + H(B, C) - H(A, B, C) - H(C)` for a joint distribution
`p` on `α × β × γ`. -/
noncomputable def condMutualInfo {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (p : α × β × γ → ℝ) : ℝ :=
  shannonEntropy (fun ac : α × γ => ∑ b : β, p (ac.1, b, ac.2)) +
  shannonEntropy (fun bc : β × γ => ∑ a : α, p (a, bc.1, bc.2)) -
  shannonEntropy p -
  shannonEntropy (fun c : γ => ∑ a : α, ∑ b : β, p (a, b, c))

/-- A finite single-letter Marton auxiliary trial distribution `p(q, u, v, x)`
for a rational DMBC `W`. -/
structure MartonTrial (W : RationalDMBC) where
  q : ℕ
  u : ℕ
  v : ℕ
  q_pos : 0 < q
  u_pos : 0 < u
  v_pos : 0 < v
  pmf : Fin q × Fin u × Fin v × Fin W.a → ℝ
  pmf_nonneg : ∀ t, 0 ≤ pmf t
  pmf_sum_one : ∑ t, pmf t = 1

namespace MartonTrial

variable {W : RationalDMBC}

/-- Induced marginal joint distribution `p(q, y)`. -/
def jointQY (T : MartonTrial W) (qy : Fin T.q × Fin W.b) : ℝ :=
  ∑ u : Fin T.u, ∑ v : Fin T.v, ∑ x : Fin W.a, T.pmf (qy.1, u, v, x) * W.probY x qy.2

/-- Induced marginal joint distribution `p(q, z)`. -/
def jointQZ (T : MartonTrial W) (qz : Fin T.q × Fin W.c) : ℝ :=
  ∑ u : Fin T.u, ∑ v : Fin T.v, ∑ x : Fin W.a, T.pmf (qz.1, u, v, x) * W.probZ x qz.2

/-- Induced marginal joint distribution `p(u, y, q)`. -/
def jointUYQ (T : MartonTrial W) (uyq : Fin T.u × Fin W.b × Fin T.q) : ℝ :=
  ∑ v : Fin T.v, ∑ x : Fin W.a, T.pmf (uyq.2.2, uyq.1, v, x) * W.probY x uyq.2.1

/-- Induced marginal joint distribution `p(v, z, q)`. -/
def jointVZQ (T : MartonTrial W) (vzq : Fin T.v × Fin W.c × Fin T.q) : ℝ :=
  ∑ u : Fin T.u, ∑ x : Fin W.a, T.pmf (vzq.2.2, u, vzq.1, x) * W.probZ x vzq.2.1

/-- Induced marginal joint distribution `p(u, v, q)`. -/
def jointUVQ (T : MartonTrial W) (uvq : Fin T.u × Fin T.v × Fin T.q) : ℝ :=
  ∑ x : Fin W.a, T.pmf (uvq.2.2, uvq.1, uvq.2.1, x)

/-- Single-letter Marton sum-rate functional:
`min(I(Q; Y), I(Q; Z)) + I(U; Y | Q) + I(V; Z | Q) - I(U; V | Q)`. -/
noncomputable def score (T : MartonTrial W) : ℝ :=
  min (mutualInfo T.jointQY) (mutualInfo T.jointQZ) +
  condMutualInfo T.jointUYQ +
  condMutualInfo T.jointVZQ -
  condMutualInfo T.jointUVQ

end MartonTrial

/-- The single-letter Marton inner bound `M₁(W)` on the sum capacity of `W`,
defined as the supremum of the Marton sum-rate functional over all finite
auxiliary single-letter trials `(Q, U, V, X)`. -/
noncomputable def MartonOneUse (W : RationalDMBC) : ℝ :=
  sSup { r : ℝ | ∃ T : MartonTrial W, T.score = r }

/-- Short alias for `MartonOneUse`. -/
noncomputable abbrev Marton1 := MartonOneUse

/-- Nonnegativity of Shannon entropy for a valid probability distribution on a finite type. -/
lemma shannonEntropy_nonneg {α : Type*} [Fintype α] {p : α → ℝ}
    (hnn : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1) : 0 ≤ shannonEntropy p := by
  unfold shannonEntropy
  refine Finset.sum_nonneg fun x _ => ?_
  have hle1 : p x ≤ 1 := by
    calc p x ≤ ∑ y : α, p y :=
          Finset.single_le_sum (fun y _ => hnn y) (Finset.mem_univ x)
      _ = 1 := hsum
  by_cases h0 : p x = 0
  · simp [h0]
  · have hpos : 0 < p x := lt_of_le_of_ne (hnn x) (Ne.symm h0)
    have hlog : Real.logb 2 (p x) ≤ 0 := Real.logb_nonpos (by norm_num) (le_of_lt hpos) hle1
    nlinarith

/-- Shannon entropy is invariant under reindexing by a bijection. -/
lemma shannonEntropy_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (p : β → ℝ) :
    shannonEntropy (fun a => p (e a)) = shannonEntropy p := by
  unfold shannonEntropy
  exact Equiv.sum_comp e (fun b => -(p b * Real.logb 2 (p b)))

/-- Upper bound `H(p) ≤ log₂ |α|` for any probability distribution `p` on a nonempty
finite type `α`. -/
lemma shannonEntropy_le_logb_card {α : Type*} [Fintype α] [Nonempty α] {p : α → ℝ}
    (hnn : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1) :
    shannonEntropy p ≤ Real.logb 2 (Fintype.card α : ℝ) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hterm : ∀ x : α, -(p x * Real.log (p x)) - p x * Real.log (Fintype.card α : ℝ) ≤
      (1 : ℝ) / (Fintype.card α : ℝ) - p x := by
    intro x
    by_cases h0 : p x = 0
    · simp only [h0, zero_mul, neg_zero, sub_zero]
      positivity
    · have hpos : 0 < p x := lt_of_le_of_ne (hnn x) (Ne.symm h0)
      have harg_pos : 0 < (1 : ℝ) / ((Fintype.card α : ℝ) * p x) := by positivity
      have hlog := Real.log_le_sub_one_of_pos harg_pos
      have hlog_eq : Real.log ((1 : ℝ) / ((Fintype.card α : ℝ) * p x)) =
          -(Real.log (p x) + Real.log (Fintype.card α : ℝ)) := by
        rw [one_div, Real.log_inv, Real.log_mul (ne_of_gt hcard_pos) (ne_of_gt hpos)]
        ring
      rw [hlog_eq] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hpos)
      have hrhs : p x * ((1 : ℝ) / ((Fintype.card α : ℝ) * p x) - 1) =
          (1 : ℝ) / (Fintype.card α : ℝ) - p x := by
        field_simp
      linarith
  have hsum_ineq := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hterm x
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, hsum, one_mul] at hsum_ineq
  have hcancel : (Fintype.card α : ℝ) * ((1 : ℝ) / (Fintype.card α : ℝ)) = 1 := by
    field_simp
  rw [hcancel, sub_self] at hsum_ineq
  have hnat : ∑ x : α, -(p x * Real.log (p x)) ≤ Real.log (Fintype.card α : ℝ) := by linarith
  unfold shannonEntropy Real.logb
  have hdiv : (∑ x : α, -(p x * Real.log (p x))) / Real.log 2 ≤
      Real.log (Fintype.card α : ℝ) / Real.log 2 :=
    div_le_div_of_nonneg_right hnat (le_of_lt hlog2)
  have heq : (∑ x : α, -(p x * (Real.log (p x) / Real.log 2))) =
      (∑ x : α, -(p x * Real.log (p x))) / Real.log 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  linarith

/-- Monotonicity of Shannon entropy: `H(X) ≤ H(X, Y)` for any joint distribution `p`. -/
lemma shannonEntropy_fst_le {α β : Type*} [Fintype α] [Fintype β] {p : α × β → ℝ}
    (hnn : ∀ x, 0 ≤ p x) :
    shannonEntropy (fun a => ∑ b : β, p (a, b)) ≤ shannonEntropy p := by
  unfold shannonEntropy
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun a _ => ?_
  set pa : ℝ := ∑ b : β, p (a, b)
  have hpa_nn : 0 ≤ pa := Finset.sum_nonneg fun b _ => hnn (a, b)
  have hterm : ∀ b : β, -(p (a, b) * Real.logb 2 pa) ≤ -(p (a, b) * Real.logb 2 (p (a, b))) := by
    intro b
    by_cases h0 : p (a, b) = 0
    · simp [h0]
    · have hpos : 0 < p (a, b) := lt_of_le_of_ne (hnn (a, b)) (Ne.symm h0)
      have hle : p (a, b) ≤ pa :=
        Finset.single_le_sum (fun b' _ => hnn (a, b')) (Finset.mem_univ b)
      have hlog : Real.logb 2 (p (a, b)) ≤ Real.logb 2 pa :=
        Real.logb_le_logb_of_le (by norm_num) hpos hle
      nlinarith
  have hsum := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hterm b
  have hlhs : ∑ b : β, -(p (a, b) * Real.logb 2 pa) = -(pa * Real.logb 2 pa) := by
    simp only [Finset.sum_neg_distrib, ← Finset.sum_mul, pa]
  linarith

/-- Nonnegativity of base-2 mutual information `I(X; Y) ≥ 0` (Gibbs' inequality). -/
lemma mutualInfo_nonneg {α β : Type*} [Fintype α] [Fintype β] {p : α × β → ℝ}
    (hnn : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1) : 0 ≤ mutualInfo p := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let pX : α → ℝ := fun a => ∑ b : β, p (a, b)
  let pY : β → ℝ := fun b => ∑ a : α, p (a, b)
  have hpX_nn : ∀ a, 0 ≤ pX a := fun a => Finset.sum_nonneg fun b _ => hnn (a, b)
  have hpY_nn : ∀ b, 0 ≤ pY b := fun b => Finset.sum_nonneg fun a _ => hnn (a, b)
  have hpX_sum : ∑ a : α, pX a = 1 := by simpa [pX, Fintype.sum_prod_type] using hsum
  have hpY_sum : ∑ b : β, pY b = 1 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm] at hsum
    exact hsum
  have hterm : ∀ x : α × β,
      p x * Real.log (pX x.1) + p x * Real.log (pY x.2) - p x * Real.log (p x) ≤
        pX x.1 * pY x.2 - p x := by
    intro ⟨a, b⟩
    by_cases h0 : p (a, b) = 0
    · simp only [h0, zero_mul, add_zero, sub_zero]
      exact mul_nonneg (hpX_nn a) (hpY_nn b)
    · have hp_pos : 0 < p (a, b) := lt_of_le_of_ne (hnn (a, b)) (Ne.symm h0)
      have ha_pos : 0 < pX a := lt_of_lt_of_le hp_pos
        (Finset.single_le_sum (fun b' _ => hnn (a, b')) (Finset.mem_univ b))
      have hb_pos : 0 < pY b := lt_of_lt_of_le hp_pos
        (Finset.single_le_sum (fun a' _ => hnn (a', b)) (Finset.mem_univ a))
      have harg_pos : 0 < pX a * pY b / p (a, b) := by positivity
      have hlog := Real.log_le_sub_one_of_pos harg_pos
      rw [Real.log_div (ne_of_gt (mul_pos ha_pos hb_pos)) (ne_of_gt hp_pos),
        Real.log_mul (ne_of_gt ha_pos) (ne_of_gt hb_pos)] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hp_pos)
      have hrhs : p (a, b) * (pX a * pY b / p (a, b) - 1) = pX a * pY b - p (a, b) := by
        field_simp
      linarith
  have hsum_ineq := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hterm x
  have hrhs_zero : ∑ x : α × β, (pX x.1 * pY x.2 - p x) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, hpY_sum, mul_one, hpX_sum, sub_self]
  rw [hrhs_zero] at hsum_ineq
  have hmul_div : ∀ r s : ℝ, -(r * (s / Real.log 2)) * Real.log 2 = -(r * s) := fun r s => by
    field_simp [ne_of_gt hlog2]
  have hlhs_eq : ∑ x : α × β,
      (p x * Real.log (pX x.1) + p x * Real.log (pY x.2) - p x * Real.log (p x)) =
      -(mutualInfo p * Real.log 2) := by
    unfold mutualInfo shannonEntropy Real.logb
    have h1 : (∑ a : α, -(pX a * (Real.log (pX a) / Real.log 2))) * Real.log 2 =
        -(∑ x : α × β, p x * Real.log (pX x.1)) := by
      rw [Finset.sum_mul, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only
      rw [← Finset.sum_mul]
      exact hmul_div (pX a) (Real.log (pX a))
    have h2 : (∑ b : β, -(pY b * (Real.log (pY b) / Real.log 2))) * Real.log 2 =
        -(∑ x : α × β, p x * Real.log (pY x.2)) := by
      rw [Finset.sum_mul, Fintype.sum_prod_type, Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only
      rw [← Finset.sum_mul]
      exact hmul_div (pY b) (Real.log (pY b))
    have h3 : (∑ x : α × β, -(p x * (Real.log (p x) / Real.log 2))) * Real.log 2 =
        -(∑ x : α × β, p x * Real.log (p x)) := by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ => hmul_div (p x) (Real.log (p x))
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    change _ = -((_ + _ - _) * Real.log 2)
    rw [sub_mul, add_mul, h1, h2, h3]
    ring
  rw [hlhs_eq] at hsum_ineq
  nlinarith

/-- Nonnegativity of base-2 conditional mutual information `I(A; B | C) ≥ 0`. -/
lemma condMutualInfo_nonneg {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {p : α × β × γ → ℝ} (hnn : ∀ x, 0 ≤ p x) : 0 ≤ condMutualInfo p := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let pAC : α × γ → ℝ := fun ac => ∑ b : β, p (ac.1, b, ac.2)
  let pBC : β × γ → ℝ := fun bc => ∑ a : α, p (a, bc.1, bc.2)
  let pC : γ → ℝ := fun c => ∑ a : α, ∑ b : β, p (a, b, c)
  have hpAC_nn : ∀ ac, 0 ≤ pAC ac := fun ac => Finset.sum_nonneg fun b _ => hnn _
  have hpBC_nn : ∀ bc, 0 ≤ pBC bc := fun bc => Finset.sum_nonneg fun a _ => hnn _
  have hpC_nn : ∀ c, 0 ≤ pC c := fun c => Finset.sum_nonneg fun a _ =>
    Finset.sum_nonneg fun b _ => hnn _
  have hterm : ∀ x : α × β × γ,
      p x * Real.log (pAC (x.1, x.2.2)) + p x * Real.log (pBC (x.2.1, x.2.2)) -
      p x * Real.log (p x) - p x * Real.log (pC x.2.2) ≤
        (if pC x.2.2 = 0 then 0 else pAC (x.1, x.2.2) * pBC (x.2.1, x.2.2) / pC x.2.2) - p x := by
    intro ⟨a, b, c⟩
    by_cases h0 : p (a, b, c) = 0
    · simp only [h0, zero_mul, add_zero, sub_zero]
      split_ifs
      · exact le_rfl
      · exact div_nonneg (mul_nonneg (hpAC_nn _) (hpBC_nn _)) (hpC_nn _)
    · have hp_pos : 0 < p (a, b, c) := lt_of_le_of_ne (hnn _) (Ne.symm h0)
      have hAC_pos : 0 < pAC (a, c) := lt_of_lt_of_le hp_pos
        (Finset.single_le_sum (fun b' _ => hnn (a, b', c)) (Finset.mem_univ b))
      have hBC_pos : 0 < pBC (b, c) := lt_of_lt_of_le hp_pos
        (Finset.single_le_sum (fun a' _ => hnn (a', b, c)) (Finset.mem_univ a))
      have hC_pos : 0 < pC c := lt_of_lt_of_le hAC_pos
        (Finset.single_le_sum (fun a' _ => Finset.sum_nonneg fun b' _ => hnn (a', b', c))
          (Finset.mem_univ a))
      have hC0 : pC c ≠ 0 := ne_of_gt hC_pos
      simp only [hC0, ↓reduceIte]
      have harg_pos : 0 < (pAC (a, c) * pBC (b, c)) / (p (a, b, c) * pC c) := by positivity
      have hlog := Real.log_le_sub_one_of_pos harg_pos
      rw [Real.log_div (ne_of_gt (mul_pos hAC_pos hBC_pos)) (ne_of_gt (mul_pos hp_pos hC_pos)),
        Real.log_mul (ne_of_gt hAC_pos) (ne_of_gt hBC_pos),
        Real.log_mul (ne_of_gt hp_pos) (ne_of_gt hC_pos)] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hp_pos)
      have hrhs : p (a, b, c) * (pAC (a, c) * pBC (b, c) / (p (a, b, c) * pC c) - 1) =
          pAC (a, c) * pBC (b, c) / pC c - p (a, b, c) := by
        field_simp
      linarith
  have hsum_ineq := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hterm x
  have hrhs_zero : ∑ x : α × β × γ,
      ((if pC x.2.2 = 0 then 0 else pAC (x.1, x.2.2) * pBC (x.2.1, x.2.2) / pC x.2.2) - p x) = 0 := by
    rw [Finset.sum_sub_distrib]
    have h1 : ∑ x : α × β × γ,
        (if pC x.2.2 = 0 then 0 else pAC (x.1, x.2.2) * pBC (x.2.1, x.2.2) / pC x.2.2) =
        ∑ c : γ, pC c := by
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      calc ∑ b : β, ∑ a : α, ∑ c : γ,
              (if pC c = 0 then 0 else pAC (a, c) * pBC (b, c) / pC c)
          = ∑ b : β, ∑ c : γ, ∑ a : α,
              (if pC c = 0 then 0 else pAC (a, c) * pBC (b, c) / pC c) :=
            Finset.sum_congr rfl fun b _ => Finset.sum_comm
        _ = ∑ c : γ, ∑ b : β, ∑ a : α,
              (if pC c = 0 then 0 else pAC (a, c) * pBC (b, c) / pC c) := Finset.sum_comm
        _ = ∑ c : γ, pC c := by
            refine Finset.sum_congr rfl fun c _ => ?_
            by_cases hc : pC c = 0
            · simp [hc]
            · simp only [hc, ↓reduceIte]
              have hsA : ∑ a : α, pAC (a, c) = pC c := rfl
              have hsB : ∑ b : β, pBC (b, c) = pC c := by
                simp only [pBC, pC]; rw [Finset.sum_comm]
              calc ∑ b : β, ∑ a : α, pAC (a, c) * pBC (b, c) / pC c
                  = ∑ b : β, (∑ a : α, pAC (a, c)) * (pBC (b, c) / pC c) := by
                    refine Finset.sum_congr rfl fun b _ => ?_
                    rw [Finset.sum_mul]
                    refine Finset.sum_congr rfl fun a _ => by ring
                _ = pC c * ((∑ b : β, pBC (b, c)) / pC c) := by
                    rw [hsA, ← Finset.mul_sum, Finset.sum_div]
                _ = pC c := by rw [hsB]; field_simp
    have h2 : ∑ x : α × β × γ, p x = ∑ c : γ, pC c := by
      simp only [Fintype.sum_prod_type, pC]
      calc ∑ a : α, ∑ b : β, ∑ c : γ, p (a, b, c)
          = ∑ a : α, ∑ c : γ, ∑ b : β, p (a, b, c) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ c : γ, ∑ a : α, ∑ b : β, p (a, b, c) := Finset.sum_comm
    rw [h1, h2, sub_self]
  rw [hrhs_zero] at hsum_ineq
  have hmul_div : ∀ r s : ℝ, -(r * (s / Real.log 2)) * Real.log 2 = -(r * s) := fun r s => by
    field_simp [ne_of_gt hlog2]
  have hlhs_eq : ∑ x : α × β × γ,
      (p x * Real.log (pAC (x.1, x.2.2)) + p x * Real.log (pBC (x.2.1, x.2.2)) -
       p x * Real.log (p x) - p x * Real.log (pC x.2.2)) =
      -(condMutualInfo p * Real.log 2) := by
    unfold condMutualInfo shannonEntropy Real.logb
    have h1 : (∑ ac : α × γ, -(pAC ac * (Real.log (pAC ac) / Real.log 2))) * Real.log 2 =
        -(∑ x : α × β × γ, p x * Real.log (pAC (x.1, x.2.2))) := by
      rw [Finset.sum_mul, Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      dsimp only
      rw [← Finset.sum_mul]
      exact hmul_div (pAC (a, c)) (Real.log (pAC (a, c)))
    have h2 : (∑ bc : β × γ, -(pBC bc * (Real.log (pBC bc) / Real.log 2))) * Real.log 2 =
        -(∑ x : α × β × γ, p x * Real.log (pBC (x.2.1, x.2.2))) := by
      have hreord2 : ∑ x : α × β × γ, p x * Real.log (pBC (x.2.1, x.2.2)) =
          ∑ bc : β × γ, pBC bc * Real.log (pBC bc) := by
        simp only [Fintype.sum_prod_type, pBC]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [Finset.sum_mul]
      rw [Finset.sum_mul, hreord2, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun bc _ => hmul_div (pBC bc) (Real.log (pBC bc))
    have h3 : (∑ x : α × β × γ, -(p x * (Real.log (p x) / Real.log 2))) * Real.log 2 =
        -(∑ x : α × β × γ, p x * Real.log (p x)) := by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ => hmul_div (p x) (Real.log (p x))
    have h4 : (∑ c : γ, -(pC c * (Real.log (pC c) / Real.log 2))) * Real.log 2 =
        -(∑ x : α × β × γ, p x * Real.log (pC x.2.2)) := by
      rw [Finset.sum_mul]
      have hreord : ∑ x : α × β × γ, p x * Real.log (pC x.2.2) =
          ∑ c : γ, pC c * Real.log (pC c) := by
        simp only [Fintype.sum_prod_type, pC]
        calc ∑ a : α, ∑ b : β, ∑ c : γ, p (a, b, c) * Real.log (pC c)
            = ∑ a : α, ∑ c : γ, ∑ b : β, p (a, b, c) * Real.log (pC c) :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = ∑ c : γ, ∑ a : α, ∑ b : β, p (a, b, c) * Real.log (pC c) := Finset.sum_comm
          _ = ∑ c : γ, (∑ a : α, ∑ b : β, p (a, b, c)) * Real.log (pC c) := by
              refine Finset.sum_congr rfl fun c _ => ?_
              simp only [Finset.sum_mul]
      rw [hreord, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun c _ => hmul_div (pC c) (Real.log (pC c))
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    change _ = -((_ + _ - _ - _) * Real.log 2)
    rw [sub_mul, sub_mul, add_mul, h1, h2, h3, h4]
    ring
  rw [hlhs_eq] at hsum_ineq
  nlinarith

/-- Trivial deterministic single-letter Marton trial achieving score `0`. -/
def MartonTrial.trivial (W : RationalDMBC) : MartonTrial W where
  q := 1
  u := 1
  v := 1
  q_pos := Nat.one_pos
  u_pos := Nat.one_pos
  v_pos := Nat.one_pos
  pmf t := if t.2.2.2 = ⟨0, W.a_pos⟩ then 1 else 0
  pmf_nonneg t := by split_ifs <;> norm_num
  pmf_sum_one := by
    simp only [Fintype.sum_prod_type]
    simp

lemma MartonTrial.trivial_score (W : RationalDMBC) : (MartonTrial.trivial W).score = 0 := by
  have h1 : ∀ (β : Type) [Fintype β] (f : Fin 1 × β → ℝ),
      shannonEntropy f = shannonEntropy (fun b => f (0, b)) := fun β _ f =>
    (shannonEntropy_equiv (Equiv.uniqueProd β (Fin 1)).symm f).symm
  have h2 : ∀ (β : Type) [Fintype β] (f : β × Fin 1 → ℝ),
      shannonEntropy f = shannonEntropy (fun b => f (b, 0)) := fun β _ f =>
    (shannonEntropy_equiv (Equiv.prodUnique β (Fin 1)).symm f).symm
  have h3 : ∀ (β : Type) [Fintype β] (f : Fin 1 × β × Fin 1 → ℝ),
      shannonEntropy f = shannonEntropy (fun b => f (0, b, 0)) := fun β _ f => by
    rw [h1 (β × Fin 1) f]
    exact h2 β (fun p => f (0, p))
  have h0 : shannonEntropy (fun _ : Fin 1 => (1 : ℝ)) = 0 := by
    simp [shannonEntropy]
  have hmi : ∀ (β : Type) [Fintype β] (f : Fin 1 × β → ℝ),
      (∑ b, f (0, b) = 1) → mutualInfo f = 0 := fun β _ f hsum => by
    unfold mutualInfo
    have hfst : (fun a : Fin 1 => ∑ b : β, f (a, b)) = fun _ => (1 : ℝ) := by
      funext a; rw [Fin.eq_zero a]; exact hsum
    rw [hfst, h0, h1 β f]
    have hsnd : (fun b : β => ∑ a : Fin 1, f (a, b)) = fun b => f (0, b) := by
      funext b; simp
    rw [hsnd]; ring
  have hcmi : ∀ (β : Type) [Fintype β] (f : Fin 1 × β × Fin 1 → ℝ),
      (∑ b, f (0, b, 0) = 1) → condMutualInfo f = 0 := fun β _ f hsum => by
    unfold condMutualInfo
    have hac : (fun ac : Fin 1 × Fin 1 => ∑ b : β, f (ac.1, b, ac.2)) = fun _ => (1 : ℝ) := by
      funext ac; rw [Fin.eq_zero ac.1, Fin.eq_zero ac.2]; exact hsum
    have hc : (fun c : Fin 1 => ∑ a : Fin 1, ∑ b : β, f (a, b, c)) = fun _ => (1 : ℝ) := by
      funext c; rw [Fin.eq_zero c]; simpa using hsum
    have hbc : (fun bc : β × Fin 1 => ∑ a : Fin 1, f (a, bc.1, bc.2)) =
        fun bc => f (0, bc.1, bc.2) := by
      funext bc; simp
    have hac0 : shannonEntropy (fun _ : Fin 1 × Fin 1 => (1 : ℝ)) = 0 := by
      simp [shannonEntropy]
    rw [hac, hc, hbc, hac0, h0, h2 β, h3 β]; ring
  have hQY : mutualInfo (MartonTrial.trivial W).jointQY = 0 := by
    refine hmi (Fin W.b) (MartonTrial.trivial W).jointQY ?_
    refine (Finset.sum_congr rfl fun y _ => ?_).trans (W.sum_probY ⟨0, W.a_pos⟩)
    change ∑ _u : Fin 1, ∑ _v : Fin 1, ∑ x : Fin W.a,
      (if x = ⟨0, W.a_pos⟩ then (1 : ℝ) else 0) * W.probY x y = W.probY ⟨0, W.a_pos⟩ y
    simp
  have hQZ : mutualInfo (MartonTrial.trivial W).jointQZ = 0 := by
    refine hmi (Fin W.c) (MartonTrial.trivial W).jointQZ ?_
    refine (Finset.sum_congr rfl fun z _ => ?_).trans (W.sum_probZ ⟨0, W.a_pos⟩)
    change ∑ _u : Fin 1, ∑ _v : Fin 1, ∑ x : Fin W.a,
      (if x = ⟨0, W.a_pos⟩ then (1 : ℝ) else 0) * W.probZ x z = W.probZ ⟨0, W.a_pos⟩ z
    simp
  have hUYQ : condMutualInfo (MartonTrial.trivial W).jointUYQ = 0 := by
    refine hcmi (Fin W.b) (MartonTrial.trivial W).jointUYQ ?_
    refine (Finset.sum_congr rfl fun y _ => ?_).trans (W.sum_probY ⟨0, W.a_pos⟩)
    change ∑ _v : Fin 1, ∑ x : Fin W.a,
      (if x = ⟨0, W.a_pos⟩ then (1 : ℝ) else 0) * W.probY x y = W.probY ⟨0, W.a_pos⟩ y
    simp
  have hVZQ : condMutualInfo (MartonTrial.trivial W).jointVZQ = 0 := by
    refine hcmi (Fin W.c) (MartonTrial.trivial W).jointVZQ ?_
    refine (Finset.sum_congr rfl fun z _ => ?_).trans (W.sum_probZ ⟨0, W.a_pos⟩)
    change ∑ _u : Fin 1, ∑ x : Fin W.a,
      (if x = ⟨0, W.a_pos⟩ then (1 : ℝ) else 0) * W.probZ x z = W.probZ ⟨0, W.a_pos⟩ z
    simp
  have hUVQ : condMutualInfo (MartonTrial.trivial W).jointUVQ = 0 := by
    refine hcmi (Fin 1) (MartonTrial.trivial W).jointUVQ ?_
    change ∑ _v : Fin 1, ∑ x : Fin W.a, (if x = ⟨0, W.a_pos⟩ then (1 : ℝ) else 0) = 1
    simp
  unfold MartonTrial.score
  rw [hQY, hQZ, hUYQ, hVZQ, hUVQ]
  simp

/-- Uniform upper bound `T.score ≤ 2 * log₂ b + log₂ c` on every Marton trial `T`,
proving that the supremum defining `MartonOneUse W` is bounded above. -/
lemma MartonTrial.score_le {W : RationalDMBC} (T : MartonTrial W) :
    T.score ≤ 2 * Real.logb 2 (W.b : ℝ) + Real.logb 2 (W.c : ℝ) := by
  have : Nonempty (Fin W.b) := ⟨⟨0, W.b_pos⟩⟩
  have : Nonempty (Fin W.c) := ⟨⟨0, W.c_pos⟩⟩
  have hQY_nn : ∀ p, 0 ≤ T.jointQY p := fun p =>
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun x _ =>
      mul_nonneg (T.pmf_nonneg _) (W.probY_nonneg _ _)
  have hQY_sum : ∑ p, T.jointQY p = 1 := by
    unfold MartonTrial.jointQY
    rw [Fintype.sum_prod_type]
    calc ∑ q, ∑ y, ∑ u, ∑ v, ∑ x, T.pmf (q, u, v, x) * W.probY x y
        = ∑ q, ∑ u, ∑ v, ∑ x, ∑ y, T.pmf (q, u, v, x) * W.probY x y := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_comm
      _ = ∑ q, ∑ u, ∑ v, ∑ x, T.pmf (q, u, v, x) := by
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun u _ =>
            Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x _ => by
              rw [← Finset.mul_sum, W.sum_probY, mul_one]
      _ = 1 := by simpa only [Fintype.sum_prod_type] using T.pmf_sum_one
  have hUYQ_nn : ∀ p, 0 ≤ T.jointUYQ p := fun p =>
    Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun x _ =>
      mul_nonneg (T.pmf_nonneg _) (W.probY_nonneg _ _)
  have hUYQ_sum : ∑ p, T.jointUYQ p = 1 := by
    unfold MartonTrial.jointUYQ
    simp only [Fintype.sum_prod_type]
    calc ∑ u, ∑ y, ∑ q, ∑ v, ∑ x, T.pmf (q, u, v, x) * W.probY x y
        = ∑ q, ∑ u, ∑ v, ∑ x, ∑ y, T.pmf (q, u, v, x) * W.probY x y := by
          trans ∑ u, ∑ q, ∑ v, ∑ x, ∑ y, T.pmf (q, u, v, x) * W.probY x y
          · refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => Finset.sum_comm
          · exact Finset.sum_comm
      _ = ∑ q, ∑ u, ∑ v, ∑ x, T.pmf (q, u, v, x) := by
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun u _ =>
            Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x _ => by
              rw [← Finset.mul_sum, W.sum_probY, mul_one]
      _ = 1 := by simpa only [Fintype.sum_prod_type] using T.pmf_sum_one
  have hVZQ_nn : ∀ p, 0 ≤ T.jointVZQ p := fun p =>
    Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun x _ =>
      mul_nonneg (T.pmf_nonneg _) (W.probZ_nonneg _ _)
  have hVZQ_sum : ∑ p, T.jointVZQ p = 1 := by
    unfold MartonTrial.jointVZQ
    simp only [Fintype.sum_prod_type]
    calc ∑ v, ∑ z, ∑ q, ∑ u, ∑ x, T.pmf (q, u, v, x) * W.probZ x z
        = ∑ q, ∑ u, ∑ v, ∑ x, ∑ z, T.pmf (q, u, v, x) * W.probZ x z := by
          trans ∑ v, ∑ q, ∑ u, ∑ x, ∑ z, T.pmf (q, u, v, x) * W.probZ x z
          · refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => Finset.sum_comm
      _ = ∑ q, ∑ u, ∑ v, ∑ x, T.pmf (q, u, v, x) := by
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun u _ =>
            Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x _ => by
              rw [← Finset.mul_sum, W.sum_probZ, mul_one]
      _ = 1 := by simpa only [Fintype.sum_prod_type] using T.pmf_sum_one
  have hUVQ_nn : ∀ p, 0 ≤ T.jointUVQ p := fun p =>
    Finset.sum_nonneg fun x _ => T.pmf_nonneg _
  have hmi_le : mutualInfo T.jointQY ≤ Real.logb 2 (W.b : ℝ) := by
    unfold mutualInfo
    have h1 := shannonEntropy_fst_le hQY_nn
    have hY_nn : ∀ y : Fin W.b, 0 ≤ ∑ q : Fin T.q, T.jointQY (q, y) :=
      fun y => Finset.sum_nonneg fun q _ => hQY_nn (q, y)
    have hY_sum : ∑ y : Fin W.b, ∑ q : Fin T.q, T.jointQY (q, y) = 1 := by
      rw [Finset.sum_comm]; simpa [Fintype.sum_prod_type] using hQY_sum
    have h2 := shannonEntropy_le_logb_card hY_nn hY_sum
    rw [Fintype.card_fin] at h2
    linarith
  have hcmi_le : ∀ {α β γ : Type} [Fintype α] [Fintype β] [Nonempty β] [Fintype γ]
      {p : α × β × γ → ℝ} (hnn : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1),
      condMutualInfo p ≤ Real.logb 2 (Fintype.card β : ℝ) := by
    intro α β γ _ _ _ _ p hnn hsum
    unfold condMutualInfo
    let eAC : (α × γ) × β ≃ α × β × γ :=
      { toFun := fun t => (t.1.1, t.2, t.1.2)
        invFun := fun t => ((t.1, t.2.2), t.2.1)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    have hAC_le : shannonEntropy (fun ac : α × γ => ∑ b : β, p (ac.1, b, ac.2)) ≤
        shannonEntropy p := by
      have h := shannonEntropy_fst_le (p := fun t : (α × γ) × β => p (eAC t))
        (fun t => hnn (eAC t))
      rw [shannonEntropy_equiv eAC p] at h
      exact h
    let pBC : β × γ → ℝ := fun bc => ∑ a : α, p (a, bc.1, bc.2)
    have hpBC_nn : ∀ bc, 0 ≤ pBC bc := fun bc => Finset.sum_nonneg fun a _ => hnn _
    have hpBC_sum : ∑ bc : β × γ, pBC bc = 1 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have : ∑ x : α × β × γ, p x = ∑ c : γ, ∑ b : β, ∑ a : α, p (a, b, c) := by
        simp only [Fintype.sum_prod_type]
        calc ∑ a, ∑ b, ∑ c, p (a, b, c)
            = ∑ a, ∑ c, ∑ b, p (a, b, c) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ c, ∑ a, ∑ b, p (a, b, c) := Finset.sum_comm
          _ = ∑ c, ∑ b, ∑ a, p (a, b, c) := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [← hsum, this]
    have hmi_BC : 0 ≤ mutualInfo pBC := mutualInfo_nonneg hpBC_nn hpBC_sum
    have hBC_sub : shannonEntropy pBC - shannonEntropy (fun c => ∑ a, ∑ b, p (a, b, c)) ≤
        shannonEntropy (fun b => ∑ c, pBC (b, c)) := by
      unfold mutualInfo at hmi_BC
      have hCeq : (fun c : γ => ∑ b : β, pBC (b, c)) = (fun c : γ => ∑ a : α, ∑ b : β, p (a, b, c)) := by
        funext c; simp only [pBC]; exact Finset.sum_comm
      rw [hCeq] at hmi_BC
      linarith
    have hB_nn : ∀ b : β, 0 ≤ ∑ c : γ, pBC (b, c) :=
      fun b => Finset.sum_nonneg fun c _ => hpBC_nn (b, c)
    have hB_sum : ∑ b : β, ∑ c : γ, pBC (b, c) = 1 := by
      simpa [Fintype.sum_prod_type] using hpBC_sum
    have hB_le := shannonEntropy_le_logb_card hB_nn hB_sum
    linarith
  have hUYQ_le : condMutualInfo T.jointUYQ ≤ Real.logb 2 (W.b : ℝ) := by
    simpa [Fintype.card_fin] using hcmi_le hUYQ_nn hUYQ_sum
  have hVZQ_le : condMutualInfo T.jointVZQ ≤ Real.logb 2 (W.c : ℝ) := by
    simpa [Fintype.card_fin] using hcmi_le hVZQ_nn hVZQ_sum
  have hUVQ_nn' : 0 ≤ condMutualInfo T.jointUVQ := condMutualInfo_nonneg hUVQ_nn
  unfold MartonTrial.score
  have hmin : min (mutualInfo T.jointQY) (mutualInfo T.jointQZ) ≤ Real.logb 2 (W.b : ℝ) :=
    le_trans (min_le_left _ _) hmi_le
  linarith

lemma martonOneUse_nonempty (W : RationalDMBC) :
    { r : ℝ | ∃ T : MartonTrial W, T.score = r }.Nonempty :=
  ⟨0, MartonTrial.trivial W, MartonTrial.trivial_score W⟩

lemma martonOneUse_bddAbove (W : RationalDMBC) :
    BddAbove { r : ℝ | ∃ T : MartonTrial W, T.score = r } :=
  ⟨2 * Real.logb 2 (W.b : ℝ) + Real.logb 2 (W.c : ℝ), by
    rintro r ⟨T, rfl⟩; exact T.score_le⟩

lemma martonOneUse_nonneg (W : RationalDMBC) : 0 ≤ MartonOneUse W :=
  le_csSup (martonOneUse_bddAbove W) ⟨MartonTrial.trivial W, MartonTrial.trivial_score W⟩

lemma martonOneUse_le (W : RationalDMBC) :
    MartonOneUse W ≤ 2 * Real.logb 2 (W.b : ℝ) + Real.logb 2 (W.c : ℝ) :=
  csSup_le (martonOneUse_nonempty W) (by rintro r ⟨T, rfl⟩; exact T.score_le)

/-! ## Section 5: Uncomputability Statements and Halting-Gap Reductions -/

/-- A finite list `L` of rational rate pairs `ε`-approximates `CapacityRegion W`
in Hausdorff `ℓ_∞`-distance if every point of `CapacityRegion W` is within `ε`
(coordinatewise) of some point of `L`, and every point of `L` is within `ε`
(coordinatewise) of some point of `CapacityRegion W`. -/
def ApproximatesCapacityRegion (W : RationalDMBC)
    (L : List (RatRep × RatRep)) (ε : ℝ) : Prop :=
  (∀ R : ℝ × ℝ, InCapacityRegion W R →
    ∃ p ∈ L, |R.1 - p.1.toReal| ≤ ε ∧ |R.2 - p.2.toReal| ≤ ε) ∧
  (∀ p ∈ L,
    ∃ R : ℝ × ℝ, InCapacityRegion W R ∧
      |R.1 - p.1.toReal| ≤ ε ∧ |R.2 - p.2.toReal| ≤ ε)

/-- **Uncomputability of Sum Capacity**:
For every finite additive accuracy `ε > 0`, there is no computable function
approximating `SumCapacity W` within `ε` uniformly over all finite rational
two-receiver DMBCs `W`. -/
def SumCapacityUncomputable : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ¬ ∃ f : RationalDMBC → RatRep,
      Computable f ∧ ∀ W : RationalDMBC, |(f W).toReal - SumCapacity W| ≤ ε

/-- **Uncomputability of the Capacity Region**:
For every finite additive accuracy `ε > 0`, there is no computable function
taking a finite rational two-receiver DMBC `W` to a finite list of rational
rate pairs that `ε`-approximates `CapacityRegion W` uniformly as alphabet
sizes grow. -/
def CapacityRegionUncomputable : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ¬ ∃ f : RationalDMBC → List (RatRep × RatRep),
      Computable f ∧ ∀ W : RationalDMBC, ApproximatesCapacityRegion W (f W) ε

/-- **No Computable Alphabet-Indexed Algorithm Family (Capacity Region)**:
For every finite additive accuracy `ε > 0`, there is no computable way
`gen : ℕ × ℕ × ℕ → Nat.Partrec.Code` to generate, from the alphabet sizes
`(a, b, c)`, a program `gen (a, b, c)` that halts on every rational two-receiver
DMBC `W` of dimensions `(a, b, c)` and outputs an `ε`-approximation to
`CapacityRegion W`. -/
def NoComputableAlphabetAlgorithmFamily : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ¬ ∃ gen : ℕ × ℕ × ℕ → Nat.Partrec.Code,
      Computable gen ∧
      ∀ W : RationalDMBC,
        ∃ L : List (RatRep × RatRep),
          Encodable.encode L ∈ (gen (W.a, W.b, W.c)).eval (Encodable.encode W) ∧
          ApproximatesCapacityRegion W L ε

/-- **No Computable Alphabet-Indexed Algorithm Family (Sum Capacity)**:
For every finite additive accuracy `ε > 0`, there is no computable way
`gen : ℕ × ℕ × ℕ → Nat.Partrec.Code` to generate, from the alphabet sizes
`(a, b, c)`, a program `gen (a, b, c)` that halts on every rational two-receiver
DMBC `W` of dimensions `(a, b, c)` and outputs a rational `ε`-approximation to
`SumCapacity W`. -/
def NoComputableSumCapacityAlgorithmFamily : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ¬ ∃ gen : ℕ × ℕ × ℕ → Nat.Partrec.Code,
      Computable gen ∧
      ∀ W : RationalDMBC,
        ∃ q : RatRep,
          Encodable.encode q ∈ (gen (W.a, W.b, W.c)).eval (Encodable.encode W) ∧
          |q.toReal - SumCapacity W| ≤ ε

/-- Halting predicate on empty input `0` for `Nat.Partrec.Code`. -/
def HaltsOnEmptyInput (c : Nat.Partrec.Code) : Prop :=
  (c.eval 0).Dom

/-- A computable halting-to-sum-capacity gap reduction: given a Turing program
`c` and any gap parameter `k ≥ 4`, outputs a finite rational two-receiver DMBC
`g c k` and natural threshold `R c k` such that `SumCapacity (g c k) ≥ R c k`
when `c` halts on `0`, and `SumCapacity (g c k) ≤ R c k - k` otherwise. -/
def HaltingGapReduction : Prop :=
  ∃ (g : Nat.Partrec.Code → ℕ → RationalDMBC) (R : Nat.Partrec.Code → ℕ → ℕ),
    Computable₂ g ∧ Computable₂ R ∧
    ∀ (c : Nat.Partrec.Code) (k : ℕ), 4 ≤ k →
      (HaltsOnEmptyInput c → (R c k : ℝ) ≤ SumCapacity (g c k)) ∧
      (¬ HaltsOnEmptyInput c → SumCapacity (g c k) ≤ (R c k : ℝ) - (k : ℝ))

/-- From any `HaltingGapReduction`, `SumCapacity` is uncomputable to any finite
additive accuracy `ε > 0`. -/
theorem sumCapacityUncomputable_of_haltingGap (hgap : HaltingGapReduction) :
    SumCapacityUncomputable := by
  rcases hgap with ⟨g, R, hg, hR, hspec⟩
  intro ε hε ⟨f, hf, happrox⟩
  set m : ℕ := Nat.ceil ε
  have hm : ε ≤ (m : ℝ) := Nat.le_ceil ε
  set k : ℕ := max 4 (2 * m + 2)
  have hk4 : 4 ≤ k := le_max_left _ _
  have hk2 : 2 * m + 2 ≤ k := le_max_right _ _
  let decideHalt : Nat.Partrec.Code → Bool := fun c =>
    ((f (g c k)).add (RatRep.ofNat m)).geNatSubHalf (R c k)
  have hdec_comp : Computable decideHalt := by
    have hgk : Computable (fun c => g c k) := hg.comp Computable.id (Computable.const k)
    have hRk : Computable (fun c => R c k) := hR.comp Computable.id (Computable.const k)
    have hfg : Computable (fun c => f (g c k)) := hf.comp hgk
    have hadd : Computable (fun c => (f (g c k)).add (RatRep.ofNat m)) :=
      RatRep.primrec₂_add.to_comp.comp hfg (Computable.const (RatRep.ofNat m))
    exact RatRep.primrec₂_geNatSubHalf.to_comp.comp hadd hRk
  have hiff : ∀ c : Nat.Partrec.Code, decideHalt c = true ↔ HaltsOnEmptyInput c := by
    intro c
    simp only [decideHalt, RatRep.geNatSubHalf_eq_true_iff, RatRep.toReal_add, RatRep.toReal_ofNat]
    rcases hspec c k hk4 with ⟨hyes, hno⟩
    have ha := happrox (g c k)
    have hlo : SumCapacity (g c k) - ε ≤ (f (g c k)).toReal := by
      linarith [(abs_le.mp ha).1]
    have hhi : (f (g c k)).toReal ≤ SumCapacity (g c k) + ε := by
      linarith [(abs_le.mp ha).2]
    constructor
    · intro hge
      by_contra hnh
      have hcap := hno hnh
      have hkcast : (2 * (m : ℝ) + 2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
      linarith
    · intro hh
      have hcap := hyes hh
      linarith
  have hpred : ComputablePred HaltsOnEmptyInput := by
    have hpredBool : ComputablePred (fun c : Nat.Partrec.Code => decideHalt c = true) :=
      Computable.computablePred (p := fun c : Nat.Partrec.Code => decideHalt c = true)
        (hdec_comp.of_eq fun c => by cases decideHalt c <;> rfl)
    exact hpredBool.of_eq hiff
  exact ComputablePred.halting_problem 0 hpred

/-- Uniform `ε`-approximation of `CapacityRegion W` implies `2ε`-approximation
of `SumCapacity W`, so `SumCapacityUncomputable` implies `CapacityRegionUncomputable`. -/
theorem capacityRegionUncomputable_of_sumCapacityUncomputable
    (hsum : SumCapacityUncomputable) : CapacityRegionUncomputable := by
  intro ε hε ⟨f, hf, happrox⟩
  refine hsum (2 * ε) (by linarith) ⟨fun W => RatRep.maxPairSum (f W),
    RatRep.primrec_maxPairSum.to_comp.comp hf, fun W => ?_⟩
  rcases happrox W with ⟨hcov, hsound⟩
  have hne : f W ≠ [] := by
    rcases hcov (0, 0) (zero_mem_capacityRegion W) with ⟨p, hp, _, _⟩
    intro hemp; rw [hemp] at hp; exact List.not_mem_nil hp
  have hhi : (RatRep.maxPairSum (f W)).toReal ≤ SumCapacity W + 2 * ε := by
    rcases RatRep.exists_eq_toReal_maxPairSum hne with ⟨p, hp, heq⟩
    rcases hsound p hp with ⟨R, hR, h1, h2⟩
    have hsumR : R.1 + R.2 ≤ SumCapacity W := le_sumCapacity hR
    have hp1 : p.1.toReal ≤ R.1 + ε := by linarith [(abs_le.mp h1).1]
    have hp2 : p.2.toReal ≤ R.2 + ε := by linarith [(abs_le.mp h2).1]
    linarith
  have hlo : SumCapacity W ≤ (RatRep.maxPairSum (f W)).toReal + 2 * ε := by
    refine csSup_le (sumCapacity_nonempty W) ?_
    rintro s ⟨R, hR, rfl⟩
    rcases hcov R hR with ⟨p, hp, h1, h2⟩
    have hpmax := RatRep.le_toReal_maxPairSum hp
    have hR1 : R.1 ≤ p.1.toReal + ε := by linarith [(abs_le.mp h1).2]
    have hR2 : R.2 ≤ p.2.toReal + ε := by linarith [(abs_le.mp h2).2]
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- From any `HaltingGapReduction`, the capacity region of a rational two-receiver
DMBC is uncomputable to any finite additive accuracy `ε > 0`. -/
theorem capacityRegionUncomputable_of_haltingGap (hgap : HaltingGapReduction) :
    CapacityRegionUncomputable :=
  capacityRegionUncomputable_of_sumCapacityUncomputable
    (sumCapacityUncomputable_of_haltingGap hgap)

/-- If `CapacityRegion` is uncomputable, then no computable family of programs
indexed by alphabet sizes `(a, b, c)` can approximate it uniformly. -/
theorem noComputableAlphabetAlgorithmFamily_of_capacityRegionUncomputable
    (huncomp : CapacityRegionUncomputable) : NoComputableAlphabetAlgorithmFamily := by
  intro ε hε ⟨gen, hgen, hspec⟩
  classical
  let f : RationalDMBC → List (RatRep × RatRep) := fun W => Classical.choose (hspec W)
  have hf_spec : ∀ W,
      Encodable.encode (f W) ∈ (gen (W.a, W.b, W.c)).eval (Encodable.encode W) ∧
      ApproximatesCapacityRegion W (f W) ε :=
    fun W => Classical.choose_spec (hspec W)
  have hpart : Partrec (fun W : RationalDMBC =>
      (gen (W.a, W.b, W.c)).eval (Encodable.encode W)) :=
    Nat.Partrec.Code.eval_part.comp (hgen.comp RationalDMBC.computable_dims) Computable.encode
  have hf_enc : Computable (fun W : RationalDMBC => Encodable.encode (f W)) :=
    Partrec.of_eq_tot hpart (fun W => (hf_spec W).1)
  have hf_comp : Computable f := Computable.encode_iff.mp hf_enc
  exact huncomp ε hε ⟨f, hf_comp, fun W => (hf_spec W).2⟩

/-- If `SumCapacity` is uncomputable, then no computable family of programs
indexed by alphabet sizes `(a, b, c)` can approximate it uniformly. -/
theorem noComputableSumCapacityAlgorithmFamily_of_sumCapacityUncomputable
    (huncomp : SumCapacityUncomputable) : NoComputableSumCapacityAlgorithmFamily := by
  intro ε hε ⟨gen, hgen, hspec⟩
  classical
  let f : RationalDMBC → RatRep := fun W => Classical.choose (hspec W)
  have hf_spec : ∀ W,
      Encodable.encode (f W) ∈ (gen (W.a, W.b, W.c)).eval (Encodable.encode W) ∧
      |(f W).toReal - SumCapacity W| ≤ ε :=
    fun W => Classical.choose_spec (hspec W)
  have hpart : Partrec (fun W : RationalDMBC =>
      (gen (W.a, W.b, W.c)).eval (Encodable.encode W)) :=
    Nat.Partrec.Code.eval_part.comp (hgen.comp RationalDMBC.computable_dims) Computable.encode
  have hf_enc : Computable (fun W : RationalDMBC => Encodable.encode (f W)) :=
    Partrec.of_eq_tot hpart (fun W => (hf_spec W).1)
  have hf_comp : Computable f := Computable.encode_iff.mp hf_enc
  exact huncomp ε hε ⟨f, hf_comp, fun W => (hf_spec W).2⟩

/-- From any `HaltingGapReduction`, there is no computable way to generate
capacity-region approximating algorithms as alphabet sizes `(a, b, c)` grow. -/
theorem noComputableAlphabetAlgorithmFamily_of_haltingGap (hgap : HaltingGapReduction) :
    NoComputableAlphabetAlgorithmFamily :=
  noComputableAlphabetAlgorithmFamily_of_capacityRegionUncomputable
    (capacityRegionUncomputable_of_haltingGap hgap)

/-- From any `HaltingGapReduction`, there is no computable way to generate
sum-capacity approximating algorithms as alphabet sizes `(a, b, c)` grow. -/
theorem noComputableSumCapacityAlgorithmFamily_of_haltingGap (hgap : HaltingGapReduction) :
    NoComputableSumCapacityAlgorithmFamily :=
  noComputableSumCapacityAlgorithmFamily_of_sumCapacityUncomputable
    (sumCapacityUncomputable_of_haltingGap hgap)

/-- `Int.toNat` is primitive recursive. -/
lemma primrec_int_toNat : Primrec Int.toNat := by
  have henc : Primrec (fun n : ℕ => if n % 2 = 0 then n / 2 else 0) :=
    Primrec.ite
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 0))
      (Primrec.nat_div.comp Primrec.id (Primrec.const 2))
      (Primrec.const 0)
  refine (henc.comp Primrec.encode).of_eq fun z => ?_
  cases z with
  | ofNat n =>
    change (if 2 * n % 2 = 0 then 2 * n / 2 else 0) = n
    simp
  | negSucc n =>
    change (if (2 * n + 1) % 2 = 0 then (2 * n + 1) / 2 else 0) = 0
    have hodd : (2 * n + 1) % 2 = 1 := by omega
    simp [hodd]

/-- Integer-threshold variant of `HaltingGapReduction`, allowing the halting gap
threshold `R c k` to be given as `ℤ` without proving `0 ≤ R c k` separately. -/
def HaltingGapReductionInt : Prop :=
  ∃ (g : Nat.Partrec.Code → ℕ → RationalDMBC) (R : Nat.Partrec.Code → ℕ → ℤ),
    Computable₂ g ∧ Computable₂ R ∧
    ∀ (c : Nat.Partrec.Code) (k : ℕ), 4 ≤ k →
      (HaltsOnEmptyInput c → (R c k : ℝ) ≤ SumCapacity (g c k)) ∧
      (¬ HaltsOnEmptyInput c → SumCapacity (g c k) ≤ (R c k : ℝ) - (k : ℝ))

lemma haltingGapReduction_of_int (h : HaltingGapReductionInt) : HaltingGapReduction := by
  rcases h with ⟨g, R, hg, hR, hspec⟩
  refine ⟨g, fun c k => (R c k).toNat, hg, ?_, fun c k hk => ?_⟩
  · exact primrec_int_toNat.to_comp.comp hR
  · rcases hspec c k hk with ⟨hyes, hno⟩
    dsimp only
    refine ⟨fun hh => ?_, fun hnh => ?_⟩
    · cases hRz : R c k with
      | ofNat n =>
        have := hyes hh
        rw [hRz] at this
        simpa using this
      | negSucc n =>
        simpa using sumCapacity_nonneg (g c k)
    · have hcap := hno hnh
      have hnn : 0 ≤ SumCapacity (g c k) := sumCapacity_nonneg (g c k)
      cases hRz : R c k with
      | ofNat n =>
        rw [hRz] at hcap
        simpa using hcap
      | negSucc n =>
        rw [hRz, Int.cast_negSucc] at hcap
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
        linarith

/-- Equivalence between `ApproximatesCapacityRegion` and Hausdorff `ℓ_∞`-distance
in the standard Mathlib product metric `dist` on `ℝ × ℝ`. -/
lemma approximatesCapacityRegion_iff_prodDist (W : RationalDMBC)
    (L : List (RatRep × RatRep)) (ε : ℝ) :
    ApproximatesCapacityRegion W L ε ↔
      (∀ R : ℝ × ℝ, InCapacityRegion W R →
        ∃ p ∈ L, dist R (p.1.toReal, p.2.toReal) ≤ ε) ∧
      (∀ p ∈ L,
        ∃ R : ℝ × ℝ, InCapacityRegion W R ∧
          dist R (p.1.toReal, p.2.toReal) ≤ ε) := by
  unfold ApproximatesCapacityRegion
  have hdist : ∀ (R : ℝ × ℝ) (p : RatRep × RatRep),
      dist R (p.1.toReal, p.2.toReal) ≤ ε ↔
        |R.1 - p.1.toReal| ≤ ε ∧ |R.2 - p.2.toReal| ≤ ε := fun R p => by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff]
  simp only [hdist]

/-- Euclidean (`ℓ₂`) Hausdorff `ε`-approximation of `CapacityRegion W` by a
finite list `L` of rational rate pairs. -/
def ApproximatesCapacityRegionL2 (W : RationalDMBC)
    (L : List (RatRep × RatRep)) (ε : ℝ) : Prop :=
  (∀ R : ℝ × ℝ, InCapacityRegion W R →
    ∃ p ∈ L, (R.1 - p.1.toReal) ^ 2 + (R.2 - p.2.toReal) ^ 2 ≤ ε ^ 2) ∧
  (∀ p ∈ L,
    ∃ R : ℝ × ℝ, InCapacityRegion W R ∧
      (R.1 - p.1.toReal) ^ 2 + (R.2 - p.2.toReal) ^ 2 ≤ ε ^ 2)

lemma approximatesCapacityRegion_of_L2 {W : RationalDMBC} {L : List (RatRep × RatRep)}
    {ε : ℝ} (hε : 0 ≤ ε) (h : ApproximatesCapacityRegionL2 W L ε) :
    ApproximatesCapacityRegion W L ε := by
  have hcoord : ∀ a b : ℝ, a ^ 2 + b ^ 2 ≤ ε ^ 2 → |a| ≤ ε ∧ |b| ≤ ε := fun a b hab => by
    have ha : a ^ 2 ≤ ε ^ 2 := by nlinarith [sq_nonneg b]
    have hb : b ^ 2 ≤ ε ^ 2 := by nlinarith [sq_nonneg a]
    exact ⟨by nlinarith [sq_abs a, abs_nonneg a], by nlinarith [sq_abs b, abs_nonneg b]⟩
  exact ⟨fun R hR => let ⟨p, hp, hab⟩ := h.1 R hR; ⟨p, hp, hcoord _ _ hab⟩,
         fun p hp => let ⟨R, hR, hab⟩ := h.2 p hp; ⟨R, hR, hcoord _ _ hab⟩⟩

/-- Euclidean (`ℓ₂`) Hausdorff uncomputability of `CapacityRegion W`. -/
def CapacityRegionUncomputableL2 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ¬ ∃ f : RationalDMBC → List (RatRep × RatRep),
      Computable f ∧ ∀ W : RationalDMBC, ApproximatesCapacityRegionL2 W (f W) ε

theorem capacityRegionUncomputableL2_of_capacityRegionUncomputable
    (h : CapacityRegionUncomputable) : CapacityRegionUncomputableL2 := by
  intro ε hε ⟨f, hf, happrox⟩
  exact h ε hε ⟨f, hf, fun W => approximatesCapacityRegion_of_L2 (le_of_lt hε) (happrox W)⟩

/-- No computable approximation scheme taking `(W, m)` to a `1 / (m + 1)`-accurate
estimate of `SumCapacity W`. -/
def NoSumCapacityApproximationScheme : Prop :=
  ¬ ∃ f : RationalDMBC → ℕ → RatRep,
      Computable₂ f ∧
      ∀ (W : RationalDMBC) (m : ℕ),
        |(f W m).toReal - SumCapacity W| ≤ (1 : ℝ) / ((m : ℝ) + 1)

theorem noSumCapacityApproximationScheme_of_sumCapacityUncomputable
    (h : SumCapacityUncomputable) : NoSumCapacityApproximationScheme := by
  rintro ⟨f, hf, happrox⟩
  refine h 1 one_pos ⟨fun W => f W 0, hf.comp Computable.id (Computable.const 0), fun W => ?_⟩
  simpa using happrox W 0

/-- No computable approximation scheme taking `(W, m)` to a `1 / (m + 1)`-accurate
Hausdorff approximation of `CapacityRegion W`. -/
def NoCapacityRegionApproximationScheme : Prop :=
  ¬ ∃ f : RationalDMBC → ℕ → List (RatRep × RatRep),
      Computable₂ f ∧
      ∀ (W : RationalDMBC) (m : ℕ),
        ApproximatesCapacityRegion W (f W m) ((1 : ℝ) / ((m : ℝ) + 1))

theorem noCapacityRegionApproximationScheme_of_capacityRegionUncomputable
    (h : CapacityRegionUncomputable) : NoCapacityRegionApproximationScheme := by
  rintro ⟨f, hf, happrox⟩
  refine h 1 one_pos ⟨fun W => f W 0, hf.comp Computable.id (Computable.const 0), fun W => ?_⟩
  simpa using happrox W 0

/-- Single-parameter alphabet-size formulation of `NoComputableAlphabetAlgorithmFamily`:
no computable generator `gen : ℕ → Nat.Partrec.Code` indexed by `M = max(a, max(b, c))`
produces capacity-region `ε`-approximating algorithms for all channels with alphabet
sizes `≤ M`. -/
def NoComputableMaxAlphabetAlgorithmFamily : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ¬ ∃ gen : ℕ → Nat.Partrec.Code,
      Computable gen ∧
      ∀ W : RationalDMBC,
        ∃ L : List (RatRep × RatRep),
          Encodable.encode L ∈ (gen (max W.a (max W.b W.c))).eval (Encodable.encode W) ∧
          ApproximatesCapacityRegion W L ε

theorem noComputableMaxAlphabetAlgorithmFamily_of_noComputableAlphabetAlgorithmFamily
    (h : NoComputableAlphabetAlgorithmFamily) : NoComputableMaxAlphabetAlgorithmFamily := by
  intro ε hε ⟨gen, hgen, hspec⟩
  have hmax : Primrec (fun d : ℕ × ℕ × ℕ => max d.1 (max d.2.1 d.2.2)) := by
    have hmax2 : Primrec₂ (max : ℕ → ℕ → ℕ) :=
      Primrec.ite (Primrec.nat_le.comp Primrec.fst Primrec.snd) Primrec.snd Primrec.fst
    exact hmax2.comp Primrec.fst
      (hmax2.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  exact h ε hε ⟨fun d => gen (max d.1 (max d.2.1 d.2.2)),
    hgen.comp hmax.to_comp, fun W => hspec W⟩

/-! ## Section 6: Shared Mathlib-Only Free Games (`RatFreeGame`, `BoolFreeGame`) -/

/-- A finite two-player free game with uniform independent questions
`(x, y) ∈ Fin qA × Fin qB`, answer alphabets `Fin aA, Fin aB`, and rational
payoffs in `[0, 1]`. -/
structure RatFreeGame where
  qA : ℕ
  qB : ℕ
  aA : ℕ
  aB : ℕ
  qA_pos : 0 < qA
  qB_pos : 0 < qB
  aA_pos : 0 < aA
  aB_pos : 0 < aB
  payoff : Fin qA → Fin qB → Fin aA → Fin aB → ℚ
  payoff_nonneg : ∀ x y a b, 0 ≤ payoff x y a b
  payoff_le_one : ∀ x y a b, payoff x y a b ≤ 1

/-- Canonical 4-index equivalence `Fin qA × Fin qB × Fin aA × Fin aB ≃ Fin (((qA * qB) * aA) * aB)`. -/
def fin4Equiv (qA qB aA aB : ℕ) :
    (((Fin qA × Fin qB) × Fin aA) × Fin aB) ≃ Fin (((qA * qB) * aA) * aB) :=
  (((finProdFinEquiv.prodCongr (Equiv.refl (Fin aA))).trans finProdFinEquiv).prodCongr
    (Equiv.refl (Fin aB))).trans finProdFinEquiv

/-- Raw flat encoding of a `RatFreeGame`. -/
abbrev RawRatFreeGame := ℕ × ℕ × ℕ × ℕ × List (ℕ × ℕ)

/-- Primitive recursive validity predicate for `RawRatFreeGame`. -/
def isValidRawRatFreeGameBool (t : RawRatFreeGame) : Bool :=
  let (qA, qB, aA, aB, l) := t
  decide (0 < qA) && decide (0 < qB) && decide (0 < aA) && decide (0 < aB) &&
  decide (l.length = qA * qB * aA * aB) && allEntriesUnitBool l

/-- Valid raw rational free game predicate. -/
def IsValidRawRatFreeGame (t : RawRatFreeGame) : Prop := isValidRawRatFreeGameBool t = true

instance : DecidablePred IsValidRawRatFreeGame := fun t =>
  inferInstanceAs (Decidable (isValidRawRatFreeGameBool t = true))

lemma primrec_isValidRawRatFreeGameBool : Primrec isValidRawRatFreeGameBool := by
  have h1 : Primrec (fun t : RawRatFreeGame => t.1) := Primrec.fst
  have h2 : Primrec (fun t : RawRatFreeGame => t.2.1) := Primrec.fst.comp Primrec.snd
  have h3 : Primrec (fun t : RawRatFreeGame => t.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have h4 : Primrec (fun t : RawRatFreeGame => t.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hl : Primrec (fun t : RawRatFreeGame => t.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have p1 : Primrec (fun t : RawRatFreeGame => decide (0 < t.1)) :=
    primrec_decide (Primrec.nat_lt.comp (Primrec.const 0) h1)
  have p2 : Primrec (fun t : RawRatFreeGame => decide (0 < t.2.1)) :=
    primrec_decide (Primrec.nat_lt.comp (Primrec.const 0) h2)
  have p3 : Primrec (fun t : RawRatFreeGame => decide (0 < t.2.2.1)) :=
    primrec_decide (Primrec.nat_lt.comp (Primrec.const 0) h3)
  have p4 : Primrec (fun t : RawRatFreeGame => decide (0 < t.2.2.2.1)) :=
    primrec_decide (Primrec.nat_lt.comp (Primrec.const 0) h4)
  have hprod : Primrec (fun t : RawRatFreeGame => t.1 * t.2.1 * t.2.2.1 * t.2.2.2.1) :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp h1 h2) h3) h4
  have plen : Primrec (fun t : RawRatFreeGame =>
      decide (t.2.2.2.2.length = t.1 * t.2.1 * t.2.2.1 * t.2.2.2.1)) :=
    primrec_decide (Primrec.eq.comp (Primrec.list_length.comp hl) hprod)
  exact Primrec.and.comp
    (Primrec.and.comp
      (Primrec.and.comp
        (Primrec.and.comp (Primrec.and.comp p1 p2) p3) p4) plen)
    (primrec_allEntriesUnitBool.comp hl)

lemma primrecPred_isValidRawRatFreeGame : PrimrecPred IsValidRawRatFreeGame :=
  Primrec.eq.comp primrec_isValidRawRatFreeGameBool (Primrec.const true)

namespace RatFreeGame

/-- Canonical raw encoding of a `RatFreeGame`. -/
def toRaw (G : RatFreeGame) : RawRatFreeGame :=
  (G.qA, G.qB, G.aA, G.aB,
    List.ofFn (fun k : Fin (((G.qA * G.qB) * G.aA) * G.aB) =>
      let p := (fin4Equiv G.qA G.qB G.aA G.aB).symm k
      ratToPair (G.payoff p.1.1.1 p.1.1.2 p.1.2 p.2)))

lemma isValid_toRaw (G : RatFreeGame) : IsValidRawRatFreeGame G.toRaw := by
  unfold IsValidRawRatFreeGame isValidRawRatFreeGameBool toRaw
  let l := List.ofFn (fun k : Fin (((G.qA * G.qB) * G.aA) * G.aB) =>
      let p := (fin4Equiv G.qA G.qB G.aA G.aB).symm k
      ratToPair (G.payoff p.1.1.1 p.1.1.2 p.1.2 p.2))
  have hlen : l.length = G.qA * G.qB * G.aA * G.aB := List.length_ofFn
  have hval : allEntriesUnitBool l = true := by
    rw [allEntriesUnitBool_eq_true_iff]
    intro p hp
    rcases List.mem_ofFn.mp hp with ⟨k, rfl⟩
    dsimp only
    let q := (fin4Equiv G.qA G.qB G.aA G.aB).symm k
    have hv := ratToPair_valid _ (G.payoff_nonneg q.1.1.1 q.1.1.2 q.1.2 q.2)
    exact ⟨hv.1, hv.2,
      ratToPair_le_of_le_one _ (G.payoff_nonneg q.1.1.1 q.1.1.2 q.1.2 q.2)
        (G.payoff_le_one q.1.1.1 q.1.1.2 q.1.2 q.2)⟩
  show decide (0 < G.qA) && decide (0 < G.qB) && decide (0 < G.aA) && decide (0 < G.aB) &&
    decide (l.length = G.qA * G.qB * G.aA * G.aB) && allEntriesUnitBool l = true
  simp only [G.qA_pos, G.qB_pos, G.aA_pos, G.aB_pos, hlen, hval, decide_true, Bool.and_self]

/-- Decode a valid raw tuple into a `RatFreeGame`. -/
def ofValidRaw (s : { t : RawRatFreeGame // IsValidRawRatFreeGame t }) : RatFreeGame := by
  rcases s with ⟨⟨qA, qB, aA, aB, l⟩, hv⟩
  unfold IsValidRawRatFreeGame isValidRawRatFreeGameBool at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨hqA, hqB⟩, haA⟩, haB⟩, hlen⟩, hval⟩
  rw [allEntriesUnitBool_eq_true_iff] at hval
  exact
    { qA := qA
      qB := qB
      aA := aA
      aB := aB
      qA_pos := hqA
      qB_pos := hqB
      aA_pos := haA
      aB_pos := haB
      payoff := fun x y a b =>
        let idx := fin4Equiv qA qB aA aB (((x, y), a), b)
        have hlt : idx.1 < l.length := by rw [hlen]; exact idx.2
        have hp := hval l[idx.1] (List.getElem_mem hlt)
        pairToRat l[idx.1] hp.1 hp.2.1
      payoff_nonneg := fun x y a b => pairToRat_nonneg _ _ _
      payoff_le_one := fun x y a b => by
        let idx := fin4Equiv qA qB aA aB (((x, y), a), b)
        have hlt : idx.1 < l.length := by rw [hlen]; exact idx.2
        have hp := hval l[idx.1] (List.getElem_mem hlt)
        exact pairToRat_le_one _ hp.1 hp.2.1 hp.2.2 }

/-- Equivalence between `RatFreeGame` and valid raw tuples. -/
def equivValidRaw : RatFreeGame ≃ { t : RawRatFreeGame // IsValidRawRatFreeGame t } where
  toFun G := ⟨G.toRaw, G.isValid_toRaw⟩
  invFun := ofValidRaw
  left_inv G := by
    rcases G with ⟨qA, qB, aA, aB, h1, h2, h3, h4, P, hPn, hP1⟩
    dsimp [ofValidRaw, toRaw]
    congr 1
    funext x y a b
    simp only [List.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply]
    exact pairToRat_ratToPair _ (hPn x y a b) _ _
  right_inv s := by
    rcases s with ⟨⟨qA, qB, aA, aB, l⟩, hv⟩
    apply Subtype.ext
    have hv' := hv
    unfold IsValidRawRatFreeGame isValidRawRatFreeGameBool at hv'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv'
    rcases hv' with ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hlen⟩, _⟩
    dsimp [toRaw, ofValidRaw]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      simp only [List.getElem_ofFn, Prod.mk.eta, Equiv.apply_symm_apply]
      exact ratToPair_pairToRat _ _ _

instance instPrimcodableValidRawRatFreeGame :
    Primcodable { t : RawRatFreeGame // IsValidRawRatFreeGame t } :=
  Primcodable.subtype primrecPred_isValidRawRatFreeGame

instance : Primcodable RatFreeGame :=
  Primcodable.ofEquiv _ equivValidRaw

lemma computable_iff {α : Type*} [Primcodable α] (f : α → RatFreeGame) :
    Computable f ↔ Computable (fun x => (f x).toRaw) := by
  have henc : ∀ G : RatFreeGame, Encodable.encode G = Encodable.encode G.toRaw := fun _ => rfl
  rw [← Computable.encode_iff (f := f), ← Computable.encode_iff (f := fun x => (f x).toRaw)]
  simp only [henc]

/-- Value of deterministic strategy pair `(fA, fB)` in the `n`-fold parallel
repetition `G^{⊗ n}`. -/
noncomputable def stratVal (G : RatFreeGame) (n : ℕ)
    (fA : (Fin n → Fin G.qA) → (Fin n → Fin G.aA))
    (fB : (Fin n → Fin G.qB) → (Fin n → Fin G.aB)) : ℝ :=
  (((G.qA * G.qB : ℕ) : ℝ) ^ n)⁻¹ *
    ∑ x : Fin n → Fin G.qA, ∑ y : Fin n → Fin G.qB,
      ∏ i : Fin n, (G.payoff (x i) (y i) (fA x i) (fB y i) : ℝ)

lemma stratVal_nonneg (G : RatFreeGame) (n : ℕ)
    (fA : (Fin n → Fin G.qA) → (Fin n → Fin G.aA))
    (fB : (Fin n → Fin G.qB) → (Fin n → Fin G.aB)) :
    0 ≤ G.stratVal n fA fB := by
  unfold stratVal
  refine mul_nonneg (by positivity)
    (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => Finset.prod_nonneg fun i _ => ?_)
  exact_mod_cast G.payoff_nonneg (x i) (y i) (fA x i) (fB y i)

lemma stratVal_le_one (G : RatFreeGame) (n : ℕ)
    (fA : (Fin n → Fin G.qA) → (Fin n → Fin G.aA))
    (fB : (Fin n → Fin G.qB) → (Fin n → Fin G.aB)) :
    G.stratVal n fA fB ≤ 1 := by
  unfold stratVal
  have hqpos : (0 : ℝ) < (((G.qA * G.qB : ℕ) : ℝ) ^ n) :=
    pow_pos (Nat.cast_pos.mpr (Nat.mul_pos G.qA_pos G.qB_pos)) n
  calc (((G.qA * G.qB : ℕ) : ℝ) ^ n)⁻¹ *
          ∑ x : Fin n → Fin G.qA, ∑ y : Fin n → Fin G.qB,
            ∏ i : Fin n, (G.payoff (x i) (y i) (fA x i) (fB y i) : ℝ)
      ≤ (((G.qA * G.qB : ℕ) : ℝ) ^ n)⁻¹ *
          ∑ _x : Fin n → Fin G.qA, ∑ _y : Fin n → Fin G.qB, (1 : ℝ) := by
        gcongr with x _ y _
        exact finset_prod_le_one Finset.univ _
          (fun i _ => by exact_mod_cast G.payoff_nonneg _ _ _ _)
          (fun i _ => by exact_mod_cast G.payoff_le_one _ _ _ _)
    _ = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
          Finset.prod_const, nsmul_eq_mul, mul_one, Nat.cast_pow]
        rw [← mul_pow, ← Nat.cast_mul, inv_mul_cancel₀ (ne_of_gt hqpos)]

/-- Classical value `v_n(G)` of the `n`-fold parallel repetition `G^{⊗ n}`. -/
noncomputable def val (G : RatFreeGame) (n : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ fA fB, G.stratVal n fA fB = r }

lemma val_bddAbove (G : RatFreeGame) (n : ℕ) :
    BddAbove { r : ℝ | ∃ fA fB, G.stratVal n fA fB = r } := by
  refine ⟨1, ?_⟩
  rintro r ⟨fA, fB, rfl⟩
  exact G.stratVal_le_one n fA fB

lemma val_nonempty (G : RatFreeGame) (n : ℕ) :
    ({ r : ℝ | ∃ fA fB, G.stratVal n fA fB = r }).Nonempty :=
  ⟨G.stratVal n (fun _ _ => ⟨0, G.aA_pos⟩) (fun _ _ => ⟨0, G.aB_pos⟩),
    fun _ _ => ⟨0, G.aA_pos⟩, fun _ _ => ⟨0, G.aB_pos⟩, rfl⟩

lemma stratVal_le_val (G : RatFreeGame) (n : ℕ)
    (fA : (Fin n → Fin G.qA) → (Fin n → Fin G.aA))
    (fB : (Fin n → Fin G.qB) → (Fin n → Fin G.aB)) :
    G.stratVal n fA fB ≤ G.val n :=
  le_csSup (G.val_bddAbove n) ⟨fA, fB, rfl⟩

lemma val_nonneg (G : RatFreeGame) (n : ℕ) : 0 ≤ G.val n := by
  have h0 := G.stratVal_nonneg n (fun _ _ => ⟨0, G.aA_pos⟩) (fun _ _ => ⟨0, G.aB_pos⟩)
  exact le_trans h0 (G.stratVal_le_val n _ _)

lemma val_le_one (G : RatFreeGame) (n : ℕ) : G.val n ≤ 1 := by
  refine csSup_le (G.val_nonempty n) ?_
  rintro r ⟨fA, fB, rfl⟩
  exact G.stratVal_le_one n fA fB

lemma exists_strat_eq_val (G : RatFreeGame) (n : ℕ) :
    ∃ fA fB, G.stratVal n fA fB = G.val n := by
  have hfin : ({ r : ℝ | ∃ fA fB, G.stratVal n fA fB = r }).Finite := by
    let g : (((Fin n → Fin G.qA) → (Fin n → Fin G.aA)) ×
             ((Fin n → Fin G.qB) → (Fin n → Fin G.aB))) → ℝ :=
      fun p => G.stratVal n p.1 p.2
    have heq : { r : ℝ | ∃ fA fB, G.stratVal n fA fB = r } = Set.range g := by
      ext r; simp [g, Prod.exists]
    rw [heq]
    exact Set.finite_range g
  exact Set.Nonempty.csSup_mem (G.val_nonempty n) hfin

/-- Asymptotic root value `r(G) = sup_{n ≥ 1} v_n(G)^{1/n}`. -/
noncomputable def root (G : RatFreeGame) : ℝ :=
  ⨆ n : ℕ, (G.val (n + 1)) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ))

lemma root_bddAbove (G : RatFreeGame) :
    BddAbove (Set.range fun n : ℕ => (G.val (n + 1)) ^ ((1 : ℝ) / ((n + 1 : ℕ) : ℝ))) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact Real.rpow_le_one (G.val_nonneg _) (G.val_le_one _) (by positivity)

lemma root_nonneg (G : RatFreeGame) : 0 ≤ G.root := by
  have h0 : 0 ≤ (G.val 1) ^ ((1 : ℝ) / ((1 : ℕ) : ℝ)) :=
    Real.rpow_nonneg (G.val_nonneg 1) _
  exact le_trans h0 (le_ciSup G.root_bddAbove 0)

lemma root_le_one (G : RatFreeGame) : G.root ≤ 1 := by
  refine ciSup_le fun n => ?_
  exact Real.rpow_le_one (G.val_nonneg _) (G.val_le_one _) (by positivity)

lemma rpow_val_le_root (G : RatFreeGame) {n : ℕ} (hn : 0 < n) :
    (G.val n) ^ ((1 : ℝ) / (n : ℝ)) ≤ G.root := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hn)
  exact le_ciSup G.root_bddAbove m

lemma val_le_root_pow (G : RatFreeGame) {n : ℕ} (hn : 0 < n) :
    G.val n ≤ G.root ^ n := by
  have h1 := G.rpow_val_le_root hn
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (G.val_nonneg n) _) h1 n
  have hEq : ((G.val n) ^ ((1 : ℝ) / (n : ℝ))) ^ n = G.val n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (G.val_nonneg n)]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
    rw [one_div_mul_cancel hn0, Real.rpow_one]
  rwa [hEq] at hpow

lemma le_root_of_pow_le_val (G : RatFreeGame) {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : 0 ≤ u)
    (h : u ^ n ≤ G.val n) : u ≤ G.root := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : (u ^ n) ^ ((1 : ℝ) / (n : ℝ)) ≤ (G.val n) ^ ((1 : ℝ) / (n : ℝ)) :=
    Real.rpow_le_rpow (pow_nonneg hu n) h (by positivity)
  have hEq : (u ^ n) ^ ((1 : ℝ) / (n : ℝ)) = u := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu, mul_one_div_cancel (ne_of_gt hn_pos),
      Real.rpow_one]
  rw [hEq] at h1
  exact le_trans h1 (G.rpow_val_le_root hn)

lemma root_le_of_val_le_pow (G : RatFreeGame) {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ n : ℕ, 0 < n → G.val n ≤ u ^ n) : G.root ≤ u := by
  refine ciSup_le fun m => ?_
  have hm : 0 < m + 1 := Nat.succ_pos m
  have hm_r : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hm
  have h1 : (G.val (m + 1)) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤
      (u ^ (m + 1)) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) :=
    Real.rpow_le_rpow (G.val_nonneg _) (h (m + 1) hm) (by positivity)
  have hEq : (u ^ (m + 1)) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) = u := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu, mul_one_div_cancel (ne_of_gt hm_r),
      Real.rpow_one]
  rwa [hEq] at h1

/-- Extracting the canonical raw table from a `RatFreeGame` is primitive recursive. -/
lemma primrec_toRaw : Primrec RatFreeGame.toRaw :=
  Primrec.subtype_val.comp Primrec.of_equiv

/-- Extracting the game dimensions `(qA, qB, aA, aB)` is computable. -/
lemma computable_dims :
    Computable (fun G : RatFreeGame => (G.qA, G.qB, G.aA, G.aB)) := by
  have hr := RatFreeGame.primrec_toRaw
  exact ((Primrec.fst.comp hr).pair
    ((Primrec.fst.comp (Primrec.snd.comp hr)).pair
      ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hr))).pair
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hr))))))).to_comp

/-- Ergonomic computability constructor for functions into `RatFreeGame` from
unreduced numerator/denominator payoff pair lists. -/
lemma computable_of_unreduced {α : Type*} [Primcodable α]
    (f : α → RatFreeGame)
    (raw : α → RawRatFreeGame)
    (hraw : Computable raw)
    (hdims : ∀ x, (raw x).1 = (f x).qA ∧ (raw x).2.1 = (f x).qB ∧
      (raw x).2.2.1 = (f x).aA ∧ (raw x).2.2.2.1 = (f x).aB)
    (hPlen : ∀ x, (raw x).2.2.2.2.length = (f x).qA * (f x).qB * (f x).aA * (f x).aB)
    (hP : ∀ x (k : Fin ((((f x).qA * (f x).qB) * (f x).aA) * (f x).aB)),
      let p := (raw x).2.2.2.2[k.1]'(by rw [hPlen x]; exact k.2)
      let q := (fin4Equiv (f x).qA (f x).qB (f x).aA (f x).aB).symm k
      0 < p.2 ∧ ((p.1 : ℚ) / (p.2 : ℚ)) = (f x).payoff q.1.1.1 q.1.1.2 q.1.2 q.2) :
    Computable f := by
  rw [RatFreeGame.computable_iff]
  have hred : Primrec (fun t : RawRatFreeGame =>
      (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.map reduceFrac)) :=
    Primrec.fst.pair
      ((Primrec.fst.comp Primrec.snd).pair
        ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
          ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).pair
            (primrec_list_map_reduceFrac.comp
              (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))))
  refine (hred.to_comp.comp hraw).of_eq fun x => ?_
  rcases hdims x with ⟨hqA, hqB, haA, haB⟩
  refine Prod.ext hqA (Prod.ext hqB (Prod.ext haA (Prod.ext haB ?_)))
  apply List.ext_getElem
  · simp [RatFreeGame.toRaw, hPlen x]
  · intro i hi1 hi2
    simp only [List.getElem_map, RatFreeGame.toRaw, List.getElem_ofFn]
    have hk : i < (((f x).qA * (f x).qB) * (f x).aA) * (f x).aB := by
      simpa [hPlen x] using hi1
    rcases hP x ⟨i, hk⟩ with ⟨hpos, heq⟩
    rw [← heq]
    exact reduceFrac_eq_ratToPair ((raw x).2.2.2.2[i]'(by rw [hPlen x]; exact hk)).1
      ((raw x).2.2.2.2[i]'(by rw [hPlen x]; exact hk)).2 hpos

/-- Relabeling invariance of `RatFreeGame.val` under question and answer bijections. -/
lemma val_congr_equiv {G₁ G₂ : RatFreeGame}
    (eqA : Fin G₁.qA ≃ Fin G₂.qA) (eqB : Fin G₁.qB ≃ Fin G₂.qB)
    (eaA : Fin G₁.aA ≃ Fin G₂.aA) (eaB : Fin G₁.aB ≃ Fin G₂.aB)
    (hP : ∀ x y a b, G₁.payoff x y a b = G₂.payoff (eqA x) (eqB y) (eaA a) (eaB b))
    (n : ℕ) : G₁.val n = G₂.val n := by
  have hle : ∀ {H₁ H₂ : RatFreeGame}
      (fqA : Fin H₁.qA ≃ Fin H₂.qA) (fqB : Fin H₁.qB ≃ Fin H₂.qB)
      (faA : Fin H₁.aA ≃ Fin H₂.aA) (faB : Fin H₁.aB ≃ Fin H₂.aB),
      (∀ x y a b, H₁.payoff x y a b = H₂.payoff (fqA x) (fqB y) (faA a) (faB b)) →
      H₁.val n ≤ H₂.val n := by
    intro H₁ H₂ fqA fqB faA faB hpay
    refine csSup_le (H₁.val_nonempty n) ?_
    rintro r ⟨fA, fB, rfl⟩
    let fA' : (Fin n → Fin H₂.qA) → (Fin n → Fin H₂.aA) :=
      fun x i => faA (fA (fun j => fqA.symm (x j)) i)
    let fB' : (Fin n → Fin H₂.qB) → (Fin n → Fin H₂.aB) :=
      fun y i => faB (fB (fun j => fqB.symm (y j)) i)
    have hEq : H₁.stratVal n fA fB = H₂.stratVal n fA' fB' := by
      unfold RatFreeGame.stratVal
      have hcardA : H₁.qA = H₂.qA := by simpa using Fintype.card_congr fqA
      have hcardB : H₁.qB = H₂.qB := by simpa using Fintype.card_congr fqB
      congr 1
      · rw [hcardA, hcardB]
      · let eAn : (Fin n → Fin H₁.qA) ≃ (Fin n → Fin H₂.qA) := Equiv.piCongrRight fun _ => fqA
        let eBn : (Fin n → Fin H₁.qB) ≃ (Fin n → Fin H₂.qB) := Equiv.piCongrRight fun _ => fqB
        rw [← Equiv.sum_comp eAn]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Equiv.sum_comp eBn]
        refine Finset.sum_congr rfl fun y _ => Finset.prod_congr rfl fun i _ => ?_
        simp [fA', fB', eAn, eBn, hpay]
    rw [hEq]
    exact le_csSup (H₂.val_bddAbove n) ⟨fA', fB', rfl⟩
  refine le_antisymm (hle eqA eqB eaA eaB hP) (hle eqA.symm eqB.symm eaA.symm eaB.symm ?_)
  intro x y a b
  simpa using (hP (eqA.symm x) (eqB.symm y) (eaA.symm a) (eaB.symm b)).symm

/-- Relabeling invariance of `RatFreeGame.root` under question and answer bijections. -/
lemma root_congr_equiv {G₁ G₂ : RatFreeGame}
    (eqA : Fin G₁.qA ≃ Fin G₂.qA) (eqB : Fin G₁.qB ≃ Fin G₂.qB)
    (eaA : Fin G₁.aA ≃ Fin G₂.aA) (eaB : Fin G₁.aB ≃ Fin G₂.aB)
    (hP : ∀ x y a b, G₁.payoff x y a b = G₂.payoff (eqA x) (eqB y) (eaA a) (eaB b)) :
    G₁.root = G₂.root := by
  unfold RatFreeGame.root
  congr 1; funext m
  rw [val_congr_equiv eqA eqB eaA eaB hP]

end RatFreeGame

/-- A finite two-player Boolean free game with uniform independent questions
`(x, y) ∈ Fin qA × Fin qB`, answer alphabets `Fin aA, Fin aB`, and winning
predicate `pred : Fin qA → Fin qB → Fin aA → Fin aB → Bool`. -/
structure BoolFreeGame where
  qA : ℕ
  qB : ℕ
  aA : ℕ
  aB : ℕ
  qA_pos : 0 < qA
  qB_pos : 0 < qB
  aA_pos : 0 < aA
  aB_pos : 0 < aB
  pred : Fin qA → Fin qB → Fin aA → Fin aB → Bool

/-- Raw flat encoding of a `BoolFreeGame`. -/
abbrev RawBoolFreeGame := ℕ × ℕ × ℕ × ℕ × List Bool

/-- Primitive recursive validity predicate for `RawBoolFreeGame`. -/
def isValidRawBoolFreeGameBool (t : RawBoolFreeGame) : Bool :=
  let (qA, qB, aA, aB, l) := t
  decide (0 < qA) && decide (0 < qB) && decide (0 < aA) && decide (0 < aB) &&
  decide (l.length = qA * qB * aA * aB)

/-- Valid raw Boolean free game predicate. -/
def IsValidRawBoolFreeGame (t : RawBoolFreeGame) : Prop := isValidRawBoolFreeGameBool t = true

instance : DecidablePred IsValidRawBoolFreeGame := fun t =>
  inferInstanceAs (Decidable (isValidRawBoolFreeGameBool t = true))

lemma primrec_isValidRawBoolFreeGameBool : Primrec isValidRawBoolFreeGameBool := by
  have h1 : Primrec (fun t : RawBoolFreeGame => t.1) := Primrec.fst
  have h2 : Primrec (fun t : RawBoolFreeGame => t.2.1) := Primrec.fst.comp Primrec.snd
  have h3 : Primrec (fun t : RawBoolFreeGame => t.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have h4 : Primrec (fun t : RawBoolFreeGame => t.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hl : Primrec (fun t : RawBoolFreeGame => t.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have p1 : Primrec (fun t : RawBoolFreeGame => decide (0 < t.1)) :=
    primrec_decide (Primrec.nat_lt.comp (Primrec.const 0) h1)
  have p2 : Primrec (fun t : RawBoolFreeGame => decide (0 < t.2.1)) :=
    primrec_decide (Primrec.nat_lt.comp (Primrec.const 0) h2)
  have p3 : Primrec (fun t : RawBoolFreeGame => decide (0 < t.2.2.1)) :=
    primrec_decide (Primrec.nat_lt.comp (Primrec.const 0) h3)
  have p4 : Primrec (fun t : RawBoolFreeGame => decide (0 < t.2.2.2.1)) :=
    primrec_decide (Primrec.nat_lt.comp (Primrec.const 0) h4)
  have hprod : Primrec (fun t : RawBoolFreeGame => t.1 * t.2.1 * t.2.2.1 * t.2.2.2.1) :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp h1 h2) h3) h4
  have plen : Primrec (fun t : RawBoolFreeGame =>
      decide (t.2.2.2.2.length = t.1 * t.2.1 * t.2.2.1 * t.2.2.2.1)) :=
    primrec_decide (Primrec.eq.comp (Primrec.list_length.comp hl) hprod)
  exact Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp p1 p2) p3) p4) plen

lemma primrecPred_isValidRawBoolFreeGame : PrimrecPred IsValidRawBoolFreeGame :=
  Primrec.eq.comp primrec_isValidRawBoolFreeGameBool (Primrec.const true)

namespace BoolFreeGame

/-- Canonical raw encoding of a `BoolFreeGame`. -/
def toRaw (H : BoolFreeGame) : RawBoolFreeGame :=
  (H.qA, H.qB, H.aA, H.aB,
    List.ofFn (fun k : Fin (((H.qA * H.qB) * H.aA) * H.aB) =>
      let p := (fin4Equiv H.qA H.qB H.aA H.aB).symm k
      H.pred p.1.1.1 p.1.1.2 p.1.2 p.2))

lemma isValid_toRaw (H : BoolFreeGame) : IsValidRawBoolFreeGame H.toRaw := by
  unfold IsValidRawBoolFreeGame isValidRawBoolFreeGameBool toRaw
  simp only [H.qA_pos, H.qB_pos, H.aA_pos, H.aB_pos, List.length_ofFn, decide_true, Bool.and_self]

/-- Decode a valid raw tuple into a `BoolFreeGame`. -/
def ofValidRaw (s : { t : RawBoolFreeGame // IsValidRawBoolFreeGame t }) : BoolFreeGame := by
  rcases s with ⟨⟨qA, qB, aA, aB, l⟩, hv⟩
  unfold IsValidRawBoolFreeGame isValidRawBoolFreeGameBool at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨⟨hqA, hqB⟩, haA⟩, haB⟩, hlen⟩
  exact
    { qA := qA
      qB := qB
      aA := aA
      aB := aB
      qA_pos := hqA
      qB_pos := hqB
      aA_pos := haA
      aB_pos := haB
      pred := fun x y a b =>
        let idx := fin4Equiv qA qB aA aB (((x, y), a), b)
        l[idx.1]'(by rw [hlen]; exact idx.2) }

/-- Equivalence between `BoolFreeGame` and valid raw tuples. -/
def equivValidRaw : BoolFreeGame ≃ { t : RawBoolFreeGame // IsValidRawBoolFreeGame t } where
  toFun H := ⟨H.toRaw, H.isValid_toRaw⟩
  invFun := ofValidRaw
  left_inv H := by
    rcases H with ⟨qA, qB, aA, aB, h1, h2, h3, h4, P⟩
    dsimp [ofValidRaw, toRaw]
    congr 1
    funext x y a b
    simp only [List.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply]
  right_inv s := by
    rcases s with ⟨⟨qA, qB, aA, aB, l⟩, hv⟩
    apply Subtype.ext
    have hv' := hv
    unfold IsValidRawBoolFreeGame isValidRawBoolFreeGameBool at hv'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv'
    rcases hv' with ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hlen⟩
    dsimp [toRaw, ofValidRaw]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
    apply List.ext_getElem
    · simp [hlen]
    · intro i h1 h2
      simp only [List.getElem_ofFn, Prod.mk.eta, Equiv.apply_symm_apply]

instance instPrimcodableValidRawBoolFreeGame :
    Primcodable { t : RawBoolFreeGame // IsValidRawBoolFreeGame t } :=
  Primcodable.subtype primrecPred_isValidRawBoolFreeGame

instance : Primcodable BoolFreeGame :=
  Primcodable.ofEquiv _ equivValidRaw

lemma computable_iff {α : Type*} [Primcodable α] (f : α → BoolFreeGame) :
    Computable f ↔ Computable (fun x => (f x).toRaw) := by
  have henc : ∀ H : BoolFreeGame, Encodable.encode H = Encodable.encode H.toRaw := fun _ => rfl
  rw [← Computable.encode_iff (f := f), ← Computable.encode_iff (f := fun x => (f x).toRaw)]
  simp only [henc]

/-- View a `BoolFreeGame` as a `{0, 1}`-valued `RatFreeGame`. -/
def toRatFreeGame (H : BoolFreeGame) : RatFreeGame where
  qA := H.qA
  qB := H.qB
  aA := H.aA
  aB := H.aB
  qA_pos := H.qA_pos
  qB_pos := H.qB_pos
  aA_pos := H.aA_pos
  aB_pos := H.aB_pos
  payoff x y a b := if H.pred x y a b then 1 else 0
  payoff_nonneg x y a b := by split_ifs <;> norm_num
  payoff_le_one x y a b := by split_ifs <;> norm_num

lemma computable_toRatFreeGame : Computable toRatFreeGame := by
  rw [RatFreeGame.computable_iff]
  have hraw : Primrec BoolFreeGame.toRaw := Primrec.subtype_val.comp Primrec.of_equiv
  have hEq : ∀ H : BoolFreeGame,
      H.toRatFreeGame.toRaw =
        (H.toRaw.1, H.toRaw.2.1, H.toRaw.2.2.1, H.toRaw.2.2.2.1,
          H.toRaw.2.2.2.2.map fun b => if b then (1, 1) else (0, 1)) := by
    intro H
    dsimp only [toRatFreeGame, RatFreeGame.toRaw, BoolFreeGame.toRaw]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_)))
    dsimp only
    rw [List.map_ofFn]
    congr 1; funext k
    dsimp only [Function.comp_apply]
    let p := (fin4Equiv H.qA H.qB H.aA H.aB).symm k
    cases H.pred p.1.1.1 p.1.1.2 p.1.2 p.2 <;> simp [ratToPair]
  have hmap : Primrec (fun H : BoolFreeGame =>
      H.toRaw.2.2.2.2.map fun b => if b then (1, 1) else (0, 1)) :=
    Primrec.list_map
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hraw))))
      (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const true))
        (Primrec.const (1, 1)) (Primrec.const (0, 1)))
  have hprim : Primrec (fun H : BoolFreeGame =>
      (H.toRaw.1, H.toRaw.2.1, H.toRaw.2.2.1, H.toRaw.2.2.2.1,
        H.toRaw.2.2.2.2.map fun b => if b then (1, 1) else (0, 1))) :=
    (Primrec.fst.comp hraw).pair
      ((Primrec.fst.comp (Primrec.snd.comp hraw)).pair
        ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hraw))).pair
          ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hraw)))).pair
            hmap)))
  exact hprim.to_comp.of_eq fun H => (hEq H).symm

/-- Value of deterministic strategy pair `(fA, fB)` in `H^{⊗ n}`. -/
noncomputable def stratVal (H : BoolFreeGame) (n : ℕ)
    (fA : (Fin n → Fin H.qA) → (Fin n → Fin H.aA))
    (fB : (Fin n → Fin H.qB) → (Fin n → Fin H.aB)) : ℝ :=
  H.toRatFreeGame.stratVal n fA fB

/-- Classical value `v_n(H)` of the `n`-fold parallel repetition `H^{⊗ n}`. -/
noncomputable def val (H : BoolFreeGame) (n : ℕ) : ℝ := H.toRatFreeGame.val n

/-- Asymptotic root value `r(H) = sup_{n ≥ 1} v_n(H)^{1/n}`. -/
noncomputable def root (H : BoolFreeGame) : ℝ := H.toRatFreeGame.root

end BoolFreeGame

end K2

end
