module

public import K2.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-!
# Mathlib-Only Palomar Audit & Equivalence Suite for `K2.Defs`

This standalone module imports **only** `K2.Defs` and narrow `Mathlib.*` modules
(zero `MIPRE` imports, zero `PFR` imports). It formally proves seven Palomar-grade
robustness, equivalence, and non-vacuity theorems certifying that the challenge
statements in `K2.Defs` match every standard textbook formulation without hidden
encoding artifacts or vacuity:

1. **Textbook Joint-Transition DMBC (`JointRationalDMBC`)**:
   defining a two-receiver DMBC directly by a single joint rational transition
   tensor `W_YZ(y, z | x)` with its own canonical `Primcodable` encoding yields
   the identical capacity region (`InJointCapacityRegion W R ↔ InCapacityRegion W.marginals R`),
   and every uncomputability theorem in `K2.Defs` transfers verbatim to `JointRationalDMBC`.
2. **Randomized (Stochastic) Codes (`StochasticCode`)**:
   allowing arbitrary stochastic encoders and decoders does not enlarge
   `CapacityRegion W` (under any joint coupling `W_YZ`).
3. **Exact-Rate Textbook Closure (`StrictlyAchievable`)**:
   `CapacityRegion W = closure { R | StrictlyAchievable W R }` where
   `StrictlyAchievable` uses exact message sizes `(⌈2^{n R₁}⌉, ⌈2^{n R₂}⌉)`.
4. **Geometry of `CapacityRegion W`**:
   compactness (`isCompact_capacityRegion`), convexity via time-sharing
   (`convex_capacityRegion`), and attainment of `SumCapacity W` on `CapacityRegion W`.
5. **Sharp Marton Bounds & Relabeling Invariance**:
   sharp single-letter chain-rule bound `MartonOneUse W ≤ log₂ b + log₂ c`
   (`martonOneUse_le_logb_add_logb`) and invariance under alphabet relabeling
   (`RationalDMBC.martonOneUse_eq_of_equiv`).
6. **Non-Vacuity Benchmark Channels**:
   exact evaluation of `CapacityRegion`, `SumCapacity`, and `MartonOneUse` on the
   1-bit noiseless broadcast channel (`SumCapacity = MartonOneUse = 1`) and the
   2-bit parallel independent channel (`SumCapacity = MartonOneUse = 2`).
7. **Output-Representation Independence, Table-Only Alphabet Algorithm Families &
   core operational audit Challenge Statement**:
   surjectivity of `RatRep.toRat`, equivalence with signed-fraction `ℤ × ℕ` outputs,
   stronger table-only `NoComputableTableOnlyAlphabetAlgorithmFamily`, and the
   `MartonTight` / `MartonOptimalityUndecidable` challenge statement.
-/

namespace K2

open scoped BigOperators Classical

/-! ## Section 1: Textbook Joint-Transition DMBC (`JointRationalDMBC`) -/

/-- Textbook finite rational two-receiver DMBC specified by a single joint
rational stochastic tensor `W_YZ(y, z | x)` with `0 ≤ W_YZ x y z` and
`∑ y, ∑ z, W_YZ x y z = 1`. -/
structure JointRationalDMBC where
  a : ℕ
  b : ℕ
  c : ℕ
  a_pos : 0 < a
  b_pos : 0 < b
  c_pos : 0 < c
  W_YZ : Fin a → Fin b → Fin c → ℚ
  W_YZ_nonneg : ∀ x y z, 0 ≤ W_YZ x y z
  W_YZ_sum_one : ∀ x, ∑ y : Fin b, ∑ z : Fin c, W_YZ x y z = 1

namespace JointRationalDMBC

/-- Induced marginal `RationalDMBC` of a joint-transition DMBC. -/
def marginals (W : JointRationalDMBC) : RationalDMBC where
  a := W.a
  b := W.b
  c := W.c
  a_pos := W.a_pos
  b_pos := W.b_pos
  c_pos := W.c_pos
  W_Y x y := ∑ z : Fin W.c, W.W_YZ x y z
  W_Z x z := ∑ y : Fin W.b, W.W_YZ x y z
  W_Y_nonneg x y := Finset.sum_nonneg fun z _ => W.W_YZ_nonneg x y z
  W_Z_nonneg x z := Finset.sum_nonneg fun y _ => W.W_YZ_nonneg x y z
  W_Y_sum_one x := W.W_YZ_sum_one x
  W_Z_sum_one x := by rw [Finset.sum_comm]; exact W.W_YZ_sum_one x

/-- Real-valued joint transition probability `W_YZ(y, z | x)`. -/
def prob (W : JointRationalDMBC) (x : Fin W.a) (y : Fin W.b) (z : Fin W.c) : ℝ :=
  (W.W_YZ x y z : ℝ)

lemma prob_nonneg (W : JointRationalDMBC) (x : Fin W.a) (y : Fin W.b) (z : Fin W.c) :
    0 ≤ W.prob x y z :=
  Rat.cast_nonneg.mpr (W.W_YZ_nonneg x y z)

lemma sum_prob_z (W : JointRationalDMBC) (x : Fin W.a) (y : Fin W.b) :
    ∑ z : Fin W.c, W.prob x y z = W.marginals.probY x y := by
  unfold prob marginals RationalDMBC.probY
  push_cast
  rfl

lemma sum_prob_y (W : JointRationalDMBC) (x : Fin W.a) (z : Fin W.c) :
    ∑ y : Fin W.b, W.prob x y z = W.marginals.probZ x z := by
  unfold prob marginals RationalDMBC.probZ
  push_cast
  rfl

/-- `n`-letter memoryless product joint transition law `W_YZ^n(y^n, z^n | x^n)`. -/
def blockProb (W : JointRationalDMBC) (n : ℕ)
    (x : Fin n → Fin W.a) (y : Fin n → Fin W.b) (z : Fin n → Fin W.c) : ℝ :=
  ∏ i : Fin n, W.prob (x i) (y i) (z i)

end JointRationalDMBC

/-- A blocklength-`n` deterministic code for a textbook joint-transition DMBC. -/
structure JointCode (W : JointRationalDMBC) (n A B : ℕ) where
  enc : Fin A → Fin B → (Fin n → Fin W.a)
  decY : (Fin n → Fin W.b) → Fin A
  decZ : (Fin n → Fin W.c) → Fin B

namespace JointCode

/-- Average joint decoding error under the joint transition law `W_YZ^n`. -/
noncomputable def avgJointError {W : JointRationalDMBC} {n A B : ℕ}
    (C : JointCode W n A B) : ℝ :=
  1 - (∑ m₁ : Fin A, ∑ m₂ : Fin B,
      ∑ y : Fin n → Fin W.b, ∑ z : Fin n → Fin W.c,
        if C.decY y = m₁ ∧ C.decZ z = m₂ then W.blockProb n (C.enc m₁ m₂) y z else 0) /
      ((A : ℝ) * (B : ℝ))

/-- Conversion of a `JointCode W` to a `Code W.marginals`. -/
def toMarginalsCode {W : JointRationalDMBC} {n A B : ℕ}
    (C : JointCode W n A B) : Code W.marginals n A B where
  enc := C.enc
  decY := C.decY
  decZ := C.decZ

/-- Conversion of a `Code W.marginals` to a `JointCode W`. -/
def ofMarginalsCode {W : JointRationalDMBC} {n A B : ℕ}
    (C : Code W.marginals n A B) : JointCode W n A B where
  enc := C.enc
  decY := C.decY
  decZ := C.decZ

lemma avgJointError_eq {W : JointRationalDMBC} {n A B : ℕ}
    (C : JointCode W n A B) :
    C.avgJointError = C.toMarginalsCode.avgJointErrorWith W.prob := by
  unfold avgJointError Code.avgJointErrorWith JointRationalDMBC.blockProb blockProbWith
    toMarginalsCode
  rfl

lemma avgJointError_ofMarginalsCode {W : JointRationalDMBC} {n A B : ℕ}
    (C : Code W.marginals n A B) :
    (ofMarginalsCode C).avgJointError = C.avgJointErrorWith W.prob := by
  unfold avgJointError Code.avgJointErrorWith JointRationalDMBC.blockProb blockProbWith
    ofMarginalsCode
  rfl

end JointCode

/-- Vanishing joint average error capacity region directly for `JointRationalDMBC`. -/
def InJointCapacityRegion (W : JointRationalDMBC) (R : ℝ × ℝ) : Prop :=
  0 ≤ R.1 ∧ 0 ≤ R.2 ∧
  ∀ ε : ℝ, 0 < ε →
    ∃ N₀ : ℕ, ∀ n ≥ N₀, 0 < n →
      ∃ (A B : ℕ) (C : JointCode W n A B),
        0 < A ∧ 0 < B ∧
        R.1 - ε ≤ Real.logb 2 (A : ℝ) / (n : ℝ) ∧
        R.2 - ε ≤ Real.logb 2 (B : ℝ) / (n : ℝ) ∧
        C.avgJointError ≤ ε

/-- Capacity region of a textbook joint-transition DMBC. -/
def JointCapacityRegion (W : JointRationalDMBC) : Set (ℝ × ℝ) :=
  { R : ℝ × ℝ | InJointCapacityRegion W R }

/-- Sum capacity of a textbook joint-transition DMBC. -/
noncomputable def JointSumCapacity (W : JointRationalDMBC) : ℝ :=
  sSup { s : ℝ | ∃ R : ℝ × ℝ, InJointCapacityRegion W R ∧ s = R.1 + R.2 }

/-- **Same-Marginals Equivalence for `JointRationalDMBC`**:
the direct joint-channel capacity region equals the marginal-pair capacity region. -/
theorem JointRationalDMBC.inJointCapacityRegion_iff_marginals
    (W : JointRationalDMBC) (R : ℝ × ℝ) :
    InJointCapacityRegion W R ↔ InCapacityRegion W.marginals R := by
  rw [inCapacityRegion_iff_anyCoupling W.marginals R W.prob
    W.prob_nonneg W.sum_prob_z W.sum_prob_y]
  constructor
  · rintro ⟨h1, h2, h⟩
    refine ⟨h1, h2, fun ε hε => ?_⟩
    rcases h ε hε with ⟨N₀, hN⟩
    refine ⟨N₀, fun n hn hpos => ?_⟩
    rcases hN n hn hpos with ⟨A, B, C, hA, hB, hr1, hr2, herr⟩
    exact ⟨A, B, C.toMarginalsCode, hA, hB, hr1, hr2, by rw [← C.avgJointError_eq]; exact herr⟩
  · rintro ⟨h1, h2, h⟩
    refine ⟨h1, h2, fun ε hε => ?_⟩
    rcases h ε hε with ⟨N₀, hN⟩
    refine ⟨N₀, fun n hn hpos => ?_⟩
    rcases hN n hn hpos with ⟨A, B, C, hA, hB, hr1, hr2, herr⟩
    exact ⟨A, B, JointCode.ofMarginalsCode C, hA, hB, hr1, hr2,
      by rw [JointCode.avgJointError_ofMarginalsCode]; exact herr⟩

theorem JointRationalDMBC.jointSumCapacity_eq_marginals (W : JointRationalDMBC) :
    JointSumCapacity W = SumCapacity W.marginals := by
  unfold JointSumCapacity SumCapacity
  congr 1; ext s
  exact exists_congr fun R => and_congr_left fun _ =>
    W.inJointCapacityRegion_iff_marginals R

/-- Raw canonical encoding type for `JointRationalDMBC`:
`(a, b, c, flatW_YZ)` in row-major order over `Fin a × (Fin b × Fin c)`. -/
abbrev RawJointDMBC := ℕ × ℕ × ℕ × List (ℕ × ℕ)

/-- Boolean validity check for canonical raw joint-transition DMBCs. -/
def isValidRawJointDMBCBool (t : RawJointDMBC) : Bool :=
  decide (0 < t.1) &&
  decide (0 < t.2.1) &&
  decide (0 < t.2.2.1) &&
  decide (t.2.2.2.length = t.1 * (t.2.1 * t.2.2.1)) &&
  allEntriesValidBool t.2.2.2 &&
  allRowsSumOneBool t.1 (t.2.1 * t.2.2.1) t.2.2.2

/-- Validity predicate for canonical raw joint-transition DMBCs. -/
def IsValidRawJointDMBC (t : RawJointDMBC) : Prop :=
  isValidRawJointDMBCBool t = true

instance : DecidablePred IsValidRawJointDMBC := fun t =>
  inferInstanceAs (Decidable (isValidRawJointDMBCBool t = true))

lemma primrec_isValidRawJointDMBCBool : Primrec isValidRawJointDMBCBool := by
  have ha : Primrec (fun t : RawJointDMBC => t.1) := Primrec.fst
  have hb : Primrec (fun t : RawJointDMBC => t.2.1) := Primrec.fst.comp Primrec.snd
  have hc : Primrec (fun t : RawJointDMBC => t.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hl : Primrec (fun t : RawJointDMBC => t.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hbc : Primrec (fun t : RawJointDMBC => t.2.1 * t.2.2.1) := Primrec.nat_mul.comp hb hc
  have pA : Primrec (fun t : RawJointDMBC => decide (0 < t.1)) :=
    primrec_decide (Primrec.nat_lt.comp (Primrec.const 0) ha)
  have pB : Primrec (fun t : RawJointDMBC => decide (0 < t.2.1)) :=
    primrec_decide (Primrec.nat_lt.comp (Primrec.const 0) hb)
  have pC : Primrec (fun t : RawJointDMBC => decide (0 < t.2.2.1)) :=
    primrec_decide (Primrec.nat_lt.comp (Primrec.const 0) hc)
  have pL : Primrec (fun t : RawJointDMBC => decide (t.2.2.2.length = t.1 * (t.2.1 * t.2.2.1))) :=
    primrec_decide (Primrec.eq.comp (Primrec.list_length.comp hl) (Primrec.nat_mul.comp ha hbc))
  have pV : Primrec (fun t : RawJointDMBC => allEntriesValidBool t.2.2.2) :=
    primrec_allEntriesValidBool.comp hl
  have pS : Primrec (fun t : RawJointDMBC => allRowsSumOneBool t.1 (t.2.1 * t.2.2.1) t.2.2.2) :=
    primrec_allRowsSumOneBool.comp (ha.pair (hbc.pair hl))
  exact Primrec.and.comp
    (Primrec.and.comp
      (Primrec.and.comp
        (Primrec.and.comp (Primrec.and.comp pA pB) pC) pL) pV) pS

lemma primrecPred_isValidRawJointDMBC : PrimrecPred IsValidRawJointDMBC :=
  Primrec.eq.comp primrec_isValidRawJointDMBCBool (Primrec.const true)

/-- Canonical raw representation of a `JointRationalDMBC`. -/
def JointRationalDMBC.toRaw (W : JointRationalDMBC) : RawJointDMBC :=
  (W.a, W.b, W.c,
    List.ofFn (fun k : Fin (W.a * (W.b * W.c)) =>
      let p := finProdFinEquiv.symm k
      let q := finProdFinEquiv.symm p.2
      ratToPair (W.W_YZ p.1 q.1 q.2)))

lemma drop_take_matrix {α : Type*} {a m : ℕ} (l : List α)
    (hlen : l.length = a * m) (i : Fin a) :
    (l.drop (i.1 * m)).take m =
      List.ofFn (fun j : Fin m =>
        l[(finProdFinEquiv (i, j) : Fin (a * m)).1]'(by
          rw [hlen]; exact (finProdFinEquiv (i, j)).2)) := by
  have h1 : ((l.drop (i.1 * m)).take m).length = m := by
    rw [List.length_take, List.length_drop, hlen]
    have hmul : (i.1 + 1) * m ≤ a * m := Nat.mul_le_mul_right m i.2
    rw [Nat.add_mul, one_mul] at hmul
    omega
  refine List.ext_getElem (by rw [h1, List.length_ofFn]) fun n hn1 hn2 => ?_
  rw [List.length_ofFn] at hn2
  rw [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
  congr 1
  simp [finProdFinEquiv]
  ring

lemma JointRationalDMBC.isValid_toRaw (W : JointRationalDMBC) :
    IsValidRawJointDMBC W.toRaw := by
  unfold IsValidRawJointDMBC isValidRawJointDMBCBool JointRationalDMBC.toRaw
  let l := List.ofFn (fun k : Fin (W.a * (W.b * W.c)) =>
    let p := finProdFinEquiv.symm k
    let q := finProdFinEquiv.symm p.2
    ratToPair (W.W_YZ p.1 q.1 q.2))
  have hlen : l.length = W.a * (W.b * W.c) := List.length_ofFn
  have hval : allEntriesValidBool l = true := by
    rw [allEntriesValidBool_eq_true_iff]
    intro p hp
    rcases List.mem_ofFn.mp hp with ⟨k, rfl⟩
    exact ratToPair_valid _ (W.W_YZ_nonneg _ _ _)
  have hsum : allRowsSumOneBool W.a (W.b * W.c) l = true := by
    rw [allRowsSumOneBool_eq_true_iff]
    intro i hi
    have hslice : (l.drop (i * (W.b * W.c))).take (W.b * W.c) =
        List.ofFn (fun jk : Fin (W.b * W.c) =>
          let q := finProdFinEquiv.symm jk
          ratToPair (W.W_YZ ⟨i, hi⟩ q.1 q.2)) := by
      rw [drop_take_matrix l hlen ⟨i, hi⟩]
      congr 1; funext jk
      simp only [l, List.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply]
    rw [hslice]
    have hpos : ∀ p ∈ List.ofFn (fun jk : Fin (W.b * W.c) =>
        let q := finProdFinEquiv.symm jk
        ratToPair (W.W_YZ ⟨i, hi⟩ q.1 q.2)), 0 < p.2 := by
      intro p hp
      rcases List.mem_ofFn.mp hp with ⟨jk, rfl⟩
      exact (ratToPair_valid _ (W.W_YZ_nonneg _ _ _)).1
    rw [sumFracList_eq_one_iff _ hpos, List.map_ofFn, List.sum_ofFn]
    have hterm : ∀ jk : Fin (W.b * W.c),
        ((ratToPair (W.W_YZ ⟨i, hi⟩ (finProdFinEquiv.symm jk).1 (finProdFinEquiv.symm jk).2)).1 : ℚ) /
        ((ratToPair (W.W_YZ ⟨i, hi⟩ (finProdFinEquiv.symm jk).1 (finProdFinEquiv.symm jk).2)).2 : ℚ) =
        W.W_YZ ⟨i, hi⟩ (finProdFinEquiv.symm jk).1 (finProdFinEquiv.symm jk).2 := fun jk => by
      have hv := ratToPair_valid _
        (W.W_YZ_nonneg ⟨i, hi⟩ (finProdFinEquiv.symm jk).1 (finProdFinEquiv.symm jk).2)
      rw [← pairToRat_eq_div _ hv.1 hv.2,
        pairToRat_ratToPair _ (W.W_YZ_nonneg _ _ _) hv.1 hv.2]
    calc (∑ jk : Fin (W.b * W.c),
            ((ratToPair (W.W_YZ ⟨i, hi⟩ (finProdFinEquiv.symm jk).1 (finProdFinEquiv.symm jk).2)).1 : ℚ) /
            ((ratToPair (W.W_YZ ⟨i, hi⟩ (finProdFinEquiv.symm jk).1 (finProdFinEquiv.symm jk).2)).2 : ℚ))
        = ∑ jk : Fin (W.b * W.c),
            W.W_YZ ⟨i, hi⟩ (finProdFinEquiv.symm jk).1 (finProdFinEquiv.symm jk).2 :=
          Finset.sum_congr rfl fun jk _ => hterm jk
      _ = ∑ q : Fin W.b × Fin W.c, W.W_YZ ⟨i, hi⟩ q.1 q.2 :=
          Equiv.sum_comp finProdFinEquiv.symm (fun q => W.W_YZ ⟨i, hi⟩ q.1 q.2)
      _ = ∑ y : Fin W.b, ∑ z : Fin W.c, W.W_YZ ⟨i, hi⟩ y z := Fintype.sum_prod_type _
      _ = 1 := W.W_YZ_sum_one ⟨i, hi⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨W.a_pos, W.b_pos⟩, W.c_pos⟩, hlen⟩, hval⟩, hsum⟩

/-- Reconstruct a `JointRationalDMBC` from a valid canonical raw representation. -/
def JointRationalDMBC.ofRaw (t : RawJointDMBC) (ht : IsValidRawJointDMBC t) :
    JointRationalDMBC := by
  have hspec := ht
  unfold IsValidRawJointDMBC isValidRawJointDMBCBool at hspec
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hspec
  rcases hspec with ⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hlen⟩, hval⟩, hsum⟩
  have hval' : ∀ p ∈ t.2.2.2, 0 < p.2 ∧ Nat.Coprime p.1 p.2 :=
    (allEntriesValidBool_eq_true_iff _).mp hval
  have hsum' : ∀ i < t.1,
      (sumFracList ((t.2.2.2.drop (i * (t.2.1 * t.2.2.1))).take (t.2.1 * t.2.2.1))).1 =
      (sumFracList ((t.2.2.2.drop (i * (t.2.1 * t.2.2.1))).take (t.2.1 * t.2.2.1))).2 :=
    (allRowsSumOneBool_eq_true_iff _ _ _).mp hsum
  refine
    { a := t.1
      b := t.2.1
      c := t.2.2.1
      a_pos := ha
      b_pos := hb
      c_pos := hc
      W_YZ := fun x y z =>
        let idx : Fin (t.1 * (t.2.1 * t.2.2.1)) :=
          finProdFinEquiv (x, finProdFinEquiv (y, z))
        let p := t.2.2.2[idx.1]'(by rw [hlen]; exact idx.2)
        have hp := hval' p (List.getElem_mem _)
        pairToRat p hp.1 hp.2
      W_YZ_nonneg := fun x y z => pairToRat_nonneg _ _ _
      W_YZ_sum_one := fun x => ?_ }
  have hslice := drop_take_matrix t.2.2.2 hlen x
  have hpos : ∀ p ∈ (t.2.2.2.drop (x.1 * (t.2.1 * t.2.2.1))).take (t.2.1 * t.2.2.1), 0 < p.2 := by
    intro p hp
    exact (hval' p (List.mem_of_mem_drop (List.mem_of_mem_take hp))).1
  have h1 := (sumFracList_eq_one_iff _ hpos).mp (hsum' x.1 x.2)
  rw [hslice, List.map_ofFn, List.sum_ofFn] at h1
  have h2 : (∑ jk : Fin (t.2.1 * t.2.2.1),
      ((t.2.2.2[(finProdFinEquiv (x, jk) : Fin (t.1 * (t.2.1 * t.2.2.1))).1]'(by
          rw [hlen]; exact (finProdFinEquiv (x, jk)).2)).1 : ℚ) /
      ((t.2.2.2[(finProdFinEquiv (x, jk) : Fin (t.1 * (t.2.1 * t.2.2.1))).1]'(by
          rw [hlen]; exact (finProdFinEquiv (x, jk)).2)).2 : ℚ)) =
      ∑ y : Fin t.2.1, ∑ z : Fin t.2.2.1,
        let idx := finProdFinEquiv (x, finProdFinEquiv (y, z))
        let p := t.2.2.2[idx.1]'(by rw [hlen]; exact idx.2)
        pairToRat p (hval' p (List.getElem_mem _)).1 (hval' p (List.getElem_mem _)).2 := by
    rw [← Equiv.sum_comp finProdFinEquiv]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    exact (pairToRat_eq_div _ _ _).symm
  rw [← h2]
  exact h1

/-- Canonical bijection between `JointRationalDMBC` and valid raw tables. -/
def JointRationalDMBC.equivValidRaw :
    JointRationalDMBC ≃ { t : RawJointDMBC // IsValidRawJointDMBC t } where
  toFun W := ⟨W.toRaw, W.isValid_toRaw⟩
  invFun s := JointRationalDMBC.ofRaw s.1 s.2
  left_inv W := by
    cases W with
    | mk a b c ha hb hc W_YZ hnn hsum =>
      dsimp only [JointRationalDMBC.ofRaw, JointRationalDMBC.toRaw]
      congr 1
      funext x y z
      simp only [List.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply]
      exact pairToRat_ratToPair _ (hnn x y z) _ _
  right_inv s := by
    rcases s with ⟨⟨a, b, c, l⟩, ht⟩
    apply Subtype.ext
    have hspec := ht
    unfold IsValidRawJointDMBC isValidRawJointDMBCBool at hspec
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hspec
    rcases hspec with ⟨⟨⟨⟨⟨_, _⟩, _⟩, hlen⟩, _⟩, _⟩
    dsimp only [JointRationalDMBC.toRaw, JointRationalDMBC.ofRaw]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    refine List.ext_getElem (by rw [List.length_ofFn, hlen]) fun n hn1 hn2 => ?_
    simp only [List.getElem_ofFn, Prod.mk.eta, Equiv.apply_symm_apply]
    exact ratToPair_pairToRat _ _ _

instance instPrimcodableValidRawJointDMBC :
    Primcodable { t : RawJointDMBC // IsValidRawJointDMBC t } :=
  Primcodable.subtype primrecPred_isValidRawJointDMBC

/-- Canonical `Primcodable` instance on textbook `JointRationalDMBC`. -/
instance : Primcodable JointRationalDMBC :=
  Primcodable.ofEquiv _ JointRationalDMBC.equivValidRaw

lemma JointRationalDMBC.primrec_toRaw : Primrec JointRationalDMBC.toRaw :=
  Primrec.subtype_val.comp Primrec.of_equiv

lemma JointRationalDMBC.computable_dims :
    Computable (fun W : JointRationalDMBC => (W.a, W.b, W.c)) := by
  have h : Primrec (fun W : JointRationalDMBC => (W.a, W.b, W.c)) := by
    have hr := JointRationalDMBC.primrec_toRaw
    exact (Primrec.fst.comp hr).pair
      ((Primrec.fst.comp (Primrec.snd.comp hr)).pair
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hr))))
  exact h.to_comp

/-- Product-coupling embedding `RationalDMBC → JointRationalDMBC` given by
`W_YZ(y, z | x) = W_Y(y | x) * W_Z(z | x)`. -/
def RationalDMBC.toJoint (W : RationalDMBC) : JointRationalDMBC where
  a := W.a
  b := W.b
  c := W.c
  a_pos := W.a_pos
  b_pos := W.b_pos
  c_pos := W.c_pos
  W_YZ x y z := W.W_Y x y * W.W_Z x z
  W_YZ_nonneg x y z := mul_nonneg (W.W_Y_nonneg x y) (W.W_Z_nonneg x z)
  W_YZ_sum_one x := by
    calc ∑ y : Fin W.b, ∑ z : Fin W.c, W.W_Y x y * W.W_Z x z
        = ∑ y : Fin W.b, W.W_Y x y * ∑ z : Fin W.c, W.W_Z x z :=
          Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ y : Fin W.b, W.W_Y x y := by
          refine Finset.sum_congr rfl fun y _ => by rw [W.W_Z_sum_one, mul_one]
      _ = 1 := W.W_Y_sum_one x

lemma RationalDMBC.toJoint_marginals (W : RationalDMBC) :
    W.toJoint.marginals = W := by
  cases W with
  | mk a b c ha hb hc W_Y W_Z hYn hZn hYs hZs =>
    dsimp only [RationalDMBC.toJoint, JointRationalDMBC.marginals]
    congr 1
    · funext x y
      rw [← Finset.mul_sum, hZs x, mul_one]
    · funext x z
      rw [← Finset.sum_mul, hYs x, one_mul]

lemma RationalDMBC.inJointCapacityRegion_toJoint_iff (W : RationalDMBC) (R : ℝ × ℝ) :
    InJointCapacityRegion W.toJoint R ↔ InCapacityRegion W R := by
  rw [JointRationalDMBC.inJointCapacityRegion_iff_marginals, W.toJoint_marginals]

lemma RationalDMBC.jointSumCapacity_toJoint (W : RationalDMBC) :
    JointSumCapacity W.toJoint = SumCapacity W := by
  rw [JointRationalDMBC.jointSumCapacity_eq_marginals, W.toJoint_marginals]

/-- Single entry lookup and reduced fraction product for `rawToJoint`. -/
def rawToJointEntry (t : RawDMBC) (k : ℕ) : ℕ × ℕ :=
  let b := t.2.1
  let c := t.2.2.1
  let lY := t.2.2.2.1
  let lZ := t.2.2.2.2
  let x := k / (b * c)
  let rem := k % (b * c)
  let y := rem / c
  let z := rem % c
  let pY := (lY[x * b + y]?).getD (0, 1)
  let pZ := (lZ[x * c + z]?).getD (0, 1)
  reduceFrac (pY.1 * pZ.1, pY.2 * pZ.2)

/-- Raw product-table construction `(a, b, c, lY, lZ) ↦ (a, b, c, flatW_YZ)`. -/
def rawToJoint (t : RawDMBC) : RawJointDMBC :=
  (t.1, t.2.1, t.2.2.1, (List.range (t.1 * (t.2.1 * t.2.2.1))).map (rawToJointEntry t))

lemma primrec_option_getD_pair :
    Primrec (fun o : Option (ℕ × ℕ) => o.getD (0, 1)) := by
  have h : Primrec (fun o : Option (ℕ × ℕ) =>
      Option.casesOn (motive := fun _ => ℕ × ℕ) o (0, 1) (fun x => x)) :=
    Primrec.option_casesOn Primrec.id (Primrec.const (0, 1)) Primrec.snd.to₂
  exact h.of_eq fun o => by cases o <;> rfl

lemma primrec₂_rawToJointEntry : Primrec₂ rawToJointEntry := by
  have hk : Primrec (fun p : RawDMBC × ℕ => p.2) := Primrec.snd
  have hb : Primrec (fun p : RawDMBC × ℕ => p.1.2.1) :=
    (Primrec.fst.comp Primrec.snd).comp Primrec.fst
  have hc : Primrec (fun p : RawDMBC × ℕ => p.1.2.2.1) :=
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp Primrec.fst
  have hbc : Primrec (fun p : RawDMBC × ℕ => p.1.2.1 * p.1.2.2.1) :=
    Primrec.nat_mul.comp hb hc
  have hlY : Primrec (fun p : RawDMBC × ℕ => p.1.2.2.2.1) :=
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp Primrec.fst
  have hlZ : Primrec (fun p : RawDMBC × ℕ => p.1.2.2.2.2) :=
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp Primrec.fst
  have hx := Primrec.nat_div.comp hk hbc
  have hrem := Primrec.nat_mod.comp hk hbc
  have hy := Primrec.nat_div.comp hrem hc
  have hz := Primrec.nat_mod.comp hrem hc
  have hidxY := Primrec.nat_add.comp (Primrec.nat_mul.comp hx hb) hy
  have hidxZ := Primrec.nat_add.comp (Primrec.nat_mul.comp hx hc) hz
  have hpY := primrec_option_getD_pair.comp (Primrec.list_getElem?.comp hlY hidxY)
  have hpZ := primrec_option_getD_pair.comp (Primrec.list_getElem?.comp hlZ hidxZ)
  have hnum := Primrec.nat_mul.comp (Primrec.fst.comp hpY) (Primrec.fst.comp hpZ)
  have hden := Primrec.nat_mul.comp (Primrec.snd.comp hpY) (Primrec.snd.comp hpZ)
  exact (primrec_reduceFrac.comp (hnum.pair hden)).to₂

lemma primrec_rawToJoint : Primrec rawToJoint := by
  have ha : Primrec (fun t : RawDMBC => t.1) := Primrec.fst
  have hb : Primrec (fun t : RawDMBC => t.2.1) := Primrec.fst.comp Primrec.snd
  have hc : Primrec (fun t : RawDMBC => t.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hrange : Primrec (fun t : RawDMBC => List.range (t.1 * (t.2.1 * t.2.2.1))) :=
    Primrec.list_range.comp (Primrec.nat_mul.comp ha (Primrec.nat_mul.comp hb hc))
  exact ha.pair (hb.pair (hc.pair (Primrec.list_map hrange primrec₂_rawToJointEntry)))

lemma RationalDMBC.rawToJoint_toRaw (W : RationalDMBC) :
    rawToJoint W.toRaw = W.toJoint.toRaw := by
  unfold rawToJoint rawToJointEntry RationalDMBC.toRaw JointRationalDMBC.toRaw RationalDMBC.toJoint
  dsimp only
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  refine List.ext_getElem (by simp) fun k hk1 hk2 => ?_
  rw [List.length_ofFn] at hk2
  rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  have hbc_pos : 0 < W.b * W.c := Nat.mul_pos W.b_pos W.c_pos
  set p := finProdFinEquiv.symm (⟨k, hk2⟩ : Fin (W.a * (W.b * W.c)))
  set q := finProdFinEquiv.symm p.2
  have hk_eq : k = (W.b * W.c) * p.1.1 + (W.c * q.1.1 + q.2.1) := by
    have h1 : finProdFinEquiv p = ⟨k, hk2⟩ := Equiv.apply_symm_apply _ _
    have h2 : finProdFinEquiv q = p.2 := Equiv.apply_symm_apply _ _
    have h1v := congrArg Fin.val h1
    have h2v := congrArg Fin.val h2
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk] at h1v h2v
    linarith
  have hrem_lt : W.c * q.1.1 + q.2.1 < W.b * W.c := by
    have h2 : finProdFinEquiv q = p.2 := Equiv.apply_symm_apply _ _
    have h2v := congrArg Fin.val h2
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk] at h2v
    have hlt := p.2.2
    linarith
  have hx_eq : k / (W.b * W.c) = p.1.1 := by
    rw [hk_eq, Nat.mul_add_div hbc_pos, Nat.div_eq_of_lt hrem_lt, add_zero]
  have hrem_eq : k % (W.b * W.c) = W.c * q.1.1 + q.2.1 := by
    rw [hk_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
  have hy_eq : (k % (W.b * W.c)) / W.c = q.1.1 := by
    rw [hrem_eq, Nat.mul_add_div W.c_pos, Nat.div_eq_of_lt q.2.2, add_zero]
  have hz_eq : (k % (W.b * W.c)) % W.c = q.2.1 := by
    rw [hrem_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt q.2.2]
  rw [hx_eq, hy_eq, hz_eq]
  have hltY : p.1.1 * W.b + q.1.1 < W.a * W.b := by
    have h := (finProdFinEquiv (p.1, q.1)).2
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk] at h
    linarith [Nat.mul_comm p.1.1 W.b]
  have hltZ : p.1.1 * W.c + q.2.1 < W.a * W.c := by
    have h := (finProdFinEquiv (p.1, q.2)).2
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk] at h
    linarith [Nat.mul_comm p.1.1 W.c]
  have hgetY :
      (List.ofFn (fun i : Fin (W.a * W.b) =>
        ratToPair (W.W_Y (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)))[
          p.1.1 * W.b + q.1.1]? =
        some (ratToPair (W.W_Y p.1 q.1)) := by
    rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hltY), List.getElem_ofFn]
    have hfin : (⟨p.1.1 * W.b + q.1.1, hltY⟩ : Fin (W.a * W.b)) =
        finProdFinEquiv (p.1, q.1) := by
      ext; simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]; ring
    rw [hfin, Equiv.symm_apply_apply]
  have hgetZ :
      (List.ofFn (fun i : Fin (W.a * W.c) =>
        ratToPair (W.W_Z (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)))[
          p.1.1 * W.c + q.2.1]? =
        some (ratToPair (W.W_Z p.1 q.2)) := by
    rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hltZ), List.getElem_ofFn]
    have hfin : (⟨p.1.1 * W.c + q.2.1, hltZ⟩ : Fin (W.a * W.c)) =
        finProdFinEquiv (p.1, q.2) := by
      ext; simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]; ring
    rw [hfin, Equiv.symm_apply_apply]
  rw [hgetY, hgetZ]
  simp only [Option.getD_some]
  have hvY := ratToPair_valid _ (W.W_Y_nonneg p.1 q.1)
  have hvZ := ratToPair_valid _ (W.W_Z_nonneg p.1 q.2)
  rw [reduceFrac_eq_ratToPair _ _ (Nat.mul_pos hvY.1 hvZ.1)]
  congr 1
  have hqY : ((ratToPair (W.W_Y p.1 q.1)).1 : ℚ) / ((ratToPair (W.W_Y p.1 q.1)).2 : ℚ) =
      W.W_Y p.1 q.1 := by
    rw [← pairToRat_eq_div _ hvY.1 hvY.2,
      pairToRat_ratToPair _ (W.W_Y_nonneg p.1 q.1) hvY.1 hvY.2]
  have hqZ : ((ratToPair (W.W_Z p.1 q.2)).1 : ℚ) / ((ratToPair (W.W_Z p.1 q.2)).2 : ℚ) =
      W.W_Z p.1 q.2 := by
    rw [← pairToRat_eq_div _ hvZ.1 hvZ.2,
      pairToRat_ratToPair _ (W.W_Z_nonneg p.1 q.2) hvZ.1 hvZ.2]
  calc (((ratToPair (W.W_Y p.1 q.1)).1 * (ratToPair (W.W_Z p.1 q.2)).1 : ℕ) : ℚ) /
        (((ratToPair (W.W_Y p.1 q.1)).2 * (ratToPair (W.W_Z p.1 q.2)).2 : ℕ) : ℚ)
      = (((ratToPair (W.W_Y p.1 q.1)).1 : ℚ) / ((ratToPair (W.W_Y p.1 q.1)).2 : ℚ)) *
        (((ratToPair (W.W_Z p.1 q.2)).1 : ℚ) / ((ratToPair (W.W_Z p.1 q.2)).2 : ℚ)) := by
        push_cast; ring
    _ = W.W_Y p.1 q.1 * W.W_Z p.1 q.2 := by rw [hqY, hqZ]

/-- The product-coupling embedding `RationalDMBC.toJoint` is primitive recursive. -/
theorem RationalDMBC.primrec_toJoint : Primrec RationalDMBC.toJoint := by
  have hraw : Primrec (fun W : RationalDMBC => W.toJoint.toRaw) :=
    (primrec_rawToJoint.comp RationalDMBC.primrec_toRaw).of_eq fun W =>
      W.rawToJoint_toRaw
  have hsub : Primrec (fun W : RationalDMBC =>
      (⟨W.toJoint.toRaw, W.toJoint.isValid_toRaw⟩ :
        { t : RawJointDMBC // IsValidRawJointDMBC t })) :=
    Primrec.subtype_mk hraw
  exact (Primrec.of_equiv_symm.comp hsub).of_eq fun W =>
    JointRationalDMBC.equivValidRaw.left_inv W.toJoint

/-- Hausdorff `ℓ∞` approximation of `JointCapacityRegion W`. -/
def ApproximatesJointCapacityRegion (W : JointRationalDMBC)
    (L : List (RatRep × RatRep)) (ε : ℝ) : Prop :=
  (∀ R : ℝ × ℝ, InJointCapacityRegion W R →
    ∃ p ∈ L, |R.1 - p.1.toReal| ≤ ε ∧ |R.2 - p.2.toReal| ≤ ε) ∧
  (∀ p ∈ L,
    ∃ R : ℝ × ℝ, InJointCapacityRegion W R ∧
      |R.1 - p.1.toReal| ≤ ε ∧ |R.2 - p.2.toReal| ≤ ε)

/-- Uncomputability of `JointSumCapacity` for textbook joint-transition DMBCs. -/
def JointSumCapacityUncomputable : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ¬ ∃ f : JointRationalDMBC → RatRep,
      Computable f ∧ ∀ W : JointRationalDMBC, |(f W).toReal - JointSumCapacity W| ≤ ε

/-- Uncomputability of `JointCapacityRegion` for textbook joint-transition DMBCs. -/
def JointCapacityRegionUncomputable : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ¬ ∃ f : JointRationalDMBC → List (RatRep × RatRep),
      Computable f ∧ ∀ W : JointRationalDMBC, ApproximatesJointCapacityRegion W (f W) ε

/-- Nonexistence of a computable alphabet-indexed algorithm family for textbook
joint-transition DMBCs. -/
def JointNoComputableAlphabetAlgorithmFamily : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ¬ ∃ gen : ℕ × ℕ × ℕ → Nat.Partrec.Code,
      Computable gen ∧
      ∀ W : JointRationalDMBC,
        ∃ L : List (RatRep × RatRep),
          Encodable.encode L ∈ (gen (W.a, W.b, W.c)).eval (Encodable.encode W) ∧
          ApproximatesJointCapacityRegion W L ε

theorem jointSumCapacityUncomputable_of_sumCapacityUncomputable
    (h : SumCapacityUncomputable) : JointSumCapacityUncomputable := by
  intro ε hε ⟨f, hf, happrox⟩
  refine h ε hε ⟨fun W => f W.toJoint, hf.comp RationalDMBC.primrec_toJoint.to_comp, fun W => ?_⟩
  rw [← W.jointSumCapacity_toJoint]
  exact happrox W.toJoint

theorem jointCapacityRegionUncomputable_of_capacityRegionUncomputable
    (h : CapacityRegionUncomputable) : JointCapacityRegionUncomputable := by
  intro ε hε ⟨f, hf, happrox⟩
  refine h ε hε ⟨fun W => f W.toJoint, hf.comp RationalDMBC.primrec_toJoint.to_comp, fun W => ?_⟩
  rcases happrox W.toJoint with ⟨h1, h2⟩
  exact ⟨fun R hR => h1 R ((W.inJointCapacityRegion_toJoint_iff R).mpr hR),
    fun p hp => by
      rcases h2 p hp with ⟨R, hR, d1, d2⟩
      exact ⟨R, (W.inJointCapacityRegion_toJoint_iff R).mp hR, d1, d2⟩⟩

theorem jointNoComputableAlphabetAlgorithmFamily_of_capacityRegionUncomputable
    (h : CapacityRegionUncomputable) : JointNoComputableAlphabetAlgorithmFamily := by
  intro ε hε ⟨gen, hgen, hspec⟩
  let f : JointRationalDMBC → List (RatRep × RatRep) := fun W => Classical.choose (hspec W)
  have hf_spec : ∀ W,
      Encodable.encode (f W) ∈ (gen (W.a, W.b, W.c)).eval (Encodable.encode W) ∧
      ApproximatesJointCapacityRegion W (f W) ε :=
    fun W => Classical.choose_spec (hspec W)
  have hpart : Partrec (fun W : JointRationalDMBC =>
      (gen (W.a, W.b, W.c)).eval (Encodable.encode W)) :=
    Nat.Partrec.Code.eval_part.comp (hgen.comp JointRationalDMBC.computable_dims) Computable.encode
  have hf_enc : Computable (fun W : JointRationalDMBC => Encodable.encode (f W)) :=
    Partrec.of_eq_tot hpart (fun W => (hf_spec W).1)
  have hf_comp : Computable f := Computable.encode_iff.mp hf_enc
  exact jointCapacityRegionUncomputable_of_capacityRegionUncomputable h ε hε
    ⟨f, hf_comp, fun W => (hf_spec W).2⟩

/-! ## Section 2: Equivalence with Randomized (Stochastic) Encoders & Decoders -/

/-- A randomized (stochastic) blocklength-`n` code for `W`:
`enc m₁ m₂` is a probability distribution over input words `Fin n → Fin W.a`,
and `decY y`, `decZ z` are probability distributions over decoded messages. -/
structure StochasticCode (W : RationalDMBC) (n A B : ℕ) where
  enc : Fin A → Fin B → (Fin n → Fin W.a) → ℝ
  enc_nonneg : ∀ m₁ m₂ x, 0 ≤ enc m₁ m₂ x
  enc_sum_one : ∀ m₁ m₂, ∑ x : Fin n → Fin W.a, enc m₁ m₂ x = 1
  decY : (Fin n → Fin W.b) → Fin A → ℝ
  decY_nonneg : ∀ y m₁, 0 ≤ decY y m₁
  decY_sum_one : ∀ y, ∑ m₁ : Fin A, decY y m₁ = 1
  decZ : (Fin n → Fin W.c) → Fin B → ℝ
  decZ_nonneg : ∀ z m₂, 0 ≤ decZ z m₂
  decZ_sum_one : ∀ z, ∑ m₂ : Fin B, decZ z m₂ = 1

namespace StochasticCode

/-- Average joint decoding success probability of a stochastic code under any
joint single-letter coupling `W_YZ`. -/
noncomputable def avgJointSuccessWith {W : RationalDMBC} {n A B : ℕ}
    (S : StochasticCode W n A B) (W_YZ : Fin W.a → Fin W.b → Fin W.c → ℝ) : ℝ :=
  ((A * B : ℕ) : ℝ)⁻¹ *
    ∑ m₁ : Fin A, ∑ m₂ : Fin B, ∑ x : Fin n → Fin W.a,
      S.enc m₁ m₂ x *
        ∑ y : Fin n → Fin W.b, ∑ z : Fin n → Fin W.c,
          (∏ i : Fin n, W_YZ (x i) (y i) (z i)) * S.decY y m₁ * S.decZ z m₂

/-- Average joint decoding error of a stochastic code under `W_YZ`. -/
noncomputable def avgJointErrorWith {W : RationalDMBC} {n A B : ℕ}
    (S : StochasticCode W n A B) (W_YZ : Fin W.a → Fin W.b → Fin W.c → ℝ) : ℝ :=
  1 - S.avgJointSuccessWith W_YZ

/-- Average joint decoding error of a stochastic code under the product law of `W`. -/
noncomputable def avgJointError {W : RationalDMBC} {n A B : ℕ}
    (S : StochasticCode W n A B) : ℝ :=
  S.avgJointErrorWith W.probJoint

private lemma weighted_sum_le_max {α : Type*} [Fintype α] [Nonempty α]
    (w f : α → ℝ) (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1) :
    ∃ x₀ : α, ∑ x, w x * f x ≤ f x₀ := by
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨x₀, ?_⟩
  calc ∑ x, w x * f x ≤ ∑ x, w x * f x₀ :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hx₀ x (Finset.mem_univ x)) (hw x)
    _ = (∑ x, w x) * f x₀ := (Finset.sum_mul _ _ _).symm
    _ = f x₀ := by rw [hsum, one_mul]

/-- **Derandomization Theorem**: every stochastic code `S` with `0 < A`, `0 < B`
admits a deterministic code `C : Code W n A B` with no larger average joint
error under *any* nonnegative joint transition law `W_YZ`. -/
theorem exists_deterministic_le_with {W : RationalDMBC} {n A B : ℕ}
    (S : StochasticCode W n A B) (hA : 0 < A) (hB : 0 < B)
    (W_YZ : Fin W.a → Fin W.b → Fin W.c → ℝ) :
    ∃ C : Code W n A B, C.avgJointErrorWith W_YZ ≤ S.avgJointErrorWith W_YZ := by
  have : Nonempty (Fin W.a) := ⟨⟨0, W.a_pos⟩⟩
  have : Nonempty (Fin A) := ⟨⟨0, hA⟩⟩
  have : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
  let bp (x : Fin n → Fin W.a) (y : Fin n → Fin W.b) (z : Fin n → Fin W.c) : ℝ :=
    ∏ i : Fin n, W_YZ (x i) (y i) (z i)
  -- Step 1: Derandomize encoder
  have hstep1 : ∀ m₁ m₂, ∃ x₀ : Fin n → Fin W.a,
      (∑ x, S.enc m₁ m₂ x *
        ∑ y, ∑ z, bp x y z * S.decY y m₁ * S.decZ z m₂) ≤
      ∑ y, ∑ z, bp x₀ y z * S.decY y m₁ * S.decZ z m₂ := fun m₁ m₂ =>
    weighted_sum_le_max (S.enc m₁ m₂)
      (fun x => ∑ y, ∑ z, bp x y z * S.decY y m₁ * S.decZ z m₂)
      (S.enc_nonneg m₁ m₂) (S.enc_sum_one m₁ m₂)
  choose encD hencD using hstep1
  -- Step 2: Derandomize decoder Y
  have hstep2 : ∀ y : Fin n → Fin W.b, ∃ m₁₀ : Fin A,
      (∑ m₁, S.decY y m₁ * ∑ m₂, ∑ z, bp (encD m₁ m₂) y z * S.decZ z m₂) ≤
      ∑ m₂, ∑ z, bp (encD m₁₀ m₂) y z * S.decZ z m₂ := fun y =>
    weighted_sum_le_max (S.decY y)
      (fun m₁ => ∑ m₂, ∑ z, bp (encD m₁ m₂) y z * S.decZ z m₂)
      (S.decY_nonneg y) (S.decY_sum_one y)
  choose decYD hdecYD using hstep2
  -- Step 3: Derandomize decoder Z
  have hstep3 : ∀ z : Fin n → Fin W.c, ∃ m₂₀ : Fin B,
      (∑ m₂, S.decZ z m₂ *
        ∑ y, bp (encD (decYD y) m₂) y z) ≤
      ∑ y, bp (encD (decYD y) m₂₀) y z := fun z =>
    weighted_sum_le_max (S.decZ z)
      (fun m₂ => ∑ y, bp (encD (decYD y) m₂) y z)
      (S.decZ_nonneg z) (S.decZ_sum_one z)
  choose decZD hdecZD using hstep3
  let C : Code W n A B := ⟨encD, decYD, decZD⟩
  refine ⟨C, ?_⟩
  have hAB : (0 : ℝ) ≤ ((A * B : ℕ) : ℝ)⁻¹ := by positivity
  -- Chain the three sum inequalities
  have h1 : (∑ m₁, ∑ m₂, ∑ x, S.enc m₁ m₂ x *
        ∑ y, ∑ z, bp x y z * S.decY y m₁ * S.decZ z m₂) ≤
      ∑ m₁, ∑ m₂, ∑ y, ∑ z, bp (encD m₁ m₂) y z * S.decY y m₁ * S.decZ z m₂ :=
    Finset.sum_le_sum fun m₁ _ => Finset.sum_le_sum fun m₂ _ => hencD m₁ m₂
  have h12_eq : (∑ m₁, ∑ m₂, ∑ y, ∑ z, bp (encD m₁ m₂) y z * S.decY y m₁ * S.decZ z m₂) =
      ∑ y, ∑ m₁, S.decY y m₁ * ∑ m₂, ∑ z, bp (encD m₁ m₂) y z * S.decZ z m₂ := by
    calc (∑ m₁, ∑ m₂, ∑ y, ∑ z, bp (encD m₁ m₂) y z * S.decY y m₁ * S.decZ z m₂)
        = ∑ m₁, ∑ y, ∑ m₂, ∑ z, S.decY y m₁ * (bp (encD m₁ m₂) y z * S.decZ z m₂) := by
          refine Finset.sum_congr rfl fun m₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun m₂ _ =>
            Finset.sum_congr rfl fun z _ => by ring
      _ = ∑ y, ∑ m₁, ∑ m₂, ∑ z, S.decY y m₁ * (bp (encD m₁ m₂) y z * S.decZ z m₂) :=
          Finset.sum_comm
      _ = ∑ y, ∑ m₁, S.decY y m₁ * ∑ m₂, ∑ z, bp (encD m₁ m₂) y z * S.decZ z m₂ := by
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun m₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m₂ _ => (Finset.mul_sum _ _ _).symm
  have h2 : (∑ y, ∑ m₁, S.decY y m₁ * ∑ m₂, ∑ z, bp (encD m₁ m₂) y z * S.decZ z m₂) ≤
      ∑ y, ∑ m₂, ∑ z, bp (encD (decYD y) m₂) y z * S.decZ z m₂ :=
    Finset.sum_le_sum fun y _ => hdecYD y
  have h23_eq : (∑ y, ∑ m₂, ∑ z, bp (encD (decYD y) m₂) y z * S.decZ z m₂) =
      ∑ z, ∑ m₂, S.decZ z m₂ * ∑ y, bp (encD (decYD y) m₂) y z := by
    calc (∑ y, ∑ m₂, ∑ z, bp (encD (decYD y) m₂) y z * S.decZ z m₂)
        = ∑ y, ∑ z, ∑ m₂, S.decZ z m₂ * bp (encD (decYD y) m₂) y z := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun m₂ _ => by ring
      _ = ∑ z, ∑ y, ∑ m₂, S.decZ z m₂ * bp (encD (decYD y) m₂) y z := Finset.sum_comm
      _ = ∑ z, ∑ m₂, ∑ y, S.decZ z m₂ * bp (encD (decYD y) m₂) y z :=
          Finset.sum_congr rfl fun z _ => Finset.sum_comm
      _ = ∑ z, ∑ m₂, S.decZ z m₂ * ∑ y, bp (encD (decYD y) m₂) y z :=
          Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun m₂ _ =>
            (Finset.mul_sum _ _ _).symm
  have h3 : (∑ z, ∑ m₂, S.decZ z m₂ * ∑ y, bp (encD (decYD y) m₂) y z) ≤
      ∑ z, ∑ y, bp (encD (decYD y) (decZD z)) y z :=
    Finset.sum_le_sum fun z _ => hdecZD z
  have hdet_eq : (∑ z, ∑ y, bp (encD (decYD y) (decZD z)) y z) =
      ∑ m₁ : Fin A, ∑ m₂ : Fin B, ∑ y : Fin n → Fin W.b, ∑ z : Fin n → Fin W.c,
        if C.decY y = m₁ ∧ C.decZ z = m₂ then bp (C.enc m₁ m₂) y z else 0 := by
    calc (∑ z, ∑ y, bp (encD (decYD y) (decZD z)) y z)
        = ∑ y, ∑ z, bp (encD (decYD y) (decZD z)) y z := Finset.sum_comm
      _ = ∑ y, ∑ z, ∑ m₁ : Fin A, ∑ m₂ : Fin B,
            if decYD y = m₁ ∧ decZD z = m₂ then bp (encD m₁ m₂) y z else 0 := by
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
          symm
          rw [Finset.sum_eq_single (decYD y)]
          · rw [Finset.sum_eq_single (decZD z)]
            · simp
            · intro m₂ _ hm₂; simp [hm₂.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro m₁ _ hm₁
            refine Finset.sum_eq_zero fun m₂ _ => ?_
            simp [hm₁.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = ∑ m₁, ∑ y, ∑ z, ∑ m₂,
            if decYD y = m₁ ∧ decZD z = m₂ then bp (encD m₁ m₂) y z else 0 := by
          trans ∑ y, ∑ m₁, ∑ z, ∑ m₂,
            if decYD y = m₁ ∧ decZD z = m₂ then bp (encD m₁ m₂) y z else 0
          · exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
          · exact Finset.sum_comm
      _ = ∑ m₁, ∑ m₂, ∑ y, ∑ z,
            if C.decY y = m₁ ∧ C.decZ z = m₂ then bp (C.enc m₁ m₂) y z else 0 := by
          refine Finset.sum_congr rfl fun m₁ _ => ?_
          trans ∑ y, ∑ m₂, ∑ z,
            if decYD y = m₁ ∧ decZD z = m₂ then bp (encD m₁ m₂) y z else 0
          · exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
          · exact Finset.sum_comm
  have htot : (∑ m₁, ∑ m₂, ∑ x, S.enc m₁ m₂ x *
        ∑ y, ∑ z, bp x y z * S.decY y m₁ * S.decZ z m₂) ≤
      ∑ m₁, ∑ m₂, ∑ y, ∑ z,
        if C.decY y = m₁ ∧ C.decZ z = m₂ then bp (C.enc m₁ m₂) y z else 0 := by
    calc _ ≤ _ := h1
      _ = _ := h12_eq
      _ ≤ _ := h2
      _ = _ := h23_eq
      _ ≤ _ := h3
      _ = _ := hdet_eq
  unfold Code.avgJointErrorWith blockProbWith StochasticCode.avgJointErrorWith
    StochasticCode.avgJointSuccessWith
  have hmul := mul_le_mul_of_nonneg_left htot hAB
  simp only [Nat.cast_mul, ← div_eq_inv_mul] at hmul ⊢
  linarith

/-- Specialization of derandomization to the product law `W.probJoint`. -/
theorem exists_deterministic_le {W : RationalDMBC} {n A B : ℕ}
    (S : StochasticCode W n A B) (hA : 0 < A) (hB : 0 < B) :
    ∃ C : Code W n A B, C.avgJointError ≤ S.avgJointError := by
  obtain ⟨C, hC⟩ := S.exists_deterministic_le_with hA hB W.probJoint
  refine ⟨C, ?_⟩
  have heq : C.avgJointError = C.avgJointErrorWith W.probJoint := by
    unfold Code.avgJointError Code.avgJointSuccess Code.jointSuccessProb
      Code.avgJointErrorWith blockProbWith RationalDMBC.blockProbJoint
    simp only [Nat.cast_mul, ← div_eq_inv_mul]
  rw [heq]
  exact hC

/-- Embed any deterministic `Code` as a `StochasticCode`. -/
noncomputable def ofDeterministic {W : RationalDMBC} {n A B : ℕ}
    (C : Code W n A B) : StochasticCode W n A B where
  enc m₁ m₂ x := if x = C.enc m₁ m₂ then 1 else 0
  enc_nonneg _ _ _ := by split_ifs <;> norm_num
  enc_sum_one _ _ := by simp
  decY y m₁ := if C.decY y = m₁ then 1 else 0
  decY_nonneg _ _ := by split_ifs <;> norm_num
  decY_sum_one _ := by simp
  decZ z m₂ := if C.decZ z = m₂ then 1 else 0
  decZ_nonneg _ _ := by split_ifs <;> norm_num
  decZ_sum_one _ := by simp

lemma avgJointError_ofDeterministic {W : RationalDMBC} {n A B : ℕ}
    (C : Code W n A B) :
    (ofDeterministic C).avgJointError = C.avgJointError := by
  unfold avgJointError avgJointErrorWith avgJointSuccessWith ofDeterministic
    Code.avgJointError Code.avgJointSuccess Code.jointSuccessProb
    RationalDMBC.blockProbJoint
  congr 2
  refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  by_cases hy : C.decY y = m₁ <;> by_cases hz : C.decZ z = m₂ <;> simp [hy, hz]

end StochasticCode

/-- Capacity region allowing arbitrary randomized encoders and decoders. -/
def InStochasticCapacityRegion (W : RationalDMBC) (R : ℝ × ℝ) : Prop :=
  0 ≤ R.1 ∧ 0 ≤ R.2 ∧
  ∀ ε : ℝ, 0 < ε →
    ∃ N₀ : ℕ, ∀ n ≥ N₀, 0 < n →
      ∃ (A B : ℕ) (S : StochasticCode W n A B),
        0 < A ∧ 0 < B ∧
        R.1 - ε ≤ Real.logb 2 (A : ℝ) / (n : ℝ) ∧
        R.2 - ε ≤ Real.logb 2 (B : ℝ) / (n : ℝ) ∧
        S.avgJointError ≤ ε

/-- Randomized encoders and decoders yield the exact same capacity region. -/
theorem inStochasticCapacityRegion_iff (W : RationalDMBC) (R : ℝ × ℝ) :
    InStochasticCapacityRegion W R ↔ InCapacityRegion W R := by
  constructor
  · rintro ⟨h1, h2, h⟩
    refine ⟨h1, h2, fun ε hε => ?_⟩
    rcases h ε hε with ⟨N₀, hN⟩
    refine ⟨N₀, fun n hn hpos => ?_⟩
    rcases hN n hn hpos with ⟨A, B, S, hA, hB, hr1, hr2, herr⟩
    rcases S.exists_deterministic_le hA hB with ⟨C, hC⟩
    exact ⟨A, B, C, hA, hB, hr1, hr2, le_trans hC herr⟩
  · rintro ⟨h1, h2, h⟩
    refine ⟨h1, h2, fun ε hε => ?_⟩
    rcases h ε hε with ⟨N₀, hN⟩
    refine ⟨N₀, fun n hn hpos => ?_⟩
    rcases hN n hn hpos with ⟨A, B, C, hA, hB, hr1, hr2, herr⟩
    exact ⟨A, B, StochasticCode.ofDeterministic C, hA, hB, hr1, hr2, by
      rw [StochasticCode.avgJointError_ofDeterministic]; exact herr⟩

/-! ## Section 3: Exact-Rate Textbook Closure Characterization (`StrictlyAchievable`) -/

/-- Textbook exact-rate achievability: there exist codes of message sizes
`(⌈2^{n R₁}⌉, ⌈2^{n R₂}⌉)` with vanishing average joint error. -/
def StrictlyAchievable (W : RationalDMBC) (R : ℝ × ℝ) : Prop :=
  0 ≤ R.1 ∧ 0 ≤ R.2 ∧
  ∀ ε : ℝ, 0 < ε →
    ∃ N₀ : ℕ, ∀ n ≥ N₀, 0 < n →
      ∃ C : Code W n (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R.1)))
                     (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R.2))),
        C.avgJointError ≤ ε

/-- Delete one worst-performing message for receiver 1 without increasing
average joint error. -/
lemma Code.exists_shrink_left_step {W : RationalDMBC} {n A B : ℕ}
    (C : Code W n (A + 1) B) (hA : 0 < A) (hB : 0 < B) :
    ∃ C' : Code W n A B, C'.avgJointError ≤ C.avgJointError := by
  let s₁ : Fin (A + 1) → ℝ := fun m₁ =>
    ∑ m₂ : Fin B, C.successProbY m₁ m₂ * C.successProbZ m₁ m₂
  obtain ⟨mStar, _, hmStar⟩ :=
    Finset.exists_min_image Finset.univ s₁ Finset.univ_nonempty
  let emb : Fin A → Fin (A + 1) := mStar.succAbove
  let ret : Fin (A + 1) → Fin A := fun x =>
    if h : ∃ i : Fin A, emb i = x then Classical.choose h else ⟨0, hA⟩
  have hret : ∀ i : Fin A, ret (emb i) = i := fun i => by
    have hex : ∃ j : Fin A, emb j = emb i := ⟨i, rfl⟩
    simp only [ret, hex, ↓reduceDIte]
    exact Fin.succAbove_right_injective (Classical.choose_spec hex)
  let C' : Code W n A B :=
    { enc := fun i m₂ => C.enc (emb i) m₂
      decY := fun y => ret (C.decY y)
      decZ := C.decZ }
  refine ⟨C', ?_⟩
  have hterm : ∀ i : Fin A, s₁ (emb i) ≤
      ∑ m₂ : Fin B, C'.successProbY i m₂ * C'.successProbZ i m₂ := by
    intro i
    refine Finset.sum_le_sum fun m₂ _ => ?_
    have hZ : C'.successProbZ i m₂ = C.successProbZ (emb i) m₂ := rfl
    have hZnn : 0 ≤ C.successProbZ (emb i) m₂ :=
      Finset.sum_nonneg fun z _ => by
        split_ifs
        · exact Finset.prod_nonneg fun k _ => W.probZ_nonneg _ _
        · exact le_refl 0
    have hY : C.successProbY (emb i) m₂ ≤ C'.successProbY i m₂ := by
      unfold Code.successProbY
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hy : C.decY y = emb i
      · have hy' : C'.decY y = i := by simp [C', hy, hret]
        simp only [hy, hy', ↓reduceIte]
        exact le_refl _
      · simp only [hy, ↓reduceIte]
        split_ifs
        · exact Finset.prod_nonneg fun k _ => W.probY_nonneg _ _
        · exact le_refl 0
    rw [hZ]
    exact mul_le_mul_of_nonneg_right hY hZnn
  have hsum_emb : ∑ i : Fin A, s₁ (emb i) = (∑ m₁ : Fin (A + 1), s₁ m₁) - s₁ mStar := by
    have h := Fin.sum_univ_succAbove s₁ mStar
    linarith
  have hmin_bound : ((A + 1 : ℕ) : ℝ) * s₁ mStar ≤ ∑ m₁ : Fin (A + 1), s₁ m₁ := by
    have h := Finset.sum_le_sum fun m₁ (_ : m₁ ∈ Finset.univ) => hmStar m₁ (Finset.mem_univ m₁)
    simpa [Finset.sum_const, nsmul_eq_mul] using h
  have hApos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA
  have hA1pos : (0 : ℝ) < ((A + 1 : ℕ) : ℝ) := by positivity
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hS : (A : ℝ) * (∑ m₁ : Fin (A + 1), s₁ m₁) ≤
      ((A + 1 : ℕ) : ℝ) * ∑ i : Fin A, s₁ (emb i) := by
    rw [hsum_emb]
    push_cast at hmin_bound ⊢
    nlinarith
  have hS' : (A : ℝ) * (∑ m₁ : Fin (A + 1), s₁ m₁) ≤
      ((A + 1 : ℕ) : ℝ) * ∑ i : Fin A, ∑ m₂ : Fin B, C'.successProbY i m₂ * C'.successProbZ i m₂ :=
    le_trans hS (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm i) (le_of_lt hA1pos))
  have hsucc : C.avgJointSuccess ≤ C'.avgJointSuccess := by
    unfold Code.avgJointSuccess
    simp_rw [Code.jointSuccessProb_eq_mul]
    have hden : (0 : ℝ) < ((A + 1 : ℕ) : ℝ) * (A : ℝ) * (B : ℝ) := by positivity
    have hdiv := div_le_div_of_nonneg_right hS' (le_of_lt hden)
    simp only [Nat.cast_mul, ← div_eq_inv_mul]
    have hL : (A : ℝ) * (∑ m₁ : Fin (A + 1), s₁ m₁) / (((A + 1 : ℕ) : ℝ) * (A : ℝ) * (B : ℝ)) =
        (∑ m₁ : Fin (A + 1), ∑ m₂ : Fin B, C.successProbY m₁ m₂ * C.successProbZ m₁ m₂) /
          (((A + 1 : ℕ) : ℝ) * (B : ℝ)) := by
      dsimp only [s₁]; field_simp
    have hR : ((A + 1 : ℕ) : ℝ) *
          (∑ i : Fin A, ∑ m₂ : Fin B, C'.successProbY i m₂ * C'.successProbZ i m₂) /
          (((A + 1 : ℕ) : ℝ) * (A : ℝ) * (B : ℝ)) =
        (∑ i : Fin A, ∑ m₂ : Fin B, C'.successProbY i m₂ * C'.successProbZ i m₂) /
          ((A : ℝ) * (B : ℝ)) := by
      field_simp
    rw [← hL, ← hR]
    exact hdiv
  unfold Code.avgJointError
  linarith

/-- Delete one worst-performing message for receiver 2 without increasing
average joint error. -/
lemma Code.exists_shrink_right_step {W : RationalDMBC} {n A B : ℕ}
    (C : Code W n A (B + 1)) (hA : 0 < A) (hB : 0 < B) :
    ∃ C' : Code W n A B, C'.avgJointError ≤ C.avgJointError := by
  let s₂ : Fin (B + 1) → ℝ := fun m₂ =>
    ∑ m₁ : Fin A, C.successProbY m₁ m₂ * C.successProbZ m₁ m₂
  obtain ⟨mStar, _, hmStar⟩ :=
    Finset.exists_min_image Finset.univ s₂ Finset.univ_nonempty
  let emb : Fin B → Fin (B + 1) := mStar.succAbove
  let ret : Fin (B + 1) → Fin B := fun x =>
    if h : ∃ j : Fin B, emb j = x then Classical.choose h else ⟨0, hB⟩
  have hret : ∀ j : Fin B, ret (emb j) = j := fun j => by
    have hex : ∃ i : Fin B, emb i = emb j := ⟨j, rfl⟩
    simp only [ret, hex, ↓reduceDIte]
    exact Fin.succAbove_right_injective (Classical.choose_spec hex)
  let C' : Code W n A B :=
    { enc := fun m₁ j => C.enc m₁ (emb j)
      decY := C.decY
      decZ := fun z => ret (C.decZ z) }
  refine ⟨C', ?_⟩
  have hterm : ∀ j : Fin B, s₂ (emb j) ≤
      ∑ m₁ : Fin A, C'.successProbY m₁ j * C'.successProbZ m₁ j := by
    intro j
    refine Finset.sum_le_sum fun m₁ _ => ?_
    have hY : C'.successProbY m₁ j = C.successProbY m₁ (emb j) := rfl
    have hYnn : 0 ≤ C.successProbY m₁ (emb j) :=
      Finset.sum_nonneg fun y _ => by
        split_ifs
        · exact Finset.prod_nonneg fun k _ => W.probY_nonneg _ _
        · exact le_refl 0
    have hZ : C.successProbZ m₁ (emb j) ≤ C'.successProbZ m₁ j := by
      unfold Code.successProbZ
      refine Finset.sum_le_sum fun z _ => ?_
      by_cases hz : C.decZ z = emb j
      · have hz' : C'.decZ z = j := by simp [C', hz, hret]
        simp only [hz, hz', ↓reduceIte]
        exact le_refl _
      · simp only [hz, ↓reduceIte]
        split_ifs
        · exact Finset.prod_nonneg fun k _ => W.probZ_nonneg _ _
        · exact le_refl 0
    rw [hY]
    exact mul_le_mul_of_nonneg_left hZ hYnn
  have hsum_emb : ∑ j : Fin B, s₂ (emb j) = (∑ m₂ : Fin (B + 1), s₂ m₂) - s₂ mStar := by
    have h := Fin.sum_univ_succAbove s₂ mStar
    linarith
  have hmin_bound : ((B + 1 : ℕ) : ℝ) * s₂ mStar ≤ ∑ m₂ : Fin (B + 1), s₂ m₂ := by
    have h := Finset.sum_le_sum fun m₂ (_ : m₂ ∈ Finset.univ) => hmStar m₂ (Finset.mem_univ m₂)
    simpa [Finset.sum_const, nsmul_eq_mul] using h
  have hApos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  have hB1pos : (0 : ℝ) < ((B + 1 : ℕ) : ℝ) := by positivity
  have hS : (B : ℝ) * (∑ m₂ : Fin (B + 1), s₂ m₂) ≤
      ((B + 1 : ℕ) : ℝ) * ∑ j : Fin B, s₂ (emb j) := by
    rw [hsum_emb]
    push_cast at hmin_bound ⊢
    nlinarith
  have hS' : (B : ℝ) * (∑ m₂ : Fin (B + 1), s₂ m₂) ≤
      ((B + 1 : ℕ) : ℝ) * ∑ j : Fin B, ∑ m₁ : Fin A, C'.successProbY m₁ j * C'.successProbZ m₁ j :=
    le_trans hS (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hterm j) (le_of_lt hB1pos))
  have hsucc : C.avgJointSuccess ≤ C'.avgJointSuccess := by
    unfold Code.avgJointSuccess
    simp_rw [Code.jointSuccessProb_eq_mul]
    have hden : (0 : ℝ) < ((B + 1 : ℕ) : ℝ) * (A : ℝ) * (B : ℝ) := by positivity
    have hdiv := div_le_div_of_nonneg_right hS' (le_of_lt hden)
    simp only [Nat.cast_mul, ← div_eq_inv_mul]
    have hL : (B : ℝ) * (∑ m₂ : Fin (B + 1), s₂ m₂) / (((B + 1 : ℕ) : ℝ) * (A : ℝ) * (B : ℝ)) =
        (∑ m₁ : Fin A, ∑ m₂ : Fin (B + 1), C.successProbY m₁ m₂ * C.successProbZ m₁ m₂) /
          ((A : ℝ) * ((B + 1 : ℕ) : ℝ)) := by
      have hcomm : (∑ m₂ : Fin (B + 1), s₂ m₂) =
          ∑ m₁ : Fin A, ∑ m₂ : Fin (B + 1), C.successProbY m₁ m₂ * C.successProbZ m₁ m₂ :=
        Finset.sum_comm
      rw [hcomm]
      field_simp
    have hR : ((B + 1 : ℕ) : ℝ) *
          (∑ j : Fin B, ∑ m₁ : Fin A, C'.successProbY m₁ j * C'.successProbZ m₁ j) /
          (((B + 1 : ℕ) : ℝ) * (A : ℝ) * (B : ℝ)) =
        (∑ m₁ : Fin A, ∑ j : Fin B, C'.successProbY m₁ j * C'.successProbZ m₁ j) /
          ((A : ℝ) * (B : ℝ)) := by
      rw [Finset.sum_comm]
      field_simp
    rw [← hL, ← hR]
    exact hdiv
  unfold Code.avgJointError
  linarith

lemma Code.exists_shrink_left {W : RationalDMBC} {n A A' B : ℕ}
    (C : Code W n A B) (hA' : 0 < A') (hle : A' ≤ A) (hB : 0 < B) :
    ∃ C' : Code W n A' B, C'.avgJointError ≤ C.avgJointError := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => exact ⟨C, le_refl _⟩
  | succ d ih =>
    have hd : 0 < A' + d := Nat.add_pos_left hA' d
    obtain ⟨C₁, hC₁⟩ := C.exists_shrink_left_step hd hB
    obtain ⟨C', hC'⟩ := ih C₁
    exact ⟨C', le_trans hC' hC₁⟩

lemma Code.exists_shrink_right {W : RationalDMBC} {n A B B' : ℕ}
    (C : Code W n A B) (hA : 0 < A) (hB' : 0 < B') (hle : B' ≤ B) :
    ∃ C' : Code W n A B', C'.avgJointError ≤ C.avgJointError := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => exact ⟨C, le_refl _⟩
  | succ d ih =>
    have hd : 0 < B' + d := Nat.add_pos_left hB' d
    obtain ⟨C₁, hC₁⟩ := C.exists_shrink_right_step hA hd
    obtain ⟨C', hC'⟩ := ih C₁
    exact ⟨C', le_trans hC' hC₁⟩

lemma Code.exists_shrink {W : RationalDMBC} {n A A' B B' : ℕ}
    (C : Code W n A B) (hA' : 0 < A') (hleA : A' ≤ A) (hB' : 0 < B') (hleB : B' ≤ B) :
    ∃ C' : Code W n A' B', C'.avgJointError ≤ C.avgJointError := by
  have hB : 0 < B := lt_of_lt_of_le hB' hleB
  obtain ⟨C₁, hC₁⟩ := C.exists_shrink_left hA' hleA hB
  obtain ⟨C', hC'⟩ := C₁.exists_shrink_right hA' hB' hleB
  exact ⟨C', le_trans hC' hC₁⟩

lemma strictlyAchievable_imp_inCapacityRegion {W : RationalDMBC} {R : ℝ × ℝ}
    (hR : StrictlyAchievable W R) : InCapacityRegion W R := by
  rcases hR with ⟨h1, h2, h⟩
  refine ⟨h1, h2, fun ε hε => ?_⟩
  rcases h ε hε with ⟨N₀, hN⟩
  refine ⟨N₀, fun n hn hpos => ?_⟩
  rcases hN n hn hpos with ⟨C, herr⟩
  let A := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R.1))
  let B := Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R.2))
  have h2A : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * R.1) := by positivity
  have h2B : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * R.2) := by positivity
  have hA : 0 < A := Nat.ceil_pos.mpr h2A
  have hB : 0 < B := Nat.ceil_pos.mpr h2B
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hpos
  have hlogA : R.1 ≤ Real.logb 2 (A : ℝ) / (n : ℝ) := by
    rw [le_div_iff₀ hnpos]
    have hle : (2 : ℝ) ^ ((n : ℝ) * R.1) ≤ (A : ℝ) := Nat.le_ceil _
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) h2A hle
    rw [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at hlog
    linarith
  have hlogB : R.2 ≤ Real.logb 2 (B : ℝ) / (n : ℝ) := by
    rw [le_div_iff₀ hnpos]
    have hle : (2 : ℝ) ^ ((n : ℝ) * R.2) ≤ (B : ℝ) := Nat.le_ceil _
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) h2B hle
    rw [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at hlog
    linarith
  exact ⟨A, B, C, hA, hB, by linarith, by linarith, herr⟩

private lemma ceil_two_rpow_le_of_logb {r δ : ℝ} {n A : ℕ}
    (hr : 0 ≤ r) (hδ : 0 < δ) (hn : 0 < n) (hA : 0 < A)
    (hn_big : 2 / δ ≤ (n : ℝ))
    (hlog : r + δ / 2 ≤ Real.logb 2 (A : ℝ) / (n : ℝ)) :
    Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r)) ≤ A := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hApos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA
  have hlog' : (n : ℝ) * r + (n : ℝ) * (δ / 2) ≤ Real.logb 2 (A : ℝ) := by
    have := (le_div_iff₀ hnpos).mp hlog
    linarith
  have hpow : (2 : ℝ) ^ ((n : ℝ) * r + (n : ℝ) * (δ / 2)) ≤ (A : ℝ) := by
    have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog'
    rwa [Real.rpow_logb (by norm_num) (by norm_num) hApos] at h1
  have hge1 : (1 : ℝ) ≤ (n : ℝ) * (δ / 2) := by
    have := mul_le_mul_of_nonneg_right hn_big (by linarith : (0 : ℝ) ≤ δ / 2)
    have h2 : (2 / δ) * (δ / 2) = 1 := by field_simp
    linarith
  have h2ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (δ / 2)) := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ ((n : ℝ) * (δ / 2)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hge1
  have h2r_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * r) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (le_of_lt hnpos) hr)
  have hprod : (2 : ℝ) ^ ((n : ℝ) * r) + 1 ≤ (A : ℝ) := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hpow
    nlinarith
  have hceil : (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r)) : ℝ) < (2 : ℝ) ^ ((n : ℝ) * r) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hlt : (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * r)) : ℝ) < (A : ℝ) := lt_of_lt_of_le hceil hprod
  exact le_of_lt (by exact_mod_cast hlt)

/-- **Exact-Rate Textbook Closure Theorem**:
`CapacityRegion W` is literally the topological closure of the set of
`StrictlyAchievable` rate pairs using exact message sizes `(⌈2^{n R₁}⌉, ⌈2^{n R₂}⌉)`. -/
theorem capacityRegion_eq_closure_strictlyAchievable (W : RationalDMBC) :
    CapacityRegion W = closure { R : ℝ × ℝ | StrictlyAchievable W R } := by
  apply Set.Subset.antisymm
  · intro R hR
    rw [Metric.mem_closure_iff]
    intro δ hδ
    let R' : ℝ × ℝ := (max 0 (R.1 - δ / 2), max 0 (R.2 - δ / 2))
    refine ⟨R', ?_, ?_⟩
    · refine ⟨le_max_left _ _, le_max_left _ _, fun ε hε => ?_⟩
      let η : ℝ := min ε (δ / 4)
      have hη : 0 < η := lt_min hε (by linarith)
      rcases hR.2.2 η hη with ⟨N₀, hN⟩
      let N₁ : ℕ := max N₀ (Nat.ceil (4 / δ))
      refine ⟨N₁, fun n hn hpos => ?_⟩
      rcases hN n (le_trans (le_max_left _ _) hn) hpos with ⟨A, B, C, hA, hB, hr1, hr2, herr⟩
      have hn_big : 4 / δ ≤ (n : ℝ) :=
        le_trans (Nat.le_ceil (4 / δ)) (by exact_mod_cast le_trans (le_max_right _ _) hn)
      have hA_le : Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R'.1)) ≤ A := by
        by_cases h0 : R.1 ≤ δ / 2
        · have hR'1 : R'.1 = 0 := max_eq_left (by linarith)
          rw [hR'1]
          simpa using (Nat.succ_le_of_lt hA)
        · push Not at h0
          have hR'1 : R'.1 = R.1 - δ / 2 := max_eq_right (by linarith)
          have hlog : R'.1 + (δ / 2) / 2 ≤ Real.logb 2 (A : ℝ) / (n : ℝ) := by
            have hη2 : η ≤ δ / 4 := min_le_right _ _
            linarith
          have hn2 : 2 / (δ / 2) ≤ (n : ℝ) := by linarith
          exact ceil_two_rpow_le_of_logb (le_max_left _ _) (by linarith) hpos hA hn2 hlog
      have hB_le : Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R'.2)) ≤ B := by
        by_cases h0 : R.2 ≤ δ / 2
        · have hR'2 : R'.2 = 0 := max_eq_left (by linarith)
          rw [hR'2]
          simpa using (Nat.succ_le_of_lt hB)
        · push Not at h0
          have hR'2 : R'.2 = R.2 - δ / 2 := max_eq_right (by linarith)
          have hlog : R'.2 + (δ / 2) / 2 ≤ Real.logb 2 (B : ℝ) / (n : ℝ) := by
            have hη2 : η ≤ δ / 4 := min_le_right _ _
            linarith
          have hn2 : 2 / (δ / 2) ≤ (n : ℝ) := by linarith
          exact ceil_two_rpow_le_of_logb (le_max_left _ _) (by linarith) hpos hB hn2 hlog
      have hA'pos : 0 < Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R'.1)) := Nat.ceil_pos.mpr (by positivity)
      have hB'pos : 0 < Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * R'.2)) := Nat.ceil_pos.mpr (by positivity)
      obtain ⟨C', hC'⟩ := C.exists_shrink hA'pos hA_le hB'pos hB_le
      exact ⟨C', le_trans hC' (le_trans herr (min_le_left _ _))⟩
    · rw [Prod.dist_eq, max_lt_iff]
      have h1 : |R.1 - R'.1| ≤ δ / 2 := by
        dsimp only [R']
        rw [abs_le]
        have hR1 : 0 ≤ R.1 := hR.1
        constructor <;> [skip; skip]
        · have : max 0 (R.1 - δ / 2) ≤ R.1 := max_le hR1 (by linarith)
          linarith
        · have : R.1 - δ / 2 ≤ max 0 (R.1 - δ / 2) := le_max_right _ _
          linarith
      have h2 : |R.2 - R'.2| ≤ δ / 2 := by
        dsimp only [R']
        rw [abs_le]
        have hR2 : 0 ≤ R.2 := hR.2.1
        constructor
        · have : max 0 (R.2 - δ / 2) ≤ R.2 := max_le hR2 (by linarith)
          linarith
        · have : R.2 - δ / 2 ≤ max 0 (R.2 - δ / 2) := le_max_right _ _
          linarith
      rw [Real.dist_eq, Real.dist_eq]
      exact ⟨by linarith, by linarith⟩
  · exact closure_minimal (fun _ hR => strictlyAchievable_imp_inCapacityRegion hR)
      (isClosed_capacityRegion W)

/-! ## Section 4: Geometry of `CapacityRegion W` (Compactness, Convexity, Attainment) -/

/-- `CapacityRegion W` is compact (closed and bounded in `[0, log₂ b] × [0, log₂ c]`). -/
theorem isCompact_capacityRegion (W : RationalDMBC) :
    IsCompact (CapacityRegion W) := by
  have hsub : CapacityRegion W ⊆
      Set.Icc (0 : ℝ) (Real.logb 2 (W.b : ℝ)) ×ˢ Set.Icc (0 : ℝ) (Real.logb 2 (W.c : ℝ)) := by
    intro R hR
    exact ⟨⟨hR.1, inCapacityRegion_le_logb_left hR⟩, ⟨hR.2.1, inCapacityRegion_le_logb_right hR⟩⟩
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (isClosed_capacityRegion W) hsub

/-- The supremum defining `SumCapacity W` is attained by an actual rate pair
`R ∈ CapacityRegion W`. -/
theorem exists_mem_capacityRegion_sum_eq_sumCapacity (W : RationalDMBC) :
    ∃ R : ℝ × ℝ, InCapacityRegion W R ∧ R.1 + R.2 = SumCapacity W := by
  have hne : (CapacityRegion W).Nonempty := ⟨(0, 0), zero_mem_capacityRegion W⟩
  have hcont : Continuous (fun R : ℝ × ℝ => R.1 + R.2) := continuous_fst.add continuous_snd
  obtain ⟨R, hR, hmax⟩ := (isCompact_capacityRegion W).exists_isMaxOn hne hcont.continuousOn
  refine ⟨R, hR, le_antisymm (le_sumCapacity hR) ?_⟩
  refine csSup_le (sumCapacity_nonempty W) ?_
  rintro s ⟨S, hS, rfl⟩
  exact hmax hS

/-- Canonical equivalence splitting a length-`(n₁ + n₂)` vector into a prefix
of length `n₁` and a suffix of length `n₂`. -/
def splitVecEquiv (n₁ n₂ : ℕ) (α : Type*) :
    (Fin (n₁ + n₂) → α) ≃ (Fin n₁ → α) × (Fin n₂ → α) where
  toFun v := (fun i => v ⟨i.1, by omega⟩, fun j => v ⟨n₁ + j.1, by omega⟩)
  invFun p k := if hk : k.1 < n₁ then p.1 ⟨k.1, hk⟩ else p.2 ⟨k.1 - n₁, by omega⟩
  left_inv v := by
    funext k
    by_cases hk : k.1 < n₁
    · simp [hk]
    · simp only [hk, ↓reduceDIte]
      congr 1
      ext
      dsimp only
      omega
  right_inv p := by
    rcases p with ⟨p₁, p₂⟩
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · simp [i.2]
    · have hnot : ¬ (n₁ + j.1 < n₁) := by omega
      simp only [hnot, ↓reduceDIte]
      congr 1
      ext
      dsimp only
      omega

lemma blockProbY_splitVecEquiv_symm {W : RationalDMBC} {n₁ n₂ : ℕ}
    (x₁ : Fin n₁ → Fin W.a) (x₂ : Fin n₂ → Fin W.a)
    (y₁ : Fin n₁ → Fin W.b) (y₂ : Fin n₂ → Fin W.b) :
    W.blockProbY ((splitVecEquiv n₁ n₂ (Fin W.a)).symm (x₁, x₂))
                 ((splitVecEquiv n₁ n₂ (Fin W.b)).symm (y₁, y₂)) =
      W.blockProbY x₁ y₁ * W.blockProbY x₂ y₂ := by
  unfold RationalDMBC.blockProbY
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [splitVecEquiv, Fin.castAdd, i.2]
  · refine Finset.prod_congr rfl fun j _ => ?_
    have hnot : ¬ (n₁ + j.1 < n₁) := by omega
    simp only [splitVecEquiv, Equiv.coe_fn_symm_mk, Fin.val_natAdd, hnot, ↓reduceDIte]
    have hj : (⟨n₁ + j.1 - n₁, by omega⟩ : Fin n₂) = j := by ext; dsimp only; omega
    rw [hj]

lemma blockProbZ_splitVecEquiv_symm {W : RationalDMBC} {n₁ n₂ : ℕ}
    (x₁ : Fin n₁ → Fin W.a) (x₂ : Fin n₂ → Fin W.a)
    (z₁ : Fin n₁ → Fin W.c) (z₂ : Fin n₂ → Fin W.c) :
    W.blockProbZ ((splitVecEquiv n₁ n₂ (Fin W.a)).symm (x₁, x₂))
                 ((splitVecEquiv n₁ n₂ (Fin W.c)).symm (z₁, z₂)) =
      W.blockProbZ x₁ z₁ * W.blockProbZ x₂ z₂ := by
  unfold RationalDMBC.blockProbZ
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp [splitVecEquiv, Fin.castAdd, i.2]
  · refine Finset.prod_congr rfl fun j _ => ?_
    have hnot : ¬ (n₁ + j.1 < n₁) := by omega
    simp only [splitVecEquiv, Equiv.coe_fn_symm_mk, Fin.val_natAdd, hnot, ↓reduceDIte]
    have hj : (⟨n₁ + j.1 - n₁, by omega⟩ : Fin n₂) = j := by ext; dsimp only; omega
    rw [hj]

/-- Time-sharing concatenation of a blocklength-`n₁` code and a blocklength-`n₂`
code into a blocklength-`(n₁ + n₂)` product code. -/
def Code.concat {W : RationalDMBC} {n₁ n₂ A₁ A₂ B₁ B₂ : ℕ}
    (C₁ : Code W n₁ A₁ B₁) (C₂ : Code W n₂ A₂ B₂) :
    Code W (n₁ + n₂) (A₁ * A₂) (B₁ * B₂) where
  enc m₁ m₂ :=
    let a := finProdFinEquiv.symm m₁
    let b := finProdFinEquiv.symm m₂
    (splitVecEquiv n₁ n₂ (Fin W.a)).symm (C₁.enc a.1 b.1, C₂.enc a.2 b.2)
  decY y :=
    let y' := splitVecEquiv n₁ n₂ (Fin W.b) y
    finProdFinEquiv (C₁.decY y'.1, C₂.decY y'.2)
  decZ z :=
    let z' := splitVecEquiv n₁ n₂ (Fin W.c) z
    finProdFinEquiv (C₁.decZ z'.1, C₂.decZ z'.2)

lemma Code.concat_successProbY {W : RationalDMBC} {n₁ n₂ A₁ A₂ B₁ B₂ : ℕ}
    (C₁ : Code W n₁ A₁ B₁) (C₂ : Code W n₂ A₂ B₂)
    (a₁ : Fin A₁) (a₂ : Fin A₂) (b₁ : Fin B₁) (b₂ : Fin B₂) :
    (C₁.concat C₂).successProbY (finProdFinEquiv (a₁, a₂)) (finProdFinEquiv (b₁, b₂)) =
      C₁.successProbY a₁ b₁ * C₂.successProbY a₂ b₂ := by
  unfold Code.successProbY
  rw [← Equiv.sum_comp (splitVecEquiv n₁ n₂ (Fin W.b)).symm, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
  simp only [Code.concat, Equiv.symm_apply_apply, Equiv.apply_symm_apply,
    Equiv.apply_eq_iff_eq, Prod.mk.injEq, blockProbY_splitVecEquiv_symm]
  by_cases h1 : C₁.decY y₁ = a₁ <;> by_cases h2 : C₂.decY y₂ = a₂ <;> simp [h1, h2]

lemma Code.concat_successProbZ {W : RationalDMBC} {n₁ n₂ A₁ A₂ B₁ B₂ : ℕ}
    (C₁ : Code W n₁ A₁ B₁) (C₂ : Code W n₂ A₂ B₂)
    (a₁ : Fin A₁) (a₂ : Fin A₂) (b₁ : Fin B₁) (b₂ : Fin B₂) :
    (C₁.concat C₂).successProbZ (finProdFinEquiv (a₁, a₂)) (finProdFinEquiv (b₁, b₂)) =
      C₁.successProbZ a₁ b₁ * C₂.successProbZ a₂ b₂ := by
  unfold Code.successProbZ
  rw [← Equiv.sum_comp (splitVecEquiv n₁ n₂ (Fin W.c)).symm, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ => ?_
  simp only [Code.concat, Equiv.symm_apply_apply, Equiv.apply_symm_apply,
    Equiv.apply_eq_iff_eq, Prod.mk.injEq, blockProbZ_splitVecEquiv_symm]
  by_cases h1 : C₁.decZ z₁ = b₁ <;> by_cases h2 : C₂.decZ z₂ = b₂ <;> simp [h1, h2]

lemma Code.concat_avgJointSuccess {W : RationalDMBC} {n₁ n₂ A₁ A₂ B₁ B₂ : ℕ}
    (C₁ : Code W n₁ A₁ B₁) (C₂ : Code W n₂ A₂ B₂) :
    (C₁.concat C₂).avgJointSuccess = C₁.avgJointSuccess * C₂.avgJointSuccess := by
  unfold Code.avgJointSuccess
  simp_rw [Code.jointSuccessProb_eq_mul]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  have hinner :
      (∑ a₁ : Fin A₁, ∑ a₂ : Fin A₂, ∑ m₂ : Fin (B₁ * B₂),
          (C₁.concat C₂).successProbY (finProdFinEquiv (a₁, a₂)) m₂ *
          (C₁.concat C₂).successProbZ (finProdFinEquiv (a₁, a₂)) m₂) =
        (∑ a₁ : Fin A₁, ∑ b₁ : Fin B₁, C₁.successProbY a₁ b₁ * C₁.successProbZ a₁ b₁) *
        (∑ a₂ : Fin A₂, ∑ b₂ : Fin B₂, C₂.successProbY a₂ b₂ * C₂.successProbZ a₂ b₂) := by
    have h1 : ∀ a₁ a₂,
        (∑ m₂ : Fin (B₁ * B₂),
          (C₁.concat C₂).successProbY (finProdFinEquiv (a₁, a₂)) m₂ *
          (C₁.concat C₂).successProbZ (finProdFinEquiv (a₁, a₂)) m₂) =
        (∑ b₁ : Fin B₁, C₁.successProbY a₁ b₁ * C₁.successProbZ a₁ b₁) *
        (∑ b₂ : Fin B₂, C₂.successProbY a₂ b₂ * C₂.successProbZ a₂ b₂) := fun a₁ a₂ => by
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
      rw [C₁.concat_successProbY C₂, C₁.concat_successProbZ C₂]
      ring
    simp_rw [h1]
    rw [Finset.sum_mul_sum]
  rw [hinner]
  have hinv : (((A₁ * A₂) * (B₁ * B₂) : ℕ) : ℝ)⁻¹ =
      ((A₁ * B₁ : ℕ) : ℝ)⁻¹ * ((A₂ * B₂ : ℕ) : ℝ)⁻¹ := by
    push_cast
    rw [← mul_inv]
    congr 1
    ring
  rw [hinv]
  ring

lemma Code.concat_avgJointError_le {W : RationalDMBC} {n₁ n₂ A₁ A₂ B₁ B₂ : ℕ}
    (C₁ : Code W n₁ A₁ B₁) (C₂ : Code W n₂ A₂ B₂) :
    (C₁.concat C₂).avgJointError ≤ C₁.avgJointError + C₂.avgJointError := by
  unfold Code.avgJointError
  rw [C₁.concat_avgJointSuccess C₂]
  have h1_le : C₁.avgJointSuccess ≤ 1 :=
    le_trans C₁.avgJointSuccess_le_avgSuccessY C₁.avgSuccessY_le_one
  have h2_le : C₂.avgJointSuccess ≤ 1 :=
    le_trans C₂.avgJointSuccess_le_avgSuccessY C₂.avgSuccessY_le_one
  nlinarith [C₁.avgJointSuccess_nonneg, C₂.avgJointSuccess_nonneg]

/-- Convexity of `CapacityRegion W` by direct block time-sharing. -/
theorem convex_capacityRegion (W : RationalDMBC) :
    Convex ℝ (CapacityRegion W) := by
  intro R hR S hS a b ha hb hab
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith
    simpa [ha0, hb1] using hS
  by_cases hb0 : b = 0
  · have ha1 : a = 1 := by linarith
    simpa [ha1, hb0] using hR
  change InCapacityRegion W (a • R + b • S)
  have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hlt1 : a < 1 := by linarith
  refine ⟨by change 0 ≤ a * R.1 + b * S.1; nlinarith [hR.1, hS.1],
          by change 0 ≤ a * R.2 + b * S.2; nlinarith [hR.2.1, hS.2.1],
          fun ε hε => ?_⟩
  set η : ℝ := ε / 4
  have hη_def : η = ε / 4 := rfl
  have hη : 0 < η := by positivity
  obtain ⟨N₁, hN₁⟩ := hR.2.2 η hη
  obtain ⟨N₂, hN₂⟩ := hS.2.2 η hη
  set M₁ : ℕ := max N₁ 1
  set M₂ : ℕ := max N₂ 1
  set K : ℝ := (R.1 + R.2 + S.1 + S.2 + 2) / (ε / 2)
  set N₀ : ℕ := max (Nat.ceil (((M₁ : ℝ) + 1) / a) + 1)
                    (max (Nat.ceil (((M₂ : ℝ) + 1) / b) + 1) (Nat.ceil K + 1))
  refine ⟨N₀, fun n hn hpos => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hpos
  set n₁ : ℕ := Nat.floor (a * (n : ℝ))
  have hn₁_le_real : (n₁ : ℝ) ≤ a * (n : ℝ) := Nat.floor_le (by positivity)
  have hn₁_gt_real : a * (n : ℝ) - 1 < (n₁ : ℝ) := by
    have := Nat.lt_floor_add_one (a * (n : ℝ))
    linarith
  have hn₁_le : n₁ ≤ n := by
    have : (n₁ : ℝ) ≤ (n : ℝ) := le_trans hn₁_le_real (by nlinarith)
    exact_mod_cast this
  set n₂ : ℕ := n - n₁
  have hnsum : n₁ + n₂ = n := Nat.add_sub_of_le hn₁_le
  have hn₂_real : (n₂ : ℝ) = (n : ℝ) - (n₁ : ℝ) := by
    have : (n₁ : ℝ) + (n₂ : ℝ) = (n : ℝ) := by exact_mod_cast hnsum
    linarith
  have hM₁_le : M₁ ≤ n₁ := by
    have h1 : (((M₁ : ℝ) + 1) / a) ≤ (n : ℝ) := by
      have hc : (((M₁ : ℝ) + 1) / a) ≤ (Nat.ceil (((M₁ : ℝ) + 1) / a) : ℝ) := Nat.le_ceil _
      have hN : Nat.ceil (((M₁ : ℝ) + 1) / a) + 1 ≤ n := le_trans (le_max_left _ _) hn
      have hN' : (Nat.ceil (((M₁ : ℝ) + 1) / a) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hN
      linarith
    have h2 : (M₁ : ℝ) + 1 ≤ a * (n : ℝ) := by
      have := (div_le_iff₀ hapos).mp h1; linarith
    have h3 : (M₁ : ℝ) ≤ (n₁ : ℝ) := by linarith
    exact_mod_cast h3
  have hM₂_le : M₂ ≤ n₂ := by
    have h1 : (((M₂ : ℝ) + 1) / b) ≤ (n : ℝ) := by
      have hc : (((M₂ : ℝ) + 1) / b) ≤ (Nat.ceil (((M₂ : ℝ) + 1) / b) : ℝ) := Nat.le_ceil _
      have hN : Nat.ceil (((M₂ : ℝ) + 1) / b) + 1 ≤ n :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
      have hN' : (Nat.ceil (((M₂ : ℝ) + 1) / b) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hN
      linarith
    have h2 : (M₂ : ℝ) + 1 ≤ b * (n : ℝ) := by
      have := (div_le_iff₀ hbpos).mp h1; linarith
    have h3 : (M₂ : ℝ) ≤ (n₂ : ℝ) := by nlinarith
    exact_mod_cast h3
  have hn₁_ge_N₁ : N₁ ≤ n₁ := le_trans (le_max_left _ _) hM₁_le
  have hn₁_pos : 0 < n₁ := lt_of_lt_of_le (Nat.succ_pos 0) (le_trans (le_max_right _ _) hM₁_le)
  have hn₂_ge_N₂ : N₂ ≤ n₂ := le_trans (le_max_left _ _) hM₂_le
  have hn₂_pos : 0 < n₂ := lt_of_lt_of_le (Nat.succ_pos 0) (le_trans (le_max_right _ _) hM₂_le)
  obtain ⟨A₁, B₁, C₁, hA₁, hB₁, hr₁1, hr₁2, herr₁⟩ := hN₁ n₁ hn₁_ge_N₁ hn₁_pos
  obtain ⟨A₂, B₂, C₂, hA₂, hB₂, hr₂1, hr₂2, herr₂⟩ := hN₂ n₂ hn₂_ge_N₂ hn₂_pos
  have hK_le : K ≤ (n : ℝ) := by
    have hc : K ≤ (Nat.ceil K : ℝ) := Nat.le_ceil _
    have hN : Nat.ceil K + 1 ≤ n :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have hN' : (Nat.ceil K : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hN
    linarith
  have hK_mul : R.1 + R.2 + S.1 + S.2 + 2 ≤ (ε / 2) * (n : ℝ) := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < ε / 2)).mp hK_le; linarith
  have hn₁_cast_pos : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.mpr hn₁_pos
  have hn₂_cast_pos : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr hn₂_pos
  have hrate1 : (a • R + b • S).1 - ε ≤
      Real.logb 2 ((A₁ * A₂ : ℕ) : ℝ) / ((n₁ + n₂ : ℕ) : ℝ) := by
    have hlog_mul : Real.logb 2 ((A₁ * A₂ : ℕ) : ℝ) =
        Real.logb 2 (A₁ : ℝ) + Real.logb 2 (A₂ : ℝ) := by
      push_cast
      exact Real.logb_mul (Nat.cast_ne_zero.mpr (ne_of_gt hA₁))
        (Nat.cast_ne_zero.mpr (ne_of_gt hA₂))
    have hL1 : (n₁ : ℝ) * (R.1 - ε / 4) ≤ Real.logb 2 (A₁ : ℝ) := by
      have := (le_div_iff₀ hn₁_cast_pos).mp hr₁1; rw [hη_def] at this; linarith
    have hL2 : (n₂ : ℝ) * (S.1 - ε / 4) ≤ Real.logb 2 (A₂ : ℝ) := by
      have := (le_div_iff₀ hn₂_cast_pos).mp hr₂1; rw [hη_def] at this; linarith
    rw [hnsum, le_div_iff₀ hn_pos, hlog_mul]
    change (a * R.1 + b * S.1 - ε) * (n : ℝ) ≤ Real.logb 2 (A₁ : ℝ) + Real.logb 2 (A₂ : ℝ)
    have hbn₂ : b * (n : ℝ) ≤ (n₂ : ℝ) := by nlinarith
    have hS1_mul : b * (n : ℝ) * S.1 ≤ (n₂ : ℝ) * S.1 :=
      mul_le_mul_of_nonneg_right hbn₂ hS.1
    have hR1_mul : (a * (n : ℝ) - 1) * R.1 ≤ (n₁ : ℝ) * R.1 :=
      mul_le_mul_of_nonneg_right (le_of_lt hn₁_gt_real) hR.1
    have hR1_le : R.1 ≤ (ε / 2) * (n : ℝ) := by linarith [hR.2.1, hS.1, hS.2.1]
    have hsum_cast : (n₁ : ℝ) + (n₂ : ℝ) = (n : ℝ) := by exact_mod_cast hnsum
    nlinarith
  have hrate2 : (a • R + b • S).2 - ε ≤
      Real.logb 2 ((B₁ * B₂ : ℕ) : ℝ) / ((n₁ + n₂ : ℕ) : ℝ) := by
    have hlog_mul : Real.logb 2 ((B₁ * B₂ : ℕ) : ℝ) =
        Real.logb 2 (B₁ : ℝ) + Real.logb 2 (B₂ : ℝ) := by
      push_cast
      exact Real.logb_mul (Nat.cast_ne_zero.mpr (ne_of_gt hB₁))
        (Nat.cast_ne_zero.mpr (ne_of_gt hB₂))
    have hL1 : (n₁ : ℝ) * (R.2 - ε / 4) ≤ Real.logb 2 (B₁ : ℝ) := by
      have := (le_div_iff₀ hn₁_cast_pos).mp hr₁2; rw [hη_def] at this; linarith
    have hL2 : (n₂ : ℝ) * (S.2 - ε / 4) ≤ Real.logb 2 (B₂ : ℝ) := by
      have := (le_div_iff₀ hn₂_cast_pos).mp hr₂2; rw [hη_def] at this; linarith
    rw [hnsum, le_div_iff₀ hn_pos, hlog_mul]
    change (a * R.2 + b * S.2 - ε) * (n : ℝ) ≤ Real.logb 2 (B₁ : ℝ) + Real.logb 2 (B₂ : ℝ)
    have hbn₂ : b * (n : ℝ) ≤ (n₂ : ℝ) := by nlinarith
    have hS2_mul : b * (n : ℝ) * S.2 ≤ (n₂ : ℝ) * S.2 :=
      mul_le_mul_of_nonneg_right hbn₂ hS.2.1
    have hR2_mul : (a * (n : ℝ) - 1) * R.2 ≤ (n₁ : ℝ) * R.2 :=
      mul_le_mul_of_nonneg_right (le_of_lt hn₁_gt_real) hR.2.1
    have hR2_le : R.2 ≤ (ε / 2) * (n : ℝ) := by linarith [hR.1, hS.1, hS.2.1]
    have hsum_cast : (n₁ : ℝ) + (n₂ : ℝ) = (n : ℝ) := by exact_mod_cast hnsum
    nlinarith
  have herr_le : (C₁.concat C₂).avgJointError ≤ ε := by
    have := C₁.concat_avgJointError_le C₂
    rw [hη_def] at herr₁ herr₂
    linarith
  rw [← hnsum]
  exact ⟨A₁ * A₂, B₁ * B₂, C₁.concat C₂, Nat.mul_pos hA₁ hA₂, Nat.mul_pos hB₁ hB₂,
    hrate1, hrate2, herr_le⟩

/-! ## Section 5: Sharp Marton Upper Bound & Relabeling Invariance -/

lemma condMutualInfo_le_logb_card {α β γ : Type} [Fintype α] [Fintype β] [Nonempty β]
    [Fintype γ] {p : α × β × γ → ℝ} (hnn : ∀ x, 0 ≤ p x) (hsum : ∑ x, p x = 1) :
    condMutualInfo p ≤ Real.logb 2 (Fintype.card β : ℝ) := by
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
    have hCeq : (fun c : γ => ∑ b : β, pBC (b, c)) =
        (fun c : γ => ∑ a : α, ∑ b : β, p (a, b, c)) := by
      funext c; simp only [pBC]; exact Finset.sum_comm
    rw [hCeq] at hmi_BC
    linarith
  have hB_nn : ∀ b : β, 0 ≤ ∑ c : γ, pBC (b, c) :=
    fun b => Finset.sum_nonneg fun c _ => hpBC_nn (b, c)
  have hB_sum : ∑ b : β, ∑ c : γ, pBC (b, c) = 1 := by
    simpa [Fintype.sum_prod_type] using hpBC_sum
  have hB_le := shannonEntropy_le_logb_card hB_nn hB_sum
  linarith

/-- Sharp single-letter Marton score bound `T.score ≤ log₂ b + log₂ c`, obtained
by telescoping the chain rule `I(Q; Y) + I(U; Y | Q) = I(Q, U; Y) ≤ H(Y) ≤ log₂ b`. -/
theorem MartonTrial.score_le_logb_add_logb {W : RationalDMBC} (T : MartonTrial W) :
    T.score ≤ Real.logb 2 (W.b : ℝ) + Real.logb 2 (W.c : ℝ) := by
  have : Nonempty (Fin W.b) := ⟨⟨0, W.b_pos⟩⟩
  have : Nonempty (Fin W.c) := ⟨⟨0, W.c_pos⟩⟩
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
  -- Chain-rule telescoping: `I(Q; Y) + I(U; Y | Q) ≤ H(Y) ≤ log₂ b`.
  have hchain : mutualInfo T.jointQY + condMutualInfo T.jointUYQ ≤ Real.logb 2 (W.b : ℝ) := by
    unfold mutualInfo condMutualInfo
    have hH_Q : (fun q : Fin T.q => ∑ y : Fin W.b, T.jointQY (q, y)) =
        (fun q : Fin T.q => ∑ u : Fin T.u, ∑ y : Fin W.b, T.jointUYQ (u, y, q)) := by
      funext q
      unfold MartonTrial.jointQY MartonTrial.jointUYQ
      exact Finset.sum_comm
    have hH_YQ : shannonEntropy (fun yq : Fin W.b × Fin T.q => ∑ u : Fin T.u, T.jointUYQ (u, yq.1, yq.2)) =
        shannonEntropy T.jointQY := by
      have heq : (fun yq : Fin W.b × Fin T.q => ∑ u : Fin T.u, T.jointUYQ (u, yq.1, yq.2)) =
          fun yq => T.jointQY (Equiv.prodComm (Fin W.b) (Fin T.q) yq) := by
        funext ⟨y, q⟩; rfl
      rw [heq, shannonEntropy_equiv]
    let eUQ : (Fin T.u × Fin T.q) × Fin W.b ≃ Fin T.u × Fin W.b × Fin T.q :=
      { toFun := fun t => (t.1.1, t.2, t.1.2)
        invFun := fun t => ((t.1, t.2.2), t.2.1)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    have hUQ_le : shannonEntropy (fun uq : Fin T.u × Fin T.q => ∑ y : Fin W.b, T.jointUYQ (uq.1, y, uq.2)) ≤
        shannonEntropy T.jointUYQ := by
      have h := shannonEntropy_fst_le (p := fun t => T.jointUYQ (eUQ t)) (fun t => hUYQ_nn (eUQ t))
      rw [shannonEntropy_equiv eUQ T.jointUYQ] at h
      exact h
    have hY_nn : ∀ y : Fin W.b, 0 ≤ ∑ q : Fin T.q, T.jointQY (q, y) := fun y =>
      Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun u _ =>
        Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun x _ =>
          mul_nonneg (T.pmf_nonneg _) (W.probY_nonneg _ _)
    have hY_sum : ∑ y : Fin W.b, ∑ q : Fin T.q, T.jointQY (q, y) = 1 := by
      have : ∑ y : Fin W.b, ∑ q : Fin T.q, T.jointQY (q, y) = ∑ p, T.jointUYQ p := by
        simp only [Fintype.sum_prod_type]
        calc ∑ y, ∑ q, T.jointQY (q, y)
            = ∑ y, ∑ q, ∑ u, T.jointUYQ (u, y, q) := rfl
          _ = ∑ y, ∑ u, ∑ q, T.jointUYQ (u, y, q) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ u, ∑ y, ∑ q, T.jointUYQ (u, y, q) := Finset.sum_comm
      rw [this, hUYQ_sum]
    have hHY_le := shannonEntropy_le_logb_card hY_nn hY_sum
    rw [Fintype.card_fin] at hHY_le
    rw [hH_Q, hH_YQ]
    linarith
  have hVZQ_le : condMutualInfo T.jointVZQ ≤ Real.logb 2 (W.c : ℝ) := by
    simpa [Fintype.card_fin] using condMutualInfo_le_logb_card hVZQ_nn hVZQ_sum
  have hUVQ_nn' : 0 ≤ condMutualInfo T.jointUVQ := condMutualInfo_nonneg hUVQ_nn
  unfold MartonTrial.score
  have hmin : min (mutualInfo T.jointQY) (mutualInfo T.jointQZ) ≤ mutualInfo T.jointQY :=
    min_le_left _ _
  linarith

/-- Sharp upper bound `MartonOneUse W ≤ log₂ b + log₂ c`. -/
theorem martonOneUse_le_logb_add_logb (W : RationalDMBC) :
    MartonOneUse W ≤ Real.logb 2 (W.b : ℝ) + Real.logb 2 (W.c : ℝ) :=
  csSup_le (martonOneUse_nonempty W) (by rintro r ⟨T, rfl⟩; exact T.score_le_logb_add_logb)

/-- Relabeling invariance of `MartonOneUse`: isomorphic channels have identical
single-letter Marton bounds. -/
theorem RationalDMBC.martonOneUse_eq_of_equiv {W₁ W₂ : RationalDMBC}
    (eX : Fin W₁.a ≃ Fin W₂.a) (eY : Fin W₁.b ≃ Fin W₂.b) (eZ : Fin W₁.c ≃ Fin W₂.c)
    (hY : ∀ x y, W₂.W_Y (eX x) (eY y) = W₁.W_Y x y)
    (hZ : ∀ x z, W₂.W_Z (eX x) (eZ z) = W₁.W_Z x z) :
    MartonOneUse W₁ = MartonOneUse W₂ := by
  have hle : ∀ {V₁ V₂ : RationalDMBC}
      (fX : Fin V₁.a ≃ Fin V₂.a) (fY : Fin V₁.b ≃ Fin V₂.b) (fZ : Fin V₁.c ≃ Fin V₂.c),
      (∀ x y, V₂.W_Y (fX x) (fY y) = V₁.W_Y x y) →
      (∀ x z, V₂.W_Z (fX x) (fZ z) = V₁.W_Z x z) →
      MartonOneUse V₁ ≤ MartonOneUse V₂ := by
    intro V₁ V₂ fX fY fZ hVY hVZ
    refine csSup_le (martonOneUse_nonempty V₁) ?_
    rintro r ⟨T, rfl⟩
    let T' : MartonTrial V₂ :=
      { q := T.q, u := T.u, v := T.v
        q_pos := T.q_pos, u_pos := T.u_pos, v_pos := T.v_pos
        pmf := fun t => T.pmf (t.1, t.2.1, t.2.2.1, fX.symm t.2.2.2)
        pmf_nonneg := fun t => T.pmf_nonneg _
        pmf_sum_one := by
          simp only [Fintype.sum_prod_type]
          have h := T.pmf_sum_one
          simp only [Fintype.sum_prod_type] at h
          rw [← h]
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun u _ =>
            Finset.sum_congr rfl fun v _ => Equiv.sum_comp fX.symm (fun x => T.pmf (q, u, v, x)) }
    have hprobY : ∀ x y, V₂.probY (fX x) (fY y) = V₁.probY x y := fun x y => by
      unfold RationalDMBC.probY; exact_mod_cast hVY x y
    have hprobZ : ∀ x z, V₂.probZ (fX x) (fZ z) = V₁.probZ x z := fun x z => by
      unfold RationalDMBC.probZ; exact_mod_cast hVZ x z
    have hjQY : ∀ q y, T'.jointQY (q, fY y) = T.jointQY (q, y) := fun q y => by
      unfold MartonTrial.jointQY
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rw [← Equiv.sum_comp fX]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [T', hprobY]
    have hjQZ : ∀ q z, T'.jointQZ (q, fZ z) = T.jointQZ (q, z) := fun q z => by
      unfold MartonTrial.jointQZ
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      rw [← Equiv.sum_comp fX]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [T', hprobZ]
    have hjUYQ : ∀ u y q, T'.jointUYQ (u, fY y, q) = T.jointUYQ (u, y, q) := fun u y q => by
      unfold MartonTrial.jointUYQ
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Equiv.sum_comp fX]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [T', hprobY]
    have hjVZQ : ∀ v z q, T'.jointVZQ (v, fZ z, q) = T.jointVZQ (v, z, q) := fun v z q => by
      unfold MartonTrial.jointVZQ
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Equiv.sum_comp fX]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [T', hprobZ]
    have hjUVQ : T'.jointUVQ = T.jointUVQ := by
      funext ⟨u, v, q⟩
      unfold MartonTrial.jointUVQ
      exact Equiv.sum_comp fX.symm (fun x => T.pmf (q, u, v, x))
    have hmiQY : mutualInfo T'.jointQY = mutualInfo T.jointQY := by
      unfold mutualInfo
      have h1 : (fun q => ∑ y', T'.jointQY (q, y')) = fun q => ∑ y, T.jointQY (q, y) := by
        funext q; rw [← Equiv.sum_comp fY]; exact Finset.sum_congr rfl fun y _ => hjQY q y
      have h2 : shannonEntropy (fun y' => ∑ q, T'.jointQY (q, y')) =
          shannonEntropy (fun y => ∑ q, T.jointQY (q, y)) := by
        rw [← shannonEntropy_equiv fY]
        congr 1; funext y; exact Finset.sum_congr rfl fun q _ => hjQY q y
      have h3 : shannonEntropy T'.jointQY = shannonEntropy T.jointQY := by
        rw [← shannonEntropy_equiv ((Equiv.refl (Fin T.q)).prodCongr fY)]
        congr 1; funext ⟨q, y⟩; exact hjQY q y
      rw [h1, h2, h3]
    have hmiQZ : mutualInfo T'.jointQZ = mutualInfo T.jointQZ := by
      unfold mutualInfo
      have h1 : (fun q => ∑ z', T'.jointQZ (q, z')) = fun q => ∑ z, T.jointQZ (q, z) := by
        funext q; rw [← Equiv.sum_comp fZ]; exact Finset.sum_congr rfl fun z _ => hjQZ q z
      have h2 : shannonEntropy (fun z' => ∑ q, T'.jointQZ (q, z')) =
          shannonEntropy (fun z => ∑ q, T.jointQZ (q, z)) := by
        rw [← shannonEntropy_equiv fZ]
        congr 1; funext z; exact Finset.sum_congr rfl fun q _ => hjQZ q z
      have h3 : shannonEntropy T'.jointQZ = shannonEntropy T.jointQZ := by
        rw [← shannonEntropy_equiv ((Equiv.refl (Fin T.q)).prodCongr fZ)]
        congr 1; funext ⟨q, z⟩; exact hjQZ q z
      rw [h1, h2, h3]
    have hcmiUYQ : condMutualInfo T'.jointUYQ = condMutualInfo T.jointUYQ := by
      unfold condMutualInfo
      have h1 : (fun uq : Fin T.u × Fin T.q => ∑ y', T'.jointUYQ (uq.1, y', uq.2)) =
          fun uq => ∑ y, T.jointUYQ (uq.1, y, uq.2) := by
        funext ⟨u, q⟩; rw [← Equiv.sum_comp fY]; exact Finset.sum_congr rfl fun y _ => hjUYQ u y q
      have h2 : shannonEntropy (fun yq : Fin V₂.b × Fin T.q => ∑ u, T'.jointUYQ (u, yq.1, yq.2)) =
          shannonEntropy (fun yq : Fin V₁.b × Fin T.q => ∑ u, T.jointUYQ (u, yq.1, yq.2)) := by
        rw [← shannonEntropy_equiv (fY.prodCongr (Equiv.refl (Fin T.q)))]
        congr 1; funext ⟨y, q⟩; exact Finset.sum_congr rfl fun u _ => hjUYQ u y q
      have h3 : (fun q => ∑ u, ∑ y', T'.jointUYQ (u, y', q)) =
          fun q => ∑ u, ∑ y, T.jointUYQ (u, y, q) := by
        funext q; refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Equiv.sum_comp fY]; exact Finset.sum_congr rfl fun y _ => hjUYQ u y q
      have h4 : shannonEntropy T'.jointUYQ = shannonEntropy T.jointUYQ := by
        rw [← shannonEntropy_equiv
          ((Equiv.refl (Fin T.u)).prodCongr (fY.prodCongr (Equiv.refl (Fin T.q))))]
        congr 1; funext ⟨u, y, q⟩; exact hjUYQ u y q
      rw [h1, h2, h3, h4]
    have hcmiVZQ : condMutualInfo T'.jointVZQ = condMutualInfo T.jointVZQ := by
      unfold condMutualInfo
      have h1 : (fun vq : Fin T.v × Fin T.q => ∑ z', T'.jointVZQ (vq.1, z', vq.2)) =
          fun vq => ∑ z, T.jointVZQ (vq.1, z, vq.2) := by
        funext ⟨v, q⟩; rw [← Equiv.sum_comp fZ]; exact Finset.sum_congr rfl fun z _ => hjVZQ v z q
      have h2 : shannonEntropy (fun zq : Fin V₂.c × Fin T.q => ∑ v, T'.jointVZQ (v, zq.1, zq.2)) =
          shannonEntropy (fun zq : Fin V₁.c × Fin T.q => ∑ v, T.jointVZQ (v, zq.1, zq.2)) := by
        rw [← shannonEntropy_equiv (fZ.prodCongr (Equiv.refl (Fin T.q)))]
        congr 1; funext ⟨z, q⟩; exact Finset.sum_congr rfl fun v _ => hjVZQ v z q
      have h3 : (fun q => ∑ v, ∑ z', T'.jointVZQ (v, z', q)) =
          fun q => ∑ v, ∑ z, T.jointVZQ (v, z, q) := by
        funext q; refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Equiv.sum_comp fZ]; exact Finset.sum_congr rfl fun z _ => hjVZQ v z q
      have h4 : shannonEntropy T'.jointVZQ = shannonEntropy T.jointVZQ := by
        rw [← shannonEntropy_equiv
          ((Equiv.refl (Fin T.v)).prodCongr (fZ.prodCongr (Equiv.refl (Fin T.q))))]
        congr 1; funext ⟨v, z, q⟩; exact hjVZQ v z q
      rw [h1, h2, h3, h4]
    have hscore : T'.score = T.score := by
      unfold MartonTrial.score
      rw [hmiQY, hmiQZ, hcmiUYQ, hcmiVZQ, hjUVQ]
    rw [← hscore]
    exact le_csSup (martonOneUse_bddAbove V₂) ⟨T', rfl⟩
  refine le_antisymm (hle eX eY eZ hY hZ) (hle eX.symm eY.symm eZ.symm ?_ ?_)
  · intro x' y'
    have h := hY (eX.symm x') (eY.symm y')
    simpa using h.symm
  · intro x' z'
    have h := hZ (eX.symm x') (eZ.symm z')
    simpa using h.symm

/-! ## Section 6: Exact Non-Vacuity Benchmark Channels -/

lemma mutualInfo_fin1_fst {β : Type*} [Fintype β]
    {p : Fin 1 × β → ℝ} (hsum : ∑ x, p x = 1) : mutualInfo p = 0 := by
  unfold mutualInfo
  let e1 : Fin 1 × β ≃ β :=
    { toFun := fun t => t.2
      invFun := fun b => (0, b)
      left_inv := fun ⟨a, b⟩ => Prod.ext (Fin.eq_zero a).symm rfl
      right_inv := fun _ => rfl }
  have hH : shannonEntropy p = shannonEntropy (fun b : β => ∑ a : Fin 1, p (a, b)) := by
    rw [← shannonEntropy_equiv e1]
    congr 1
    funext ⟨a, b⟩
    simp [e1, Fin.eq_zero a]
  have hQ : shannonEntropy (fun a : Fin 1 => ∑ b : β, p (a, b)) = 0 := by
    unfold shannonEntropy
    rw [Fin.sum_univ_one]
    dsimp only
    have h1 : ∑ b : β, p (0, b) = 1 := by
      have := hsum
      rw [Fintype.sum_prod_type, Fin.sum_univ_one] at this
      exact this
    rw [h1]
    simp
  linarith

lemma condMutualInfo_fin1_fst {β γ : Type*} [Fintype β] [Fintype γ]
    (p : Fin 1 × β × γ → ℝ) : condMutualInfo p = 0 := by
  unfold condMutualInfo
  let e1 : Fin 1 × γ ≃ γ :=
    { toFun := fun t => t.2
      invFun := fun c => (0, c)
      left_inv := fun ⟨a, c⟩ => Prod.ext (Fin.eq_zero a).symm rfl
      right_inv := fun _ => rfl }
  let e2 : Fin 1 × β × γ ≃ β × γ :=
    { toFun := fun t => t.2
      invFun := fun bc => (0, bc)
      left_inv := fun ⟨a, b, c⟩ => Prod.ext (Fin.eq_zero a).symm rfl
      right_inv := fun _ => rfl }
  have h1 : shannonEntropy (fun ac : Fin 1 × γ => ∑ b : β, p (ac.1, b, ac.2)) =
      shannonEntropy (fun c : γ => ∑ a : Fin 1, ∑ b : β, p (a, b, c)) := by
    rw [← shannonEntropy_equiv e1]
    congr 1
    funext ⟨a, c⟩
    simp [e1, Fin.eq_zero a]
  have h2 : shannonEntropy (fun bc : β × γ => ∑ a : Fin 1, p (a, bc.1, bc.2)) =
      shannonEntropy p := by
    rw [← shannonEntropy_equiv e2]
    congr 1
    funext ⟨a, b, c⟩
    simp [e2, Fin.eq_zero a]
  linarith

/-- Benchmark 1: the noiseless 1-bit broadcast channel (`Y = Z = X ∈ Fin 2`). -/
def noiselessBitChannel : RationalDMBC where
  a := 2
  b := 2
  c := 2
  a_pos := by omega
  b_pos := by omega
  c_pos := by omega
  W_Y x y := if x = y then 1 else 0
  W_Z x z := if x = z then 1 else 0
  W_Y_nonneg _ _ := by split_ifs <;> norm_num
  W_Z_nonneg _ _ := by split_ifs <;> norm_num
  W_Y_sum_one _ := by simp
  W_Z_sum_one _ := by simp

/-- Helper to expand a sum over `Fin k` when `k = 2` even when `k` is a struct projection. -/
lemma sum_fin_eq_two {k : ℕ} (hk : k = 2) (f : Fin k → ℝ) :
    ∑ x : Fin k, f x = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  subst hk
  exact Fin.sum_univ_two f

/-- Explicit alphabet equivalences for `noiselessBitChannel` so equalities remain
syntactically well-typed under `implicit` tactic transparency. -/
def nbCastAB : Fin noiselessBitChannel.a ≃ Fin noiselessBitChannel.b := Equiv.refl (Fin 2)

/-- Explicit alphabet equivalence `a ≃ c` for `noiselessBitChannel`. -/
def nbCastAC : Fin noiselessBitChannel.a ≃ Fin noiselessBitChannel.c := Equiv.refl (Fin 2)

lemma noiselessBitChannel_probY (x : Fin noiselessBitChannel.a) (y : Fin noiselessBitChannel.b) :
    noiselessBitChannel.probY x y = if nbCastAB x = y then 1 else 0 := by
  unfold RationalDMBC.probY noiselessBitChannel
  dsimp only
  split_ifs with h1 h2 h3
  · simp
  · exact absurd h1 h2
  · exact absurd h3 h1
  · simp

lemma noiselessBitChannel_probZ (x : Fin noiselessBitChannel.a) (z : Fin noiselessBitChannel.c) :
    noiselessBitChannel.probZ x z = if nbCastAC x = z then 1 else 0 := by
  unfold RationalDMBC.probZ noiselessBitChannel
  dsimp only
  split_ifs with h1 h2 h3
  · simp
  · exact absurd h1 h2
  · exact absurd h3 h1
  · simp

lemma noiselessBitChannel_blockProbY {n : ℕ}
    (x : Fin n → Fin noiselessBitChannel.a) (y : Fin n → Fin noiselessBitChannel.b) :
    noiselessBitChannel.blockProbY x y = if (fun i => nbCastAB (x i)) = y then 1 else 0 := by
  unfold RationalDMBC.blockProbY
  simp_rw [noiselessBitChannel_probY]
  by_cases h : (fun i => nbCastAB (x i)) = y
  · rw [← h]
    simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ i : Fin n, nbCastAB (x i) ≠ y i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hex with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [hi]

lemma noiselessBitChannel_blockProbZ {n : ℕ}
    (x : Fin n → Fin noiselessBitChannel.a) (z : Fin n → Fin noiselessBitChannel.c) :
    noiselessBitChannel.blockProbZ x z = if (fun i => nbCastAC (x i)) = z then 1 else 0 := by
  unfold RationalDMBC.blockProbZ
  simp_rw [noiselessBitChannel_probZ]
  by_cases h : (fun i => nbCastAC (x i)) = z
  · rw [← h]
    simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ i : Fin n, nbCastAC (x i) ≠ z i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hex with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [hi]

lemma noiselessBitChannel_one_zero : InCapacityRegion noiselessBitChannel (1, 0) := by
  refine ⟨by norm_num, by norm_num, fun ε hε => ⟨1, fun n _ hpos => ?_⟩⟩
  let e : Fin (2 ^ n) ≃ (Fin n → Fin noiselessBitChannel.a) :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; rfl :
      Fintype.card (Fin n → Fin noiselessBitChannel.a) = 2 ^ n)).symm
  let C : Code noiselessBitChannel n (2 ^ n) 1 :=
    { enc := fun m₁ _ => e m₁
      decY := fun y => e.symm (fun i => nbCastAB.symm (y i))
      decZ := fun _ => 0 }
  refine ⟨2 ^ n, 1, C, by positivity, by omega, ?_, ?_, ?_⟩
  · have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hpos)
    have hlog : Real.logb 2 ((2 ^ n : ℕ) : ℝ) / (n : ℝ) = 1 := by
      push_cast
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      field_simp
    linarith
  · simp; linarith
  · have hsucc : C.avgJointSuccess = 1 := by
      unfold Code.avgJointSuccess
      simp_rw [Code.jointSuccessProb_eq_mul]
      have hterm : ∀ (m₁ : Fin (2 ^ n)) (m₂ : Fin 1),
          C.successProbY m₁ m₂ * C.successProbZ m₁ m₂ = 1 := fun m₁ m₂ => by
        have hY : C.successProbY m₁ m₂ = 1 := by
          unfold Code.successProbY
          simp_rw [noiselessBitChannel_blockProbY]
          rw [Finset.sum_eq_single (fun i => nbCastAB (C.enc m₁ m₂ i))]
          · simp [C]
          · intro y _ hy; simp [Ne.symm hy]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hZ : C.successProbZ m₁ m₂ = 1 := by
          unfold Code.successProbZ
          simp_rw [noiselessBitChannel_blockProbZ]
          rw [Finset.sum_eq_single (fun i => nbCastAC (C.enc m₁ m₂ i))]
          · simp [C, Fin.eq_zero m₂]
          · intro z _ hz; simp [Ne.symm hz]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hY, hZ, mul_one]
      simp_rw [hterm]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hpos' : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
      field_simp
      norm_num
    unfold Code.avgJointError
    linarith

lemma noiselessBitChannel_zero_one : InCapacityRegion noiselessBitChannel (0, 1) := by
  refine ⟨by norm_num, by norm_num, fun ε hε => ⟨1, fun n _ hpos => ?_⟩⟩
  let e : Fin (2 ^ n) ≃ (Fin n → Fin noiselessBitChannel.a) :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; rfl :
      Fintype.card (Fin n → Fin noiselessBitChannel.a) = 2 ^ n)).symm
  let C : Code noiselessBitChannel n 1 (2 ^ n) :=
    { enc := fun _ m₂ => e m₂
      decY := fun _ => 0
      decZ := fun z => e.symm (fun i => nbCastAC.symm (z i)) }
  refine ⟨1, 2 ^ n, C, by omega, by positivity, ?_, ?_, ?_⟩
  · simp; linarith
  · have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hpos)
    have hlog : Real.logb 2 ((2 ^ n : ℕ) : ℝ) / (n : ℝ) = 1 := by
      push_cast
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      field_simp
    linarith
  · have hsucc : C.avgJointSuccess = 1 := by
      unfold Code.avgJointSuccess
      simp_rw [Code.jointSuccessProb_eq_mul]
      have hterm : ∀ (m₁ : Fin 1) (m₂ : Fin (2 ^ n)),
          C.successProbY m₁ m₂ * C.successProbZ m₁ m₂ = 1 := fun m₁ m₂ => by
        have hY : C.successProbY m₁ m₂ = 1 := by
          unfold Code.successProbY
          simp_rw [noiselessBitChannel_blockProbY]
          rw [Finset.sum_eq_single (fun i => nbCastAB (C.enc m₁ m₂ i))]
          · simp [C, Fin.eq_zero m₁]
          · intro y _ hy; simp [Ne.symm hy]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hZ : C.successProbZ m₁ m₂ = 1 := by
          unfold Code.successProbZ
          simp_rw [noiselessBitChannel_blockProbZ]
          rw [Finset.sum_eq_single (fun i => nbCastAC (C.enc m₁ m₂ i))]
          · simp [C]
          · intro z _ hz; simp [Ne.symm hz]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hY, hZ, mul_one]
      simp_rw [hterm]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hpos' : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
      field_simp
      norm_num
    unfold Code.avgJointError
    linarith

lemma noiselessBitChannel_sum_le_one {R : ℝ × ℝ}
    (hR : InCapacityRegion noiselessBitChannel R) : R.1 + R.2 ≤ 1 := by
  by_contra hlt
  push Not at hlt
  set δ : ℝ := (R.1 + R.2 - 1) / 4
  have hδ_def : δ = (R.1 + R.2 - 1) / 4 := rfl
  have hδ : 0 < δ := by rw [hδ_def]; linarith
  set ε : ℝ := min δ (1 / 2)
  have hε : 0 < ε := lt_min hδ (by norm_num)
  obtain ⟨N₀, hN⟩ := hR.2.2 ε hε
  set n : ℕ := max N₀ (Nat.ceil (1 / δ) + 1)
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.succ_pos _) (le_max_right _ _)
  obtain ⟨A, B, C, hA, hB, hr1, hr2, herr⟩ := hN n (le_max_left _ _) hn_pos
  have hsucc_ge : (1 / 2 : ℝ) ≤ C.avgJointSuccess := by
    have : ε ≤ 1 / 2 := min_le_right _ _
    unfold Code.avgJointError at herr
    linarith
  -- Elementary counting converse: `C.enc` is injective on correctly decoded pairs.
  let S : Finset (Fin A × Fin B) := Finset.univ.filter fun m =>
    C.decY (fun i => nbCastAB (C.enc m.1 m.2 i)) = m.1 ∧
    C.decZ (fun i => nbCastAC (C.enc m.1 m.2 i)) = m.2
  have hinj : Set.InjOn (fun m : Fin A × Fin B => C.enc m.1 m.2) (S : Set (Fin A × Fin B)) := by
    intro m₁ hm₁ m₂ hm₂ heq
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hm₁ hm₂
    ext
    · have := congrArg (fun x => C.decY (fun i => nbCastAB (x i))) heq
      rw [hm₁.1, hm₂.1] at this
      exact congrArg Fin.val this
    · have := congrArg (fun x => C.decZ (fun i => nbCastAC (x i))) heq
      rw [hm₁.2, hm₂.2] at this
      exact congrArg Fin.val this
  have hcard : S.card ≤ 2 ^ n := by
    have h1 := Finset.card_le_card_of_injOn (fun m : Fin A × Fin B => C.enc m.1 m.2)
      (fun _ _ => Finset.mem_univ _) hinj
    have h2 : (Finset.univ : Finset (Fin n → Fin noiselessBitChannel.a)).card = 2 ^ n := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      rfl
    omega
  have hsucc_eq : C.avgJointSuccess = ((S.card : ℕ) : ℝ) / ((A * B : ℕ) : ℝ) := by
    unfold Code.avgJointSuccess
    simp_rw [Code.jointSuccessProb_eq_mul]
    rw [← div_eq_inv_mul]
    congr 1
    have hprod_sum : (∑ m₁ : Fin A, ∑ m₂ : Fin B, C.successProbY m₁ m₂ * C.successProbZ m₁ m₂) =
        ∑ m : Fin A × Fin B, C.successProbY m.1 m.2 * C.successProbZ m.1 m.2 :=
      (Fintype.sum_prod_type (fun m : Fin A × Fin B =>
        C.successProbY m.1 m.2 * C.successProbZ m.1 m.2)).symm
    rw [hprod_sum]
    have hterm : ∀ m : Fin A × Fin B,
        C.successProbY m.1 m.2 * C.successProbZ m.1 m.2 =
        if m ∈ S then (1 : ℝ) else 0 := fun m => by
      have hY : C.successProbY m.1 m.2 =
          if C.decY (fun i => nbCastAB (C.enc m.1 m.2 i)) = m.1 then 1 else 0 := by
        unfold Code.successProbY
        simp_rw [noiselessBitChannel_blockProbY]
        rw [Finset.sum_eq_single (fun i => nbCastAB (C.enc m.1 m.2 i))]
        · simp
        · intro y _ hy; simp [Ne.symm hy]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hZ : C.successProbZ m.1 m.2 =
          if C.decZ (fun i => nbCastAC (C.enc m.1 m.2 i)) = m.2 then 1 else 0 := by
        unfold Code.successProbZ
        simp_rw [noiselessBitChannel_blockProbZ]
        rw [Finset.sum_eq_single (fun i => nbCastAC (C.enc m.1 m.2 i))]
        · simp
        · intro z _ hz; simp [Ne.symm hz]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hY, hZ]
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hy : C.decY (fun i => nbCastAB (C.enc m.1 m.2 i)) = m.1 <;>
        by_cases hz : C.decZ (fun i => nbCastAC (C.enc m.1 m.2 i)) = m.2 <;> simp [hy, hz]
    simp_rw [hterm]
    simp
  have hABpos : (0 : ℝ) < ((A * B : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hA hB)
  have hAB_le : ((A * B : ℕ) : ℝ) ≤ 2 * ((2 : ℝ) ^ n) := by
    have h1 : (1 / 2 : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) / ((A * B : ℕ) : ℝ) := by
      have hc : ((S.card : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hcard
      calc (1 / 2 : ℝ) ≤ C.avgJointSuccess := hsucc_ge
        _ = ((S.card : ℕ) : ℝ) / ((A * B : ℕ) : ℝ) := hsucc_eq
        _ ≤ ((2 ^ n : ℕ) : ℝ) / ((A * B : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hc (le_of_lt hABpos)
    have h2 := (le_div_iff₀ hABpos).mp h1
    push_cast at h2 ⊢
    linarith
  have hlog : Real.logb 2 (A : ℝ) + Real.logb 2 (B : ℝ) ≤ 1 + (n : ℝ) := by
    have h2 : (1 : ℝ) < 2 := by norm_num
    have hmul := Real.logb_mul (b := 2) (Nat.cast_ne_zero.mpr (ne_of_gt hA))
      (Nat.cast_ne_zero.mpr (ne_of_gt hB))
    have hle := Real.logb_le_logb_of_le h2 hABpos hAB_le
    rw [Nat.cast_mul, hmul] at hle
    rw [Real.logb_mul (by norm_num) (pow_ne_zero n (by norm_num)),
      Real.logb_pow, Real.logb_self_eq_one h2] at hle
    linarith
  have hn_cast_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_real : 1 / δ < (n : ℝ) := by
    have h1 : 1 / δ ≤ (Nat.ceil (1 / δ) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (1 / δ) : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast le_max_right N₀ (Nat.ceil (1 / δ) + 1)
    linarith
  have hinv : 1 / (n : ℝ) < δ := by
    rw [div_lt_iff₀ hn_cast_pos]
    have := (div_lt_iff₀ hδ).mp hn_real
    linarith
  have hsum_div : Real.logb 2 (A : ℝ) / (n : ℝ) + Real.logb 2 (B : ℝ) / (n : ℝ) ≤
      1 + 1 / (n : ℝ) := by
    rw [← add_div, div_le_iff₀ hn_cast_pos]
    have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_cast_pos
    calc Real.logb 2 (A : ℝ) + Real.logb 2 (B : ℝ)
        ≤ 1 + (n : ℝ) := hlog
      _ = (1 + 1 / (n : ℝ)) * (n : ℝ) := by field_simp; ring
  have hεδ : ε ≤ δ := min_le_left _ _
  linarith

/-- Exact capacity region of the 1-bit noiseless broadcast channel. -/
theorem noiselessBitChannel_capacityRegion :
    CapacityRegion noiselessBitChannel = { R : ℝ × ℝ | 0 ≤ R.1 ∧ 0 ≤ R.2 ∧ R.1 + R.2 ≤ 1 } := by
  ext R
  constructor
  · intro hR
    exact ⟨hR.1, hR.2.1, noiselessBitChannel_sum_le_one hR⟩
  · rintro ⟨h1, h2, hsum⟩
    have hconv : InCapacityRegion noiselessBitChannel (R.1 • (1, 0) + (1 - R.1) • (0, 1)) :=
      convex_capacityRegion noiselessBitChannel
        noiselessBitChannel_one_zero noiselessBitChannel_zero_one
        h1 (by linarith) (by ring)
    have hpt : R.1 • ((1 : ℝ), (0 : ℝ)) + (1 - R.1) • ((0 : ℝ), (1 : ℝ)) = (R.1, 1 - R.1) := by
      ext <;> simp
    rw [hpt] at hconv
    exact inCapacityRegion_downward hconv h1 h2 (le_refl _) (by linarith)

/-- Exact sum capacity of the 1-bit noiseless broadcast channel: `C_Σ = 1`. -/
theorem noiselessBitChannel_sumCapacity : SumCapacity noiselessBitChannel = 1 := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (sumCapacity_nonempty _) ?_
    rintro s ⟨R, hR, rfl⟩
    exact noiselessBitChannel_sum_le_one hR
  · have h := le_sumCapacity noiselessBitChannel_one_zero
    linarith

/-- Exact single-letter Marton bound of the 1-bit noiseless broadcast channel: `M₁ = 1`. -/
theorem noiselessBitChannel_martonOneUse : MartonOneUse noiselessBitChannel = 1 := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (martonOneUse_nonempty _) ?_
    rintro r ⟨T, rfl⟩
    -- Exact algebraic identity: `T.score ≤ H(X) - I(U; V | X, Q) - H(X | U, V, Q) ≤ H(X) ≤ 1`.
    have hjQY : ∀ (q : Fin T.q) (y : Fin noiselessBitChannel.b),
        T.jointQY (q, y) = ∑ u, ∑ v, T.pmf (q, u, v, nbCastAB.symm y) := fun q y => by
      unfold MartonTrial.jointQY
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      simp_rw [noiselessBitChannel_probY]
      rw [Finset.sum_eq_single (nbCastAB.symm y)]
      · simp
      · intro x _ hx
        have hne : nbCastAB x ≠ y := fun h => hx (nbCastAB.injective (h.trans (nbCastAB.apply_symm_apply y).symm))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hjUYQ : ∀ (u : Fin T.u) (y : Fin noiselessBitChannel.b) (q : Fin T.q),
        T.jointUYQ (u, y, q) = ∑ v, T.pmf (q, u, v, nbCastAB.symm y) := fun u y q => by
      unfold MartonTrial.jointUYQ
      refine Finset.sum_congr rfl fun v _ => ?_
      simp_rw [noiselessBitChannel_probY]
      rw [Finset.sum_eq_single (nbCastAB.symm y)]
      · simp
      · intro x _ hx
        have hne : nbCastAB x ≠ y := fun h => hx (nbCastAB.injective (h.trans (nbCastAB.apply_symm_apply y).symm))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hjVZQ : ∀ (v : Fin T.v) (z : Fin noiselessBitChannel.c) (q : Fin T.q),
        T.jointVZQ (v, z, q) = ∑ u, T.pmf (q, u, v, nbCastAC.symm z) := fun v z q => by
      unfold MartonTrial.jointVZQ
      refine Finset.sum_congr rfl fun u _ => ?_
      simp_rw [noiselessBitChannel_probZ]
      rw [Finset.sum_eq_single (nbCastAC.symm z)]
      · simp
      · intro x _ hx
        have hne : nbCastAC x ≠ z := fun h => hx (nbCastAC.injective (h.trans (nbCastAC.apply_symm_apply z).symm))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    let pUVXQ : Fin T.u × Fin T.v × (Fin noiselessBitChannel.a × Fin T.q) → ℝ :=
      fun t => T.pmf (t.2.2.2, t.1, t.2.1, t.2.2.1)
    have hpUVXQ_nn : ∀ t, 0 ≤ pUVXQ t := fun t => T.pmf_nonneg _
    have hcmi_nn : 0 ≤ condMutualInfo pUVXQ := condMutualInfo_nonneg hpUVXQ_nn
    let eUVQX : (Fin T.u × Fin T.v × Fin T.q) × Fin noiselessBitChannel.a ≃
        Fin T.u × Fin T.v × (Fin noiselessBitChannel.a × Fin T.q) :=
      { toFun := fun t => (t.1.1, t.1.2.1, (t.2, t.1.2.2))
        invFun := fun t => ((t.1, t.2.1, t.2.2.2), t.2.2.1)
        left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _, _⟩ => rfl }
    have hHUVQ_le : shannonEntropy T.jointUVQ ≤ shannonEntropy pUVXQ := by
      have h := shannonEntropy_fst_le (p := fun t => pUVXQ (eUVQX t)) (fun t => hpUVXQ_nn (eUVQX t))
      rw [shannonEntropy_equiv eUVQX pUVXQ] at h
      exact h
    have hHX_le : shannonEntropy (fun x : Fin noiselessBitChannel.b =>
        ∑ q : Fin T.q, T.jointQY (q, x)) ≤ 1 := by
      have : Nonempty (Fin noiselessBitChannel.b) := ⟨⟨0, noiselessBitChannel.b_pos⟩⟩
      have hnn : ∀ x : Fin noiselessBitChannel.b, 0 ≤ ∑ q : Fin T.q, T.jointQY (q, x) := fun x =>
        Finset.sum_nonneg fun q _ => by
          rw [hjQY]; exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => T.pmf_nonneg _
      have hsum : ∑ x : Fin noiselessBitChannel.b, ∑ q : Fin T.q, T.jointQY (q, x) = 1 := by
        simp_rw [hjQY]
        have h := T.pmf_sum_one
        simp only [Fintype.sum_prod_type] at h
        rw [← h, Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        exact Equiv.sum_comp nbCastAB.symm (fun a => T.pmf (q, u, v, a))
      have hcard := shannonEntropy_le_logb_card hnn hsum
      have hlog1 : Real.logb 2 (Fintype.card (Fin noiselessBitChannel.b) : ℝ) = 1 := by
        rw [Fintype.card_fin]
        change Real.logb 2 ((2 : ℕ) : ℝ) = 1
        rw [Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      linarith
    have hHQ : (fun q => ∑ y, T.jointQY (q, y)) =
        (fun q => ∑ u, ∑ y, T.jointUYQ (u, y, q)) := by
      funext q; simp_rw [hjQY, hjUYQ]; exact Finset.sum_comm
    have hHQ2 : (fun q => ∑ v, ∑ z, T.jointVZQ (v, z, q)) =
        (fun q => ∑ u, ∑ y, T.jointUYQ (u, y, q)) := by
      funext q
      simp_rw [hjVZQ, hjUYQ]
      calc ∑ v, ∑ z, ∑ u, T.pmf (q, u, v, nbCastAC.symm z)
          = ∑ v, ∑ u, ∑ z, T.pmf (q, u, v, nbCastAC.symm z) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ u, ∑ v, ∑ z, T.pmf (q, u, v, nbCastAC.symm z) := Finset.sum_comm
        _ = ∑ u, ∑ v, ∑ y, T.pmf (q, u, v, nbCastAB.symm y) :=
            Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
              rw [Equiv.sum_comp nbCastAC.symm (fun a => T.pmf (q, u, v, a)),
                Equiv.sum_comp nbCastAB.symm (fun a => T.pmf (q, u, v, a))]
        _ = ∑ u, ∑ y, ∑ v, T.pmf (q, u, v, nbCastAB.symm y) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have hHQ3 : (fun q => ∑ u, ∑ v, T.jointUVQ (u, v, q)) =
        (fun q => ∑ u, ∑ y, T.jointUYQ (u, y, q)) := by
      funext q
      simp_rw [hjUYQ, MartonTrial.jointUVQ]
      refine Finset.sum_congr rfl fun u _ => ?_
      calc ∑ v, ∑ a, T.pmf (q, u, v, a)
          = ∑ v, ∑ y, T.pmf (q, u, v, nbCastAB.symm y) :=
            Finset.sum_congr rfl fun v _ =>
              (Equiv.sum_comp nbCastAB.symm (fun a => T.pmf (q, u, v, a))).symm
        _ = ∑ y, ∑ v, T.pmf (q, u, v, nbCastAB.symm y) := Finset.sum_comm
    have hHUQ : (fun uq : Fin T.u × Fin T.q => ∑ y, T.jointUYQ (uq.1, y, uq.2)) =
        (fun uq => ∑ v, T.jointUVQ (uq.1, v, uq.2)) := by
      funext ⟨u, q⟩
      simp_rw [hjUYQ, MartonTrial.jointUVQ]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ =>
        Equiv.sum_comp nbCastAB.symm (fun a => T.pmf (q, u, v, a))
    have hHVQ : (fun vq : Fin T.v × Fin T.q => ∑ z, T.jointVZQ (vq.1, z, vq.2)) =
        (fun vq => ∑ u, T.jointUVQ (u, vq.1, vq.2)) := by
      funext ⟨v, q⟩
      simp_rw [hjVZQ, MartonTrial.jointUVQ]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ =>
        Equiv.sum_comp nbCastAC.symm (fun a => T.pmf (q, u, v, a))
    let eBQ : Fin noiselessBitChannel.b × Fin T.q ≃ Fin T.q × Fin noiselessBitChannel.b :=
      Equiv.prodComm _ _
    let eCQ : Fin noiselessBitChannel.c × Fin T.q ≃ Fin T.q × Fin noiselessBitChannel.b :=
      { toFun := fun p => (p.2, nbCastAB (nbCastAC.symm p.1))
        invFun := fun p => (nbCastAC (nbCastAB.symm p.2), p.1)
        left_inv := fun ⟨_, _⟩ => by simp
        right_inv := fun ⟨_, _⟩ => by simp }
    let eAQ : Fin noiselessBitChannel.a × Fin T.q ≃ Fin T.q × Fin noiselessBitChannel.b :=
      { toFun := fun p => (p.2, nbCastAB p.1)
        invFun := fun p => (nbCastAB.symm p.2, p.1)
        left_inv := fun ⟨_, _⟩ => by simp
        right_inv := fun ⟨_, _⟩ => by simp }
    let eUAQ : Fin T.u × (Fin noiselessBitChannel.a × Fin T.q) ≃
        Fin T.u × (Fin noiselessBitChannel.b × Fin T.q) :=
      { toFun := fun t => (t.1, nbCastAB t.2.1, t.2.2)
        invFun := fun t => (t.1, nbCastAB.symm t.2.1, t.2.2)
        left_inv := fun ⟨_, _, _⟩ => by simp
        right_inv := fun ⟨_, _, _⟩ => by simp }
    let eVAQ : Fin T.v × (Fin noiselessBitChannel.a × Fin T.q) ≃
        Fin T.v × (Fin noiselessBitChannel.c × Fin T.q) :=
      { toFun := fun t => (t.1, nbCastAC t.2.1, t.2.2)
        invFun := fun t => (t.1, nbCastAC.symm t.2.1, t.2.2)
        left_inv := fun ⟨_, _, _⟩ => by simp
        right_inv := fun ⟨_, _, _⟩ => by simp }
    have hHYQ1 : shannonEntropy (fun yq : Fin noiselessBitChannel.b × Fin T.q =>
        ∑ u, T.jointUYQ (u, yq.1, yq.2)) = shannonEntropy T.jointQY := by
      rw [← shannonEntropy_equiv eBQ]
      congr 1
    have hHYQ2 : shannonEntropy (fun zq : Fin noiselessBitChannel.c × Fin T.q =>
        ∑ v, T.jointVZQ (v, zq.1, zq.2)) = shannonEntropy T.jointQY := by
      rw [← shannonEntropy_equiv eCQ]
      congr 1; funext ⟨z, q⟩; simp_rw [hjQY, hjVZQ]; simp [eCQ]; exact Finset.sum_comm
    have hHYQ3 : shannonEntropy (fun xq : Fin noiselessBitChannel.a × Fin T.q =>
        ∑ u, ∑ v, pUVXQ (u, v, xq)) = shannonEntropy T.jointQY := by
      rw [← shannonEntropy_equiv eAQ]
      congr 1; funext ⟨x, q⟩; simp_rw [hjQY]; simp [eAQ, pUVXQ]
    have hHUXQ : shannonEntropy (fun uxq : Fin T.u × (Fin noiselessBitChannel.a × Fin T.q) =>
        ∑ v, pUVXQ (uxq.1, v, uxq.2)) = shannonEntropy T.jointUYQ := by
      rw [← shannonEntropy_equiv eUAQ]
      congr 1; funext ⟨u, x, q⟩; simp_rw [hjUYQ]; simp [eUAQ, pUVXQ]
    have hHVXQ : shannonEntropy (fun vxq : Fin T.v × (Fin noiselessBitChannel.a × Fin T.q) =>
        ∑ u, pUVXQ (u, vxq.1, vxq.2)) = shannonEntropy T.jointVZQ := by
      rw [← shannonEntropy_equiv eVAQ]
      congr 1; funext ⟨v, x, q⟩; simp_rw [hjVZQ]; simp [eVAQ, pUVXQ]
    unfold MartonTrial.score
    have hmin : min (mutualInfo T.jointQY) (mutualInfo T.jointQZ) ≤ mutualInfo T.jointQY :=
      min_le_left _ _
    unfold mutualInfo at hmin ⊢
    unfold condMutualInfo at hcmi_nn ⊢
    rw [hHQ] at hmin
    rw [hHQ, hHQ2, hHQ3, hHUQ, hHVQ, hHYQ1, hHYQ2]
    rw [hHUXQ, hHVXQ, hHYQ3] at hcmi_nn
    linarith
  · -- Achievability of `M₁ = 1` via `Q = X ~ Uniform(Fin 2)`, trivial `U, V`.
    let T₁ : MartonTrial noiselessBitChannel :=
      { q := 2, u := 1, v := 1
        q_pos := by omega, u_pos := by omega, v_pos := by omega
        pmf := fun t => if t.1.val = t.2.2.2.val then (1 / 2 : ℝ) else 0
        pmf_nonneg := fun _ => by split_ifs <;> norm_num
        pmf_sum_one := by
          simp only [Fintype.sum_prod_type]
          simp only [Fin.sum_univ_one, Fin.sum_univ_two,
            sum_fin_eq_two (rfl : noiselessBitChannel.a = 2)]
          norm_num }
    have hscore : T₁.score = 1 := by
      have hUYQ : condMutualInfo T₁.jointUYQ = 0 := condMutualInfo_fin1_fst _
      have hVZQ : condMutualInfo T₁.jointVZQ = 0 := condMutualInfo_fin1_fst _
      have hUVQ : condMutualInfo T₁.jointUVQ = 0 := condMutualInfo_fin1_fst _
      have hQY_eq : ∀ (q : Fin T₁.q) (y : Fin noiselessBitChannel.b),
          T₁.jointQY (q, y) = if q.val = y.val then (1 / 2 : ℝ) else 0 := fun q y => by
        unfold MartonTrial.jointQY
        simp_rw [noiselessBitChannel_probY]
        dsimp only [T₁]
        rw [Fin.sum_univ_one, Fin.sum_univ_one, Finset.sum_eq_single (nbCastAB.symm y)]
        · have hval : (nbCastAB.symm y).val = y.val := rfl
          simp [hval]
        · intro x _ hx
          have hne : nbCastAB x ≠ y := fun h => hx (nbCastAB.injective (h.trans (nbCastAB.apply_symm_apply y).symm))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hQZ_eq : ∀ (q : Fin T₁.q) (z : Fin noiselessBitChannel.c),
          T₁.jointQZ (q, z) = if q.val = z.val then (1 / 2 : ℝ) else 0 := fun q z => by
        unfold MartonTrial.jointQZ
        simp_rw [noiselessBitChannel_probZ]
        dsimp only [T₁]
        rw [Fin.sum_univ_one, Fin.sum_univ_one, Finset.sum_eq_single (nbCastAC.symm z)]
        · have hval : (nbCastAC.symm z).val = z.val := rfl
          simp [hval]
        · intro x _ hx
          have hne : nbCastAC x ≠ z := fun h => hx (nbCastAC.injective (h.trans (nbCastAC.apply_symm_apply z).symm))
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hlog_half : Real.logb 2 (1 / 2 : ℝ) = -1 := by
        rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      have hmiY : mutualInfo T₁.jointQY = 1 := by
        unfold mutualInfo shannonEntropy
        simp_rw [hQY_eq]
        rw [Fintype.sum_prod_type]
        simp only [sum_fin_eq_two (rfl : T₁.q = 2),
          sum_fin_eq_two (rfl : noiselessBitChannel.b = 2)]
        norm_num [hlog_half]
      have hmiZ : mutualInfo T₁.jointQZ = 1 := by
        unfold mutualInfo shannonEntropy
        simp_rw [hQZ_eq]
        rw [Fintype.sum_prod_type]
        simp only [sum_fin_eq_two (rfl : T₁.q = 2),
          sum_fin_eq_two (rfl : noiselessBitChannel.c = 2)]
        norm_num [hlog_half]
      unfold MartonTrial.score
      rw [hmiY, hmiZ, min_self, hUYQ, hVZQ, hUVQ]
      ring
    rw [← hscore]
    exact le_csSup (martonOneUse_bddAbove _) ⟨T₁, rfl⟩

/-- Benchmark 2: two independent parallel noiseless 1-bit channels
(`X = (X₁, X₂) ∈ Fin 2 × Fin 2 ≃ Fin 4`, `Y = X₁`, `Z = X₂`). -/
def parallelBitChannel : RationalDMBC where
  a := 4
  b := 2
  c := 2
  a_pos := by omega
  b_pos := by omega
  c_pos := by omega
  W_Y x y := if (finProdFinEquiv.symm x : Fin 2 × Fin 2).1 = y then 1 else 0
  W_Z x z := if (finProdFinEquiv.symm x : Fin 2 × Fin 2).2 = z then 1 else 0
  W_Y_nonneg _ _ := by split_ifs <;> norm_num
  W_Z_nonneg _ _ := by split_ifs <;> norm_num
  W_Y_sum_one _ := by simp
  W_Z_sum_one _ := by simp

/-- Explicit alphabet equivalences for `parallelBitChannel`. -/
def pbCastA : Fin parallelBitChannel.a ≃ Fin 2 × Fin 2 :=
  (finProdFinEquiv (m := 2) (n := 2)).symm

/-- Explicit output-Y equivalence for `parallelBitChannel`. -/
def pbCastB : Fin parallelBitChannel.b ≃ Fin 2 := Equiv.refl (Fin 2)

/-- Explicit output-Z equivalence for `parallelBitChannel`. -/
def pbCastC : Fin parallelBitChannel.c ≃ Fin 2 := Equiv.refl (Fin 2)

lemma parallelBitChannel_probY (x : Fin parallelBitChannel.a) (y : Fin parallelBitChannel.b) :
    parallelBitChannel.probY x y = if (pbCastA x).1 = pbCastB y then 1 else 0 := by
  unfold RationalDMBC.probY parallelBitChannel
  dsimp only
  split_ifs with h1 h2 h3
  · simp
  · exact absurd h1 h2
  · exact absurd h3 h1
  · simp

lemma parallelBitChannel_probZ (x : Fin parallelBitChannel.a) (z : Fin parallelBitChannel.c) :
    parallelBitChannel.probZ x z = if (pbCastA x).2 = pbCastC z then 1 else 0 := by
  unfold RationalDMBC.probZ parallelBitChannel
  dsimp only
  split_ifs with h1 h2 h3
  · simp
  · exact absurd h1 h2
  · exact absurd h3 h1
  · simp

lemma parallelBitChannel_one_one : InCapacityRegion parallelBitChannel (1, 1) := by
  refine ⟨by norm_num, by norm_num, fun ε hε => ⟨1, fun n _ hpos => ?_⟩⟩
  let e : Fin (2 ^ n) ≃ (Fin n → Fin 2) :=
    (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin n → Fin 2) = 2 ^ n)).symm
  let C : Code parallelBitChannel n (2 ^ n) (2 ^ n) :=
    { enc := fun m₁ m₂ i => pbCastA.symm (e m₁ i, e m₂ i)
      decY := fun y => e.symm (fun i => pbCastB (y i))
      decZ := fun z => e.symm (fun i => pbCastC (z i)) }
  have hlog : Real.logb 2 ((2 ^ n : ℕ) : ℝ) / (n : ℝ) = 1 := by
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hpos)
    push_cast
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    field_simp
  refine ⟨2 ^ n, 2 ^ n, C, by positivity, by positivity, by linarith, by linarith, ?_⟩
  have hsucc : C.avgJointSuccess = 1 := by
    unfold Code.avgJointSuccess
    simp_rw [Code.jointSuccessProb_eq_mul]
    have hterm : ∀ m₁ m₂ : Fin (2 ^ n), C.successProbY m₁ m₂ * C.successProbZ m₁ m₂ = 1 := by
      intro m₁ m₂
      have hY : C.successProbY m₁ m₂ = 1 := by
        unfold Code.successProbY RationalDMBC.blockProbY
        simp_rw [parallelBitChannel_probY]
        rw [Finset.sum_eq_single (fun i => pbCastB.symm (e m₁ i))]
        · simp [C]
        · intro y _ hy
          have hex : ∃ i, e m₁ i ≠ pbCastB (y i) := by
            by_contra h
            push Not at h
            refine hy (funext fun i => ?_)
            have hi := congrArg pbCastB.symm (h i)
            simpa using hi.symm
          rcases hex with ⟨i, hi⟩
          have hzero : (∏ j : Fin n,
              (if (pbCastA (C.enc m₁ m₂ j)).1 = pbCastB (y j) then (1 : ℝ) else 0)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) (by simp [C, hi])
          simp [hzero]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hZ : C.successProbZ m₁ m₂ = 1 := by
        unfold Code.successProbZ RationalDMBC.blockProbZ
        simp_rw [parallelBitChannel_probZ]
        rw [Finset.sum_eq_single (fun i => pbCastC.symm (e m₂ i))]
        · simp [C]
        · intro z _ hz
          have hex : ∃ i, e m₂ i ≠ pbCastC (z i) := by
            by_contra h
            push Not at h
            refine hz (funext fun i => ?_)
            have hi := congrArg pbCastC.symm (h i)
            simpa using hi.symm
          rcases hex with ⟨i, hi⟩
          have hzero : (∏ j : Fin n,
              (if (pbCastA (C.enc m₁ m₂ j)).2 = pbCastC (z j) then (1 : ℝ) else 0)) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i) (by simp [C, hi])
          simp [hzero]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hY, hZ, mul_one]
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_mul]
    have hpos' : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
    field_simp
  unfold Code.avgJointError
  linarith

/-- Exact capacity region of two parallel noiseless 1-bit channels: `[0, 1] × [0, 1]`. -/
theorem parallelBitChannel_capacityRegion :
    CapacityRegion parallelBitChannel = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  ext R
  constructor
  · intro hR
    have h1 := inCapacityRegion_le_logb_left hR
    have h2 := inCapacityRegion_le_logb_right hR
    simp only [parallelBitChannel, Nat.cast_ofNat,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h1 h2
    exact ⟨⟨hR.1, h1⟩, ⟨hR.2.1, h2⟩⟩
  · rintro ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
    exact inCapacityRegion_downward parallelBitChannel_one_one h1l h2l h1u h2u

/-- Exact sum capacity of two parallel noiseless 1-bit channels: `C_Σ = 2`. -/
theorem parallelBitChannel_sumCapacity : SumCapacity parallelBitChannel = 2 := by
  refine le_antisymm ?_ ?_
  · have h := sumCapacity_le parallelBitChannel
    have hlog : Real.logb 2 (parallelBitChannel.b : ℝ) + Real.logb 2 (parallelBitChannel.c : ℝ) = 2 := by
      simp only [parallelBitChannel, Nat.cast_ofNat,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      norm_num
    linarith
  · have h := le_sumCapacity parallelBitChannel_one_one
    linarith

/-- Exact single-letter Marton bound of two parallel noiseless 1-bit channels: `M₁ = 2`. -/
theorem parallelBitChannel_martonOneUse : MartonOneUse parallelBitChannel = 2 := by
  refine le_antisymm ?_ ?_
  · have h := martonOneUse_le_logb_add_logb parallelBitChannel
    have hlog : Real.logb 2 (parallelBitChannel.b : ℝ) + Real.logb 2 (parallelBitChannel.c : ℝ) = 2 := by
      simp only [parallelBitChannel, Nat.cast_ofNat,
        Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      norm_num
    linarith
  · let T₂ : MartonTrial parallelBitChannel :=
      { q := 1, u := 2, v := 2
        q_pos := by omega, u_pos := by omega, v_pos := by omega
        pmf := fun t => if t.2.2.2 = pbCastA.symm (t.2.1, t.2.2.1) then (1 / 4 : ℝ) else 0
        pmf_nonneg := fun _ => by split_ifs <;> norm_num
        pmf_sum_one := by
          simp only [Fintype.sum_prod_type]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            Fin.sum_univ_one, Fin.sum_univ_two]
          norm_num }
    have hlog_half : Real.logb 2 (1 / 2 : ℝ) = -1 := by
      rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    have hlog_quarter : Real.logb 2 (1 / 4 : ℝ) = -2 := by
      have h4 : (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ := by norm_num
      rw [h4, Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      norm_num
    have hQY_sum : ∑ p, T₂.jointQY p = 1 := by
      unfold MartonTrial.jointQY
      rw [Fintype.sum_prod_type]
      calc ∑ q, ∑ y, ∑ u, ∑ v, ∑ x, T₂.pmf (q, u, v, x) * parallelBitChannel.probY x y
          = ∑ q, ∑ u, ∑ v, ∑ x, ∑ y, T₂.pmf (q, u, v, x) * parallelBitChannel.probY x y := by
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => Finset.sum_comm
        _ = ∑ q, ∑ u, ∑ v, ∑ x, T₂.pmf (q, u, v, x) := by
            refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun u _ =>
              Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x _ => by
                rw [← Finset.mul_sum, parallelBitChannel.sum_probY, mul_one]
        _ = 1 := by simpa only [Fintype.sum_prod_type] using T₂.pmf_sum_one
    have hQZ_sum : ∑ p, T₂.jointQZ p = 1 := by
      unfold MartonTrial.jointQZ
      rw [Fintype.sum_prod_type]
      calc ∑ q, ∑ z, ∑ u, ∑ v, ∑ x, T₂.pmf (q, u, v, x) * parallelBitChannel.probZ x z
          = ∑ q, ∑ u, ∑ v, ∑ x, ∑ z, T₂.pmf (q, u, v, x) * parallelBitChannel.probZ x z := by
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => Finset.sum_comm
        _ = ∑ q, ∑ u, ∑ v, ∑ x, T₂.pmf (q, u, v, x) := by
            refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun u _ =>
              Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x _ => by
                rw [← Finset.mul_sum, parallelBitChannel.sum_probZ, mul_one]
        _ = 1 := by simpa only [Fintype.sum_prod_type] using T₂.pmf_sum_one
    have hQY : mutualInfo T₂.jointQY = 0 := mutualInfo_fin1_fst hQY_sum
    have hQZ : mutualInfo T₂.jointQZ = 0 := mutualInfo_fin1_fst hQZ_sum
    have hjUYQ : ∀ (u : Fin T₂.u) (y : Fin parallelBitChannel.b) (q : Fin T₂.q),
        T₂.jointUYQ (u, y, q) = if u.val = y.val then (1 / 2 : ℝ) else 0 := fun u y q => by
      unfold MartonTrial.jointUYQ
      simp_rw [parallelBitChannel_probY]
      dsimp only [T₂]
      have hinner : ∀ v : Fin 2,
          (∑ x : Fin parallelBitChannel.a,
            (if x = pbCastA.symm (u, v) then (1 / 4 : ℝ) else 0) *
              (if (pbCastA x).1 = pbCastB y then 1 else 0)) =
            if u.val = y.val then (1 / 4 : ℝ) else 0 := fun v => by
        rw [Finset.sum_eq_single (pbCastA.symm (u, v))]
        · have hval : (pbCastB y).val = y.val := rfl
          have hiff : (u = pbCastB y) ↔ (u.val = y.val) := by
            constructor
            · intro h; rw [← hval]; exact congrArg Fin.val h
            · intro h; exact Fin.ext (h.trans hval.symm)
          by_cases h : u.val = y.val
          · have h' := hiff.mpr h; simp [h', hval]
          · have h' : u ≠ pbCastB y := fun he => h (hiff.mp he); simp [h, h']
        · intro x _ hx; simp [hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      by_cases h : u.val = y.val
      · simp [h]; norm_num
      · simp [h]
    have hjVZQ : ∀ (v : Fin T₂.v) (z : Fin parallelBitChannel.c) (q : Fin T₂.q),
        T₂.jointVZQ (v, z, q) = if v.val = z.val then (1 / 2 : ℝ) else 0 := fun v z q => by
      unfold MartonTrial.jointVZQ
      simp_rw [parallelBitChannel_probZ]
      dsimp only [T₂]
      have hinner : ∀ u : Fin 2,
          (∑ x : Fin parallelBitChannel.a,
            (if x = pbCastA.symm (u, v) then (1 / 4 : ℝ) else 0) *
              (if (pbCastA x).2 = pbCastC z then 1 else 0)) =
            if v.val = z.val then (1 / 4 : ℝ) else 0 := fun u => by
        rw [Finset.sum_eq_single (pbCastA.symm (u, v))]
        · have hval : (pbCastC z).val = z.val := rfl
          have hiff : (v = pbCastC z) ↔ (v.val = z.val) := by
            constructor
            · intro h; rw [← hval]; exact congrArg Fin.val h
            · intro h; exact Fin.ext (h.trans hval.symm)
          by_cases h : v.val = z.val
          · have h' := hiff.mpr h; simp [h', hval]
          · have h' : v ≠ pbCastC z := fun he => h (hiff.mp he); simp [h, h']
        · intro x _ hx; simp [hx]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      by_cases h : v.val = z.val
      · simp [h]; norm_num
      · simp [h]
    have hjUVQ : ∀ (u : Fin T₂.u) (v : Fin T₂.v) (q : Fin T₂.q),
        T₂.jointUVQ (u, v, q) = (1 / 4 : ℝ) := fun u v q => by
      unfold MartonTrial.jointUVQ
      dsimp only [T₂]
      rw [Finset.sum_eq_single (pbCastA.symm (u, v))]
      · simp
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hcmiUYQ : condMutualInfo T₂.jointUYQ = 1 := by
      unfold condMutualInfo shannonEntropy
      simp_rw [hjUYQ]
      simp only [Fintype.sum_prod_type]
      simp only [sum_fin_eq_two (rfl : T₂.u = 2),
        sum_fin_eq_two (rfl : parallelBitChannel.b = 2)]
      norm_num [hlog_half]
    have hcmiVZQ : condMutualInfo T₂.jointVZQ = 1 := by
      unfold condMutualInfo shannonEntropy
      simp_rw [hjVZQ]
      simp only [Fintype.sum_prod_type]
      simp only [sum_fin_eq_two (rfl : T₂.v = 2),
        sum_fin_eq_two (rfl : parallelBitChannel.c = 2)]
      norm_num [hlog_half]
    have hcmiUVQ : condMutualInfo T₂.jointUVQ = 0 := by
      unfold condMutualInfo shannonEntropy
      simp_rw [hjUVQ]
      simp only [Fintype.sum_prod_type]
      simp only [sum_fin_eq_two (rfl : T₂.u = 2),
        sum_fin_eq_two (rfl : T₂.v = 2)]
      norm_num [hlog_half, hlog_quarter]
    have hscore : T₂.score = 2 := by
      unfold MartonTrial.score
      rw [hQY, hQZ, hcmiUYQ, hcmiVZQ, hcmiUVQ]
      norm_num
    rw [← hscore]
    exact le_csSup (martonOneUse_bddAbove _) ⟨T₂, rfl⟩

/-! ## Section 7: Output-Representation Independence, Table-Only Families & core operational audit -/

/-- `RatRep.toRat` surjects onto all of `ℚ`. -/
theorem RatRep.exists_toRat (r : ℚ) : ∃ q : RatRep, q.toRat = r := by
  refine ⟨⟨decide (r < 0), r.num.natAbs, r.den - 1⟩, ?_⟩
  have hden : (⟨decide (r < 0), r.num.natAbs, r.den - 1⟩ : RatRep).den = r.den := by
    unfold RatRep.den
    dsimp only
    have := r.den_pos
    omega
  unfold RatRep.toRat
  rw [hden]
  by_cases hr : r < 0
  · simp only [hr, decide_true, ↓reduceIte]
    have hnum_neg : r.num < 0 := Rat.num_neg.mpr hr
    have hz : -((r.num.natAbs : ℕ) : ℤ) = r.num := by omega
    have hneg : -((r.num.natAbs : ℕ) : ℚ) = (r.num : ℚ) := by
      simpa using congrArg (Int.cast (R := ℚ)) hz
    rw [← neg_div, hneg]
    exact Rat.num_div_den r
  · simp only [hr, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hnum_nn : 0 ≤ r.num := Rat.num_nonneg.mpr (not_lt.mp hr)
    have hz : ((r.num.natAbs : ℕ) : ℤ) = r.num := by omega
    have hpos : ((r.num.natAbs : ℕ) : ℚ) = (r.num : ℚ) := by
      simpa using congrArg (Int.cast (R := ℚ)) hz
    rw [hpos]
    exact Rat.num_div_den r

/-- Interpretation of a signed integer/natural pair `(z, d) : ℤ × ℕ` as `z / (d + 1) ∈ ℝ`. -/
noncomputable def intPairToReal (p : ℤ × ℕ) : ℝ := (p.1 : ℝ) / ((p.2 + 1 : ℕ) : ℝ)

/-- Convert a signed fraction `(z, d) : ℤ × ℕ` (`z / (d + 1)`) to `RatRep`. -/
def ratRepOfIntPair (p : ℤ × ℕ) : RatRep :=
  ⟨decide (p.1 < 0), p.1.natAbs, p.2⟩

/-- Convert a `RatRep` to a signed fraction `(z, d) : ℤ × ℕ`. -/
def intPairOfRatRep (q : RatRep) : ℤ × ℕ :=
  (if q.neg then -(q.num : ℤ) else (q.num : ℤ), q.denPred)

lemma toReal_ratRepOfIntPair (p : ℤ × ℕ) :
    (ratRepOfIntPair p).toReal = intPairToReal p := by
  unfold ratRepOfIntPair intPairToReal RatRep.toReal RatRep.toRat RatRep.den
  by_cases h : p.1 < 0
  · simp only [h, decide_true, ↓reduceIte]
    push_cast
    have hz : -((p.1.natAbs : ℕ) : ℤ) = p.1 := by omega
    have hzr : -((p.1.natAbs : ℕ) : ℝ) = (p.1 : ℝ) := by
      simpa using congrArg (Int.cast (R := ℝ)) hz
    rw [← neg_div, hzr]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    push_cast
    have hz : ((p.1.natAbs : ℕ) : ℤ) = p.1 := by omega
    have hzr : ((p.1.natAbs : ℕ) : ℝ) = (p.1 : ℝ) := by
      simpa using congrArg (Int.cast (R := ℝ)) hz
    rw [hzr]

lemma intPairToReal_intPairOfRatRep (q : RatRep) :
    intPairToReal (intPairOfRatRep q) = q.toReal := by
  unfold intPairOfRatRep intPairToReal RatRep.toReal RatRep.toRat RatRep.den
  cases q.neg <;> simp [neg_div]

lemma primrec_ratRepOfIntPair : Primrec ratRepOfIntPair := by
  have hneg_eq : ∀ z : ℤ, decide (z < 0) = decide (Encodable.encode z % 2 = 1) := by
    intro z
    cases z with
    | ofNat n =>
      change decide ((n : ℤ) < 0) = decide ((2 * n) % 2 = 1)
      simp
    | negSucc n =>
      change decide (Int.negSucc n < 0) = decide ((2 * n + 1) % 2 = 1)
      have hodd : (2 * n + 1) % 2 = 1 := by omega
      simp [Int.negSucc_lt_zero, hodd]
  have habs_eq : ∀ z : ℤ, z.natAbs = (Encodable.encode z + 1) / 2 := by
    intro z
    cases z with
    | ofNat n =>
      have he : Encodable.encode (Int.ofNat n) = 2 * n := rfl
      rw [he]
      change n = (2 * n + 1) / 2
      omega
    | negSucc n =>
      have he : Encodable.encode (Int.negSucc n) = 2 * n + 1 := rfl
      rw [he]
      change n + 1 = (2 * n + 1 + 1) / 2
      omega
  have henc : Primrec (fun p : ℤ × ℕ => Encodable.encode p.1) :=
    Primrec.encode.comp Primrec.fst
  have hneg : Primrec (fun p : ℤ × ℕ => decide (p.1 < 0)) :=
    (primrec_decide (Primrec.eq.comp (Primrec.nat_mod.comp henc (Primrec.const 2))
      (Primrec.const 1))).of_eq fun p => (hneg_eq p.1).symm
  have habs : Primrec (fun p : ℤ × ℕ => p.1.natAbs) :=
    (Primrec.nat_div.comp (Primrec.nat_add.comp henc (Primrec.const 1))
      (Primrec.const 2)).of_eq fun p => (habs_eq p.1).symm
  have htriple : Primrec (fun p : ℤ × ℕ => (decide (p.1 < 0), p.1.natAbs, p.2)) :=
    hneg.pair (habs.pair Primrec.snd)
  exact (Primrec.of_equiv_symm.comp htriple).of_eq fun p => rfl

lemma primrec_intPairOfRatRep : Primrec intPairOfRatRep := by
  have hcode : ∀ q : RatRep, Encodable.encode (intPairOfRatRep q).1 =
      if q.neg = true then
        if q.num = 0 then 0 else 2 * (q.num - 1) + 1
      else 2 * q.num := by
    intro ⟨neg, num, dp⟩
    cases neg
    · simp only [intPairOfRatRep, Bool.false_eq_true, ↓reduceIte]
      rfl
    · simp only [intPairOfRatRep, ↓reduceIte]
      cases num with
      | zero => simp; rfl
      | succ k =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]
        change Equiv.intEquivNat (Int.negSucc k) = 2 * k + 1
        rfl
  have hp_code : Primrec (fun q : RatRep => Encodable.encode (intPairOfRatRep q).1) := by
    have hcond1 : PrimrecPred (fun q : RatRep => q.neg = true) :=
      Primrec.eq.comp RatRep.primrec_neg (Primrec.const true)
    have hcond2 : PrimrecPred (fun q : RatRep => q.num = 0) :=
      Primrec.eq.comp RatRep.primrec_num (Primrec.const 0)
    have hodd : Primrec (fun q : RatRep => 2 * (q.num - 1) + 1) :=
      Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp RatRep.primrec_num (Primrec.const 1)))
        (Primrec.const 1)
    have heven : Primrec (fun q : RatRep => 2 * q.num) :=
      Primrec.nat_mul.comp (Primrec.const 2) RatRep.primrec_num
    exact (Primrec.ite hcond1 (Primrec.ite hcond2 (Primrec.const 0) hodd) heven).of_eq
      fun q => (hcode q).symm
  have hz : Primrec (fun q : RatRep => (intPairOfRatRep q).1) :=
    Primrec.encode_iff.mp hp_code
  exact hz.pair RatRep.primrec_denPred

/-- Elementwise pair conversion `RatRep × RatRep → (ℤ × ℕ) × (ℤ × ℕ)`. -/
def pairToIntPair (p : RatRep × RatRep) : (ℤ × ℕ) × (ℤ × ℕ) :=
  (intPairOfRatRep p.1, intPairOfRatRep p.2)

/-- Elementwise pair conversion `(ℤ × ℕ) × (ℤ × ℕ) → RatRep × RatRep`. -/
def pairToRatRep (p : (ℤ × ℕ) × (ℤ × ℕ)) : RatRep × RatRep :=
  (ratRepOfIntPair p.1, ratRepOfIntPair p.2)

lemma primrec_list_map_pairToIntPair :
    Primrec (fun L : List (RatRep × RatRep) => L.map pairToIntPair) :=
  Primrec.list_map Primrec.id
    (((primrec_intPairOfRatRep.comp Primrec.fst).pair
      (primrec_intPairOfRatRep.comp Primrec.snd)).comp Primrec.snd).to₂

lemma primrec_list_map_pairToRatRep :
    Primrec (fun L : List ((ℤ × ℕ) × (ℤ × ℕ)) => L.map pairToRatRep) :=
  Primrec.list_map Primrec.id
    (((primrec_ratRepOfIntPair.comp Primrec.fst).pair
      (primrec_ratRepOfIntPair.comp Primrec.snd)).comp Primrec.snd).to₂

/-- Sum-capacity uncomputability stated directly for signed-fraction outputs `ℤ × ℕ`. -/
def SumCapacityUncomputableIntPair : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ¬ ∃ f : RationalDMBC → ℤ × ℕ,
      Computable f ∧ ∀ W : RationalDMBC, |intPairToReal (f W) - SumCapacity W| ≤ ε

/-- Capacity-region uncomputability stated directly for lists of signed-fraction pairs
`List ((ℤ × ℕ) × (ℤ × ℕ))`. -/
def CapacityRegionUncomputableIntPair : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ¬ ∃ f : RationalDMBC → List ((ℤ × ℕ) × (ℤ × ℕ)),
      Computable f ∧ ∀ W : RationalDMBC,
        (∀ R : ℝ × ℝ, InCapacityRegion W R →
          ∃ p ∈ f W, |R.1 - intPairToReal p.1| ≤ ε ∧ |R.2 - intPairToReal p.2| ≤ ε) ∧
        (∀ p ∈ f W,
          ∃ R : ℝ × ℝ, InCapacityRegion W R ∧
            |R.1 - intPairToReal p.1| ≤ ε ∧ |R.2 - intPairToReal p.2| ≤ ε)

theorem sumCapacityUncomputableIntPair_iff :
    SumCapacityUncomputableIntPair ↔ SumCapacityUncomputable := by
  constructor
  · intro h ε hε ⟨f, hf, happrox⟩
    refine h ε hε ⟨fun W => intPairOfRatRep (f W), primrec_intPairOfRatRep.to_comp.comp hf, ?_⟩
    intro W
    rw [intPairToReal_intPairOfRatRep]
    exact happrox W
  · intro h ε hε ⟨f, hf, happrox⟩
    refine h ε hε ⟨fun W => ratRepOfIntPair (f W), primrec_ratRepOfIntPair.to_comp.comp hf, ?_⟩
    intro W
    rw [toReal_ratRepOfIntPair]
    exact happrox W

theorem capacityRegionUncomputableIntPair_iff :
    CapacityRegionUncomputableIntPair ↔ CapacityRegionUncomputable := by
  constructor
  · intro h ε hε ⟨f, hf, happrox⟩
    refine h ε hε ⟨fun W => (f W).map pairToIntPair,
      primrec_list_map_pairToIntPair.to_comp.comp hf, fun W => ⟨?_, ?_⟩⟩
    · intro R hR
      obtain ⟨p, hp, h1, h2⟩ := (happrox W).1 R hR
      exact ⟨pairToIntPair p, List.mem_map_of_mem hp, by
        simpa [pairToIntPair, intPairToReal_intPairOfRatRep] using h1,
        by simpa [pairToIntPair, intPairToReal_intPairOfRatRep] using h2⟩
    · intro q hq
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      obtain ⟨R, hR, h1, h2⟩ := (happrox W).2 p hp
      exact ⟨R, hR, by simpa [pairToIntPair, intPairToReal_intPairOfRatRep] using h1,
        by simpa [pairToIntPair, intPairToReal_intPairOfRatRep] using h2⟩
  · intro h ε hε ⟨f, hf, happrox⟩
    refine h ε hε ⟨fun W => (f W).map pairToRatRep,
      primrec_list_map_pairToRatRep.to_comp.comp hf, fun W => ⟨?_, ?_⟩⟩
    · intro R hR
      obtain ⟨p, hp, h1, h2⟩ := (happrox W).1 R hR
      exact ⟨pairToRatRep p, List.mem_map_of_mem hp, by
        simpa [pairToRatRep, toReal_ratRepOfIntPair] using h1,
        by simpa [pairToRatRep, toReal_ratRepOfIntPair] using h2⟩
    · intro q hq
      rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
      obtain ⟨R, hR, h1, h2⟩ := (happrox W).2 p hp
      exact ⟨R, hR, by simpa [pairToRatRep, toReal_ratRepOfIntPair] using h1,
        by simpa [pairToRatRep, toReal_ratRepOfIntPair] using h2⟩

/-- Raw flattened transition-table pair `(flatW_Y, flatW_Z)` without dimensions. -/
def RationalDMBC.rawTables (W : RationalDMBC) : List (ℕ × ℕ) × List (ℕ × ℕ) :=
  W.toRaw.2.2.2

lemma RationalDMBC.computable_rawTables : Computable RationalDMBC.rawTables :=
  (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp RationalDMBC.primrec_toRaw))).to_comp

/-- Stronger table-only variant of `NoComputableAlphabetAlgorithmFamily`:
even if the generated program `gen (a, b, c)` is only fed the flattened
transition-table lists `(flatW_Y, flatW_Z)` (without repeating `(a, b, c)`),
no computable generator `gen` exists. -/
def NoComputableTableOnlyAlphabetAlgorithmFamily : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ¬ ∃ gen : ℕ × ℕ × ℕ → Nat.Partrec.Code,
      Computable gen ∧
      ∀ W : RationalDMBC,
        ∃ L : List (RatRep × RatRep),
          Encodable.encode L ∈ (gen (W.a, W.b, W.c)).eval (Encodable.encode W.rawTables) ∧
          ApproximatesCapacityRegion W L ε

theorem noComputableTableOnlyAlphabetAlgorithmFamily_of_capacityRegionUncomputable
    (h : CapacityRegionUncomputable) : NoComputableTableOnlyAlphabetAlgorithmFamily := by
  intro ε hε ⟨gen, hgen, hspec⟩
  let f : RationalDMBC → List (RatRep × RatRep) := fun W => Classical.choose (hspec W)
  have hf_spec : ∀ W,
      Encodable.encode (f W) ∈ (gen (W.a, W.b, W.c)).eval (Encodable.encode W.rawTables) ∧
      ApproximatesCapacityRegion W (f W) ε :=
    fun W => Classical.choose_spec (hspec W)
  have htabs : Computable (fun W : RationalDMBC => Encodable.encode W.rawTables) :=
    Computable.encode.comp RationalDMBC.computable_rawTables
  have hpart : Partrec (fun W : RationalDMBC =>
      (gen (W.a, W.b, W.c)).eval (Encodable.encode W.rawTables)) :=
    Nat.Partrec.Code.eval_part.comp (hgen.comp RationalDMBC.computable_dims) htabs
  have hf_enc : Computable (fun W : RationalDMBC => Encodable.encode (f W)) :=
    Partrec.of_eq_tot hpart (fun W => (hf_spec W).1)
  exact h ε hε ⟨f, Computable.encode_iff.mp hf_enc, fun W => (hf_spec W).2⟩

/-- **core operational audit (Marton Optimality Predicate)**:
whether Marton's single-letter inner bound equals the true sum capacity of `W`. -/
def MartonTight (W : RationalDMBC) : Prop :=
  SumCapacity W = MartonOneUse W

/-- **core operational audit Challenge Statement**:
it is undecidable whether Marton's single-letter bound is tight (`M₁(W) = C_Σ(W)`)
for a finite rational two-receiver DMBC `W`. -/
def MartonOptimalityUndecidable : Prop :=
  ¬ ComputablePred MartonTight

end K2

