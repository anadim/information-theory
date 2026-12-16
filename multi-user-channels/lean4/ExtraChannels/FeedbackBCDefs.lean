module

public import Relay.Defs

/-! # Private messages over a broadcast channel with full, strictly past feedback -/

@[expose] public section

namespace ExtraChannels

/-- One input and a joint rational law; the two outputs need not be independent. -/
structure FeedbackDMBC where
  a : ℕ
  b : ℕ
  c : ℕ
  a_pos : 0 < a
  b_pos : 0 < b
  c_pos : 0 < c
  W : Fin a → Fin b → Fin c → ℚ
  W_nonneg : ∀ x y z, 0 ≤ W x y z
  W_sum_one : ∀ x, ∑ y, ∑ z, W x y z = 1

namespace FeedbackDMBC

/-- Each row is uniform on its support, with the same power-of-two support size. -/
def FlatDyadic (W : FeedbackDMBC) : Prop :=
  ∃ d : ℕ, ∀ x y z, W.W x y z = 0 ∨ W.W x y z = 1 / (2 : ℚ) ^ d

/-- Use the existing checked rational-table format with a singleton second input.
Only the table codec is shared; the code and feedback model are different. -/
def toRelay (W : FeedbackDMBC) : Relay.RationalRelayChannel where
  a := W.a
  b := 1
  c := W.b
  d := W.c
  a_pos := W.a_pos
  b_pos := Nat.one_pos
  c_pos := W.b_pos
  d_pos := W.c_pos
  W x _ := W.W x
  W_nonneg x _ := W.W_nonneg x
  W_sum_one x _ := W.W_sum_one x

def tableEquiv : FeedbackDMBC ≃ {W : Relay.RationalRelayChannel // W.b = 1} where
  toFun W := ⟨W.toRelay, rfl⟩
  invFun W := ⟨W.val.a, W.val.c, W.val.d, W.val.a_pos, W.val.c_pos, W.val.d_pos,
    fun x => W.val.W x ⟨0, W.val.b_pos⟩, fun x => W.val.W_nonneg x ⟨0, W.val.b_pos⟩,
    fun x => W.val.W_sum_one x ⟨0, W.val.b_pos⟩⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨a, b, c, d, ha, hb, hc, hd, w, hw, hs⟩, h⟩
    change b = 1 at h
    subst b
    apply Subtype.ext
    dsimp only [toRelay]
    congr 1
    funext x u
    exact congrArg (w x) (Subsingleton.elim _ _)

instance : Primcodable {W : Relay.RationalRelayChannel // W.b = 1} :=
  Primcodable.subtype (Primrec.eq.comp
    (Primrec.fst.comp (Primrec.snd.comp Relay.RationalRelayChannel.primrec_dims))
    (Primrec.const 1))

instance : Primcodable FeedbackDMBC := Primcodable.ofEquiv _ tableEquiv

def toRaw (W : FeedbackDMBC) : Relay.RawRelayChannel := W.toRelay.toRaw

theorem encode_eq (W : FeedbackDMBC) : Encodable.encode W = Encodable.encode W.toRaw := rfl

theorem primrec_toRelay : Primrec toRelay := Primrec.subtype_val.comp Primrec.of_equiv

theorem primrec_toRaw : Primrec toRaw :=
  Relay.RationalRelayChannel.primrec_toRaw.comp primrec_toRelay

theorem primrec_iff {α : Type*} [Primcodable α] (f : α → FeedbackDMBC) :
    Primrec f ↔ Primrec (fun x => (f x).toRelay) := by
  rw [← Primrec.encode_iff (f := f), ← Primrec.encode_iff (f := fun x => (f x).toRelay)]
  rfl

theorem computable_iff {α : Type*} [Primcodable α] (f : α → FeedbackDMBC) :
    Computable f ↔ Computable (fun x => (f x).toRelay) := by
  rw [← Computable.encode_iff (f := f),
    ← Computable.encode_iff (f := fun x => (f x).toRelay)]
  rfl

/-- On invalid strings a program is allowed to diverge. -/
theorem computable_iff_program {β : Type*} [Primcodable β] (f : FeedbackDMBC → β) :
    Computable f ↔ ∃ c : Nat.Partrec.Code, ∀ W,
      Encodable.encode (f W) ∈ c.eval (Encodable.encode W.toRaw) := by
  constructor
  · intro hf
    obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hf
    refine ⟨c, fun W => ?_⟩
    rw [← encode_eq, hc]
    simp
  · rintro ⟨c, hc⟩
    exact Computable.encode_iff.mp <|
      (Nat.Partrec.Code.eval_part.comp (.const c) Computable.encode).of_eq_tot hc

end FeedbackDMBC

/-- At time `t` both histories have exactly `t.val` entries. Each receiver
decodes only its own output word. -/
structure FeedbackBCCode (W : FeedbackDMBC) (n M1 M2 : ℕ) where
  enc : (t : Fin n) → Fin M1 → Fin M2 → (Fin t.val → Fin W.b) →
    (Fin t.val → Fin W.c) → Fin W.a
  dec1 : (Fin n → Fin W.b) → Fin M1
  dec2 : (Fin n → Fin W.c) → Fin M2

namespace FeedbackBCCode

variable {W : FeedbackDMBC} {n M1 M2 : ℕ} (C : FeedbackBCCode W n M1 M2)

include C in
theorem M1_pos : 0 < M1 := Nat.zero_lt_of_lt (C.dec1 fun _ => ⟨0, W.b_pos⟩).isLt

include C in
theorem M2_pos : 0 < M2 := Nat.zero_lt_of_lt (C.dec2 fun _ => ⟨0, W.c_pos⟩).isLt

def past {α : Type} (w : Fin n → α) (t : Fin n) (i : Fin t.val) : α :=
  w (i.castLT (lt_trans i.isLt t.isLt))

def input (m1 : Fin M1) (m2 : Fin M2) (y : Fin n → Fin W.b) (z : Fin n → Fin W.c)
    (t : Fin n) : Fin W.a := C.enc t m1 m2 (past y t) (past z t)

theorem input_congr {m1 m2 y z y' z' t}
    (hy : ∀ i < t, y i = y' i) (hz : ∀ i < t, z i = z' i) :
    C.input m1 m2 y z t = C.input m1 m2 y' z' t :=
  congrArg₂ (C.enc t m1 m2) (funext fun i => hy _ i.isLt) (funext fun i => hz _ i.isLt)

def blockProb (m1 : Fin M1) (m2 : Fin M2) (y : Fin n → Fin W.b) (z : Fin n → Fin W.c) : ℝ :=
  ∏ t, (W.W (C.input m1 m2 y z t) (y t) (z t) : ℝ)

noncomputable def jointError (i : Fin M1) (j : Fin M2) : ℝ :=
  ∑ y, ∑ z, if C.dec1 y = i ∧ C.dec2 z = j then 0 else C.blockProb i j y z

/-- Uniform independent messages, and failure if either decoder is wrong. -/
noncomputable def avgJointError : ℝ :=
  (∑ m1, ∑ m2, ∑ y, ∑ z,
    if C.dec1 y = m1 ∧ C.dec2 z = m2 then 0 else C.blockProb m1 m2 y z) /
      ((M1 : ℝ) * M2)

include C in
theorem pairs_nonempty : (Finset.univ : Finset (Fin M1 × Fin M2)).Nonempty :=
  ⟨(⟨0, C.M1_pos⟩, ⟨0, C.M2_pos⟩), Finset.mem_univ _⟩

/-- Maximize over message pairs, not over the channel randomness. -/
noncomputable def maxJointError : ℝ :=
  Finset.univ.sup' C.pairs_nonempty (fun p => C.jointError p.1 p.2)

def ZeroError : Prop :=
  ∀ m1 m2 y z, 0 < C.blockProb m1 m2 y z → C.dec1 y = m1 ∧ C.dec2 z = m2

theorem nonneg_blockProb (m1 m2 y z) : 0 ≤ C.blockProb m1 m2 y z :=
  Finset.prod_nonneg fun _ _ => Rat.cast_nonneg.mpr (W.W_nonneg ..)

theorem blockProb_pos_iff (i j y z) : 0 < C.blockProb i j y z ↔
    ∀ t, 0 < W.W (C.input i j y z t) (y t) (z t) := by
  constructor
  · intro hp t
    refine lt_of_le_of_ne (W.W_nonneg ..) fun he => hp.ne' ?_
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by rw [← he, Rat.cast_zero])
  · exact fun h => Finset.prod_pos fun t _ => Rat.cast_pos.mpr (h t)

private theorem sum_snoc {α : Type} [Fintype α] (f : (Fin (n + 1) → α) → ℝ) :
    ∑ w, f w = ∑ w : Fin n → α, ∑ u, f (Fin.snoc (α := fun _ => α) w u) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ => α)), Fintype.sum_prod_type, Finset.sum_comm]
  rfl

private theorem past_snoc {α : Type} (w : Fin n → α) (a : α) (t : Fin n) :
    past (Fin.snoc (α := fun _ => α) w a) t.castSucc = past w t := by
  funext i
  exact Fin.snoc_castSucc (α := fun _ => α) a w (i.castLT (lt_trans i.isLt t.isLt))

private theorem past_last {α : Type} (w : Fin n → α) (a : α) :
    past (Fin.snoc (α := fun _ => α) w a) (Fin.last n) = w := by
  funext i
  exact Fin.snoc_castSucc (α := fun _ => α) a w i

/-- Sum out the last *pair* first. Its input is fixed by the preceding pairs. -/
theorem sum_blockProb (m1 : Fin M1) (m2 : Fin M2) :
    ∑ y, ∑ z, C.blockProb m1 m2 y z = 1 := by
  induction n with
  | zero => simp [blockProb]
  | succ n ih =>
    let D : FeedbackBCCode W n M1 M2 := ⟨fun t => C.enc t.castSucc, fun _ => m1, fun _ => m2⟩
    have hp (y : Fin n → Fin W.b) (z : Fin n → Fin W.c) (u : Fin W.b) (v : Fin W.c) :
        C.blockProb m1 m2 (Fin.snoc y u) (Fin.snoc z v) = D.blockProb m1 m2 y z *
          (W.W (C.enc (Fin.last n) m1 m2 y z) u v : ℝ) := by
      rw [blockProb, Fin.prod_univ_castSucc]
      simp only [input, past_snoc, past_last, Fin.snoc_castSucc, Fin.snoc_last]
      rfl
    simp_rw [sum_snoc, hp]
    rw [← ih D]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ← Rat.cast_sum, W.W_sum_one, Rat.cast_one, mul_one]

theorem joint_success_mass (i j) :
    1 - C.jointError i j = ∑ y, ∑ z,
      if C.dec1 y = i ∧ C.dec2 z = j then C.blockProb i j y z else 0 := by
  rw [← C.sum_blockProb i j, jointError]
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  split <;> simp

theorem jointError_nonneg (i j) : 0 ≤ C.jointError i j :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    ite_nonneg le_rfl (C.nonneg_blockProb ..)

theorem jointError_le_one (i j) : C.jointError i j ≤ 1 := by
  rw [← sub_nonneg, C.joint_success_mass]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    ite_nonneg (C.nonneg_blockProb ..) le_rfl

theorem maxJointError_le_iff {r : ℝ} : C.maxJointError ≤ r ↔ ∀ i j, C.jointError i j ≤ r := by
  simp only [maxJointError, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left, Prod.forall]

theorem jointError_le_maxJointError (i j) : C.jointError i j ≤ C.maxJointError :=
  C.maxJointError_le_iff.mp le_rfl i j

theorem maxJointError_le_one : C.maxJointError ≤ 1 :=
  C.maxJointError_le_iff.mpr C.jointError_le_one

theorem avgJointError_le_maxJointError : C.avgJointError ≤ C.maxJointError := by
  rw [avgJointError, div_le_iff₀ (mul_pos (Nat.cast_pos.mpr C.M1_pos) (Nat.cast_pos.mpr C.M2_pos))]
  calc
    _ ≤ ∑ _ : Fin M1, ∑ _ : Fin M2, C.maxJointError :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => C.jointError_le_maxJointError i j
    _ = _ := by simp [mul_comm, mul_assoc]

theorem zeroError_iff_avgJointError_zero : C.ZeroError ↔ C.avgJointError = 0 := by
  have hp (i j y z) : 0 ≤ if C.dec1 y = i ∧ C.dec2 z = j then 0 else C.blockProb i j y z :=
    ite_nonneg le_rfl (C.nonneg_blockProb ..)
  have hy (i j y) := Finset.sum_nonneg (s := Finset.univ) fun z _ => hp i j y z
  have hj (i j) := Finset.sum_nonneg (s := Finset.univ) fun y _ => hy i j y
  have hi (i) := Finset.sum_nonneg (s := Finset.univ) fun j _ => hj i j
  have hd : (M1 : ℝ) * M2 ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr C.M1_pos.ne') (Nat.cast_ne_zero.mpr C.M2_pos.ne')
  rw [avgJointError, div_eq_zero_iff, or_iff_left hd]
  simp only [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hi i),
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hj _ j),
    Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hy _ _ y),
    Finset.sum_eq_zero_iff_of_nonneg (fun z _ => hp _ _ _ z), Finset.mem_univ,
    forall_true_left]
  constructor
  · intro h i j y z
    split
    · rfl
    · rename_i he
      exact le_antisymm (le_of_not_gt fun hpos => he (h i j y z hpos)) (C.nonneg_blockProb ..)
  · intro h i j y z hpos
    by_contra he
    exact hpos.ne' (by simpa only [ite_eq_right he] using h i j y z)

def jointErrorRat (i : Fin M1) (j : Fin M2) : ℚ :=
  ∑ y, ∑ z, if C.dec1 y = i ∧ C.dec2 z = j then 0
    else ∏ t, W.W (C.input i j y z t) (y t) (z t)

def avgJointErrorRat : ℚ :=
  (∑ i, ∑ j, C.jointErrorRat i j) / ((M1 : ℚ) * M2)

def maxJointErrorRat : ℚ :=
  Finset.univ.sup' C.pairs_nonempty (fun p => C.jointErrorRat p.1 p.2)

theorem cast_jointErrorRat (i j) : (C.jointErrorRat i j : ℝ) = C.jointError i j := by
  simp only [jointErrorRat, jointError, blockProb, Rat.cast_sum,
    apply_ite (fun q : ℚ => (q : ℝ)), Rat.cast_zero, Rat.cast_prod]

theorem cast_avgJointErrorRat : (C.avgJointErrorRat : ℝ) = C.avgJointError := by
  simp only [avgJointErrorRat, avgJointError, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast,
    Rat.cast_sum, C.cast_jointErrorRat, jointError]

theorem cast_maxJointErrorRat : (C.maxJointErrorRat : ℝ) = C.maxJointError := by
  rw [maxJointErrorRat, Finset.apply_sup'_eq_sup'_comp _ (fun q : ℚ => (q : ℝ)) Rat.cast_max]
  simp only [Function.comp_def, C.cast_jointErrorRat, maxJointError]

theorem zeroError_iff_avgJointErrorRat_zero : C.ZeroError ↔ C.avgJointErrorRat = 0 := by
  rw [C.zeroError_iff_avgJointError_zero, ← C.cast_avgJointErrorRat, Rat.cast_eq_zero]

instance : Decidable C.ZeroError :=
  decidable_of_iff (C.avgJointErrorRat = 0) C.zeroError_iff_avgJointErrorRat_zero.symm

/-! ## Uniform evaluation of finite adaptive codes -/

def historyEquiv (n b c : ℕ) :
    ((t : Fin n) × (Fin t.val → Fin b) × (Fin t.val → Fin c)) ≃
      Fin (∑ t : Fin n, b ^ t.val * c ^ t.val) :=
  (Equiv.sigmaCongrRight fun _ =>
    (finFunctionFinEquiv.prodCongr finFunctionFinEquiv).trans finProdFinEquiv).trans
    finSigmaFinEquiv

def tableEntry (p : (t : Fin n) × (Fin t.val → Fin W.b) × (Fin t.val → Fin W.c))
    (i : Fin M1) (j : Fin M2) : Fin W.a := C.enc p.1 i j p.2.1 p.2.2

/-- A column for every pair of past words, including unreachable histories. -/
def equivTables (W : FeedbackDMBC) (n M1 M2 : ℕ) : FeedbackBCCode W n M1 M2 ≃
    (Fin (∑ t : Fin n, W.b ^ t.val * W.c ^ t.val) → Fin M1 → Fin M2 → Fin W.a) ×
    (Fin (W.b ^ n) → Fin M1) × (Fin (W.c ^ n) → Fin M2) where
  toFun D := (D.tableEntry ∘ (historyEquiv n W.b W.c).symm,
    D.dec1 ∘ finFunctionFinEquiv.symm, D.dec2 ∘ finFunctionFinEquiv.symm)
  invFun p := ⟨fun t i j y z => p.1 (historyEquiv n W.b W.c ⟨t, y, z⟩) i j,
    p.2.1 ∘ finFunctionFinEquiv, p.2.2 ∘ finFunctionFinEquiv⟩
  left_inv _ := by simp only [Function.comp_def, Equiv.symm_apply_apply]; rfl
  right_inv p := by
    refine Prod.ext ?_ (by simp [Function.comp_def])
    funext k i j
    change p.1 (historyEquiv n W.b W.c ((historyEquiv n W.b W.c).symm k)) i j = p.1 k i j
    rw [Equiv.apply_symm_apply]

instance : Fintype (FeedbackBCCode W n M1 M2) := Fintype.ofEquiv _ (equivTables W n M1 M2).symm

instance : Primcodable (FeedbackBCCode W n M1 M2) := Primcodable.ofEquiv _ (equivTables W n M1 M2)

/-- The encoder is indexed by the pair of past words (including its
length), then the two messages. Each decoder is indexed by one word. -/
abbrev Raw := List (List (List ℕ)) × List ℕ × List ℕ

def toRaw : Raw :=
  let t := equivTables W n M1 M2 C
  (List.ofFn (fun h => List.ofFn fun i => List.ofFn fun j => (t.1 h i j).val),
    List.ofFn (fun y => (t.2.1 y).val), List.ofFn (fun z => (t.2.2 z).val))

private theorem encode_table {A B : Type} [Primcodable A] [Encodable B] {k : ℕ}
    (f : Fin k → A) (g : A → B) (hg : ∀ x, Encodable.encode x = Encodable.encode (g x)) :
    @Encodable.encode _ Primcodable.toEncodable f = Encodable.encode (List.ofFn fun i => g (f i)) := by
  have h (l : List A) : Encodable.encode l = Encodable.encode (l.map g) := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, Encodable.encode_list_cons, Encodable.encode_list_cons, hg, ih]
  change Encodable.encode (List.Vector.ofFn f).toList = _
  rw [List.Vector.toList_ofFn, h, List.map_ofFn]
  rfl

theorem encode_eq : Encodable.encode C = Encodable.encode C.toRaw := by
  let t := equivTables W n M1 M2 C
  rw [toRaw, Encodable.encode_prod_val, Encodable.encode_prod_val]
  exact congrArg₂ Nat.pair
    (encode_table t.1 (fun f => List.ofFn fun i => List.ofFn fun j => (f i j).val)
      (fun f => encode_table f (fun g => List.ofFn fun j => (g j).val)
        (fun g => encode_table g Fin.val (fun _ => rfl))))
    (congrArg₂ Nat.pair (encode_table t.2.1 Fin.val (fun _ => rfl))
      (encode_table t.2.2 Fin.val (fun _ => rfl)))

theorem primrec_toRaw : Primrec (@toRaw W n M1 M2) :=
  Primrec.encode_iff.mp (Primrec.encode.of_eq fun D => D.encode_eq)

namespace Eval

open Relay.RationalRelayChannel Primrec

-- The least significant digits of each word are its strict prefix.
private theorem prefix_val {d : ℕ} (hd : 0 < d) (y : Fin (d ^ n)) (t : Fin n) :
    (finFunctionFinEquiv (past (finFunctionFinEquiv.symm y) t)).val = y.val % d ^ t.val := by
  have h := Relay.RelayCode.historyEquiv_prefix hd y t
  simp only [Relay.RelayCode.historyEquiv, Equiv.trans_apply, Equiv.sigmaCongrRight_apply,
    finSigmaFinEquiv_apply] at h
  exact Nat.add_left_cancel h

private def index (b c y z t : ℕ) :=
  (∑ i : Fin t, b ^ i.val * c ^ i.val) + (z % c ^ t + c ^ t * (y % b ^ t))

private theorem index_eq (y : Fin (W.b ^ n)) (z : Fin (W.c ^ n)) (t : Fin n) :
    index W.b W.c y.val z.val t.val = (historyEquiv n W.b W.c
      ⟨t, past (finFunctionFinEquiv.symm y) t, past (finFunctionFinEquiv.symm z) t⟩).val := by
  simp only [index, historyEquiv, Equiv.trans_apply, Equiv.sigmaCongrRight_apply,
    finSigmaFinEquiv_apply, Equiv.prodCongr_apply, Prod.map, finProdFinEquiv_apply_val,
    prefix_val W.b_pos, prefix_val W.c_pos]
  rfl

-- Clearing one common denominator per channel use makes even the maximum
-- over message pairs a bounded integer computation.
private def den (W : FeedbackDMBC) := (W.toRaw.2.2.2.2.map Prod.snd).prod

private theorem den_pos (W : FeedbackDMBC) : 0 < den W := by
  apply List.prod_pos
  intro d hd
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
  exact (W.toRelay.valid_toRaw.2.2.2.2.2.1 p hp).1

private def weight (W : FeedbackDMBC) (s : Raw) (i j y z t : ℕ) : ℕ :=
  let k := index W.b W.c y z t
  let x := ((s.1.getD k []).getD i []).getD j 0
  let p := (W.toRelay.lookup (x, 0, y / W.b ^ t % W.b, z / W.c ^ t % W.c)).getD (0, 1)
  p.1 * (den W / p.2)

private theorem get_ofFn {A : Type} {k : ℕ} (f : Fin k → A) (i : Fin k) (d : A) :
    (List.ofFn f).getD i.val d = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left i.isLt]
  rfl

private theorem weight_eq (i : Fin M1) (j : Fin M2) (y : Fin (W.b ^ n)) (z : Fin (W.c ^ n))
    (t : Fin n) :
    (weight W C.toRaw i.val j.val y.val z.val t.val : ℚ) =
      W.W (C.input i j (finFunctionFinEquiv.symm y) (finFunctionFinEquiv.symm z) t)
        (finFunctionFinEquiv.symm y t) (finFunctionFinEquiv.symm z t) * den W := by
  let Y := finFunctionFinEquiv.symm y
  let Z := finFunctionFinEquiv.symm z
  let x := C.input i j Y Z t
  let q := W.W x (Y t) (Z t)
  let p := ratToPair q
  have he : W.toRelay.lookup (x.val, 0, (Y t).val, (Z t).val) = some p :=
    W.toRelay.lookup_fin x ⟨0, Nat.one_pos⟩ (Y t) (Z t)
  have hd : p.2 ∣ den W := by
    rw [lookup, ite_eq_left ⟨x.isLt, Nat.one_pos, (Y t).isLt, (Z t).isLt⟩] at he
    exact List.dvd_prod (List.mem_map_of_mem (f := Prod.snd) (List.mem_of_getElem? he))
  simp only [weight, index_eq (W := W) y z t, toRaw, get_ofFn, equivTables, Equiv.coe_fn_mk,
    Function.comp_apply, Equiv.symm_apply_apply]
  let r := (W.toRelay.lookup (x.val, 0, (Y t).val, (Z t).val)).getD (0, 1)
  have hr : r = p := congrArg (fun a => a.getD (0, 1)) he
  change ((r.1 * (den W / r.2) : ℕ) : ℚ) = q * den W
  have h₀ : (p.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_pos q).ne'
  rw [hr, Nat.cast_mul, Nat.cast_div hd h₀, ← mul_div_assoc, mul_comm (p.1 : ℚ),
    mul_div_assoc]
  exact (congrArg ((den W : ℚ) * ·) (pairToRat_ratToPair q (W.W_nonneg ..))).trans (mul_comm ..)

private def errors (W : FeedbackDMBC) (n : ℕ) (s : Raw) (i j : ℕ) : ℕ :=
  ∑ y : Fin (W.b ^ n), ∑ z : Fin (W.c ^ n),
    if s.2.1.getD y.val 0 = i ∧ s.2.2.getD z.val 0 = j then 0
    else ∏ t : Fin n, weight W s i j y.val z.val t.val

private theorem errors_eq (i : Fin M1) (j : Fin M2) :
    (errors W n C.toRaw i.val j.val : ℚ) = C.jointErrorRat i j * ↑(den W ^ n) := by
  simp only [errors, Nat.cast_sum, jointErrorRat, Finset.sum_mul]
  rw [← Equiv.sum_comp (finFunctionFinEquiv (m := W.b) (n := n)).symm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Equiv.sum_comp (finFunctionFinEquiv (m := W.c) (n := n)).symm]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hy : C.toRaw.2.1.getD y.val 0 = (C.dec1 (finFunctionFinEquiv.symm y)).val :=
    get_ofFn _ y _
  have hz : C.toRaw.2.2.getD z.val 0 = (C.dec2 (finFunctionFinEquiv.symm z)).val :=
    get_ofFn _ z _
  simp only [hy, hz, Fin.val_inj]
  split
  · simp
  · simp only [Nat.cast_prod, weight_eq, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Nat.cast_pow]

private def fraction (a d : ℕ) : Relay.RatRep :=
  let p := reduceFraction (a, d)
  ⟨false, p.1, p.2 - 1⟩

private theorem fraction_eq {a d : ℕ} (hd : 0 < d) {q : ℚ} (h : (a : ℚ) = q * d) :
    fraction a d = Relay.RatRep.ofRat q := by
  have he : pairToRat (a, d) = q := (div_eq_iff (Nat.cast_ne_zero.mpr hd.ne')).mpr h
  have hp : 0 ≤ q.num := Rat.num_nonneg.mpr (by rw [← he, pairToRat]; positivity)
  rw [fraction, reduceFraction_eq _ hd, he]
  simp [Relay.RatRep.ofRat, ratToPair, not_lt.mpr hp, show q.num.toNat = q.num.natAbs by omega]

private def evaluate (W : FeedbackDMBC) (n m k : ℕ) (s : Raw) :=
  let f := errors W n s
  let d := den W ^ n
  (fraction (∑ i : Fin m, ∑ j : Fin k, f i.val j.val) (d * (m * k)),
    fraction ((Finset.range m).sup fun i => (Finset.range k).sup (f i)) d)

private theorem max_scaled {m k d : ℕ} {f : ℕ → ℕ → ℕ} {g : Fin m × Fin k → ℚ}
    (hn : (Finset.univ : Finset (Fin m × Fin k)).Nonempty)
    (h : ∀ (i : Fin m) (j : Fin k), (f i.val j.val : ℚ) = g (i, j) * d) :
    (((Finset.range m).sup fun i => (Finset.range k).sup (f i) : ℕ) : ℚ) =
      Finset.univ.sup' hn g * d := by
  obtain ⟨⟨i, j⟩, _, he⟩ := Finset.exists_mem_eq_sup' hn g
  rw [he, ← h, Nat.cast_inj]
  refine le_antisymm (Finset.sup_le fun a ha => Finset.sup_le fun b hb => ?_)
    ((Finset.le_sup (f := f i.val) (Finset.mem_range.mpr j.isLt)).trans
      (Finset.le_sup (f := fun x => (Finset.range k).sup (f x)) (Finset.mem_range.mpr i.isLt)))
  let a' : Fin m := ⟨a, Finset.mem_range.mp ha⟩
  let b' : Fin k := ⟨b, Finset.mem_range.mp hb⟩
  have hl := (Finset.le_sup' g (Finset.mem_univ (a', b'))).trans_eq he
  exact Nat.cast_le (α := ℚ) |>.mp ((h a' b').trans_le
    ((mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg d)).trans_eq (h i j).symm))

private theorem evaluate_eq : evaluate W n M1 M2 C.toRaw =
    (Relay.RatRep.ofRat C.avgJointErrorRat, Relay.RatRep.ofRat C.maxJointErrorRat) := by
  have hd : 0 < den W ^ n := pow_pos (den_pos W) _
  refine Prod.ext (fraction_eq (Nat.mul_pos hd (Nat.mul_pos C.M1_pos C.M2_pos)) ?_)
    (fraction_eq hd ?_)
  · simp only [Nat.cast_sum, errors_eq, ← Finset.sum_mul, avgJointErrorRat, Nat.cast_mul]
    rw [mul_comm (↑(den W ^ n) : ℚ), ← mul_assoc, div_mul_cancel₀ _
      (mul_ne_zero (Nat.cast_ne_zero.mpr C.M1_pos.ne') (Nat.cast_ne_zero.mpr C.M2_pos.ne'))]
  · exact max_scaled (g := fun p => C.jointErrorRat p.1 p.2) C.pairs_nonempty (errors_eq C)

private theorem primrec_den : Primrec den := by
  have hs := snd.comp (snd.comp (snd.comp (snd.comp FeedbackDMBC.primrec_toRaw)))
  unfold den
  simp only [List.prod_eq_foldr]
  exact list_foldr (list_map hs (snd.comp₂ .right)) (const 1)
    (nat_mul.comp₂ (fst.comp₂ .right) (snd.comp₂ .right))

variable {A : Type} [Primcodable A]

private theorem primrec_sum {k : A → ℕ} {f : A → ℕ → ℕ} (hk : Primrec k) (hf : Primrec₂ f) :
    Primrec fun a => ∑ i : Fin (k a), f a i.val := by
  refine (nat_rec' hk (const 0) (nat_add.comp (snd.comp snd)
    (hf.comp fst (fst.comp snd))).to₂).of_eq fun a => ?_
  induction k a with
  | zero => simp
  | succ k ih => rw [Fin.sum_univ_castSucc]; exact congrArg (· + f a k) ih

private theorem primrec_prod {k : A → ℕ} {f : A → ℕ → ℕ} (hk : Primrec k) (hf : Primrec₂ f) :
    Primrec fun a => ∏ i : Fin (k a), f a i.val := by
  refine (nat_rec' hk (const 1) (nat_mul.comp (snd.comp snd)
    (hf.comp fst (fst.comp snd))).to₂).of_eq fun a => ?_
  induction k a with
  | zero => simp
  | succ k ih => rw [Fin.prod_univ_castSucc]; exact congrArg (· * f a k) ih

private theorem primrec_sup {k : A → ℕ} {f : A → ℕ → ℕ} (hk : Primrec k) (hf : Primrec₂ f) :
    Primrec fun a => (Finset.range (k a)).sup (f a) := by
  refine (nat_rec' hk (const 0) (nat_max.comp (hf.comp fst (fst.comp snd))
    (snd.comp snd)).to₂).of_eq fun a => ?_
  induction k a with
  | zero => simp
  | succ k ih => rw [Finset.range_add_one, Finset.sup_insert]; exact congrArg (max (f a k)) ih

private theorem primrec_outputs : Primrec fun W : FeedbackDMBC => (W.b, W.c) :=
  snd.comp (snd.comp (primrec_dims.comp FeedbackDMBC.primrec_toRelay))

private theorem primrec_weight {w : A → FeedbackDMBC} {s : A → Raw} {i j y z t : A → ℕ}
    (hw : Primrec w) (hs : Primrec s) (hi : Primrec i) (hj : Primrec j)
    (hy : Primrec y) (hz : Primrec z) (ht : Primrec t) :
    Primrec fun a => weight (w a) (s a) (i a) (j a) (y a) (z a) (t a) := by
  have hp := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have hb := fst.comp (primrec_outputs.comp hw)
  have hc := snd.comp (primrec_outputs.comp hw)
  have hbt := hp.comp hb ht
  have hct := hp.comp hc ht
  have hoff := primrec_sum ht (nat_mul.comp (hp.comp (hb.comp fst) snd)
    (hp.comp (hc.comp fst) snd)).to₂
  have hk := nat_add.comp hoff (nat_add.comp (nat_mod.comp hz hct)
    (nat_mul.comp hct (nat_mod.comp hy hbt)))
  have hx := (list_getD 0).comp ((list_getD []).comp ((list_getD []).comp (fst.comp hs) hk) hi) hj
  have hy' := nat_mod.comp (nat_div.comp hy hbt) hb
  have hz' := nat_mod.comp (nat_div.comp hz hct) hc
  have h := option_getD.comp (primrec₂_lookup.comp (FeedbackDMBC.primrec_toRelay.comp hw)
    (hx.pair ((const 0).pair (hy'.pair hz')))) (const (0, 1))
  exact nat_mul.comp (fst.comp h) (nat_div.comp (primrec_den.comp hw) (snd.comp h))

private theorem primrec_errors {w : A → FeedbackDMBC} {s : A → Raw} {n i j : A → ℕ}
    (hw : Primrec w) (hn : Primrec n) (hs : Primrec s) (hi : Primrec i) (hj : Primrec j) :
    Primrec fun a => errors (w a) (n a) (s a) (i a) (j a) := by
  have hp := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have hb := hp.comp (fst.comp (primrec_outputs.comp hw)) hn
  have hc := hp.comp (snd.comp (primrec_outputs.comp hw)) hn
  have base : Primrec fun p : (A × ℕ) × ℕ => p.1.1 := fst.comp fst
  have dec := snd.comp (hs.comp base)
  have h₁ := (list_getD 0).comp (fst.comp dec) (snd.comp fst)
  have h₂ := (list_getD 0).comp (snd.comp dec) snd
  have b := base.comp (fst (β := ℕ))
  have h := Primrec.ite ((Primrec.eq.comp h₁ (hi.comp base)).and (Primrec.eq.comp h₂ (hj.comp base)))
    (const 0) (primrec_prod (hn.comp base) (primrec_weight (hw.comp b) (hs.comp b) (hi.comp b)
      (hj.comp b) (snd.comp (fst.comp fst)) (snd.comp fst) snd).to₂)
  exact primrec_sum hb (primrec_sum (hc.comp fst) h.to₂).to₂

private theorem primrec_fraction : Primrec₂ fraction :=
  Relay.RatRep.primrec_mk.comp ((const false).pair ((fst.comp primrec_reduceFraction).pair
    (nat_sub.comp (snd.comp primrec_reduceFraction) (const 1))))

private theorem primrec_evaluate :
    Primrec fun p : FeedbackDMBC × ℕ × ℕ × ℕ × Raw =>
      evaluate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  have hw : Primrec (@Prod.fst FeedbackDMBC (ℕ × ℕ × ℕ × Raw)) := fst
  have ht := snd (α := FeedbackDMBC) (β := ℕ × ℕ × ℕ × Raw)
  have hn := fst.comp ht
  have hm := fst.comp (snd.comp ht)
  have rest := snd.comp (snd.comp ht)
  have hk := fst.comp rest
  have hs := snd.comp rest
  have hd := (Primrec₂.unpaired'.mp Nat.Primrec.pow).comp (primrec_den.comp hw) hn
  have h := primrec_errors (hw.comp (fst.comp fst)) (hn.comp (fst.comp fst))
    (hs.comp (fst.comp fst)) (snd.comp fst) snd
  exact (primrec_fraction.comp (primrec_sum hm (primrec_sum (hk.comp fst) h.to₂).to₂)
    (nat_mul.comp hd (nat_mul.comp hm hk))).pair
    (primrec_fraction.comp (primrec_sup hm (primrec_sup (hk.comp fst) h.to₂).to₂) hd)

end Eval

/-- The same primitive-recursive procedure evaluates both joint errors on
all valid tables, without fixing the channel, blocklength or message counts. -/
theorem exists_primrec_errors :
    ∃ f : FeedbackDMBC × ℕ × ℕ × ℕ × Raw → Relay.RatRep × Relay.RatRep, Primrec f ∧
      ∀ {W : FeedbackDMBC} {n M1 M2 : ℕ} (D : FeedbackBCCode W n M1 M2),
        f (W, n, M1, M2, D.toRaw) =
          (Relay.RatRep.ofRat D.avgJointErrorRat, Relay.RatRep.ofRat D.maxJointErrorRat) :=
  ⟨_, Eval.primrec_evaluate, fun D => Eval.evaluate_eq D⟩

private theorem primrec_jointErrors (W : FeedbackDMBC) (n M1 M2 : ℕ) :
    Primrec fun D : FeedbackBCCode W n M1 M2 =>
      (Relay.RatRep.ofRat D.avgJointErrorRat, Relay.RatRep.ofRat D.maxJointErrorRat) := by
  obtain ⟨f, hf, he⟩ := exists_primrec_errors
  exact (hf.comp ((Primrec.const W).pair ((Primrec.const n).pair
    ((Primrec.const M1).pair ((Primrec.const M2).pair primrec_toRaw))))).of_eq he

theorem primrec_avgJointErrorRat (W : FeedbackDMBC) (n M1 M2 : ℕ) :
    Primrec fun D : FeedbackBCCode W n M1 M2 => Relay.RatRep.ofRat D.avgJointErrorRat :=
  Primrec.fst.comp (primrec_jointErrors W n M1 M2)

theorem primrec_maxJointErrorRat (W : FeedbackDMBC) (n M1 M2 : ℕ) :
    Primrec fun D : FeedbackBCCode W n M1 M2 => Relay.RatRep.ofRat D.maxJointErrorRat :=
  Primrec.snd.comp (primrec_jointErrors W n M1 M2)

theorem primrec_zeroError : PrimrecPred (@ZeroError W n M1 M2) := by
  refine (Primrec.eq.comp (Relay.RatRep.primrec_num.comp (primrec_avgJointErrorRat W n M1 M2))
    (.const 0)).of_eq fun D => ?_
  simp [Relay.RatRep.ofRat, D.zeroError_iff_avgJointErrorRat_zero]

/-- A single machine returns two ordinary rational numbers and the exact
zero-error verdict on the printed channel and adaptive code tables. -/
theorem error_program :
    ∃ c : Nat.Partrec.Code, ∀ {W : FeedbackDMBC} {n M1 M2 : ℕ} (D : FeedbackBCCode W n M1 M2),
      Encodable.encode (D.avgJointErrorRat, D.maxJointErrorRat, decide D.ZeroError) ∈
        c.eval (Encodable.encode (W.toRaw, n, M1, M2, D.toRaw)) := by
  obtain ⟨f, hf, he⟩ := exists_primrec_errors
  have h₁ := Primrec.fst.comp hf
  have h₂ := Primrec.snd.comp hf
  have h := (Relay.RatRep.primrec_encode_toRat.comp h₁).pair
    ((Relay.RatRep.primrec_encode_toRat.comp h₂).pair
      (Primrec.eq.comp (Relay.RatRep.primrec_num.comp h₁) (.const 0)).decide)
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp h.to_comp
  refine ⟨c, fun {W n M1 M2} D => ?_⟩
  have henc : Encodable.encode (W.toRaw, n, M1, M2, D.toRaw) =
      Encodable.encode (W, n, M1, M2, D.toRaw) := rfl
  rw [henc]
  simp only [hc, Encodable.encodek, Part.coe_some, Part.bind_some, PFun.coe_val, Part.map_some,
    he, Relay.RatRep.toRat_ofRat]
  simp [Relay.RatRep.ofRat, D.zeroError_iff_avgJointErrorRat_zero, Encodable.encode_prod_val]

/-! ## Finite-block bounds and repetition -/

theorem success_mass :
    (1 - C.avgJointError) * ((M1 : ℝ) * M2) = ∑ y, ∑ z, C.blockProb (C.dec1 y) (C.dec2 z) y z := by
  have ht : (∑ i, ∑ j, ∑ y, ∑ z, C.blockProb i j y z) = (M1 : ℝ) * M2 := by
    simp [C.sum_blockProb]
  have hd (i j y z) :
      C.blockProb i j y z -
        (if C.dec1 y = i ∧ C.dec2 z = j then 0 else C.blockProb i j y z) =
      if C.dec1 y = i then (if C.dec2 z = j then C.blockProb i j y z else 0) else 0 := by
    by_cases h : C.dec1 y = i <;> by_cases k : C.dec2 z = j <;> simp [h, k]
  have swap (f : Fin M1 → Fin M2 → (Fin n → Fin W.b) → (Fin n → Fin W.c) → ℝ) :
      (∑ i, ∑ j, ∑ y, ∑ z, f i j y z) = ∑ y, ∑ z, ∑ i, ∑ j, f i j y z := by
    simpa only [Fintype.sum_prod_type] using
      (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun (p : Fin M1 × Fin M2) (q : (Fin n → Fin W.b) × (Fin n → Fin W.c)) =>
          f p.1 p.2 q.1 q.2))
  rw [sub_mul, one_mul, avgJointError, div_mul_cancel₀ _ (mul_ne_zero
    (Nat.cast_ne_zero.mpr C.M1_pos.ne') (Nat.cast_ne_zero.mpr C.M2_pos.ne')), ← ht]
  simp only [← Finset.sum_sub_distrib, hd]
  rw [swap]
  simp

theorem avgJointError_nonneg : 0 ≤ C.avgJointError :=
  div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    C.jointError_nonneg i j) (by positivity)

theorem avgJointError_le_one : C.avgJointError ≤ 1 :=
  C.avgJointError_le_maxJointError.trans C.maxJointError_le_one

theorem maxJointError_nonneg : 0 ≤ C.maxJointError :=
  C.avgJointError_nonneg.trans C.avgJointError_le_maxJointError

theorem zeroError_iff_maxJointError_zero : C.ZeroError ↔ C.maxJointError = 0 := by
  constructor
  · intro h
    refine le_antisymm (C.maxJointError_le_iff.mpr fun i j => ?_) C.maxJointError_nonneg
    refine Finset.sum_nonpos fun y _ => Finset.sum_nonpos fun z _ => ?_
    split
    · exact le_rfl
    · exact le_of_not_gt (mt (h i j y z) ‹_›)
  · intro h
    exact C.zeroError_iff_avgJointError_zero.mpr
      (le_antisymm (C.avgJointError_le_maxJointError.trans_eq h) C.avgJointError_nonneg)

theorem success_mass_le : (1 - C.avgJointError) * ((M1 : ℝ) * M2) ≤ ((W.b : ℝ) * W.c) ^ n := by
  have hp (i j y z) : C.blockProb i j y z ≤ 1 := by
    rw [← C.sum_blockProb i j]
    exact (Finset.single_le_sum (f := C.blockProb i j y) (fun _ _ => C.nonneg_blockProb ..)
      (Finset.mem_univ z)).trans (Finset.single_le_sum (f := fun y => ∑ z, C.blockProb i j y z)
        (fun _ _ => Finset.sum_nonneg fun _ _ => C.nonneg_blockProb ..) (Finset.mem_univ y))
  rw [C.success_mass]
  calc
    _ ≤ ∑ _ : Fin n → Fin W.b, ∑ _ : Fin n → Fin W.c, (1 : ℝ) :=
      Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hp ..
    _ = _ := by simp [mul_pow]

theorem sumRate_le (hn : 0 < n) (he : C.avgJointError ≤ 1 / 2) :
    Real.logb 2 ((M1 : ℝ) * M2) / n ≤ Real.logb 2 ((W.b : ℝ) * W.c) + 1 / n := by
  have hp : 0 < (M1 : ℝ) * M2 := mul_pos (Nat.cast_pos.mpr C.M1_pos) (Nat.cast_pos.mpr C.M2_pos)
  have hb : 0 < (W.b : ℝ) * W.c := mul_pos (Nat.cast_pos.mpr W.b_pos) (Nat.cast_pos.mpr W.c_pos)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hv := (mul_le_mul_of_nonneg_right (show (1 / 2 : ℝ) ≤ 1 - C.avgJointError by linarith)
    hp.le).trans C.success_mass_le
  have hvol : (M1 : ℝ) * M2 ≤ 2 * ((W.b : ℝ) * W.c) ^ n := by linarith
  rw [div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
  refine (Real.logb_le_logb_of_le (by norm_num) hp hvol).trans_eq ?_
  rw [Real.logb_mul two_ne_zero (pow_ne_zero _ hb.ne'), Real.logb_self_eq_one (by norm_num),
    Real.logb_pow]
  ring

/-- Extend the supplied past by a fixed dummy suffix to evaluate a causal map. -/
def extend {α : Type} (a : α) (t : Fin n) (w : Fin t.val → α) (i : Fin n) : α :=
  if h : i.val < t.val then w ⟨i.val, h⟩ else a

theorem extend_past {α : Type} (a : α) (w : Fin n → α) {i t : Fin n} (h : i < t) :
    extend a t (past w t) i = w i := by
  rw [extend, dite_eq_left (show i.val < t.val from h)]
  rfl

def slice {α : Type} {k : ℕ} (w : Fin (k * n) → α) (b : Fin k) (t : Fin n) : α :=
  w (finProdFinEquiv (b, t))

def repeatBlock (k : ℕ) : FeedbackBCCode W (k * n) (M1 ^ k) (M2 ^ k) where
  enc t i j y z :=
    let p := finProdFinEquiv.symm t
    C.input (finFunctionFinEquiv.symm i p.1) (finFunctionFinEquiv.symm j p.1)
      (slice (extend ⟨0, W.b_pos⟩ t y) p.1) (slice (extend ⟨0, W.c_pos⟩ t z) p.1) p.2
  dec1 y := finFunctionFinEquiv fun b => C.dec1 (slice y b)
  dec2 z := finFunctionFinEquiv fun b => C.dec2 (slice z b)

theorem input_repeatBlock (k : ℕ) (i j y z) (b : Fin k) (t : Fin n) :
    (C.repeatBlock k).input i j y z (finProdFinEquiv (b, t)) =
      C.input (finFunctionFinEquiv.symm i b) (finFunctionFinEquiv.symm j b)
        (slice y b) (slice z b) t := by
  change (C.repeatBlock k).enc _ _ _ _ _ = _
  simp only [repeatBlock, Equiv.symm_apply_apply]
  apply C.input_congr <;> intro r hr <;>
    exact extend_past _ _ (show finProdFinEquiv (b, r) < finProdFinEquiv (b, t) from
      Nat.add_lt_add_right hr _)

theorem zeroError_repeatBlock (h : C.ZeroError) (k : ℕ) : (C.repeatBlock k).ZeroError := by
  intro i j y z hp
  have hs (b : Fin k) := h (finFunctionFinEquiv.symm i b) (finFunctionFinEquiv.symm j b)
    (slice y b) (slice z b) (by
      apply (C.blockProb_pos_iff ..).mpr
      intro t
      have ht := ((C.repeatBlock k).blockProb_pos_iff ..).mp hp (finProdFinEquiv (b, t))
      rw [C.input_repeatBlock] at ht
      exact ht)
  exact ⟨finFunctionFinEquiv.eq_symm_apply.mp (funext fun b => (hs b).1),
    finFunctionFinEquiv.eq_symm_apply.mp (funext fun b => (hs b).2)⟩

end FeedbackBCCode

/-- Arbitrarily long finite codes with simultaneously vanishing rate slack
and joint error. No single-letter expression is assumed. -/
def FeedbackBCSumAchievable (W : FeedbackDMBC) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ (n M1 M2 : ℕ) (C : FeedbackBCCode W n M1 M2),
    N ≤ n ∧ 0 < n ∧ R - ε ≤ Real.logb 2 ((M1 : ℝ) * M2) / n ∧ C.avgJointError ≤ ε

noncomputable def FeedbackBCSumCapacity (W : FeedbackDMBC) : ℝ :=
  sSup {R : ℝ | FeedbackBCSumAchievable W R}

def FeedbackBCMaxErrorSumAchievable (W : FeedbackDMBC) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ (n M1 M2 : ℕ) (C : FeedbackBCCode W n M1 M2),
    N ≤ n ∧ 0 < n ∧ R - ε ≤ Real.logb 2 ((M1 : ℝ) * M2) / n ∧ C.maxJointError ≤ ε

noncomputable def FeedbackBCMaxErrorSumCapacity (W : FeedbackDMBC) : ℝ :=
  sSup {R : ℝ | FeedbackBCMaxErrorSumAchievable W R}

def FeedbackBCZeroErrorSumRates (W : FeedbackDMBC) : Set ℝ :=
  {R | ∃ (n M1 M2 : ℕ) (C : FeedbackBCCode W n M1 M2),
    0 < n ∧ C.ZeroError ∧ R = Real.logb 2 ((M1 : ℝ) * M2) / n}

noncomputable def FeedbackBCZeroErrorSumCapacity (W : FeedbackDMBC) : ℝ :=
  sSup (FeedbackBCZeroErrorSumRates W)

def FeedbackBCSumCapacityUncomputable : Prop :=
  ∀ ε : ℝ, 0 < ε → ¬ ∃ f : FeedbackDMBC → Relay.RatRep, Computable f ∧
    ∀ W, |(f W).toReal - FeedbackBCSumCapacity W| ≤ ε

def FeedbackBCMaxErrorSumCapacityUncomputable : Prop :=
  ∀ ε : ℝ, 0 < ε → ¬ ∃ f : FeedbackDMBC → Relay.RatRep, Computable f ∧
    ∀ W, |(f W).toReal - FeedbackBCMaxErrorSumCapacity W| ≤ ε

def FeedbackBCZeroErrorSumCapacityUncomputable : Prop :=
  ∀ ε : ℝ, 0 < ε → ¬ ∃ f : FeedbackDMBC → Relay.RatRep, Computable f ∧
    ∀ W, |(f W).toReal - FeedbackBCZeroErrorSumCapacity W| ≤ ε

theorem zero_mem_feedbackBCZeroErrorSumRates (W : FeedbackDMBC) :
    0 ∈ FeedbackBCZeroErrorSumRates W :=
  ⟨1, 1, 1, ⟨fun _ _ _ _ _ => ⟨0, W.a_pos⟩, fun _ => 0, fun _ => 0⟩, Nat.one_pos,
    fun _ _ _ _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩, by simp⟩

theorem FeedbackBCMaxErrorSumAchievable.toAverage {W : FeedbackDMBC} {R : ℝ}
    (h : FeedbackBCMaxErrorSumAchievable W R) : FeedbackBCSumAchievable W R := by
  refine ⟨h.1, fun ε he N => ?_⟩
  obtain ⟨n, M1, M2, C, hN, hn, hr, herr⟩ := h.2 ε he N
  exact ⟨n, M1, M2, C, hN, hn, hr, C.avgJointError_le_maxJointError.trans herr⟩

theorem feedbackBCMaxErrorSumAchievable_of_zeroError {W : FeedbackDMBC} {R : ℝ}
    (hr : R ∈ FeedbackBCZeroErrorSumRates W) : FeedbackBCMaxErrorSumAchievable W R := by
  obtain ⟨n, M1, M2, C, hn, hz, rfl⟩ := hr
  refine ⟨div_nonneg (Real.logb_nonneg (by norm_num) ?_) (Nat.cast_nonneg _), ?_⟩
  · exact_mod_cast Nat.mul_pos C.M1_pos C.M2_pos
  intro ε hε N
  let k := N + 1
  have hk : 0 < k := Nat.succ_pos _
  refine ⟨_, _, _, C.repeatBlock k, (Nat.le_succ _).trans (Nat.le_mul_of_pos_right k hn),
    Nat.mul_pos hk hn, ?_, ?_⟩
  · rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, ← mul_pow, Real.logb_pow,
      mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hk.ne')]
    exact sub_le_self _ hε.le
  · rw [(C.repeatBlock k).zeroError_iff_maxJointError_zero.mp (C.zeroError_repeatBlock hz k)]
    exact hε.le

theorem feedbackBCSumAchievable_of_zeroError {W : FeedbackDMBC} {R : ℝ}
    (hr : R ∈ FeedbackBCZeroErrorSumRates W) : FeedbackBCSumAchievable W R :=
  (feedbackBCMaxErrorSumAchievable_of_zeroError hr).toAverage

theorem zero_feedbackBCMaxErrorSumAchievable (W : FeedbackDMBC) :
    FeedbackBCMaxErrorSumAchievable W 0 :=
  feedbackBCMaxErrorSumAchievable_of_zeroError (zero_mem_feedbackBCZeroErrorSumRates W)

theorem zero_feedbackBCSumAchievable (W : FeedbackDMBC) : FeedbackBCSumAchievable W 0 :=
  feedbackBCSumAchievable_of_zeroError (zero_mem_feedbackBCZeroErrorSumRates W)

theorem FeedbackBCSumAchievable.le_logb {W : FeedbackDMBC} {R : ℝ}
    (hr : FeedbackBCSumAchievable W R) : R ≤ Real.logb 2 ((W.b : ℝ) * W.c) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (ε / 2))
  obtain ⟨n, _, _, C, hnN, hn, hrate, he⟩ :=
    hr.2 (min (ε / 2) (1 / 2)) (lt_min (half_pos hε) (by norm_num)) N
  have hsize := C.sumRate_le hn (he.trans (min_le_right _ _))
  have hn' := (div_lt_iff₀ (half_pos hε)).mp (hN.trans_le (Nat.cast_le.mpr hnN))
  have hsmall : 1 / (n : ℝ) ≤ ε / 2 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn)]
    linarith
  linarith [min_le_left (ε / 2) (1 / 2)]

theorem feedbackBCSumAchievable_bddAbove (W : FeedbackDMBC) :
    BddAbove {R : ℝ | FeedbackBCSumAchievable W R} :=
  ⟨_, fun _ hr => FeedbackBCSumAchievable.le_logb hr⟩

theorem feedbackBCMaxErrorSumAchievable_bddAbove (W : FeedbackDMBC) :
    BddAbove {R : ℝ | FeedbackBCMaxErrorSumAchievable W R} :=
  (feedbackBCSumAchievable_bddAbove W).mono fun _ h => FeedbackBCMaxErrorSumAchievable.toAverage h

theorem feedbackBCZeroErrorSumRates_bddAbove (W : FeedbackDMBC) :
    BddAbove (FeedbackBCZeroErrorSumRates W) :=
  (feedbackBCSumAchievable_bddAbove W).mono fun _ h => feedbackBCSumAchievable_of_zeroError h

theorem feedbackBCZeroErrorSumCapacity_le_maxError (W : FeedbackDMBC) :
    FeedbackBCZeroErrorSumCapacity W ≤ FeedbackBCMaxErrorSumCapacity W :=
  csSup_le ⟨0, zero_mem_feedbackBCZeroErrorSumRates W⟩ fun _ h =>
    le_csSup (feedbackBCMaxErrorSumAchievable_bddAbove W)
      (feedbackBCMaxErrorSumAchievable_of_zeroError h)

theorem feedbackBCMaxErrorSumCapacity_le_sumCapacity (W : FeedbackDMBC) :
    FeedbackBCMaxErrorSumCapacity W ≤ FeedbackBCSumCapacity W :=
  csSup_le ⟨0, zero_feedbackBCMaxErrorSumAchievable W⟩ fun _ h =>
    le_csSup (feedbackBCSumAchievable_bddAbove W) (FeedbackBCMaxErrorSumAchievable.toAverage h)

theorem feedbackBCZeroErrorSumCapacity_le_sumCapacity (W : FeedbackDMBC) :
    FeedbackBCZeroErrorSumCapacity W ≤ FeedbackBCSumCapacity W :=
  (feedbackBCZeroErrorSumCapacity_le_maxError W).trans (feedbackBCMaxErrorSumCapacity_le_sumCapacity W)

namespace FeedbackBC

/-- Two private noiseless binary wires, expressed as one joint kernel. -/
def toy : FeedbackDMBC where
  a := 2 * 2
  b := 2
  c := 2
  a_pos := by decide
  b_pos := by decide
  c_pos := by decide
  W x y z := if (finProdFinEquiv.symm x).1 = y then
    if (finProdFinEquiv.symm x).2 = z then 1 else 0 else 0
  W_nonneg _ _ _ := by split_ifs <;> norm_num
  W_sum_one x := by simp

def toyCode (n : ℕ) : FeedbackBCCode toy n (2 ^ n) (2 ^ n) where
  enc t i j _ _ := finProdFinEquiv (finFunctionFinEquiv.symm i t, finFunctionFinEquiv.symm j t)
  dec1 := finFunctionFinEquiv
  dec2 := finFunctionFinEquiv

theorem toy_zeroError (n : ℕ) : (toyCode n).ZeroError := by
  intro i j y z hp
  have hs (t : Fin n) : finFunctionFinEquiv.symm i t = y t ∧
      finFunctionFinEquiv.symm j t = z t := by
    have ht : toy.W ((toyCode n).input i j y z t) (y t) (z t) ≠ 0 := by
      intro h
      exact hp.ne' (Finset.prod_eq_zero (Finset.mem_univ t) (by rw [h, Rat.cast_zero]))
    simpa [toy, toyCode, FeedbackBCCode.input] using ht
  exact ⟨finFunctionFinEquiv.eq_symm_apply.mp (funext fun t => (hs t).1.symm),
    finFunctionFinEquiv.eq_symm_apply.mp (funext fun t => (hs t).2.symm)⟩

theorem toy_capacities :
    FeedbackBCZeroErrorSumCapacity toy = 2 ∧ FeedbackBCSumCapacity toy = 2 := by
  have hlog : Real.logb 2 ((2 : ℝ) * 2) = 2 := by
    rw [Real.logb_mul two_ne_zero two_ne_zero, Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hlo : 2 ≤ FeedbackBCZeroErrorSumCapacity toy :=
    le_csSup (feedbackBCZeroErrorSumRates_bddAbove toy)
      ⟨1, _, _, toyCode 1, Nat.one_pos, toy_zeroError 1, by simp [hlog]⟩
  have hhi : FeedbackBCSumCapacity toy ≤ 2 := by
    refine csSup_le ⟨0, zero_feedbackBCSumAchievable toy⟩ fun _ hr =>
      (FeedbackBCSumAchievable.le_logb hr).trans_eq ?_
    exact_mod_cast hlog
  have h := feedbackBCZeroErrorSumCapacity_le_sumCapacity toy
  exact ⟨le_antisymm (h.trans hhi) hlo, le_antisymm hhi (hlo.trans h)⟩

theorem toy_maxError_capacity : FeedbackBCMaxErrorSumCapacity toy = 2 :=
  le_antisymm ((feedbackBCMaxErrorSumCapacity_le_sumCapacity toy).trans_eq toy_capacities.2)
    (toy_capacities.1.symm.trans_le (feedbackBCZeroErrorSumCapacity_le_maxError toy))

end FeedbackBC

end ExtraChannels

#print axioms ExtraChannels.FeedbackDMBC.computable_iff_program
#print axioms ExtraChannels.FeedbackBCCode.sum_blockProb
#print axioms ExtraChannels.FeedbackBCCode.zeroError_iff_avgJointError_zero
#print axioms ExtraChannels.FeedbackBCCode.cast_maxJointErrorRat
#print axioms ExtraChannels.FeedbackBCCode.encode_eq
#print axioms ExtraChannels.FeedbackBCCode.exists_primrec_errors
#print axioms ExtraChannels.FeedbackBCCode.primrec_zeroError
#print axioms ExtraChannels.FeedbackBCCode.error_program
#print axioms ExtraChannels.FeedbackBCCode.zeroError_iff_maxJointError_zero
#print axioms ExtraChannels.FeedbackBCCode.zeroError_repeatBlock
#print axioms ExtraChannels.feedbackBCZeroErrorSumCapacity_le_maxError
#print axioms ExtraChannels.feedbackBCMaxErrorSumCapacity_le_sumCapacity
#print axioms ExtraChannels.feedbackBCZeroErrorSumCapacity_le_sumCapacity
#print axioms ExtraChannels.FeedbackBCSumCapacityUncomputable
#print axioms ExtraChannels.FeedbackBC.toy_capacities
#print axioms ExtraChannels.FeedbackBC.toy_maxError_capacity
