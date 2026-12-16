module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Computability.Halting
public import Mathlib.Computability.Primrec.List
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Deterministic two-user interference channels

One channel use has two private inputs and two separate outputs. Rates are in bits
per use. All four nonempty alphabets can grow with the instance.
-/

@[expose] public section

set_option autoImplicit false

namespace IC

/-- Two input alphabets, two output alphabets, and the two deterministic output maps. -/
structure DetIC2 where
  a1 : ℕ
  a2 : ℕ
  b1 : ℕ
  b2 : ℕ
  a1_pos : 0 < a1
  a2_pos : 0 < a2
  b1_pos : 0 < b1
  b2_pos : 0 < b2
  f1 : Fin a1 → Fin a2 → Fin b1
  f2 : Fin a1 → Fin a2 → Fin b2

namespace DetIC2

def dims (W : DetIC2) : ℕ × ℕ × ℕ × ℕ := (W.a1, W.a2, W.b1, W.b2)

/-- Alphabet sizes followed by the pairs of outputs in row-major input order. -/
abbrev Raw := (ℕ × ℕ × ℕ × ℕ) × List (ℕ × ℕ)

def toRaw (W : DetIC2) : Raw :=
  (W.dims, List.ofFn fun i : Fin (W.a1 * W.a2) =>
    let x := finProdFinEquiv.symm i
    ((W.f1 x.1 x.2).val, (W.f2 x.1 x.2).val))

def ValidRaw (t : Raw) : Prop :=
  0 < t.1.1 ∧ 0 < t.1.2.1 ∧ 0 < t.1.2.2.1 ∧ 0 < t.1.2.2.2 ∧
  t.2.length = t.1.1 * t.1.2.1 ∧
  ∀ p ∈ t.2, p.1 < t.1.2.2.1 ∧ p.2 < t.1.2.2.2

instance : DecidablePred ValidRaw := fun t => by unfold ValidRaw; infer_instance

theorem primrec_validRaw : PrimrecPred ValidRaw := by
  have bounds : PrimrecRel fun p b : ℕ × ℕ => p.1 < b.1 ∧ p.2 < b.2 :=
    (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).and
      (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
  have ha : Primrec (fun t : Raw => t.1.1) := Primrec.fst.comp Primrec.fst
  have hb : Primrec (fun t : Raw => t.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hout : Primrec (fun t : Raw => t.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  exact (Primrec.nat_lt.comp (Primrec.const 0) ha).and <|
    (Primrec.nat_lt.comp (Primrec.const 0) hb).and <|
    (Primrec.nat_lt.comp (Primrec.const 0) (Primrec.fst.comp hout)).and <|
    (Primrec.nat_lt.comp (Primrec.const 0) (Primrec.snd.comp hout)).and <|
    (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) (Primrec.nat_mul.comp ha hb)).and
      (bounds.forall_mem_list.comp Primrec.snd hout)

theorem valid_toRaw (W : DetIC2) : ValidRaw W.toRaw := by
  refine ⟨W.a1_pos, W.a2_pos, W.b1_pos, W.b2_pos, List.length_ofFn, fun p hp => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
  exact ⟨(W.f1 _ _).isLt, (W.f2 _ _).isLt⟩

def ofValidRaw (r : { t : Raw // ValidRaw t }) : DetIC2 := by
  rcases r with ⟨⟨⟨a1, a2, b1, b2⟩, l⟩, ha1, ha2, hb1, hb2, hlen, hbounds⟩
  have hi (x : Fin a1) (y : Fin a2) : (finProdFinEquiv (x, y)).val < l.length := by
    change l.length = a1 * a2 at hlen
    rw [hlen]
    exact (finProdFinEquiv (x, y)).isLt
  exact ⟨a1, a2, b1, b2, ha1, ha2, hb1, hb2,
    fun x y => ⟨(l[(finProdFinEquiv (x, y)).val]'(hi x y)).1,
      (hbounds _ (List.getElem_mem (hi x y))).1⟩,
    fun x y => ⟨(l[(finProdFinEquiv (x, y)).val]'(hi x y)).2,
      (hbounds _ (List.getElem_mem (hi x y))).2⟩⟩

def equivValidRaw : DetIC2 ≃ { t : Raw // ValidRaw t } where
  toFun W := ⟨W.toRaw, W.valid_toRaw⟩
  invFun := ofValidRaw
  left_inv W := by
    cases W
    dsimp only [ofValidRaw, toRaw, dims]
    congr 1 <;> funext x y <;>
      simp only [List.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply]
  right_inv r := by
    rcases r with ⟨⟨⟨a1, a2, b1, b2⟩, l⟩, ha1, ha2, hb1, hb2, hlen, hbounds⟩
    apply Subtype.ext
    refine Prod.ext rfl ?_
    apply List.ext_getElem
    · exact List.length_ofFn.trans hlen.symm
    · intro i hi hi'
      simp only [toRaw, ofValidRaw, List.getElem_ofFn, Prod.mk.eta]
      congr 1
      exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply ⟨i, hlen ▸ hi'⟩)

instance : Primcodable { t : Raw // ValidRaw t } := Primcodable.subtype primrec_validRaw

instance : Primcodable DetIC2 := Primcodable.ofEquiv _ equivValidRaw

theorem encode_eq (W : DetIC2) : Encodable.encode W = Encodable.encode W.toRaw := rfl

theorem primrec_ofValidRaw : Primrec ofValidRaw := Primrec.of_equiv_symm

theorem primrec_toRaw : Primrec toRaw := Primrec.subtype_val.comp Primrec.of_equiv

/-- Parse a printed table, rejecting empty alphabets, wrong lengths and invalid outputs. -/
def ofRaw? (t : Raw) : Option DetIC2 :=
  if h : ValidRaw t then some (ofValidRaw ⟨t, h⟩) else none

theorem ofRaw?_eq_some_iff {t : Raw} {W : DetIC2} : ofRaw? t = some W ↔ W.toRaw = t := by
  unfold ofRaw?
  split
  · rename_i h
    change some (equivValidRaw.symm ⟨t, h⟩) = some W ↔ _
    rw [Option.some.injEq, Equiv.symm_apply_eq, Subtype.ext_iff]
    exact eq_comm
  · rename_i h
    exact iff_of_false (by simp) fun he => h (he ▸ W.valid_toRaw)

@[simp] theorem ofRaw?_toRaw (W : DetIC2) : ofRaw? W.toRaw = some W :=
  ofRaw?_eq_some_iff.mpr rfl

theorem ofRaw?_eq_none_iff {t : Raw} : ofRaw? t = none ↔ ¬ValidRaw t := by
  unfold ofRaw?
  split <;> simp_all

theorem primrec_ofRaw? : Primrec ofRaw? := by
  refine ((Primrec.decode₂ (α := DetIC2)).comp Primrec.encode).of_eq fun t => ?_
  exact Option.ext fun W => by
    rw [Encodable.decode₂_eq_some, encode_eq, Encodable.encode_inj, ofRaw?_eq_some_iff]

theorem primrec_dims : Primrec dims := Primrec.fst.comp primrec_toRaw

theorem primrec_a1 : Primrec a1 := Primrec.fst.comp primrec_dims
theorem primrec_a2 : Primrec a2 := Primrec.fst.comp (Primrec.snd.comp primrec_dims)
theorem primrec_b1 : Primrec b1 :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp primrec_dims))
theorem primrec_b2 : Primrec b2 :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp primrec_dims))

theorem computable_dims : Computable dims := primrec_dims.to_comp

theorem primrec_iff {α : Type*} [Primcodable α] (f : α → DetIC2) :
    Primrec f ↔ Primrec (fun x => (f x).toRaw) := by
  rw [← Primrec.encode_iff (f := f), ← Primrec.encode_iff (f := fun x => (f x).toRaw)]
  rfl

/-- Computability of a channel construction is exactly computability of its printed table. -/
theorem computable_iff {α : Type*} [Primcodable α] (f : α → DetIC2) :
    Computable f ↔ Computable (fun x => (f x).toRaw) := by
  rw [← Computable.encode_iff (f := f), ← Computable.encode_iff (f := fun x => (f x).toRaw)]
  rfl

/-- A channel algorithm is computable exactly when its extension to all raw tables
is computable, returning `none` on malformed tables. -/
theorem computable_on_raw_iff {α : Type*} [Primcodable α] (f : DetIC2 → α) :
    Computable f ↔ Computable (fun t : Raw => (ofRaw? t).map f) := by
  constructor
  · intro hf
    exact primrec_ofRaw?.to_comp.option_map (hf.comp Computable.snd).to₂
  · intro hf
    exact Computable.option_some_iff.mp ((hf.comp primrec_toRaw.to_comp).of_eq fun W => by simp)

private theorem table_eq (W : DetIC2) {table : ℕ × ℕ → ℕ × ℕ}
    (hs : ∀ (x : Fin W.a1) (y : Fin W.a2),
      table (x.val, y.val) = ((W.f1 x y).val, (W.f2 x y).val)) :
    (List.range (W.a1 * W.a2)).map (fun i => table (i / W.a2, i % W.a2)) = W.toRaw.2 := by
  apply List.ext_getElem
  · simp [toRaw]
  · intro i h h'
    let j : Fin (W.a1 * W.a2) := ⟨i, by simpa [toRaw] using h'⟩
    simp only [List.getElem_map, List.getElem_range, toRaw, List.getElem_ofFn]
    exact hs (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

/-- To construct a channel uniformly it suffices to compute the sizes and the
two outputs on valid inputs. The table algorithm is unrestricted off the alphabet. -/
theorem primrec_of_table {α : Type*} [Primcodable α] (f : α → DetIC2)
    (hd : Primrec fun a => (f a).dims) {table : α → ℕ × ℕ → ℕ × ℕ}
    (ht : Primrec₂ table)
    (hs : ∀ a (x : Fin (f a).a1) (y : Fin (f a).a2),
      table a (x.val, y.val) = (((f a).f1 x y).val, ((f a).f2 x y).val)) : Primrec f := by
  have h1 : Primrec fun a => (f a).a1 := Primrec.fst.comp hd
  have h2 : Primrec fun a => (f a).a2 := Primrec.fst.comp (Primrec.snd.comp hd)
  have hi : Primrec₂ (fun a i => table a (i / (f a).a2, i % (f a).a2)) :=
    ht.comp Primrec.fst ((Primrec.nat_div.comp Primrec.snd (h2.comp Primrec.fst)).pair
      (Primrec.nat_mod.comp Primrec.snd (h2.comp Primrec.fst)))
  have hl := Primrec.list_map (Primrec.list_range.comp (Primrec.nat_mul.comp h1 h2)) hi
  exact (primrec_iff f).mpr ((hd.pair hl).of_eq fun a => Prod.ext rfl (table_eq _ (hs a)))

theorem computable_of_table {α : Type*} [Primcodable α] (f : α → DetIC2)
    (hd : Computable fun a => (f a).dims) {table : α → ℕ × ℕ → ℕ × ℕ}
    (ht : Computable₂ table)
    (hs : ∀ a (x : Fin (f a).a1) (y : Fin (f a).a2),
      table a (x.val, y.val) = (((f a).f1 x y).val, ((f a).f2 x y).val)) : Computable f := by
  have h1 : Computable fun a => (f a).a1 := Computable.fst.comp hd
  have h2 : Computable fun a => (f a).a2 := Computable.fst.comp (Computable.snd.comp hd)
  let row (a : α) (i : ℕ) := table a (i / (f a).a2, i % (f a).a2)
  have hi : Computable₂ row :=
    ht.comp Computable.fst
      ((Primrec.nat_div.to_comp.comp Computable.snd (h2.comp Computable.fst)).pair
        (Primrec.nat_mod.to_comp.comp Computable.snd (h2.comp Computable.fst)))
  have hstep : Computable₂ (fun (a : α) (p : ℕ × List (ℕ × ℕ)) => p.2 ++ [row a p.1]) :=
    Computable.list_concat.comp (Computable.snd.comp Computable.snd)
      (hi.comp Computable.fst (Computable.fst.comp Computable.snd))
  have hl : Computable fun a => (List.range ((f a).a1 * (f a).a2)).map (row a) := by
    refine (Computable.nat_rec (Primrec.nat_mul.to_comp.comp h1 h2)
      (Computable.const []) hstep).of_eq fun a => ?_
    induction (f a).a1 * (f a).a2 with
    | zero => rfl
    | succ n ih => simp [List.range_succ, ih]
  exact (computable_iff f).mpr ((hd.pair hl).of_eq fun a => Prod.ext rfl (table_eq _ (hs a)))

/-- Read the two outputs at natural-number inputs, rejecting out-of-alphabet indices. -/
def lookup (W : DetIC2) (p : ℕ × ℕ) : Option (ℕ × ℕ) :=
  if p.1 < W.a1 ∧ p.2 < W.a2 then W.toRaw.2[p.2 + W.a2 * p.1]? else none

theorem primrec₂_lookup : Primrec₂ lookup :=
  Primrec.ite
    ((Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd) (primrec_a1.comp Primrec.fst)).and
      (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.snd) (primrec_a2.comp Primrec.fst)))
    (Primrec.list_getElem?.comp (Primrec.snd.comp (primrec_toRaw.comp Primrec.fst))
      (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
        (Primrec.nat_mul.comp (primrec_a2.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))))
    (Primrec.const none)

@[simp] theorem lookup_fin (W : DetIC2) (x : Fin W.a1) (y : Fin W.a2) :
    W.lookup (x.val, y.val) = some ((W.f1 x y).val, (W.f2 x y).val) := by
  rw [lookup, ite_eq_left ⟨x.isLt, y.isLt⟩]
  change W.toRaw.2[(finProdFinEquiv (x, y)).val]? = _
  have hi : (finProdFinEquiv (x, y)).val < W.toRaw.2.length := by
    rw [toRaw, List.length_ofFn]
    exact (finProdFinEquiv (x, y)).isLt
  rw [List.getElem?_eq_getElem hi]
  simp only [toRaw, List.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply]

theorem finite_dims (d : ℕ × ℕ × ℕ × ℕ) : { W : DetIC2 | W.dims = d }.Finite := by
  rcases Set.eq_empty_or_nonempty { W : DetIC2 | W.dims = d } with h | ⟨W, hW⟩
  · rw [h]; exact Set.finite_empty
  change W.dims = d at hW
  subst d
  let build (p : (Fin W.a1 → Fin W.a2 → Fin W.b1) × (Fin W.a1 → Fin W.a2 → Fin W.b2)) :=
    { W with f1 := p.1, f2 := p.2 }
  apply (Set.finite_range build).subset
  rintro ⟨_, _, _, _, _, _, _, _, f, g⟩ he
  simp only [Set.mem_ofPred_eq, dims, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  exact ⟨(f, g), rfl⟩

end DetIC2

/-- Neither encoder sees the other message; neither decoder sees the other output. -/
structure ICCode (W : DetIC2) (n M1 M2 : ℕ) where
  enc1 : Fin M1 → Fin n → Fin W.a1
  enc2 : Fin M2 → Fin n → Fin W.a2
  dec1 : (Fin n → Fin W.b1) → Fin M1
  dec2 : (Fin n → Fin W.b2) → Fin M2

namespace ICCode

/-- The two decoder tables are indexed by base-`bᵢ` representations of output words. -/
def equivTables (W : DetIC2) (n M1 M2 : ℕ) :
    ICCode W n M1 M2 ≃ (Fin M1 → Fin n → Fin W.a1) × (Fin M2 → Fin n → Fin W.a2) ×
      (Fin (W.b1 ^ n) → Fin M1) × (Fin (W.b2 ^ n) → Fin M2) where
  toFun C := (C.enc1, C.enc2, C.dec1 ∘ finFunctionFinEquiv.symm, C.dec2 ∘ finFunctionFinEquiv.symm)
  invFun t := ⟨t.1, t.2.1, t.2.2.1 ∘ finFunctionFinEquiv, t.2.2.2 ∘ finFunctionFinEquiv⟩
  left_inv C := by simp [Function.comp_def]
  right_inv t := by simp [Function.comp_def]

instance (W : DetIC2) (n M1 M2 : ℕ) : Primcodable (ICCode W n M1 M2) :=
  Primcodable.ofEquiv _ (equivTables W n M1 M2)

variable {W : DetIC2} {n M1 M2 : ℕ} (C : ICCode W n M1 M2)

instance : Fintype (ICCode W n M1 M2) := Fintype.ofEquiv _ (equivTables W n M1 M2).symm

theorem primrec_toTables : Primrec (equivTables W n M1 M2) := Primrec.of_equiv
theorem primrec_ofTables : Primrec (equivTables W n M1 M2).symm := Primrec.of_equiv_symm

/-- The same four tables without type-level sizes: one row per message, then
one decoder entry per output word in `finFunctionFinEquiv` order. -/
abbrev Raw := List (List ℕ) × List (List ℕ) × List ℕ × List ℕ

def toRaw : Raw :=
  let t := equivTables W n M1 M2 C
  (List.ofFn fun i => List.ofFn fun k => (t.1 i k).val,
   List.ofFn fun j => List.ofFn fun k => (t.2.1 j k).val,
   List.ofFn fun u => (t.2.2.1 u).val, List.ofFn fun v => (t.2.2.2 v).val)

-- `Primcodable.finArrow` uses vectors, unlike the dependent `Encodable.finPi`.
open Encodable in
private theorem encode_ofFn {α β : Type} [Primcodable α] [Primcodable β] {k : ℕ}
    {f : Fin k → α} {g : Fin k → β} (h : ∀ i, encode (f i) = encode (g i)) :
    @encode _ Primcodable.toEncodable f = encode (List.ofFn g) := by
  change encode (List.Vector.ofFn f).toList = _
  rw [List.Vector.toList_ofFn]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.ofFn_succ, List.ofFn_succ, encode_list_cons, encode_list_cons]
    exact congrArg Nat.succ (congrArg₂ Nat.pair (h 0) (ih fun i => h i.succ))

open Encodable in
theorem encode_eq : encode C = encode C.toRaw := by
  let t := equivTables W n M1 M2 C
  change @encode _ Primcodable.toEncodable (t.1, t.2.1, t.2.2.1, t.2.2.2) = _
  simp only [toRaw, encode_prod_val]
  refine congrArg₂ Nat.pair ?_ (congrArg₂ Nat.pair ?_ (congrArg₂ Nat.pair ?_ ?_))
  · exact encode_ofFn fun _ => encode_ofFn fun _ => rfl
  · exact encode_ofFn fun _ => encode_ofFn fun _ => rfl
  · exact encode_ofFn fun _ => rfl
  · exact encode_ofFn fun _ => rfl

theorem primrec_toRaw : Primrec (@toRaw W n M1 M2) :=
  Primrec.encode_iff.mp (Primrec.encode.of_eq encode_eq)

/-- Encoder rows have length `n`; decoder tables cover *all* output words,
including ones never reached by this code. -/
def ValidRaw (W : DetIC2) (n M1 M2 : ℕ) (t : Raw) : Prop :=
  (t.1.length = M1 ∧ ∀ r ∈ t.1, r.length = n ∧ ∀ x ∈ r, x < W.a1) ∧
  (t.2.1.length = M2 ∧ ∀ r ∈ t.2.1, r.length = n ∧ ∀ x ∈ r, x < W.a2) ∧
  (t.2.2.1.length = W.b1 ^ n ∧ ∀ i ∈ t.2.2.1, i < M1) ∧
  (t.2.2.2.length = W.b2 ^ n ∧ ∀ j ∈ t.2.2.2, j < M2)

instance : DecidablePred (ValidRaw W n M1 M2) := fun t => by unfold ValidRaw; infer_instance

theorem valid_toRaw : ValidRaw W n M1 M2 C.toRaw := by
  simp [ValidRaw, toRaw]

def ofValidRaw {t : Raw} (h : ValidRaw W n M1 M2 t) : ICCode W n M1 M2 :=
  let word {k b : ℕ} (l : List ℕ) (hl : l.length = k ∧ ∀ x ∈ l, x < b) (i : Fin k) : Fin b :=
    have hi : i.val < l.length := hl.1.symm ▸ i.isLt
    ⟨l[i.val], hl.2 _ (List.getElem_mem hi)⟩
  let enc {m b : ℕ} (l : List (List ℕ))
      (hl : l.length = m ∧ ∀ r ∈ l, r.length = n ∧ ∀ x ∈ r, x < b) (i : Fin m) :=
    have hi : i.val < l.length := hl.1.symm ▸ i.isLt
    word l[i.val] (hl.2 _ (List.getElem_mem hi))
  (equivTables W n M1 M2).symm (enc _ h.1, enc _ h.2.1, word _ h.2.2.1, word _ h.2.2.2)

theorem toRaw_ofValidRaw {t : Raw} (h : ValidRaw W n M1 M2 t) : (ofValidRaw h).toRaw = t := by
  have word {k : ℕ} {l : List ℕ} (hl : l.length = k) :
      (List.ofFn fun i : Fin k => l[i.val]'(hl.symm ▸ i.isLt)) = l := by
    subst k
    exact List.ofFn_get l
  simp only [toRaw, ofValidRaw, Equiv.apply_symm_apply]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext (word h.2.2.1.1) (word h.2.2.2.1)))
  · refine List.ext_getElem (List.length_ofFn.trans h.1.1.symm) fun i _ hi => ?_
    rw [List.getElem_ofFn]
    exact word (h.1.2 _ (List.getElem_mem hi)).1
  · refine List.ext_getElem (List.length_ofFn.trans h.2.1.1.symm) fun i _ hi => ?_
    rw [List.getElem_ofFn]
    exact word (h.2.1.2 _ (List.getElem_mem hi)).1

def ofRaw? (W : DetIC2) (n M1 M2 : ℕ) (t : Raw) : Option (ICCode W n M1 M2) :=
  if h : ValidRaw W n M1 M2 t then some (ofValidRaw h) else none

theorem ofRaw?_eq_some_iff {C : ICCode W n M1 M2} {t : Raw} :
    ofRaw? W n M1 M2 t = some C ↔ C.toRaw = t := by
  unfold ofRaw?
  split
  · rw [Option.some.injEq, ← Encodable.encode_inj, encode_eq, encode_eq,
      Encodable.encode_inj, toRaw_ofValidRaw, eq_comm]
  · rename_i h
    exact iff_of_false (by simp) fun he => h (he ▸ C.valid_toRaw)

@[simp] theorem ofRaw?_toRaw : ofRaw? W n M1 M2 C.toRaw = some C :=
  ofRaw?_eq_some_iff.mpr rfl

theorem ofRaw?_eq_none_iff {t : Raw} : ofRaw? W n M1 M2 t = none ↔ ¬ValidRaw W n M1 M2 t := by
  unfold ofRaw?
  split <;> simp_all

theorem primrec_ofRaw? : Primrec (ofRaw? W n M1 M2) := by
  refine ((Primrec.decode₂ (α := ICCode W n M1 M2)).comp Primrec.encode).of_eq fun t => ?_
  exact Option.ext fun D => by
    rw [Encodable.decode₂_eq_some, encode_eq, Encodable.encode_inj, ofRaw?_eq_some_iff]

include C in
theorem M1_pos : 0 < M1 := Nat.zero_lt_of_lt (C.dec1 (fun _ => ⟨0, W.b1_pos⟩)).isLt

include C in
theorem M2_pos : 0 < M2 := Nat.zero_lt_of_lt (C.dec2 (fun _ => ⟨0, W.b2_pos⟩)).isLt

def out1 (i : Fin M1) (j : Fin M2) (t : Fin n) : Fin W.b1 :=
  W.f1 (C.enc1 i t) (C.enc2 j t)

def out2 (i : Fin M1) (j : Fin M2) (t : Fin n) : Fin W.b2 :=
  W.f2 (C.enc1 i t) (C.enc2 j t)

def Correct (i : Fin M1) (j : Fin M2) : Prop :=
  C.dec1 (C.out1 i j) = i ∧ C.dec2 (C.out2 i j) = j

instance (i : Fin M1) (j : Fin M2) : Decidable (C.Correct i j) := by
  unfold Correct
  infer_instance

def errors : Finset (Fin M1 × Fin M2) :=
  Finset.univ.filter fun p => ¬ C.Correct p.1 p.2

/-- Probability that at least one decoder fails for independent uniform messages. -/
noncomputable def avgJointError : ℝ := (C.errors.card : ℝ) / ((M1 : ℝ) * M2)

def ZeroError : Prop := ∀ i j, C.Correct i j

instance : Decidable C.ZeroError := by unfold ZeroError; infer_instance

theorem errors_card_eq_zero_iff : C.errors.card = 0 ↔ C.ZeroError := by
  simp [Finset.card_eq_zero, Finset.ext_iff, errors, ZeroError]

theorem avgJointError_nonneg : 0 ≤ C.avgJointError := by
  unfold avgJointError
  positivity

theorem avgJointError_le_one : C.avgJointError ≤ 1 := by
  have hp : 0 < (M1 : ℝ) * M2 := mul_pos (Nat.cast_pos.mpr C.M1_pos) (Nat.cast_pos.mpr C.M2_pos)
  rw [avgJointError, div_le_iff₀ hp, one_mul]
  have h := Finset.card_le_univ C.errors
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  exact_mod_cast h

theorem avgJointError_eq_zero_iff : C.avgJointError = 0 ↔ C.ZeroError := by
  have hp : 0 < (M1 : ℝ) * M2 := mul_pos (Nat.cast_pos.mpr C.M1_pos) (Nat.cast_pos.mpr C.M2_pos)
  rw [avgJointError, div_eq_zero_iff, or_iff_left hp.ne', Nat.cast_eq_zero, C.errors_card_eq_zero_iff]

/-- Each correctly decoded pair is in the image of the two decoders. -/
theorem message_bound : M1 * M2 ≤ (W.b1 * W.b2) ^ n + C.errors.card := by
  let good := Finset.univ.filter fun p : Fin M1 × Fin M2 => C.Correct p.1 p.2
  have hcard : good.card + C.errors.card = M1 * M2 := by
    unfold good errors
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  have hgood : good.card ≤ (Finset.univ :
      Finset ((Fin n → Fin W.b1) × (Fin n → Fin W.b2))).card := by
    apply Finset.card_le_card_of_surjOn (fun p => (C.dec1 p.1, C.dec2 p.2))
    intro p hp
    have h := (Finset.mem_filter.mp hp).2
    exact ⟨(C.out1 p.1 p.2, C.out2 p.1 p.2), Finset.mem_univ _, Prod.ext h.1 h.2⟩
  rw [← hcard]
  exact Nat.add_le_add_right (by simpa [Fintype.card_fun, mul_pow] using hgood) _

theorem message_bound_of_avgJointError_le_half (herr : C.avgJointError ≤ 1 / 2) :
    M1 * M2 ≤ 2 * (W.b1 * W.b2) ^ n := by
  have h1 : (0 : ℝ) < M1 := Nat.cast_pos.mpr C.M1_pos
  have h2 : (0 : ℝ) < M2 := Nat.cast_pos.mpr C.M2_pos
  rw [avgJointError, div_le_iff₀ (mul_pos h1 h2)] at herr
  have he : 2 * C.errors.card ≤ M1 * M2 := by
    exact_mod_cast (show 2 * (C.errors.card : ℝ) ≤ M1 * (M2 : ℝ) by linarith)
  have := C.message_bound
  omega

theorem sumRate_le (hn : 0 < n) (herr : C.avgJointError ≤ 1 / 2) :
    Real.logb 2 M1 / n + Real.logb 2 M2 / n ≤
      Real.logb 2 ((W.b1 : ℝ) * W.b2) + 1 / n := by
  have h1 : (0 : ℝ) < M1 := Nat.cast_pos.mpr C.M1_pos
  have h2 : (0 : ℝ) < M2 := Nat.cast_pos.mpr C.M2_pos
  have hb : 0 < (W.b1 : ℝ) * W.b2 := mul_pos (Nat.cast_pos.mpr W.b1_pos) (Nat.cast_pos.mpr W.b2_pos)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsize : (M1 : ℝ) * M2 ≤ 2 * ((W.b1 : ℝ) * W.b2) ^ n := by
    exact_mod_cast C.message_bound_of_avgJointError_le_half herr
  rw [← add_div, ← Real.logb_mul h1.ne' h2.ne', div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
  refine (Real.logb_le_logb_of_le (by norm_num) (mul_pos h1 h2) hsize).trans_eq ?_
  rw [Real.logb_mul two_ne_zero (pow_ne_zero _ hb.ne'), Real.logb_self_eq_one (by norm_num),
    Real.logb_pow]
  ring

/-- Pad with fixed inputs and discard the extra output coordinates. -/
def pad {m : ℕ} (h : n ≤ m) : ICCode W m M1 M2 where
  enc1 i t := if ht : t.val < n then C.enc1 i ⟨t.val, ht⟩ else ⟨0, W.a1_pos⟩
  enc2 j t := if ht : t.val < n then C.enc2 j ⟨t.val, ht⟩ else ⟨0, W.a2_pos⟩
  dec1 y := C.dec1 fun t => y (Fin.castLE h t)
  dec2 y := C.dec2 fun t => y (Fin.castLE h t)

@[simp] theorem correct_pad {m : ℕ} (h : n ≤ m) (i : Fin M1) (j : Fin M2) :
    (C.pad h).Correct i j ↔ C.Correct i j := by
  simp [Correct, pad, out1, out2]
  rfl

@[simp] theorem avgJointError_pad {m : ℕ} (h : n ≤ m) :
    (C.pad h).avgJointError = C.avgJointError := by
  simp only [avgJointError, errors, correct_pad]

@[simp] theorem zeroError_pad {m : ℕ} (h : n ≤ m) : (C.pad h).ZeroError ↔ C.ZeroError := by
  simp only [ZeroError, correct_pad]

/-- Send independent blocks, using the two Cartesian powers of the message sets. -/
def repeatBlock (k : ℕ) : ICCode W (k * n) (M1 ^ k) (M2 ^ k) where
  enc1 i t := C.enc1 (finFunctionFinEquiv.symm i (finProdFinEquiv.symm t).1)
    (finProdFinEquiv.symm t).2
  enc2 j t := C.enc2 (finFunctionFinEquiv.symm j (finProdFinEquiv.symm t).1)
    (finProdFinEquiv.symm t).2
  dec1 y := finFunctionFinEquiv fun b => C.dec1 fun t => y (finProdFinEquiv (b, t))
  dec2 y := finFunctionFinEquiv fun b => C.dec2 fun t => y (finProdFinEquiv (b, t))

theorem zeroError_repeatBlock (h : C.ZeroError) (k : ℕ) : (C.repeatBlock k).ZeroError := by
  intro i j
  constructor
  · apply finFunctionFinEquiv.symm.injective
    simp only [repeatBlock, out1, Equiv.symm_apply_apply]
    funext b
    exact (h (finFunctionFinEquiv.symm i b) (finFunctionFinEquiv.symm j b)).1
  · apply finFunctionFinEquiv.symm.injective
    simp only [repeatBlock, out2, Equiv.symm_apply_apply]
    funext b
    exact (h (finFunctionFinEquiv.symm i b) (finFunctionFinEquiv.symm j b)).2

private def oneMessage (W : DetIC2) (n : ℕ) : ICCode W n 1 1 where
  enc1 _ _ := ⟨0, W.a1_pos⟩
  enc2 _ _ := ⟨0, W.a2_pos⟩
  dec1 _ := 0
  dec2 _ := 0

private theorem zeroError_oneMessage (W : DetIC2) (n : ℕ) : (oneMessage W n).ZeroError :=
  fun _ _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩

end ICCode

/-- Vanishing joint average error, with both rates approached from below at all
sufficiently large blocklengths. -/
def InICCapacityRegion (W : DetIC2) (R : ℝ × ℝ) : Prop :=
  0 ≤ R.1 ∧ 0 ≤ R.2 ∧
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, 0 < n →
    ∃ (M1 M2 : ℕ) (C : ICCode W n M1 M2),
      0 < M1 ∧ 0 < M2 ∧
      R.1 - ε ≤ Real.logb 2 M1 / n ∧ R.2 - ε ≤ Real.logb 2 M2 / n ∧
      C.avgJointError ≤ ε

def ICCapacityRegion (W : DetIC2) : Set (ℝ × ℝ) := { R | InICCapacityRegion W R }

noncomputable def ICSumCapacity (W : DetIC2) : ℝ :=
  sSup { s : ℝ | ∃ R : ℝ × ℝ, InICCapacityRegion W R ∧ s = R.1 + R.2 }

/-- Sum rates attained by finite, positive-length zero-error product codes. -/
def ICZeroErrorSumRates (W : DetIC2) : Set ℝ :=
  { s : ℝ | ∃ (n M1 M2 : ℕ) (C : ICCode W n M1 M2),
    0 < n ∧ 0 < M1 ∧ 0 < M2 ∧ C.ZeroError ∧
    s = Real.logb 2 M1 / n + Real.logb 2 M2 / n }

noncomputable def ICZeroErrorSumCapacity (W : DetIC2) : ℝ := sSup (ICZeroErrorSumRates W)

private theorem repeated_rate {n m M : ℕ} {ε : ℝ} (hn : 0 < n) (hm : 0 < m)
    (hM : 0 < M) (he : Real.logb 2 M ≤ (m : ℝ) * ε) :
    Real.logb 2 M / n - ε ≤ Real.logb 2 (↑(M ^ (m / n)) : ℝ) / m := by
  have hlog : 0 ≤ Real.logb 2 M := Real.logb_nonneg (by norm_num) (by exact_mod_cast hM)
  have hlen : (m : ℝ) ≤ (↑(m / n) : ℝ) * n + n := by
    exact_mod_cast (Nat.lt_div_mul_add (a := m) hn).le
  rw [Nat.cast_pow, Real.logb_pow, le_div_iff₀ (Nat.cast_pos.mpr hm : (0 : ℝ) < m),
    sub_mul, div_mul_eq_mul_div, sub_le_iff_le_add, div_le_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n)]
  calc
    _ ≤ Real.logb 2 M * ((↑(m / n) : ℝ) * n + n) := mul_le_mul_of_nonneg_left hlen hlog
    _ = ((↑(m / n) : ℝ) * Real.logb 2 M + Real.logb 2 M) * n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (he.trans_eq (mul_comm _ _))) (Nat.cast_nonneg _)

/-- Repeat a fixed zero-error code and pad the last incomplete block. This gives
the required rates for every sufficiently large length, not just multiples of `n`. -/
theorem ICCode.inICCapacityRegion_of_zeroError {W : DetIC2} {n M1 M2 : ℕ}
    (C : ICCode W n M1 M2) (hn : 0 < n) (h : C.ZeroError) :
    InICCapacityRegion W (Real.logb 2 M1 / n, Real.logb 2 M2 / n) := by
  have hrate (M : ℕ) (hM : 0 < M) : 0 ≤ Real.logb 2 M / (n : ℝ) :=
    div_nonneg (Real.logb_nonneg (by norm_num) (by exact_mod_cast hM)) (Nat.cast_nonneg _)
  refine ⟨hrate _ C.M1_pos, hrate _ C.M2_pos, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (max (Real.logb 2 M1) (Real.logb 2 M2) / ε)
  refine ⟨N, fun m hm hm0 => ?_⟩
  have hmax := (div_le_iff₀ hε).mp (hN.le.trans (Nat.cast_le.mpr hm))
  let D := C.repeatBlock (m / n)
  refine ⟨_, _, D.pad (Nat.div_mul_le_self m n), D.M1_pos, D.M2_pos,
    repeated_rate hn hm0 C.M1_pos ((le_max_left _ _).trans hmax),
    repeated_rate hn hm0 C.M2_pos ((le_max_right _ _).trans hmax), ?_⟩
  rw [ICCode.avgJointError_pad, D.avgJointError_eq_zero_iff.mpr (C.zeroError_repeatBlock h _)]
  exact hε.le

theorem zero_mem_icCapacityRegion (W : DetIC2) : InICCapacityRegion W (0, 0) := by
  simpa using (ICCode.oneMessage W 1).inICCapacityRegion_of_zeroError Nat.one_pos
    (ICCode.zeroError_oneMessage W 1)

theorem InICCapacityRegion.sum_le {W : DetIC2} {R : ℝ × ℝ} (h : InICCapacityRegion W R) :
    R.1 + R.2 ≤ Real.logb 2 ((W.b1 : ℝ) * W.b2) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let δ := min (ε / 3) (1 / 2)
  obtain ⟨N, hN⟩ := h.2.2 δ (lt_min (by positivity) (by norm_num))
  obtain ⟨n, hn⟩ := exists_nat_gt (max (N : ℝ) (3 / ε))
  have hnN : N ≤ n := Nat.cast_le.mp ((le_max_left _ _).trans hn.le)
  have hne : 3 / ε < (n : ℝ) := (le_max_right _ _).trans_lt hn
  have hn' : (0 : ℝ) < n := lt_trans (by positivity) hne
  obtain ⟨_, _, C, _, _, h1, h2, herr⟩ := hN n hnN (Nat.cast_pos.mp hn')
  have hvol := C.sumRate_le (Nat.cast_pos.mp hn') (herr.trans (min_le_right _ _))
  have hi : 1 / (n : ℝ) ≤ ε / 3 := by
    rw [div_le_iff₀ hn']
    linarith [(div_lt_iff₀ hε).mp hne]
  have hd : δ ≤ ε / 3 := min_le_left _ _
  linarith

theorem isClosed_icCapacityRegion (W : DetIC2) : IsClosed (ICCapacityRegion W) := by
  rw [← closure_subset_iff_isClosed]
  intro R hR
  have hpos : ICCapacityRegion W ⊆ Set.Ici (0, 0) := fun _ h => ⟨h.1, h.2.1⟩
  have hR0 := closure_minimal hpos isClosed_Ici hR
  refine ⟨hR0.1, hR0.2, fun ε hε => ?_⟩
  obtain ⟨S, hS, hd⟩ := Metric.mem_closure_iff.mp hR (ε / 2) (half_pos hε)
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff, abs_lt, abs_lt] at hd
  obtain ⟨N, hN⟩ := hS.2.2 (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn hn0 => ?_⟩
  obtain ⟨M1, M2, C, h1, h2, hr1, hr2, herr⟩ := hN n hn hn0
  exact ⟨M1, M2, C, h1, h2, by linarith [hd.1.2], by linarith [hd.2.2],
    herr.trans (half_le_self hε.le)⟩

theorem isCompact_icCapacityRegion (W : DetIC2) : IsCompact (ICCapacityRegion W) := by
  let B := Real.logb 2 ((W.b1 : ℝ) * W.b2)
  refine (isCompact_Icc (a := (0, 0)) (b := (B, B))).of_isClosed_subset
    (isClosed_icCapacityRegion W) ?_
  intro R h
  change InICCapacityRegion W R at h
  exact ⟨⟨h.1, h.2.1⟩, (le_add_of_nonneg_right h.2.1).trans h.sum_le,
    (le_add_of_nonneg_left h.1).trans h.sum_le⟩

theorem icSumCapacity_nonempty (W : DetIC2) :
    { s : ℝ | ∃ R : ℝ × ℝ, InICCapacityRegion W R ∧ s = R.1 + R.2 }.Nonempty :=
  ⟨0, (0, 0), zero_mem_icCapacityRegion W, (add_zero _).symm⟩

theorem icSumCapacity_bddAbove (W : DetIC2) :
    BddAbove { s : ℝ | ∃ R : ℝ × ℝ, InICCapacityRegion W R ∧ s = R.1 + R.2 } :=
  ⟨Real.logb 2 ((W.b1 : ℝ) * W.b2), by rintro s ⟨R, hR, rfl⟩; exact hR.sum_le⟩

theorem le_icSumCapacity {W : DetIC2} {R : ℝ × ℝ} (hR : InICCapacityRegion W R) :
    R.1 + R.2 ≤ ICSumCapacity W :=
  le_csSup (icSumCapacity_bddAbove W) ⟨R, hR, rfl⟩

theorem icSumCapacity_nonneg (W : DetIC2) : 0 ≤ ICSumCapacity W := by
  simpa using le_icSumCapacity (zero_mem_icCapacityRegion W)

theorem zero_mem_icZeroErrorSumRates (W : DetIC2) : 0 ∈ ICZeroErrorSumRates W :=
  ⟨1, 1, 1, ICCode.oneMessage W 1, Nat.one_pos, Nat.one_pos, Nat.one_pos,
    ICCode.zeroError_oneMessage W 1, by simp⟩

theorem icZeroErrorSumCapacity_nonempty (W : DetIC2) : (ICZeroErrorSumRates W).Nonempty :=
  ⟨0, zero_mem_icZeroErrorSumRates W⟩

theorem icZeroErrorSumRates_subset (W : DetIC2) :
    ICZeroErrorSumRates W ⊆ { s : ℝ | ∃ R : ℝ × ℝ, InICCapacityRegion W R ∧ s = R.1 + R.2 } := by
  rintro s ⟨n, M1, M2, C, hn, _, _, h, rfl⟩
  exact ⟨_, C.inICCapacityRegion_of_zeroError hn h, rfl⟩

theorem icZeroErrorSumCapacity_bddAbove (W : DetIC2) : BddAbove (ICZeroErrorSumRates W) :=
  (icSumCapacity_bddAbove W).mono (icZeroErrorSumRates_subset W)

theorem le_icZeroErrorSumCapacity {W : DetIC2} {n M1 M2 : ℕ} {C : ICCode W n M1 M2}
    (hn : 0 < n) (h : C.ZeroError) :
    Real.logb 2 M1 / n + Real.logb 2 M2 / n ≤ ICZeroErrorSumCapacity W :=
  le_csSup (icZeroErrorSumCapacity_bddAbove W) ⟨n, M1, M2, C, hn, C.M1_pos, C.M2_pos, h, rfl⟩

theorem icZeroErrorSumCapacity_nonneg (W : DetIC2) : 0 ≤ ICZeroErrorSumCapacity W :=
  le_csSup (icZeroErrorSumCapacity_bddAbove W) (zero_mem_icZeroErrorSumRates W)

theorem icZeroErrorSumCapacity_le_icSumCapacity (W : DetIC2) :
    ICZeroErrorSumCapacity W ≤ ICSumCapacity W :=
  csSup_le_csSup (icSumCapacity_bddAbove W) (icZeroErrorSumCapacity_nonempty W)
    (icZeroErrorSumRates_subset W)

/-- A signed rational represented by `(negative, numerator, denominator - 1)`. -/
abbrev ICRat := Bool × ℕ × ℕ

namespace ICRat

def toRat (q : ICRat) : ℚ :=
  let r := (q.2.1 : ℚ) / ((q.2.2 + 1 : ℕ) : ℚ)
  if q.1 then -r else r

def toReal (q : ICRat) : ℝ := (q.toRat : ℝ)

def ofRat (q : ℚ) : ICRat := (decide (q.num < 0), q.num.natAbs, q.den - 1)

@[simp] theorem toRat_ofRat (q : ℚ) : (ofRat q).toRat = q := by
  simp only [ofRat, toRat, Nat.sub_add_cancel q.den_pos, decide_eq_true_eq]
  by_cases h : q.num < 0
  · rw [ite_eq_left h, ← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos h.le, Int.cast_neg,
      neg_div, neg_neg, Rat.num_div_den]
  · rw [ite_eq_right h, ← Int.cast_natCast, Int.natAbs_of_nonneg (not_lt.mp h), Rat.num_div_den]

@[simp] theorem toReal_ofRat (q : ℚ) : (ofRat q).toReal = (q : ℝ) := by
  rw [toReal, toRat_ofRat]

def posNum (q : ICRat) : ℕ := bif q.1 then 0 else q.2.1
def negNum (q : ICRat) : ℕ := bif q.1 then q.2.1 else 0

private theorem toReal_eq (q : ICRat) :
    q.toReal = ((q.posNum : ℝ) - q.negNum) / ((q.2.2 + 1 : ℕ) : ℝ) := by
  rcases q with ⟨s, p, d⟩
  cases s <;> simp [posNum, negNum, toReal, toRat, neg_div]

open Primrec

private theorem primrec_posNum : Primrec posNum := Primrec.cond fst (const 0) (fst.comp snd)
private theorem primrec_negNum : Primrec negNum := Primrec.cond fst (fst.comp snd) (const 0)
private theorem primrec_den : Primrec fun q : ICRat => q.2.2 + 1 := succ.comp (snd.comp snd)

/-- Compare signed fractions by natural-number cross products, without normalizing them. -/
theorem primrec_le : PrimrecRel fun p q : ICRat => p.toReal ≤ q.toReal := by
  have h : Primrec₂ fun p q : ICRat => p.posNum * (q.2.2 + 1) + q.negNum * (p.2.2 + 1) :=
    nat_add.comp (nat_mul.comp (primrec_posNum.comp fst) (primrec_den.comp snd))
      (nat_mul.comp (primrec_negNum.comp snd) (primrec_den.comp fst))
  refine (nat_le.comp h (h.comp snd fst)).of_eq fun ⟨p, q⟩ => ?_
  dsimp only
  rw [toReal_eq, toReal_eq, div_le_div_iff₀ (by positivity) (by positivity), sub_mul, sub_mul,
    sub_le_sub_iff]
  norm_cast

/-- Strict comparison with the rate of `M` messages in `n` uses, using only natural powers.
Moving the negative part to the right also handles signed zero. -/
def ltRate (q : ICRat) (n M : ℕ) : Prop :=
  0 < n ∧ 2 ^ (q.posNum * n) < M ^ (q.2.2 + 1) * 2 ^ (q.negNum * n)

instance (q : ICRat) (n M : ℕ) : Decidable (q.ltRate n M) := by unfold ltRate; infer_instance

theorem ltRate_iff (q : ICRat) {n M : ℕ} (hM : 0 < M) :
    q.ltRate n M ↔ 0 < n ∧ q.toReal < Real.logb 2 M / n := by
  unfold ltRate
  refine and_congr_right fun hn => ?_
  rw [toReal_eq, div_lt_div_iff₀ (by positivity) (by positivity), sub_mul, sub_lt_iff_lt_add,
    ← Nat.cast_lt (α := ℝ), Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat, ← Real.logb_lt_logb_iff (b := 2) (by norm_num) (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity)]
  simp only [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), Nat.cast_mul, mul_one]
  rw [mul_comm (↑(q.2.2 + 1) : ℝ)]

theorem primrec_ltRate {α : Type*} [Primcodable α] {q : α → ICRat} {n M : α → ℕ}
    (hq : Primrec q) (hn : Primrec n) (hM : Primrec M) :
    PrimrecPred fun a => (q a).ltRate (n a) (M a) := by
  have pow := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have lhs := pow.comp (const 2) (nat_mul.comp (primrec_posNum.comp hq) hn)
  have rhs := pow.comp (const 2) (nat_mul.comp (primrec_negNum.comp hq) hn)
  exact (nat_lt.comp (const 0) hn).and
    (nat_lt.comp lhs (nat_mul.comp (pow.comp hM (primrec_den.comp hq)) rhs))

end ICRat

namespace ICCode

variable {W : DetIC2} {n M1 M2 : ℕ}

/-- Exact joint error as a rational output, with no real-number computation. -/
def avgJointErrorRat (C : ICCode W n M1 M2) : ICRat := (false, C.errors.card, M1 * M2 - 1)

@[simp] theorem toReal_avgJointErrorRat (C : ICCode W n M1 M2) :
    C.avgJointErrorRat.toReal = C.avgJointError := by
  simp [avgJointErrorRat, ICRat.toReal, ICRat.toRat,
    Nat.sub_add_cancel (Nat.mul_pos C.M1_pos C.M2_pos), avgJointError]

-- These private extensions to arbitrary lists are used only on encoded codes.
-- On those inputs every table access below is in bounds.
private def readPair (W : DetIC2) (x y : List ℕ) : ℕ × ℕ :=
  let z (k : ℕ) := (W.lookup (x.getD k 0, y.getD k 0)).getD (0, 0)
  (∑ k ∈ Finset.range x.length, (z k).1 * W.b1 ^ k,
   ∑ k ∈ Finset.range x.length, (z k).2 * W.b2 ^ k)

private def errorAt (W : DetIC2) (t : Raw) (i j : ℕ) : ℕ :=
  let p := readPair W (t.1.getD i []) (t.2.1.getD j [])
  if t.2.2.1[p.1]? = some i ∧ t.2.2.2[p.2]? = some j then 0 else 1

private theorem getElem?_ofFn_fin {α : Type} (f : Fin n → α) (i : Fin n) :
    (List.ofFn f)[i.val]? = some (f i) := by
  rw [List.getElem?_ofFn, dite_eq_left i.isLt]

private theorem readPair_ofFn (x : Fin n → Fin W.a1) (y : Fin n → Fin W.a2) :
    readPair W (List.ofFn fun k => (x k).val) (List.ofFn fun k => (y k).val) =
      ((finFunctionFinEquiv fun k => W.f1 (x k) (y k)).val,
       (finFunctionFinEquiv fun k => W.f2 (x k) (y k)).val) := by
  simp only [readPair, List.length_ofFn, ← Fin.sum_univ_eq_sum_range, List.getD_eq_getElem?_getD,
    getElem?_ofFn_fin, Option.getD_some, DetIC2.lookup_fin, finFunctionFinEquiv_apply]

private theorem errorAt_toRaw (C : ICCode W n M1 M2) (i : Fin M1) (j : Fin M2) :
    errorAt W C.toRaw i.val j.val = if C.Correct i j then 0 else 1 := by
  simp only [errorAt, toRaw, equivTables, Equiv.coe_fn_mk, Function.comp_apply,
    List.getD_eq_getElem?_getD, getElem?_ofFn_fin, Option.getD_some, readPair_ofFn,
    Equiv.symm_apply_apply, Option.some.injEq, Fin.val_inj, Correct]
  rfl

open Primrec

private theorem primrec_sum_range {α : Type} [Primcodable α] {n : α → ℕ} {f : α → ℕ → ℕ}
    (hn : Primrec n) (hf : Primrec₂ f) : Primrec fun a => ∑ i ∈ Finset.range (n a), f a i := by
  refine (nat_rec' hn (const 0) (nat_add.comp (snd.comp snd)
    (hf.comp fst (fst.comp snd))).to₂).of_eq fun a => ?_
  induction n a with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ]; exact congrArg (· + f a m) ih

private theorem primrec_errorAt {α : Type} [Primcodable α] {w : α → DetIC2} {t : α → Raw}
    {i j : α → ℕ} (hw : Primrec w) (ht : Primrec t) (hi : Primrec i) (hj : Primrec j) :
    Primrec fun a => errorAt (w a) (t a) (i a) (j a) := by
  have hx := (list_getD []).comp (fst.comp ht) hi
  have hy := (list_getD []).comp (fst.comp (snd.comp ht)) hj
  have hz := option_getD.comp (DetIC2.primrec₂_lookup.comp (hw.comp fst)
    (((list_getD 0).comp (hx.comp fst) snd).pair ((list_getD 0).comp (hy.comp fst) snd)))
    (const (0, 0))
  have hp := Primrec₂.unpaired'.mp Nat.Primrec.pow
  have hu := primrec_sum_range (list_length.comp hx) (nat_mul.comp (fst.comp hz)
    (hp.comp (DetIC2.primrec_b1.comp (hw.comp fst)) snd)).to₂
  have hv := primrec_sum_range (list_length.comp hx) (nat_mul.comp (snd.comp hz)
    (hp.comp (DetIC2.primrec_b2.comp (hw.comp fst)) snd)).to₂
  have hd := snd.comp (snd.comp ht)
  exact Primrec.ite ((Primrec.eq.comp (list_getElem?.comp (fst.comp hd) hu) (option_some.comp hi)).and
    (Primrec.eq.comp (list_getElem?.comp (snd.comp hd) hv) (option_some.comp hj))) (const 0) (const 1)

/-- One evaluator for all channels, blocklengths and message sizes. Its only
inputs are the channel and the ordinary encoding of the four code tables. -/
theorem exists_primrec_avgJointErrorRat :
    ∃ f : DetIC2 → ℕ → ICRat, Primrec₂ f ∧ ∀ {W : DetIC2} {n M1 M2 : ℕ}
      (C : ICCode W n M1 M2), f W (Encodable.encode C) = C.avgJointErrorRat := by
  let f (W : DetIC2) (k : ℕ) : ICRat :=
    let t := Denumerable.ofNat Raw k
    (false, ∑ i ∈ Finset.range t.1.length, ∑ j ∈ Finset.range t.2.1.length, errorAt W t i j,
      t.1.length * t.2.1.length - 1)
  refine ⟨f, ?_, ?_⟩
  · have ht : Primrec (fun p : DetIC2 × ℕ => Denumerable.ofNat Raw p.2) :=
      (Primrec.ofNat _).comp snd
    have h1 := list_length.comp (fst.comp ht)
    have h2 := list_length.comp (fst.comp (snd.comp ht))
    have he := primrec_sum_range h1 (primrec_sum_range (h2.comp fst)
      (primrec_errorAt (fst.comp (fst.comp fst)) (ht.comp (fst.comp fst)) (snd.comp fst) snd).to₂).to₂
    exact (const false).pair (he.pair (nat_sub.comp (nat_mul.comp h1 h2) (const 1)))
  · intro W n M1 M2 C
    have h1 : C.toRaw.1.length = M1 := List.length_ofFn
    have h2 : C.toRaw.2.1.length = M2 := List.length_ofFn
    dsimp only [f]
    rw [C.encode_eq, Denumerable.ofNat_encode, h1, h2]
    simp only [← Fin.sum_univ_eq_sum_range, errorAt_toRaw, avgJointErrorRat, errors,
      Finset.card_filter, Fintype.sum_prod_type, ite_not]

theorem exists_primrec_zeroError :
    ∃ f : DetIC2 → ℕ → Bool, Primrec₂ f ∧ ∀ {W : DetIC2} {n M1 M2 : ℕ}
      (C : ICCode W n M1 M2), f W (Encodable.encode C) = decide C.ZeroError := by
  obtain ⟨f, hf, h⟩ := exists_primrec_avgJointErrorRat
  refine ⟨_, (Primrec.eq.comp (fst.comp (snd.comp hf)) (const 0)).decide.to₂, ?_⟩
  intro W n M1 M2 C
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, h C]
  exact C.errors_card_eq_zero_iff

theorem primrec_avgJointErrorRat : Primrec (@avgJointErrorRat W n M1 M2) := by
  obtain ⟨f, hf, h⟩ := exists_primrec_avgJointErrorRat
  exact (hf.comp (const W) Primrec.encode).of_eq h

theorem primrec_zeroError : PrimrecPred (@ZeroError W n M1 M2) := by
  obtain ⟨f, hf, h⟩ := exists_primrec_zeroError
  exact Primrec.primrecPred ((hf.comp (const W) Primrec.encode).of_eq h)

/-- Checked evaluation on untyped tables. A malformed code has no error value. -/
def avgJointErrorRat? (W : DetIC2) (n M1 M2 : ℕ) (t : Raw) : Option ICRat :=
  (ofRaw? W n M1 M2 t).map avgJointErrorRat

theorem avgJointErrorRat?_eq_some_iff {t : Raw} {q : ICRat} :
    avgJointErrorRat? W n M1 M2 t = some q ↔
      ∃ C : ICCode W n M1 M2, C.toRaw = t ∧ C.avgJointErrorRat = q := by
  simp only [avgJointErrorRat?, Option.map_eq_some_iff, ofRaw?_eq_some_iff]

theorem avgJointErrorRat?_eq_none_iff {t : Raw} :
    avgJointErrorRat? W n M1 M2 t = none ↔ ¬ValidRaw W n M1 M2 t := by
  simp [avgJointErrorRat?, ofRaw?_eq_none_iff]

theorem avgJointErrorRat?_eq_zero_iff {t : Raw} :
    avgJointErrorRat? W n M1 M2 t = some (false, 0, M1 * M2 - 1) ↔
      ∃ C : ICCode W n M1 M2, C.toRaw = t ∧ C.ZeroError := by
  simp only [avgJointErrorRat?_eq_some_iff, avgJointErrorRat, Prod.mk.injEq,
    errors_card_eq_zero_iff, and_true, true_and]

/-- Enumerate both encoder tables and both full decoder tables independently. -/
def allRaw (W : DetIC2) (n M1 M2 : ℕ) : List Raw :=
  let rows {β : Type} (k : ℕ) (l : List β) := (List.replicate k l).sections
  rows M1 (rows n (List.range W.a1)) ×ˢ rows M2 (rows n (List.range W.a2)) ×ˢ
    rows (W.b1 ^ n) (List.range M1) ×ˢ rows (W.b2 ^ n) (List.range M2)

theorem mem_allRaw {t : Raw} : t ∈ allRaw W n M1 M2 ↔ ValidRaw W n M1 M2 t := by
  have mem {β : Type} {l r : List β} {k : ℕ} :
      r ∈ (List.replicate k l).sections ↔ r.length = k ∧ ∀ x ∈ r, x ∈ l := by
    induction k generalizing r with
    | zero => cases r <;> simp [List.sections]
    | succ k ih =>
      cases r <;> simp [List.replicate_succ, List.sections, List.mem_flatMap, ih,
        and_assoc, and_left_comm, and_comm]
  rcases t with ⟨x, y, u, v⟩
  simp only [allRaw, List.mem_product, mem, List.mem_range, ValidRaw]

section

variable {α : Type*} [Primcodable α] {w : α → DetIC2} {k m₁ m₂ : α → ℕ} {t : α → Raw}
  (hw : Primrec w) (hk : Primrec k) (h₁ : Primrec m₁) (h₂ : Primrec m₂) (ht : Primrec t)
include hw hk h₁ h₂ ht

theorem primrec_validRaw :
    PrimrecPred fun a => ValidRaw (w a) (k a) (m₁ a) (m₂ a) (t a) := by
  have word : PrimrecRel fun (l : List ℕ) (d : ℕ × ℕ) =>
      l.length = d.1 ∧ ∀ x ∈ l, x < d.2 :=
    (Primrec.eq.comp (list_length.comp fst) (fst.comp snd)).and
      (nat_lt.forall_mem_list.comp fst (snd.comp snd))
  have hx := fst.comp ht
  have hy := fst.comp (snd.comp ht)
  have hd := snd.comp (snd.comp ht)
  have hp := Primrec₂.unpaired'.mp Nat.Primrec.pow
  exact ((Primrec.eq.comp (list_length.comp hx) h₁).and
    (word.forall_mem_list.comp hx (hk.pair (DetIC2.primrec_a1.comp hw)))).and <|
    ((Primrec.eq.comp (list_length.comp hy) h₂).and
      (word.forall_mem_list.comp hy (hk.pair (DetIC2.primrec_a2.comp hw)))).and <|
    (word.comp (fst.comp hd) ((hp.comp (DetIC2.primrec_b1.comp hw) hk).pair h₁)).and
      (word.comp (snd.comp hd) ((hp.comp (DetIC2.primrec_b2.comp hw) hk).pair h₂))

/-- Validation and exact evaluation are uniform in the channel and all three sizes. -/
theorem primrec_avgJointErrorRat? :
    Primrec fun a => avgJointErrorRat? (w a) (k a) (m₁ a) (m₂ a) (t a) := by
  obtain ⟨f, hf, hs⟩ := exists_primrec_avgJointErrorRat
  refine (Primrec.ite (primrec_validRaw hw hk h₁ h₂ ht)
    (option_some.comp (hf.comp hw (Primrec.encode.comp ht))) (const none)).of_eq fun a => ?_
  split
  · rename_i h
    have he := hs (ofValidRaw h)
    rw [encode_eq, toRaw_ofValidRaw] at he
    exact (avgJointErrorRat?_eq_some_iff.mpr ⟨_, toRaw_ofValidRaw h, he.symm⟩).symm
  · rename_i h
    exact (avgJointErrorRat?_eq_none_iff.mpr h).symm

theorem primrec_zeroErrorRaw : PrimrecPred fun a =>
    ∃ C : ICCode (w a) (k a) (m₁ a) (m₂ a), C.toRaw = t a ∧ C.ZeroError := by
  exact (Primrec.eq.comp (primrec_avgJointErrorRat? hw hk h₁ h₂ ht)
    (option_some.comp ((const false).pair ((const 0).pair
      (nat_sub.comp (nat_mul.comp h₁ h₂) (const 1)))))).of_eq fun _ => avgJointErrorRat?_eq_zero_iff

omit ht

theorem primrec_allRaw : Primrec fun a => allRaw (w a) (k a) (m₁ a) (m₂ a) := by
  have rows {β : Type} [Primcodable β] : Primrec₂ fun (l : List β) (r : ℕ) =>
      (List.replicate r l).sections := by
    have step : Primrec₂ fun (l : List β) (p : ℕ × List (List β)) =>
        p.2.flatMap fun w => l.map fun x => x :: w :=
      list_flatMap (snd.comp snd)
        (list_map (fst.comp fst) (list_cons.comp snd (snd.comp fst)).to₂).to₂
    refine (Primrec.nat_rec (const [[]]) step).of_eq fun l r => ?_
    induction r with
    | zero => rfl
    | succ r ih => simp [List.replicate_succ, List.sections, ih]
  have prod {β γ : Type} [Primcodable β] [Primcodable γ] : Primrec₂ (@List.product β γ) :=
    list_flatMap fst (list_map (snd.comp fst) ((snd.comp fst).pair snd).to₂).to₂
  have hp := Primrec₂.unpaired'.mp Nat.Primrec.pow
  exact prod.comp (rows.comp (rows.comp (list_range.comp (DetIC2.primrec_a1.comp hw)) hk) h₁) <|
    prod.comp (rows.comp (rows.comp (list_range.comp (DetIC2.primrec_a2.comp hw)) hk) h₂) <|
    prod.comp (rows.comp (list_range.comp h₁) (hp.comp (DetIC2.primrec_b1.comp hw) hk))
      (rows.comp (list_range.comp h₂) (hp.comp (DetIC2.primrec_b2.comp hw) hk))

/-- Finite-block feasibility is decidable uniformly in the channel, sizes and rational tolerance. -/
theorem primrec_exists_avgJointError_le {q : α → ICRat} (hq : Primrec q) :
    PrimrecPred fun a => ∃ C : ICCode (w a) (k a) (m₁ a) (m₂ a), C.avgJointError ≤ (q a).toReal := by
  obtain ⟨f, hf, hs⟩ := exists_primrec_avgJointErrorRat
  have test : PrimrecRel fun (t : Raw) (a : α) =>
      (f (w a) (Encodable.encode t)).toReal ≤ (q a).toReal :=
    ICRat.primrec_le.comp (hf.comp (hw.comp snd) (Primrec.encode.comp fst)) (hq.comp snd)
  refine (test.exists_mem_list.comp (primrec_allRaw hw hk h₁ h₂) Primrec.id).of_eq fun a => ?_
  have eval (C : ICCode (w a) (k a) (m₁ a) (m₂ a)) :
      (f (w a) (Encodable.encode C.toRaw)).toReal = C.avgJointError := by
    rw [← C.encode_eq, hs, toReal_avgJointErrorRat]
  constructor
  · rintro ⟨t, ht, hle⟩
    refine ⟨ofValidRaw (mem_allRaw.mp ht), ?_⟩
    rwa [← eval, toRaw_ofValidRaw]
  · rintro ⟨C, hC⟩
    exact ⟨C.toRaw, mem_allRaw.mpr C.valid_toRaw, (eval C).trans_le hC⟩

theorem primrec_exists_zeroError :
    PrimrecPred fun a => ∃ C : ICCode (w a) (k a) (m₁ a) (m₂ a), C.ZeroError := by
  refine (primrec_exists_avgJointError_le hw hk h₁ h₂ (const (false, 0, 0))).of_eq fun a => ?_
  refine exists_congr fun C => ?_
  rw [show ICRat.toReal (false, 0, 0) = 0 by simp [ICRat.toReal, ICRat.toRat],
    ← C.avgJointError_eq_zero_iff]
  exact ⟨fun h => le_antisymm h C.avgJointError_nonneg, fun h => h.le⟩

end

end ICCode

/-- Strict rational rate targets at length `n`, with joint error at most `1/(k+2)`.
The targets may be negative so the test also handles boundary points on either axis. -/
def ICBlockTest (W : DetIC2) (n : ℕ) (r₁ r₂ : ICRat) (k : ℕ) : Prop :=
  ∃ M1 M2 : ℕ, r₁.ltRate n M1 ∧ r₂.ltRate n M2 ∧
    ∃ C : ICCode W n M1 M2, C.avgJointError ≤ 1 / ((k : ℝ) + 2)

open Primrec in
/-- The message counts need not be supplied: the success probability is at least
one half, so each count is bounded by twice the number of output-word pairs. -/
theorem primrec_icBlockTest {α : Type*} [Primcodable α] {w : α → DetIC2}
    {n k : α → ℕ} {r₁ r₂ : α → ICRat} (hw : Primrec w) (hn : Primrec n)
    (h₁ : Primrec r₁) (h₂ : Primrec r₂) (hk : Primrec k) :
    PrimrecPred fun a => ICBlockTest (w a) (n a) (r₁ a) (r₂ a) (k a) := by
  let B (a : α) := 2 * ((w a).b1 * (w a).b2) ^ n a
  have rows : Primrec fun a => List.range (B a + 1) :=
    list_range.comp (succ.comp (nat_mul.comp (const 2) ((Primrec₂.unpaired'.mp Nat.Primrec.pow).comp
      (nat_mul.comp (DetIC2.primrec_b1.comp hw) (DetIC2.primrec_b2.comp hw)) hn)))
  let test (a : α) (i j : ℕ) := (r₁ a).ltRate (n a) i ∧ (r₂ a).ltRate (n a) j ∧
    ∃ C : ICCode (w a) (n a) i j, C.avgJointError ≤ 1 / ((k a : ℝ) + 2)
  have inner : PrimrecRel fun j (p : ℕ × α) => test p.2 p.1 j := by
    have ha : Primrec fun p : ℕ × ℕ × α => p.2.2 := snd.comp snd
    have hq : Primrec fun p : ℕ × ℕ × α => (false, 1, k p.2.2 + 1) :=
      (const false).pair ((const 1).pair (succ.comp (hk.comp ha)))
    refine (ICRat.primrec_ltRate (h₁.comp ha) (hn.comp ha) (fst.comp snd)).and <|
      (ICRat.primrec_ltRate (h₂.comp ha) (hn.comp ha) fst).and ?_
    refine (ICCode.primrec_exists_avgJointError_le (hw.comp ha) (hn.comp ha)
      (fst.comp snd) fst hq).of_eq fun p => ?_
    simp [ICRat.toReal, ICRat.toRat, add_assoc, one_add_one_eq_two]
  have outer : PrimrecRel fun i a => ∃ j ∈ List.range (B a + 1), test a i j :=
    inner.exists_mem_list.comp (rows.comp snd) Primrec.id
  refine (outer.exists_mem_list.comp rows Primrec.id).of_eq fun a => ?_
  simp only [List.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨i, _, j, _, h⟩
    exact ⟨i, j, h⟩
  · rintro ⟨i, j, hi, hj, C, he⟩
    have h : i * j ≤ B a := C.message_bound_of_avgJointError_le_half
      (he.trans (one_div_le_one_div_of_le (by norm_num) (le_add_of_nonneg_left (Nat.cast_nonneg _))))
    exact ⟨i, (Nat.le_mul_of_pos_right i C.M2_pos).trans h, j,
      (Nat.le_mul_of_pos_left j C.M1_pos).trans h, hi, hj, C, he⟩

/-- Only the quantifiers over accuracy and sufficiently large lengths are unbounded.
At rational rates all comparisons and the individual block tests are primitive recursive. -/
theorem inICCapacityRegion_iff_blockTest (W : DetIC2) (R : ℝ × ℝ) :
    InICCapacityRegion W R ↔ 0 ≤ R.1 ∧ 0 ≤ R.2 ∧
      ∀ r₁ r₂ : ICRat, r₁.toReal < R.1 → r₂.toReal < R.2 →
        ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ICBlockTest W n r₁ r₂ k := by
  constructor
  · rintro ⟨h₁, h₂, h⟩
    refine ⟨h₁, h₂, fun r₁ r₂ hr₁ hr₂ k => ?_⟩
    have hd : 0 < min (R.1 - r₁.toReal) (min (R.2 - r₂.toReal) (1 / ((k : ℝ) + 2))) :=
      lt_min (sub_pos.mpr hr₁) (lt_min (sub_pos.mpr hr₂) (by positivity))
    obtain ⟨N, hN⟩ := h _ (half_pos hd)
    obtain ⟨hd₁, hd₂, he⟩ := (lt_min_iff.trans (and_congr_right' lt_min_iff)).mp (half_lt_self hd)
    refine ⟨N + 1, fun n hn => ?_⟩
    have hn0 := (Nat.succ_pos N).trans_le hn
    obtain ⟨i, j, C, _, _, hi, hj, herr⟩ := hN n (Nat.le_of_succ_le hn) hn0
    exact ⟨i, j, (r₁.ltRate_iff C.M1_pos).mpr ⟨hn0, by linarith⟩,
      (r₂.ltRate_iff C.M2_pos).mpr ⟨hn0, by linarith⟩, C, herr.trans he.le⟩
  · rintro ⟨h₁, h₂, h⟩
    refine ⟨h₁, h₂, fun ε hε => ?_⟩
    obtain ⟨x, hx, hx'⟩ := exists_rat_btwn (sub_lt_self R.1 hε)
    obtain ⟨y, hy, hy'⟩ := exists_rat_btwn (sub_lt_self R.2 hε)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := h (ICRat.ofRat x) (ICRat.ofRat y) (by simpa) (by simpa) k
    refine ⟨N, fun n hn _ => ?_⟩
    obtain ⟨i, j, hi, hj, C, he⟩ := hN n hn
    rw [ICRat.ltRate_iff _ C.M1_pos, ICRat.toReal_ofRat] at hi
    rw [ICRat.ltRate_iff _ C.M2_pos, ICRat.toReal_ofRat] at hj
    exact ⟨i, j, C, C.M1_pos, C.M2_pos, (hx.trans hi.2).le, (hy.trans hj.2).le,
      he.trans ((one_div_le_one_div_of_le (by positivity) (by linarith)).trans hk.le)⟩

/-- A strict lower bound has a finite witness, even when the supremum is not attained. -/
theorem lt_icZeroErrorSumCapacity_iff (W : DetIC2) (q : ICRat) :
    q.toReal < ICZeroErrorSumCapacity W ↔
      ∃ n M1 M2 : ℕ, q.ltRate n (M1 * M2) ∧ ∃ C : ICCode W n M1 M2, C.ZeroError := by
  have rate {n M1 M2 : ℕ} (C : ICCode W n M1 M2) :
      q.ltRate n (M1 * M2) ↔ 0 < n ∧
        q.toReal < Real.logb 2 M1 / n + Real.logb 2 M2 / n := by
    rw [q.ltRate_iff (Nat.mul_pos C.M1_pos C.M2_pos), Nat.cast_mul,
      Real.logb_mul (Nat.cast_ne_zero.mpr C.M1_pos.ne') (Nat.cast_ne_zero.mpr C.M2_pos.ne'), add_div]
  constructor
  · intro h
    obtain ⟨_, ⟨n, M1, M2, C, hn, _, _, hz, rfl⟩, hr⟩ :=
      exists_lt_of_lt_csSup (icZeroErrorSumCapacity_nonempty W) h
    exact ⟨n, M1, M2, (rate C).mpr ⟨hn, hr⟩, C, hz⟩
  · rintro ⟨n, M1, M2, ht, C, hz⟩
    obtain ⟨hn, hr⟩ := (rate C).mp ht
    exact hr.trans_le (le_icZeroErrorSumCapacity hn hz)

open Primrec in
/-- Search all triples of blocklength and message sizes. This semidecides strict
lower thresholds; it does not give a stopping rule at or above capacity. -/
theorem icZeroErrorSumCapacity_gt_re :
    REPred fun p : DetIC2 × ICRat => p.2.toReal < ICZeroErrorSumCapacity p.1 := by
  have hs : Primrec fun p : (DetIC2 × ICRat) × ℕ => Denumerable.ofNat (ℕ × ℕ × ℕ) p.2 :=
    (Primrec.ofNat _).comp snd
  have hn := fst.comp hs
  have h₁ := fst.comp (snd.comp hs)
  have h₂ := snd.comp (snd.comp hs)
  obtain ⟨_, test⟩ := (ICRat.primrec_ltRate (snd.comp fst) hn (nat_mul.comp h₁ h₂)).and
    (ICCode.primrec_exists_zeroError (fst.comp fst) hn h₁ h₂)
  refine (Partrec.rfind test.to_comp.to₂.partrec₂).dom_re.of_eq fun ⟨W, q⟩ => ?_
  rw [lt_icZeroErrorSumCapacity_iff]
  simp only [Nat.rfind_dom, PFun.coe_val, Part.mem_some_iff, true_eq_decide_iff, Part.some_dom,
    implies_true, and_true]
  constructor
  · rintro ⟨k, h⟩
    exact ⟨_, _, _, h⟩
  · rintro ⟨n, M1, M2, h⟩
    exact ⟨Encodable.encode (n, M1, M2), by rwa [Denumerable.ofNat_encode]⟩

/-- Two-sided Hausdorff approximation in the coordinatewise maximum norm. -/
def ApproximatesICCapacityRegion (W : DetIC2) (L : List (ICRat × ICRat)) (ε : ℝ) : Prop :=
  (∀ R, InICCapacityRegion W R →
    ∃ p ∈ L, |R.1 - p.1.toReal| ≤ ε ∧ |R.2 - p.2.toReal| ≤ ε) ∧
  (∀ p ∈ L, ∃ R, InICCapacityRegion W R ∧
    |R.1 - p.1.toReal| ≤ ε ∧ |R.2 - p.2.toReal| ≤ ε)

/-- Each region admits finite rational approximations; no uniform choice is asserted. -/
theorem exists_approximatesICCapacityRegion (W : DetIC2) {ε : ℝ} (hε : 0 < ε) :
    ∃ L, ApproximatesICCapacityRegion W L ε := by
  have hrat (x : ℝ) : ∃ q : ICRat, |x - q.toReal| < ε := by
    obtain ⟨q, hlo, hhi⟩ := exists_rat_btwn (show x - ε < x + ε by linarith)
    refine ⟨ICRat.ofRat q, ?_⟩
    rw [ICRat.toReal_ofRat, abs_lt]
    constructor <;> linarith
  choose q hq using hrat
  let center (R : ICCapacityRegion W) := (q R.val.1, q R.val.2)
  let U (R : ICCapacityRegion W) := Metric.ball ((center R).1.toReal, (center R).2.toReal) ε
  have hcover : ICCapacityRegion W ⊆ ⋃ R, U R := by
    intro R hR
    exact Set.mem_iUnion.mpr ⟨⟨R, hR⟩, max_lt (hq R.1) (hq R.2)⟩
  obtain ⟨t, ht⟩ := (isCompact_icCapacityRegion W).elim_finite_subcover U
    (fun _ => Metric.isOpen_ball) hcover
  refine ⟨t.toList.map center, fun R hR => ?_, fun p hp => ?_⟩
  · obtain ⟨S, hS, h⟩ := Set.mem_iUnion₂.mp (ht hR)
    exact ⟨center S, List.mem_map.mpr ⟨S, Finset.mem_toList.mpr hS, rfl⟩,
      max_le_iff.mp (Metric.mem_ball.mp h).le⟩
  · obtain ⟨R, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨R.val, R.property, (hq _).le, (hq _).le⟩

/-- No single algorithm works on all channel tables, even at fixed additive error. -/
def ICSumCapacityUncomputable : Prop :=
  ∀ ε : ℝ, 0 < ε → ¬ ∃ f : DetIC2 → ICRat, Computable f ∧
    ∀ W, |(f W).toReal - ICSumCapacity W| ≤ ε

def ICZeroErrorUncomputable : Prop :=
  ∀ ε : ℝ, 0 < ε → ¬ ∃ f : DetIC2 → ICRat, Computable f ∧
    ∀ W, |(f W).toReal - ICZeroErrorSumCapacity W| ≤ ε

def ICCapacityRegionUncomputable : Prop :=
  ∀ ε : ℝ, 0 < ε → ¬ ∃ f : DetIC2 → List (ICRat × ICRat), Computable f ∧
    ∀ W, ApproximatesICCapacityRegion W (f W) ε

/-- Excludes a computable generator of region algorithms, not nonuniform algorithms
for individual fixed alphabet sizes. Only termination on matching tables is required. -/
def NoComputableICAlphabetFamily : Prop :=
  ∀ ε : ℝ, 0 < ε → ¬ ∃ gen : ℕ × ℕ × ℕ × ℕ → Nat.Partrec.Code, Computable gen ∧
    ∀ W : DetIC2, ∃ L : List (ICRat × ICRat),
      Encodable.encode L ∈ (gen W.dims).eval (Encodable.encode W) ∧
      ApproximatesICCapacityRegion W L ε

private theorem exists_program {α β : Type*} [Primcodable α] [Primcodable β] {f : α → β}
    (hf : Computable f) : ∃ c : Nat.Partrec.Code, ∀ x,
      Encodable.encode (f x) ∈ c.eval (Encodable.encode x) := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hf
  refine ⟨c, fun x => ?_⟩
  rw [hc]
  simp

private theorem exists_computable_of_eval {α : Type*} [Primcodable α]
    (P : DetIC2 → α → Prop) {g : DetIC2 →. ℕ} (hg : Partrec g)
    (hs : ∀ W, ∃ y, Encodable.encode y ∈ g W ∧ P W y) :
    ∃ f : DetIC2 → α, Computable f ∧ ∀ W, P W (f W) := by
  choose f hf hP using hs
  exact ⟨f, Computable.encode_iff.mp (hg.of_eq_tot hf), hP⟩

/-- For a rational estimate or a finite net, the correct output need not be unique.
The program need only halt on valid printed tables. -/
theorem DetIC2.exists_computable_iff_raw_program {α : Type*} [Primcodable α]
    (P : DetIC2 → α → Prop) :
    (∃ f : DetIC2 → α, Computable f ∧ ∀ W, P W (f W)) ↔
    ∃ c : Nat.Partrec.Code, ∀ W : DetIC2, ∃ y : α,
      Encodable.encode y ∈ c.eval (Encodable.encode W.toRaw) ∧ P W y := by
  constructor
  · rintro ⟨f, hf, hP⟩
    obtain ⟨c, hc⟩ := exists_program hf
    exact ⟨c, fun W => ⟨f W, hc W, hP W⟩⟩
  · rintro ⟨c, hc⟩
    exact exists_computable_of_eval P (Nat.Partrec.Code.eval_part.comp (Computable.const c)
      (Computable.encode.comp primrec_toRaw.to_comp)) hc

/-- With both the dimensions and the error tolerance fixed, a finite lookup table
suffices. This does not compute the program from either parameter. -/
theorem exists_fixedICAlphabetProgram (d : ℕ × ℕ × ℕ × ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : Nat.Partrec.Code, ∀ W : DetIC2, W.dims = d → ∃ L : List (ICRat × ICRat),
      Encodable.encode L ∈ c.eval (Encodable.encode W) ∧ ApproximatesICCapacityRegion W L ε := by
  let : Primcodable { W : DetIC2 // W.dims = d } :=
    Primcodable.subtype (Primrec.eq.comp DetIC2.primrec_dims (Primrec.const d))
  have : Finite { W : DetIC2 // W.dims = d } := (DetIC2.finite_dims d).to_subtype
  choose f hf using fun W : { W : DetIC2 // W.dims = d } =>
    exists_approximatesICCapacityRegion W.val hε
  obtain ⟨c, hc⟩ := exists_program (Primrec.dom_finite f).to_comp
  exact ⟨c, fun W h => ⟨f ⟨W, h⟩, hc ⟨W, h⟩, hf ⟨W, h⟩⟩⟩

/-- Computing the dimensions and running their generated program would give a
single total approximation algorithm on channel tables. -/
theorem ICCapacityRegionUncomputable.noComputableICAlphabetFamily
    (h : ICCapacityRegionUncomputable) : NoComputableICAlphabetFamily := by
  intro ε hε
  rintro ⟨gen, hgen, hspec⟩
  exact h ε hε (exists_computable_of_eval (fun W L => ApproximatesICCapacityRegion W L ε)
    (Nat.Partrec.Code.eval_part.comp (hgen.comp DetIC2.computable_dims) Computable.encode) hspec)

/-- A uniform algorithm also gives a generator: output the same program for all dimensions. -/
theorem noComputableICAlphabetFamily_iff :
    NoComputableICAlphabetFamily ↔ ICCapacityRegionUncomputable := by
  refine ⟨?_, ICCapacityRegionUncomputable.noComputableICAlphabetFamily⟩
  intro h ε hε hspec
  obtain ⟨c, hc⟩ := (DetIC2.exists_computable_iff_raw_program
    (fun W L => ApproximatesICCapacityRegion W L ε)).mp hspec
  exact h ε hε ⟨fun _ => c, Computable.const c, hc⟩

end IC

#print axioms IC.DetIC2
#print axioms IC.DetIC2.equivValidRaw
#print axioms IC.DetIC2.instPrimcodable
#print axioms IC.DetIC2.ofRaw?_eq_some_iff
#print axioms IC.DetIC2.ofRaw?_eq_none_iff
#print axioms IC.DetIC2.primrec_ofRaw?
#print axioms IC.DetIC2.primrec_of_table
#print axioms IC.DetIC2.computable_of_table
#print axioms IC.DetIC2.primrec₂_lookup
#print axioms IC.DetIC2.computable_iff
#print axioms IC.DetIC2.computable_on_raw_iff
#print axioms IC.DetIC2.exists_computable_iff_raw_program
#print axioms IC.DetIC2.finite_dims
#print axioms IC.ICCode
#print axioms IC.ICCode.instPrimcodable
#print axioms IC.ICCode.instFintype
#print axioms IC.ICCode.primrec_toTables
#print axioms IC.ICCode.primrec_ofTables
#print axioms IC.ICCode.encode_eq
#print axioms IC.ICCode.primrec_toRaw
#print axioms IC.ICCode.toRaw_ofValidRaw
#print axioms IC.ICCode.ofRaw?_eq_some_iff
#print axioms IC.ICCode.ofRaw?_eq_none_iff
#print axioms IC.ICCode.primrec_ofRaw?
#print axioms IC.ICCode.primrec_validRaw
#print axioms IC.ICCode.avgJointError
#print axioms IC.ICCode.avgJointErrorRat
#print axioms IC.ICCode.toReal_avgJointErrorRat
#print axioms IC.ICCode.exists_primrec_avgJointErrorRat
#print axioms IC.ICCode.primrec_avgJointErrorRat
#print axioms IC.ICCode.avgJointErrorRat?_eq_some_iff
#print axioms IC.ICCode.avgJointErrorRat?_eq_none_iff
#print axioms IC.ICCode.avgJointErrorRat?_eq_zero_iff
#print axioms IC.ICCode.primrec_avgJointErrorRat?
#print axioms IC.ICCode.ZeroError
#print axioms IC.ICCode.exists_primrec_zeroError
#print axioms IC.ICCode.primrec_zeroError
#print axioms IC.ICCode.primrec_zeroErrorRaw
#print axioms IC.ICCode.avgJointError_eq_zero_iff
#print axioms IC.ICCode.message_bound_of_avgJointError_le_half
#print axioms IC.ICCode.allRaw
#print axioms IC.ICCode.mem_allRaw
#print axioms IC.ICCode.primrec_allRaw
#print axioms IC.ICCode.primrec_exists_avgJointError_le
#print axioms IC.ICCode.primrec_exists_zeroError
#print axioms IC.InICCapacityRegion
#print axioms IC.isClosed_icCapacityRegion
#print axioms IC.isCompact_icCapacityRegion
#print axioms IC.ICSumCapacity
#print axioms IC.ICZeroErrorSumCapacity
#print axioms IC.ICCode.inICCapacityRegion_of_zeroError
#print axioms IC.le_icSumCapacity
#print axioms IC.le_icZeroErrorSumCapacity
#print axioms IC.icZeroErrorSumCapacity_le_icSumCapacity
#print axioms IC.ICRat.toReal_ofRat
#print axioms IC.ICRat.primrec_le
#print axioms IC.ICRat.ltRate
#print axioms IC.ICRat.ltRate_iff
#print axioms IC.ICRat.primrec_ltRate
#print axioms IC.ICBlockTest
#print axioms IC.primrec_icBlockTest
#print axioms IC.inICCapacityRegion_iff_blockTest
#print axioms IC.lt_icZeroErrorSumCapacity_iff
#print axioms IC.icZeroErrorSumCapacity_gt_re
#print axioms IC.ApproximatesICCapacityRegion
#print axioms IC.exists_approximatesICCapacityRegion
#print axioms IC.ICSumCapacityUncomputable
#print axioms IC.ICZeroErrorUncomputable
#print axioms IC.ICCapacityRegionUncomputable
#print axioms IC.NoComputableICAlphabetFamily
#print axioms IC.exists_fixedICAlphabetProgram
#print axioms IC.ICCapacityRegionUncomputable.noComputableICAlphabetFamily
#print axioms IC.noComputableICAlphabetFamily_iff
