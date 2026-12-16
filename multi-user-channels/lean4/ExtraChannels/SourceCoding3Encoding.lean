module

public import ExtraChannels.SourceCoding3Model
public import ExtraChannels.SourceCoding3Group
public import ExtraChannels.SourceCoding3Print

/-!
# Finite rational tables for the three separate observations

The book of tickets enumerates the independent draws, not just their
support after projection. Columns enumerate all reproductions, including
all possible registry and negative-selector choices. Only the observation
numbers, not a name for the underlying draw, occur in a row.
-/

@[expose] public section
namespace ExtraChannels.SC3.Printing

open Relay.Budget Book Primrec
open scoped Classical

set_option synthInstance.maxSize 4096

abbrev Row := List (List Bool) × List (Bool × Bool)
abbrev X := List Row
abbrev Q := List ℕ × ℕ
abbrev D := List (List Bool × List Bool)
abbrev U := (X × X × X) × Q
abbrev Y := Q × ℕ × List ℕ × X × D × D

variable (G : Gadget)

def byRows :
    ((Fin 4 → Fin (G.J * G.m) → Bool) × (Fin (G.J * G.w) → Bool × Bool)) ≃
    Table G.m G.w G.J where
  toFun p
    | .inl (a,k) => p.1 a k
    | .inr (k,b) => bif b then (p.2 k).2 else (p.2 k).1
  invFun t := (fun a k => t (.inl (a,k)), fun k => (t (.inr (k,false)),t (.inr (k,true))))
  left_inv _ := rfl
  right_inv t := by
    funext p
    rcases p with ⟨a,k⟩ | ⟨k,b⟩
    · rfl
    · cases b <;> rfl

def byPorts : (Fin G.u → Table G.m G.w G.J) ≃ G.X where
  toFun v p := v p.1 p.2
  invFun v i j := v (i,j)
  left_inv _ := rfl
  right_inv _ := rfl

def bySlots : ((Fin (G.J * G.m) → Bool) × (Fin (G.J * G.w) → Bool)) ≃
    (Slot G.m G.w G.J → Bool) where
  toFun p := Sum.elim p.1 p.2
  invFun v := (fun k => v (.inl k),fun k => v (.inr k))
  left_inv _ := rfl
  right_inv _ := by funext p; cases p <;> rfl

def row : Book (Table G.m G.w G.J) Row :=
  (((bit.vec (G.J * G.m)).vec 4).prod ((bit.prod bit).vec (G.J * G.w))).transport (byRows G)

def tape : Book G.X X := ((row G).vec G.u).transport (byPorts G)
def sel : Book (Word G.u) (List ℕ) := (fin 4).vec G.u
def query : Book G.Q Q := (sel G).prod (fin (2 ^ G.z))
def report : Book G.Read D :=
  (((bit.vec (G.J * G.m)).prod (bit.vec (G.J * G.w))).transport (bySlots G)).vec G.u
def ticket : Book G.Ticket U :=
  ((tape G).prod ((tape G).prod (tape G))).prod (query G)
def output : Book G.Output Y :=
  (query G).prod ((fin G.r).prod ((sel G).prod ((tape G).prod ((report G).prod (report G)))))

section Aligned
variable {A B C V : Type} [Inhabited A] [Inhabited B]

def aligned (f : A → B → C) (x : List A) (y : List B) :=
  values x.length fun i => f (atD x i) (atD y i)

@[simp] theorem aligned_ofFn {n : ℕ} (f : A → B → C) (x : Fin n → A) (y : Fin n → B) :
    aligned f (List.ofFn x) (List.ofFn y) = List.ofFn fun i => f (x i) (y i) := by
  rw [aligned,List.length_ofFn]
  exact values_eq fun i => by rw [atD_ofFn, atD_ofFn]

variable [Primcodable V] [Primcodable A] [Primcodable B] [Primcodable C]

theorem pr_aligned {x : V → List A} {y : V → List B} (hx : Primrec x) (hy : Primrec y)
    {f : V → A → B → C} (hf : Primrec fun p : V × A × B => f p.1 p.2.1 p.2.2) :
    Primrec fun v => aligned (f v) (x v) (y v) :=
  pr_values (list_length.comp hx) (hf.comp (fst.pair
    ((pr_at (hx.comp fst) snd).pair (pr_at (hy.comp fst) snd)))).to₂

theorem pr_zip {x : V → List A} {y : V → List B} (hx : Primrec x) (hy : Primrec y)
    {f : A → B → C} (hf : Primrec₂ f) : Primrec fun v => aligned f (x v) (y v) :=
  pr_aligned hx hy (f := fun _ => f) (hf.comp (fst.comp snd) (snd.comp snd))

end Aligned

def xorRow (a b : Row) : Row :=
  (aligned (aligned xor) a.1 b.1,
    aligned (fun (p q : Bool × Bool) => (xor p.1 q.1,xor p.2 q.2)) a.2 b.2)

theorem pr_xorRow : Primrec₂ xorRow := by
  have hx := dom_bool₂ xor
  have hr : Primrec₂ (aligned xor) := (pr_zip fst snd hx).to₂
  have hp : Primrec₂ (fun (p q : Bool × Bool) => (xor p.1 q.1,xor p.2 q.2)) :=
    ((hx.comp (fst.comp fst) (fst.comp snd)).pair
      (hx.comp (snd.comp fst) (snd.comp snd))).to₂
  exact ((pr_zip (fst.comp fst) (fst.comp snd) hr).pair
    (pr_zip (snd.comp fst) (snd.comp snd) hp)).to₂

theorem name_row (x : Table G.m G.w G.J) :
    (row G).name x = (List.ofFn fun a => List.ofFn fun k => x (.inl (a,k)),
      List.ofFn fun k => (x (.inr (k,false)),x (.inr (k,true)))) := rfl

theorem name_tape (x : G.X) :
    (tape G).name x = List.ofFn fun i => (row G).name fun k => x (i,k) := rfl

theorem name_mask (x y : G.X) :
    aligned xorRow ((tape G).name x) ((tape G).name y) = (tape G).name (mask x y) := by
  simp only [name_tape, name_row, aligned_ofFn, xorRow, mask]

def chooseBit (J l a k : ℕ) (p : Bool × Bool) : Bool :=
  if k < J * l then (if a = 1 ∨ a = 3 then p.2 else p.1)
  else (if a = 1 ∨ a = 2 then p.2 else p.1)

def rawProbe (J l a : ℕ) (x : Row) : List Bool × List Bool :=
  (atD x.1 a, values x.2.length fun k => chooseBit J l a k (atD x.2 k))

def rawRead (J : ℕ) (l : ℕ → ℕ) (s : List ℕ) (x : X) : D :=
  values x.length fun i => rawProbe J (l i) (atD s i) (atD x i)

theorem name_probe (l : ℕ) (a : Fin 4) (x : Table G.m G.w G.J) :
    rawProbe G.J l a.val ((row G).name x) =
    (List.ofFn fun k : Fin (G.J * G.m) => probe l a x (.inl k),
     List.ofFn fun k : Fin (G.J * G.w) => probe l a x (.inr k)) := by
  simp only [rawProbe, name_row, atD_ofFn, List.length_ofFn]
  refine Prod.ext rfl (values_eq fun i => ?_)
  rw [atD_ofFn]
  by_cases h : i.val < G.J * l <;> fin_cases a <;>
    simp [chooseBit, probe, position, shared, h, side02, side03]

theorem name_read (l : ℕ → ℕ) (g : Fin G.u → ℕ) (s : Word G.u) (x : G.X)
    (hl : ∀ i : Fin G.u, l i.val = g i) :
    rawRead G.J l ((sel G).name s) ((tape G).name x) =
      (report G).name (Relay.Budget.read g s x) := by
  rw [rawRead, name_tape, List.length_ofFn]
  change values _ _ = List.ofFn _
  apply values_eq
  intro i
  rw [atD_ofFn, show (sel G).name s = List.ofFn (fun j => (s j).val) from rfl,
    atD_ofFn, hl]
  exact name_probe G (g i) (s i) (fun k => x (i,k))

section Effective
variable {V : Type} [Primcodable V]

theorem pr_probe {J l a : V → ℕ} {x : V → Row}
    (hJ : Primrec J) (hl : Primrec l) (ha : Primrec a) (hx : Primrec x) :
    Primrec fun v => rawProbe (J v) (l v) (a v) (x v) := by
  have hp := pr_at ((snd.comp hx).comp (fst (β := ℕ))) snd
  have h₁ := Primrec.eq.comp (ha.comp (fst (β := ℕ))) (const 1)
  have h₂ := Primrec.eq.comp (ha.comp (fst (β := ℕ))) (const 2)
  have h₃ := Primrec.eq.comp (ha.comp (fst (β := ℕ))) (const 3)
  refine (pr_at (fst.comp hx) ha).pair (pr_values (list_length.comp (snd.comp hx)) ?_)
  exact (Primrec.ite (nat_lt.comp snd ((nat_mul.comp hJ hl).comp fst))
    (Primrec.ite (h₁.or h₃) (snd.comp hp) (fst.comp hp))
    (Primrec.ite (h₁.or h₂) (snd.comp hp) (fst.comp hp))).to₂

theorem pr_read {J : V → ℕ} {l : V → ℕ → ℕ} {s : V → List ℕ} {x : V → X}
    (hJ : Primrec J) (hl : Primrec₂ l) (hs : Primrec s) (hx : Primrec x) :
    Primrec fun v => rawRead (J v) (l v) (s v) (x v) :=
  pr_values (list_length.comp hx) (pr_probe (hJ.comp fst) (hl.comp fst snd)
    (pr_at (hs.comp fst) snd) (pr_at (hx.comp fst) snd)).to₂

end Effective

def observations (x : List U) : ℕ × ℕ × ℕ :=
  (Encodable.encode (x.map fun a => (a.1.1,a.1.2.1)),
   Encodable.encode (x.map fun a => (a.1.1,a.1.2.2)),
   Encodable.encode (x.map fun a => (a.1.2.2,a.2)))

theorem pr_observations : Primrec observations :=
  (Primrec.encode.comp (list_map .id
    ((fst.comp (fst.comp snd)).pair (fst.comp (snd.comp (fst.comp snd)))).to₂)).pair
  ((Primrec.encode.comp (list_map .id
    ((fst.comp (fst.comp snd)).pair (snd.comp (snd.comp (fst.comp snd)))).to₂)).pair
   (Primrec.encode.comp (list_map .id
    ((snd.comp (snd.comp (fst.comp snd))).pair (snd.comp snd)).to₂)))

def rows (k : ℕ) (xs : List U) (ys : List Y) (correct : U → Y → Y) : DistSource3.Raw :=
  (vectors xs k).map fun x => (observations x, (vectors ys k).map fun y =>
    if aligned correct x y = y then (0,1) else (1,1))

theorem pr_rows_of {V : Type} [Primcodable V] {k : V → ℕ} (hk : Primrec k)
    {xs : V → List U} {ys : V → List Y}
    {correct : V → U → Y → Y} (hx : Primrec xs) (hy : Primrec ys)
    (hc : Primrec fun p : V × U × Y => correct p.1 p.2.1 p.2.2) :
    Primrec fun v => rows (k v) (xs v) (ys v) (correct v) := by
  have ht : Primrec (fun p : (V × List U) × List Y =>
      aligned (correct p.1.1) p.1.2 p.2) :=
    pr_aligned (snd.comp fst) snd (f := fun p : (V × List U) × List Y => correct p.1.1)
      (hc.comp ((fst.comp (fst.comp fst)).pair snd))
  have hl := Primrec.ite (Primrec.eq.comp ht snd) (const ((0,1) : ℕ × ℕ)) (const (1,1))
  exact list_map (pr_vectors hx hk) ((pr_observations.comp snd).pair
    (list_map ((pr_vectors hy hk).comp fst) hl.to₂)).to₂

theorem pr_rows {V : Type} [Primcodable V] (k : ℕ) {xs : V → List U} {ys : V → List Y}
    {correct : V → U → Y → Y} (hx : Primrec xs) (hy : Primrec ys)
    (hc : Primrec fun p : V × U × Y => correct p.1 p.2.1 p.2.2) :
    Primrec fun v => rows k (xs v) (ys v) (correct v) :=
  pr_rows_of (const k) hx hy (correct := correct) hc

def key {A C : Type} [Primcodable C] (s : Book A C) (k : ℕ) (x : Fin k → A) :=
  Encodable.encode ((s.vec k).name x)

theorem key_inj {A C : Type} [Primcodable C] (s : Book A C) (k : ℕ) :
    Function.Injective (key s k) :=
  Encodable.encode_injective.comp (s.vec k).inj

theorem presents (k : ℕ) (correct : U → Y → Y)
    (hc : ∀ x y, correct ((ticket G).name x) ((output G).name y) = (output G).name y ↔
      G.valid x y) :
    (G.source.group k).Presents (rows k (ticket G).names (output G).names correct) := by
  let a := (tape G).prod (tape G)
  let c := (tape G).prod (query G)
  let xs := (ticket G).vec k
  let ys := (output G).vec k
  refine ⟨key a k,key a k,key c k,xs.elems,ys.elems,key_inj a k,key_inj a k,key_inj c k,
    xs.nodup,xs.all,ys.nodup,ys.all,?_⟩
  rw [rows, ← names_vec, ← names_vec]
  unfold names
  rw [List.map_map]
  refine List.map_congr_left fun x _ => Prod.ext ?_ ?_
  · simp only [Function.comp_apply,observations,Book.vec,List.map_ofFn]
    rfl
  · dsimp only [Function.comp_apply]
    rw [List.map_map]
    refine List.map_congr_left fun y _ => ?_
    have he : aligned correct (xs.name x) (ys.name y) = ys.name y ↔
        ∀ i, G.source.loss (x i) (y i) = 0 := by
      change aligned correct (List.ofFn _) (List.ofFn _) = List.ofFn _ ↔ _
      rw [aligned_ofFn, List.ofFn_injective.eq_iff, funext_iff]
      exact forall_congr' fun i => (hc (x i) (y i)).trans
        (by rw [G.loss_eq]; split <;> simp_all only [one_ne_zero])
    change (if aligned correct (xs.name x) (ys.name y) = ys.name y then
      ((0,1) : ℕ × ℕ) else (1,1)) = _
    rw [G.source.group_loss k x y]
    split_ifs <;> first | rfl | tauto

#print axioms presents

end ExtraChannels.SC3.Printing
