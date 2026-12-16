module

public import IC.Defs

/-! # Primitive recursive printing of products and words of varying finite types -/

@[expose] public section
namespace ExtraChannels.SC3

open Primrec
open scoped Classical

structure Book (A C : Type) where
  elems : List A
  nodup : elems.Nodup
  all : ∀ a, a ∈ elems
  name : A → C
  inj : Function.Injective name

namespace Book
variable {A B C D : Type}

def names (s : Book A C) := s.elems.map s.name

def transport (s : Book A C) (e : A ≃ B) : Book B C where
  elems := s.elems.map e
  nodup := s.nodup.map e.injective
  all b := List.mem_map.mpr ⟨e.symm b,s.all _,e.apply_symm_apply b⟩
  name b := s.name (e.symm b)
  inj := s.inj.comp e.symm.injective

@[simp] theorem names_transport (s : Book A C) (e : A ≃ B) :
    (s.transport e).names = s.names := by simp [transport, names, Function.comp_def]

def bit : Book Bool Bool where
  elems := [false,true]
  nodup := by decide
  all b := by cases b <;> simp
  name := id
  inj := Function.injective_id

def fin (k : ℕ) : Book (Fin k) ℕ where
  elems := List.finRange k
  nodup := List.nodup_finRange _
  all := List.mem_finRange
  name := Fin.val
  inj := Fin.val_injective

@[simp] theorem names_fin (k : ℕ) : (fin k).names = List.range k := by
  apply List.ext_getElem
  · simp [names, fin]
  · intro i h h'
    simp [names, fin]

def prod (s : Book A C) (t : Book B D) : Book (A × B) (C × D) where
  elems := s.elems ×ˢ t.elems
  nodup := s.nodup.product t.nodup
  all := fun _ => List.mem_product.mpr ⟨s.all _,t.all _⟩
  name x := (s.name x.1,t.name x.2)
  inj := fun _ _ h => Prod.ext (s.inj (Prod.mk.inj h).1) (t.inj (Prod.mk.inj h).2)

theorem map_prod (a : List A) (b : List B) (f : A → C) (g : B → D) :
    (a ×ˢ b).map (fun p => (f p.1,g p.2)) = a.map f ×ˢ b.map g := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    change (b.map (x, ·) ++ (a ×ˢ b)).map _ =
      (b.map g).map (f x, ·) ++ (a.map f ×ˢ b.map g)
    rw [List.map_append, ih, List.map_map, List.map_map]
    rfl

@[simp] theorem names_prod (s : Book A C) (t : Book B D) :
    (s.prod t).names = s.names ×ˢ t.names :=
  map_prod _ _ _ _

def words (s : Book A C) : (n : ℕ) → List (Fin n → A)
  | 0 => [Fin.elim0]
  | n+1 => (s.elems ×ˢ words s n).map (Fin.consEquiv (fun _ => A))

theorem words_nodup (s : Book A C) (n : ℕ) : (s.words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih => exact (s.nodup.product ih).map (Fin.consEquiv (fun _ => A)).injective

theorem words_all (s : Book A C) (n : ℕ) (v : Fin n → A) : v ∈ s.words n := by
  induction n with
  | zero => exact List.mem_singleton.mpr (Subsingleton.elim ..)
  | succ n ih =>
    let e := Fin.consEquiv (n := n) (fun _ => A)
    exact List.mem_map.mpr ⟨e.symm v, List.mem_product.mpr ⟨s.all _,ih _⟩, e.apply_symm_apply _⟩

def vec (s : Book A C) (n : ℕ) : Book (Fin n → A) (List C) where
  elems := s.words n
  nodup := s.words_nodup n
  all := s.words_all n
  name v := List.ofFn fun i => s.name (v i)
  inj := fun _ _ h => funext fun i => s.inj (congrFun (List.ofFn_injective h) i)

def vectors (l : List C) : ℕ → List (List C)
  | 0 => [[]]
  | n+1 => (l ×ˢ vectors l n).map fun p => p.1 :: p.2

@[simp] theorem names_vec (s : Book A C) (n : ℕ) :
    (s.vec n).names = vectors s.names n := by
  induction n with
  | zero => simp [vec,names,words,vectors]
  | succ n ih =>
    rw [vectors, ← ih]
    change ((s.elems ×ˢ s.words n).map (Fin.consEquiv (fun _ => A))).map _ =
      (s.elems.map s.name ×ˢ (s.words n).map (fun v => List.ofFn fun i => s.name (v i))).map _
    rw [← map_prod, List.map_map, List.map_map]
    apply List.map_congr_left
    intro p _
    simp [vec, Fin.consEquiv, List.ofFn_succ]

variable {X : Type} [Primcodable X] [Primcodable C] [Primcodable D]

theorem pr_prod {f : X → List C} {g : X → List D} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun x => f x ×ˢ g x := by
  change Primrec fun x => (f x).flatMap fun c => (g x).map fun d => (c,d)
  exact list_flatMap hf (list_map (hg.comp fst) ((snd.comp fst).pair snd).to₂).to₂

theorem pr_vectors {f : X → List C} {n : X → ℕ} (hf : Primrec f) (hn : Primrec n) :
    Primrec fun x => vectors (f x) (n x) := by
  let step (x : X) (p : ℕ × List (List C)) := (f x ×ˢ p.2).map fun cd => cd.1 :: cd.2
  have h : Primrec₂ step :=
    (list_map (pr_prod (hf.comp fst) (snd.comp snd))
      (list_cons.comp (fst.comp snd) (snd.comp snd)).to₂).to₂
  refine (nat_rec' hn (const [[]]) h).of_eq fun x => ?_
  induction n x with
  | zero => rfl
  | succ k ih => simp only [step, ih, vectors]

def values (n : ℕ) (f : ℕ → C) := (List.range n).map f

omit [Primcodable C] in
theorem values_eq {n : ℕ} {f : ℕ → C} {g : Fin n → C}
    (h : ∀ i : Fin n, f i.val = g i) : values n f = List.ofFn g := by
  apply List.ext_getElem
  · simp [values]
  · intro i hi hi'
    simpa only [values, List.getElem_map, List.getElem_range, List.getElem_ofFn] using
      h ⟨i, by simpa [values] using hi⟩

theorem pr_values {f : X → ℕ → C} {n : X → ℕ} (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec fun x => values (n x) (f x) := list_map (list_range.comp hn) hf

def atD [Inhabited C] (l : List C) (i : ℕ) : C := l[i]?.getD default

omit [Primcodable C] in
@[simp] theorem atD_ofFn [Inhabited C] {n : ℕ} (f : Fin n → C) (i : Fin n) :
    atD (List.ofFn f) i.val = f i := by simp [atD, i.isLt]

theorem pr_at [Inhabited C] {f : X → List C} {i : X → ℕ} (hf : Primrec f) (hi : Primrec i) :
    Primrec fun x => atD (f x) (i x) :=
  option_getD.comp (list_getElem?.comp hf hi) (const default)

end Book
end ExtraChannels.SC3
