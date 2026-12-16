module

public import K2.Catalogue.Effective

@[expose] public section

/-! Ordinal coordinates for the colour part of the verifier. In particular
the word numbering does not depend on a choice of ordering of a finset. -/

open Finset
open scoped Classical
noncomputable section

namespace K2.Catalogue.Printer

open SubgroupTestValue (SubgroupTestData)

set_option maxHeartbeats 600000

def grid {β : Type} (n : ℕ) (f : ℕ → β) := (List.range n).map f

theorem grid_eq {β : Type} (n : ℕ) (f : ℕ → β) :
    grid n f = List.ofFn fun i : Fin n => f i := by
  apply List.ext_getElem
  · simp [grid]
  · intro i h h'
    simp [grid]

def digit (b x i : ℕ) := x / b^i % b

def vector {X : Type} {n m : ℕ} (e : X ≃ Fin n) :
    (X → Fin m) ≃ Fin (m^n) :=
  (e.arrowCongr (Equiv.refl _)).trans finFunctionFinEquiv

theorem digit_vector {X : Type} {n m : ℕ} (e : X ≃ Fin n) (f : X → Fin m) (i : X) :
    digit m (vector e f) (e i) = (f i).val := by
  let r := e.arrowCongr (Equiv.refl (Fin m))
  have h := congrFun (finFunctionFinEquiv.symm_apply_apply (r f)) (e i)
  change digit m (vector e f) (e i) = _
  exact (congrArg Fin.val h).trans (by simp [r])

theorem digits_exist {X : Type} [Finite X] (a : X → ℕ) (hi : Function.Injective a)
    {b : ℕ} (hb : 0 < b) (f : X → ℕ) (h : ∀ x, f x < b) :
    ∃ k, ∀ x, digit b k (a x) = f x := by
  obtain ⟨n, hn⟩ := (Set.finite_range a).bddAbove
  let u : X → Fin (n+1) := fun x => ⟨a x, Nat.lt_succ_of_le (hn (Set.mem_range_self x))⟩
  have hu : Function.Injective u := fun _ _ he => hi (congrArg Fin.val he)
  let v : X → Fin b := fun x => ⟨f x,h x⟩
  let w := Function.extend u v (fun _ => ⟨0,hb⟩)
  refine ⟨vector (Equiv.refl _) w, fun x => ?_⟩
  exact (digit_vector (Equiv.refl _) w (u x)).trans
    (congrArg Fin.val (hu.extend_apply v (fun _ => ⟨0,hb⟩) x))

def node (g i : ℕ) (b : Bool) (w : ℕ) :=
  g * 2 * w + (i * 2 + if b then 1 else 0) + 1

def wordNo {g : ℕ} : Word (Fin g) → ℕ
  | [] => 0
  | l :: w => node g l.1 l.2 (wordNo w)

theorem node_inj {g : ℕ} {i j : Fin g} {b c : Bool} {x y : ℕ}
    (h : node g i b x = node g j c y) : i = j ∧ b = c ∧ x = y := by
  have hi : i.val * 2 + (if b then 1 else 0) < g * 2 := by split <;> omega
  have hj : j.val * 2 + (if c then 1 else 0) < g * 2 := by split <;> omega
  have hpos : 0 < g * 2 := by omega
  unfold node at h
  have h' := congrArg (· % (g*2)) (Nat.succ.inj h)
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h'
  rw [h'] at h
  have hx := Nat.eq_of_mul_eq_mul_left hpos (Nat.add_right_cancel (Nat.succ.inj h))
  cases b <;> cases c <;> simp at h' ⊢ <;> omega

theorem wordNo_inj {g : ℕ} : Function.Injective (@wordNo g) := by
  intro w v
  induction w generalizing v with
  | nil => cases v <;> simp [wordNo, node]
  | cons a w ih =>
    cases v with
    | nil => simp [wordNo, node]
    | cons b v =>
      intro he
      obtain ⟨h₁,h₂,h₃⟩ := node_inj (show node g a.1 a.2 (wordNo w) =
          node g b.1 b.2 (wordNo v) from he)
      exact congrArg₂ List.cons (Prod.ext h₁ h₂) (ih h₃)

theorem wordNo_lt {g D : ℕ} (w : Word (Fin g)) (hw : w.length ≤ D) :
    wordNo w < wordCount g D := by
  induction D generalizing w with
  | zero =>
    have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst w
    exact Nat.zero_lt_succ _
  | succ D ih =>
    cases w with
    | nil => exact Nat.zero_lt_succ _
    | cons l w =>
      have h := Nat.mul_le_mul_left (g*2) (ih w (Nat.le_of_succ_le_succ hw))
      rw [Nat.mul_succ] at h
      change node g l.1 l.2 (wordNo w) < g*2*wordCount g D + 1
      unfold node
      split <;> omega

def wordOrder (g D : ℕ) : ↥(words (Fin g) D) ≃ Fin (wordCount g D) :=
  Equiv.ofBijective (fun w => ⟨wordNo w.val,wordNo_lt w.val ((mem_words _).mp w.prop)⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => Subtype.ext (wordNo_inj (congrArg Fin.val h)),
        by rw [Fintype.card_coe, words_count, Fintype.card_fin, Fintype.card_fin]⟩)

def shortOrder (g D : ℕ) : ↥(short (Fin g) (D+1)) ≃ Fin (wordCount g D) :=
  Equiv.ofBijective (fun w => ⟨wordNo w.val,wordNo_lt w.val
    (Nat.le_of_lt_succ ((mem_short _).mp w.prop))⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => Subtype.ext (wordNo_inj (congrArg Fin.val h)), by
        have hs : short (Fin g) (D+1) = words (Fin g) D := by
          ext w; simp only [mem_short, mem_words, Nat.lt_succ_iff]
        rw [Fintype.card_coe, hs, words_count, Fintype.card_fin, Fintype.card_fin]⟩)

def traversalNo (g : ℕ) (w : SubgroupTestValue.Word) : ℕ :=
  w.foldl (fun x l => if l.1 < g then node g l.1 l.2 x else x) 0

theorem traversalNo_eq (g : ℕ) (w : SubgroupTestValue.Word) :
    traversalNo g w = wordNo (traversal g w) := by
  suffices ∀ u : Word (Fin g), w.foldl
      (fun x l => if l.1 < g then node g l.1 l.2 x else x) (wordNo u) =
        wordNo (traversal g w ++ u) by simpa [traversalNo, wordNo] using this []
  induction w with
  | nil => intro; rfl
  | cons l w ih =>
    intro u
    by_cases h : l.1 < g
    · simpa only [List.foldl_cons, ite_eq_left h, traversal, dite_eq_left h, List.append_assoc,
        List.singleton_append, wordNo] using ih ((⟨l.1,h⟩,l.2) :: u)
    · simpa only [List.foldl_cons, ite_eq_right h, traversal, dite_eq_right h, List.append_nil] using ih u

def checked (T : SubgroupTestData) (c z a : ℕ) : Prop :=
  digit c a 0 = z ∧ ∀ r ∈ T.challenges, r.1 = 0 ∨ ∃ d ∈ r.2.2, ∀ l ∈ d,
    l.1 < r.2.1.length ∧
    l.2 = decide (digit c a (traversalNo T.nGen (r.2.1.getD l.1 [])) = z)

theorem checked_iff (T : SubgroupTestData) {c : ℕ} (z : Fin c)
    (a : Chart (Fin T.nGen) (Fin c) (depth T)) :
    checked T c z (vector (wordOrder _ _) a) ↔ legal (accepts T) z a := by
  have hit (w : Word (Fin T.nGen)) (hw : w ∈ words (Fin T.nGen) (depth T)) :
      digit c (vector (wordOrder _ _) a) (wordNo w) = z.val ↔ a ⟨w,hw⟩ = z :=
    (digit_vector (wordOrder _ _) a ⟨w,hw⟩) ▸ Fin.ext_iff.symm
  unfold checked legal accepts
  apply and_congr (hit [] (by simp))
  refine forall_congr' fun r => forall_congr' fun hr => ?_
  rcases Nat.eq_zero_or_pos r.1 with h | h
  · simp [h]
  rw [or_iff_right h.ne', imp_iff_right h]
  refine exists_congr fun d => and_congr_right fun _ => forall_congr' fun l =>
    forall_congr' fun _ => ?_
  by_cases hl : l.1 < r.2.1.length
  · have hw := traversal_mem T r hr r.2.1[l.1] (List.getElem_mem hl)
    rw [and_iff_right hl, List.getD_eq_getElem _ _ hl, traversalNo_eq]
    simp only [hl, hw, hit _ hw]
    cases l.2 <;> simp
  · simp [hl]

abbrev Name := ℕ × List ℕ × List ℕ

def labelNo {g D c : ℕ} (l : Label (Fin g) (Fin c) (D+1)) : Name :=
  (l.1, List.ofFn (fun i => (l.2.1 ((shortOrder g D).symm i)).val),
    List.ofFn (fun i => (l.2.2 ((shortOrder g D).symm i)).val))

theorem labelNo_inj {g D c : ℕ} : Function.Injective (@labelNo g D c) := by
  have hi : Function.Injective (fun f : ↥(short (Fin g) (D+1)) → Fin c =>
      List.ofFn (fun i => (f ((shortOrder g D).symm i)).val)) := by
    intro f f' h
    funext w
    apply Fin.ext
    simpa using congrFun (List.ofFn_injective h) (shortOrder g D w)
  intro l l' h
  exact Prod.ext (Fin.ext (congrArg Prod.fst h))
    (Prod.ext (hi (congrArg (fun p : Name => p.2.1) h))
      (hi (congrArg (fun p : Name => p.2.2) h)))

def portNo (g D c a i : ℕ) (b : Bool) : Name :=
  let here := grid (wordCount g D) (digit c a)
  let there := grid (wordCount g D) fun j => digit c a (node g i b j)
  if b then (i,there,here) else (i,here,there)

theorem portNo_eq {g D c : ℕ} (a : Chart (Fin g) (Fin c) (D+1)) (i : Fin g) (b : Bool) :
    portNo g D c (vector (wordOrder _ _) a) i b = labelNo (portLabel a (i,b)) := by
  have he (j : Fin (wordCount g D)) :
      wordNo ((shortOrder g D).symm j).val = j.val :=
    congrArg Fin.val ((shortOrder g D).apply_symm_apply j)
  have hh : grid (wordCount g D) (digit c (vector (wordOrder _ _) a)) =
      List.ofFn fun j : Fin (wordCount g D) =>
        (a ⟨((shortOrder g D).symm j).val, (mem_words _).mpr
          ((mem_short _).mp ((shortOrder g D).symm j).prop).le⟩).val := by
    rw [grid_eq]
    apply congrArg List.ofFn
    funext j
    rw [← he j]
    exact digit_vector (wordOrder _ _) a ⟨((shortOrder g D).symm j).val,
      (mem_words _).mpr ((mem_short _).mp ((shortOrder g D).symm j).prop).le⟩
  have ht : grid (wordCount g D) (fun j => digit c (vector (wordOrder _ _) a) (node g i b j)) =
      List.ofFn fun j : Fin (wordCount g D) =>
        (a ⟨(i,b) :: ((shortOrder g D).symm j).val, (mem_words _).mpr
          ((mem_short _).mp ((shortOrder g D).symm j).prop)⟩).val := by
    rw [grid_eq]
    apply congrArg List.ofFn
    funext j
    rw [← he j]
    exact digit_vector (wordOrder _ _) a ⟨(i,b) :: ((shortOrder g D).symm j).val,
      (mem_words _).mpr ((mem_short _).mp ((shortOrder g D).symm j).prop)⟩
  simp only [portNo, hh, ht, portLabel]
  cases b <;> rfl

section Recursion

open Primrec
variable {X Y : Type} [Primcodable X] [Primcodable Y]

theorem pr_grid {n : X → ℕ} {f : X → ℕ → Y} (hn : Primrec n)
    (hf : Primrec fun p : X × ℕ => f p.1 p.2) :
    Primrec fun x => grid (n x) (f x) :=
  Primrec.list_map (list_range.comp hn) hf.to₂

theorem pr_digit {b x i : X → ℕ} (hb : Primrec b) (hx : Primrec x) (hi : Primrec i) :
    Primrec fun y => digit (b y) (x y) (i y) :=
  nat_mod.comp (nat_div.comp hx (primrec_pow.comp hb hi)) hb

theorem pr_node {g i x : X → ℕ} {b : X → Bool} (hg : Primrec g) (hi : Primrec i)
    (hb : Primrec b) (hx : Primrec x) : Primrec fun y => node (g y) (i y) (b y) (x y) :=
  succ.comp (nat_add.comp (nat_mul.comp (nat_mul.comp hg (const 2)) hx)
    (nat_add.comp (nat_mul.comp hi (const 2)) ((dom_bool fun j => if j then 1 else 0).comp hb)))

theorem pr_traversalNo : Primrec₂ traversalNo := by
  refine (list_foldl (h := fun p : ℕ × SubgroupTestValue.Word =>
    fun s : ℕ × ℕ × Bool => if s.2.1 < p.1 then node p.1 s.2.1 s.2.2 s.1 else s.1)
    snd (const 0) ?_).to₂
  exact (Primrec.ite (nat_lt.comp (fst.comp (snd.comp snd)) (fst.comp fst))
    (pr_node (fst.comp fst) (fst.comp (snd.comp snd)) (snd.comp (snd.comp snd))
      (fst.comp snd)) (fst.comp snd)).to₂

theorem pr_all {l : X → List Y} {p : X → Y → Prop} (hl : Primrec l)
    (hp : PrimrecPred fun z : X × Y => p z.1 z.2) :
    PrimrecPred fun x => ∀ y ∈ l x, p x y :=
  hp.primrecRel.swap.forall_mem_list.comp hl Primrec.id

theorem pr_some {l : X → List Y} {p : X → Y → Prop} (hl : Primrec l)
    (hp : PrimrecPred fun z : X × Y => p z.1 z.2) :
    PrimrecPred fun x => ∃ y ∈ l x, p x y :=
  hp.primrecRel.swap.exists_mem_list.comp hl Primrec.id

theorem pr_checked {T : X → SubgroupTestData} {c z a : X → ℕ}
    (hT : Primrec T) (hc : Primrec c) (hz : Primrec z) (ha : Primrec a) :
    PrimrecPred fun x => checked (T x) (c x) (z x) (a x) := by
  have hl : Primrec fun x => (T x).challenges :=
    snd.comp ((Primrec.of_equiv (e := SubgroupTestData.equivTuple)).comp hT)
  refine (Primrec.eq.comp (pr_digit hc ha (const 0)) hz).and (pr_all hl ?_)
  refine (Primrec.eq.comp (fst.comp snd) (const 0)).or (pr_some (snd.comp (snd.comp snd)) ?_)
  refine pr_all snd ?_
  have hw : Primrec fun p : ((X × (ℕ × List SubgroupTestValue.Word × List (List (ℕ × Bool)))) ×
      List (ℕ × Bool)) × ℕ × Bool => p.1.1.2.2.1 :=
    fst.comp (snd.comp (snd.comp (fst.comp fst)))
  have h₀ := (Primrec.fst.comp (fst.comp fst) : Primrec fun p :
      ((X × (ℕ × List SubgroupTestValue.Word × List (List (ℕ × Bool)))) ×
        List (ℕ × Bool)) × ℕ × Bool => p.1.1.1)
  have hidx := pr_traversalNo.comp (primrec_gen.comp (hT.comp h₀))
    ((list_getD []).comp hw (fst.comp snd))
  exact (nat_lt.comp (fst.comp snd) (list_length.comp hw)).and
    (Primrec.eq.comp (snd.comp snd) (Primrec.eq.comp
      (pr_digit (hc.comp h₀) (ha.comp h₀) hidx) (hz.comp h₀)).decide)

theorem pr_portNo {g D c a i : X → ℕ} (b : Bool) (hg : Primrec g) (hD : Primrec D)
    (hc : Primrec c) (ha : Primrec a) (hi : Primrec i) :
    Primrec fun x => portNo (g x) (D x) (c x) (a x) (i x) b := by
  have hw := primrec_wordCount.comp hg hD
  have h₁ : Primrec fun x => grid (wordCount (g x) (D x)) (digit (c x) (a x)) :=
    pr_grid hw (pr_digit (hc.comp fst) (ha.comp fst) snd)
  have h₂ : Primrec fun x => grid (wordCount (g x) (D x))
      (fun j => digit (c x) (a x) (node (g x) (i x) b j)) :=
    pr_grid hw (pr_digit (hc.comp fst) (ha.comp fst)
      (pr_node (hg.comp fst) (hi.comp fst) (const b) snd))
  cases b
  · exact hi.pair (h₁.pair h₂)
  · exact hi.pair (h₂.pair h₁)

end Recursion

#print axioms checked_iff
#print axioms portNo_eq
#print axioms pr_checked
#print axioms pr_portNo

end K2.Catalogue.Printer
