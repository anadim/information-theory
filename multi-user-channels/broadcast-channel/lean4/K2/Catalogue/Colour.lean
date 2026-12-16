module

public import Mathlib

@[expose] public section

/-! Broadcast core, section 1. All routings here are fixed before drawing colors. -/

open Finset
open scoped Classical
noncomputable section
namespace K2.Catalogue

set_option synthInstance.maxSize 512

universe u v w

/-- A set of equalities oriented strictly downhill costs one free color per tail. -/
theorem downhill_ext {V : Type v} {C : Type w} (next : V → V) (height : V → Nat) (forced : V → Prop)
    (decr : ∀ i, forced i → height (next i) < height i)
    {x y : V → C} (hx : ∀ i, forced i → x i = x (next i))
    (hy : ∀ i, forced i → y i = y (next i))
    (free : ∀ i, ¬forced i → x i = y i) : x = y := by
  funext i
  suffices ∀ m : Nat, ∀ j, height j < m → x j = y j from this _ i (Nat.lt_succ_self _)
  intro m
  induction m with
  | zero => intro j hj; exact False.elim (Nat.not_lt_zero _ hj)
  | succ m ih =>
    intro j hj
    by_cases h : forced j
    · rw [hx j h, hy j h]
      exact ih _ (Nat.lt_of_lt_of_le (decr j h) (Nat.le_of_lt_succ hj))
    · exact free j h

abbrev Letter (G : Type u) := G × Bool
abbrev Word (G : Type u) := List (Letter G)

/-- A covered incidence transmits the whole suffix, also on the inverse port. -/
def Transmits {G : Type u} {V : Type v} {C : Type w} (step : Letter G → V → V)
    (covered : Letter G → V → Prop) (D : Nat) (z : V → C)
    (a : V → Word G → C) : Prop :=
  (∀ i, a i [] = z i) ∧
  ∀ l i, covered l i → ∀ w : Word G, w.length < D → a i (l :: w) = a (step l i) w

def walk {G : Type u} {V : Type v} (step : Letter G → V → V) (i : V) (w : Word G) : V :=
  w.foldl (fun j l => step l j) i

/-- Safety is needed only at prefixes of this path, not globally at its intermediate roots. -/
theorem safe_chart {G : Type u} {V : Type v} {C : Type w} {step : Letter G → V → V}
    {covered : Letter G → V → Prop} {D : Nat} {z : V → C} {a : V → Word G → C}
    (ha : Transmits step covered D z a) (i : V) (w : Word G) (hw : w.length ≤ D)
    (safe : ∀ v l u, w = v ++ l :: u → covered l (walk step i v)) :
    a i w = z (walk step i w) := by
  induction w generalizing i with
  | nil => exact ha.1 _
  | cons l w ih =>
    have hw' : w.length < D := hw
    rw [ha.2 l i (safe [] l w rfl) w hw']
    apply ih _ (Nat.le_of_lt hw')
    intro v k u eq
    exact safe (l :: v) k u (congrArg (l :: ·) eq)

/-- Recording just the missing incidences and their suffixes determines the chart. -/
theorem chart_ext {G : Type u} {V : Type v} {C : Type w} {step : Letter G → V → V}
    {covered : Letter G → V → Prop} {D : Nat} {z : V → C} {a a' : V → Word G → C}
    (ha : Transmits step covered D z a) (ha' : Transmits step covered D z a')
    (missing : ∀ l i, ¬covered l i → ∀ w : Word G, w.length < D → a i (l :: w) = a' i (l :: w))
    (i : V) (w : Word G) (hw : w.length ≤ D) : a i w = a' i w := by
  induction w generalizing i with
  | nil => rw [ha.1, ha'.1]
  | cons l w ih =>
    have hw' : w.length < D := hw
    by_cases h : covered l i
    · rw [ha.2 l i h w hw', ha'.2 l i h w hw']
      exact ih _ (Nat.le_of_lt hw')
    · exact missing l i h w hw'

section Routing

variable {G V C : Type*} [Fintype G] [Fintype V] [Fintype C]

/-- Unreduced words in traversal order. `true` denotes an inverse letter. -/
def words (G : Type*) [Fintype G] : ℕ → Finset (Word G)
  | 0 => {[]}
  | d+1 => insert [] ((univ ×ˢ words G d).image fun p => p.1 :: p.2)

@[simp] theorem mem_words {D : ℕ} (w : Word G) : w ∈ words G D ↔ w.length ≤ D := by
  induction D generalizing w with
  | zero => simp [words]
  | succ D ih =>
    cases w with
    | nil => simp [words]
    | cons l w => simp [words, ih]

def short (G : Type*) [Fintype G] (D : ℕ) : Finset (Word G) :=
  (words G D).filter fun w => w.length < D

@[simp] theorem mem_short {D : ℕ} (w : Word G) : w ∈ short G D ↔ w.length < D := by
  simp [short]; omega

variable (P : G → Equiv.Perm V) (J : Finset (G × V))

def step (l : Letter G) : Equiv.Perm V :=
  if l.2 then (P l.1).symm else P l.1

def move (l : Letter G) (i : V) : V := step P l i

def path : Word G → Equiv.Perm V
  | [] => Equiv.refl _
  | l :: w => (step P l).trans (path w)

omit [Fintype G] [Fintype V] in
theorem path_apply (w : Word G) (i : V) : path P w i = walk (move P) i w := by
  induction w generalizing i with
  | nil => rfl
  | cons l w ih => exact ih _

def covered (l : Letter G) (i : V) : Prop :=
  (l.1, if l.2 then (P l.1).symm i else i) ∈ J

def endpoint (e : G × V) (b : Bool) : V := if b then P e.1 e.2 else e.2

def slots (D : ℕ) : Finset ((G × V) × Bool × Word G) :=
  Jᶜ ×ˢ univ ×ˢ short G D

theorem slots_card (D : ℕ) :
    (slots J D).card =
    2 * (Fintype.card G * Fintype.card V - J.card) * (short G D).card := by
  simp only [slots, card_product, card_compl, Fintype.card_prod, card_univ,
    Fintype.card_bool]
  ring

/-- Pull back both endpoints under every possible proper prefix. -/
def unsafeRoots (D : ℕ) : Finset V :=
  (slots J D).image fun p => (path P p.2.2).symm (endpoint P p.1 p.2.1)

theorem unsafe_card (D : ℕ) :
    (unsafeRoots P J D).card ≤
    2 * (Fintype.card G * Fintype.card V - J.card) * (short G D).card := by
  rw [← slots_card]
  exact card_image_le

omit [Fintype C] in
theorem safe_root {D : ℕ} {z : V → C} {a : V → Word G → C}
    (ha : Transmits (move P) (covered P J) D z a) {i : V} (hi : i ∉ unsafeRoots P J D)
    (w : Word G) (hw : w ∈ words G D) : a i w = z (path P w i) := by
  rw [path_apply]
  apply safe_chart ha i w ((mem_words _).mp hw)
  rintro v ⟨g,b⟩ u rfl
  rw [← path_apply]
  have hv : v ∈ short G D := by
    simp only [mem_words, List.length_append, List.length_cons] at hw
    rw [mem_short]; omega
  by_contra h
  let e := (g, if b then (P g).symm (path P v i) else path P v i)
  apply hi
  apply mem_image.mpr
  refine ⟨(e, b, v), mem_product.mpr ⟨mem_compl.mpr h,
    mem_product.mpr ⟨mem_univ _, hv⟩⟩, ?_⟩
  cases b <;> simp [e, endpoint]

abbrev Label (G C : Type*) [Fintype G] (D : ℕ) :=
  G × (↥(short G D) → C) × (↥(short G D) → C)

abbrev LabelWord (G V C : Type*) [Fintype G] (D : ℕ) :=
  Letter G → V → Label G C D

def labels (D : ℕ) (a : V → Word G → C) : LabelWord G V C D :=
  fun l i => if l.2 then (l.1, fun w => a i (l :: w.val), fun w => a i w.val)
      else (l.1, fun w => a i w.val, fun w => a i (l :: w.val))

omit [Fintype V] [Fintype C] in
theorem transmits_iff {D : ℕ} {z : V → C} {a : V → Word G → C} (hz : ∀ i, a i [] = z i) :
    Transmits (move P) (covered P J) D z a ↔
    ∀ g i, (g,i) ∈ J → labels D a (g,false) i = labels D a (g,true) (P g i) := by
  constructor
  · intro h g i hi
    simp only [labels, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and]
    constructor
    · funext w
      have ht := h.2 (g,true) (P g i) (by simpa [covered]) w.val ((mem_short _).mp w.prop)
      simpa [move, step] using ht.symm
    · funext w
      exact h.2 (g,false) i hi w.val ((mem_short _).mp w.prop)
  · intro h
    refine ⟨hz, ?_⟩
    rintro ⟨g,b⟩ i hi w hw
    let u : ↥(short G D) := ⟨w, (mem_short _).mpr hw⟩
    cases b with
    | false => exact congrFun (congrArg (fun p => p.2.2) (h g i hi)) u
    | true =>
      have ht := congrFun (congrArg (fun p => p.2.1) (h g ((P g).symm i) hi)) u
      simpa [labels, u, move, step] using ht.symm

variable {D : ℕ} (test : (↥(words G D) → Prop) → Prop)

def eligible (z : V → C) : Finset (LabelWord G V C D) :=
  univ.filter fun L => ∃ a, Transmits (move P) (covered P J) D z a ∧
    (∀ i, test (fun w => a i w.val = z i)) ∧ labels D a = L

/-- V01's sharper exponent. No factor for a completion or for Bob's replies. -/
theorem eligible_card (z : V → C) {b : ℕ} (hc : Fintype.card C = 2 ^ b) :
    (eligible P J test z).card ≤
      2 ^ (b * (2 * (Fintype.card G * Fintype.card V - J.card) * (short G D).card)) := by
  let A := eligible P J test z
  have ex (l : ↥A) : ∃ a, Transmits (move P) (covered P J) D z a ∧ labels D a = l.val := by
    obtain ⟨a, ha, _, he⟩ := (mem_filter.mp l.prop).2
    exact ⟨a, ha, he⟩
  choose a ha he using ex
  let record : ↥A → ↥(slots J D) → C := fun l p =>
    a l (endpoint P p.val.1 p.val.2.1) ((p.val.1.1, p.val.2.1) :: p.val.2.2)
  have inj : Function.Injective record := by
    intro l l' eq
    have hm : ∀ k i, ¬covered P J k i → ∀ w : Word G, w.length < D →
        a l i (k :: w) = a l' i (k :: w) := by
      rintro ⟨g,t⟩ i hi w hw
      let e := (g, if t then (P g).symm i else i)
      have hs : (e,t,w) ∈ slots J D := mem_product.mpr ⟨mem_compl.mpr hi,
        mem_product.mpr ⟨mem_univ _, (mem_short _).mpr hw⟩⟩
      have h := congrFun eq ⟨(e,t,w), hs⟩
      cases t <;> simpa [record, e, endpoint] using h
    have ht := chart_ext (ha l) (ha l') hm
    apply Subtype.ext
    rw [← he l, ← he l']
    funext k i
    have h₁ (w : ↥(short G D)) : a l i w.val = a l' i w.val :=
      ht i _ ((mem_short _).mp w.prop).le
    have h₂ (w : ↥(short G D)) : a l i (k :: w.val) = a l' i (k :: w.val) :=
      ht i _ ((mem_short _).mp w.prop)
    unfold labels
    split <;> simp only [h₁, h₂]
  simpa only [A, Fintype.card_coe, Fintype.card_fun, hc, ← pow_mul, slots_card] using
    Fintype.card_le_of_injective record inj

end Routing

section Collision
variable {V C : Type*} [Fintype V] [Fintype C]

def collisions (C : Type*) [Fintype C] (p : V → V) (S : Finset V) : Finset (V → C) :=
  univ.filter fun z => ∀ i ∈ S, z i = z (p i)

theorem downhill_card (p : V → V) (S T : Finset V) (h : T ⊆ S)
    (height : V → ℕ) (decr : ∀ i ∈ T, height (p i) < height i) :
    (collisions C p S).card ≤ Fintype.card C ^ (Fintype.card V - T.card) := by
  let f : ↥(collisions C p S) → ↥(Tᶜ) → C := fun z i => z.val i.val
  have hf : Function.Injective f := by
    intro z z' eq
    apply Subtype.ext
    exact downhill_ext p height (· ∈ T) decr
      (fun i hi => (mem_filter.mp z.prop).2 i (h hi))
      (fun i hi => (mem_filter.mp z'.prop).2 i (h hi))
      (fun i hi => congrFun eq ⟨i, mem_compl.mpr hi⟩)
  simpa only [Fintype.card_fun, Fintype.card_coe, card_compl] using
    Fintype.card_le_of_injective f hf

/-- The path/cycle rank bound: one of the two orders makes at least half the
edges downhill. It works even without an indegree bound. -/
theorem collision_half (p : V → V) (S : Finset V) (hm : ∀ i ∈ S, p i ≠ i) :
    ∃ k : ℕ, k ≤ Fintype.card V ∧ S.card ≤ 2*k ∧
      (collisions C p S).card ≤ Fintype.card C ^ (Fintype.card V - k) := by
  let f := Fintype.equivFin V
  let down := fun i => (f (p i)).val < (f i).val
  have hc := card_filter_add_card_filter_not (s := S) down
  by_cases h : S.card ≤ 2 * (S.filter down).card
  · exact ⟨_, card_le_univ _, h, downhill_card p S _ (filter_subset _ _)
      (fun i => (f i).val) (fun _ hi => (mem_filter.mp hi).2)⟩
  · let U := S.filter fun i => ¬down i
    refine ⟨U.card, card_le_univ _, by unfold U; omega,
      downhill_card p S U (filter_subset _ _) (fun i => Fintype.card V - (f i).val) ?_⟩
    intro i hi
    have he : (f (p i)).val ≠ (f i).val :=
      fun e => hm i (mem_filter.mp hi).1 (f.injective (Fin.ext e))
    have hn : ¬(f (p i)).val < (f i).val := (mem_filter.mp hi).2
    have := (f (p i)).isLt
    omega

theorem collision_rpow {b s : ℕ} (hc : Fintype.card C = 2^b) (hs : 0 < s)
    (p : V → V) (S : Finset V) (hm : ∀ i ∈ S, p i ≠ i)
    (hsize : Fintype.card V ≤ 2 * s^2 * S.card) :
    ((collisions C p S).card : ℝ) ≤
      (2:ℝ) ^ ((b:ℝ) * Fintype.card V - b * Fintype.card V / (4 * (s:ℝ)^2)) := by
  obtain ⟨k, hk, hl, hc'⟩ := collision_half (C := C) p S hm
  rw [hc, ← pow_mul] at hc'
  have hnk : (Fintype.card V : ℝ) ≤ 4 * (s:ℝ)^2 * k := by
    exact_mod_cast hsize.trans ((Nat.mul_le_mul_left _ hl).trans_eq (by ring))
  calc
    _ ≤ (2:ℝ) ^ (b * (Fintype.card V - k)) := by exact_mod_cast hc'
    _ ≤ _ := by
      rw [← Real.rpow_natCast, Nat.cast_mul, Nat.cast_sub hk]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      rw [mul_sub, sub_le_sub_iff_left, div_le_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left hnk (Nat.cast_nonneg b)).trans_eq (by ring)

end Collision

section Soundness
variable {G V C : Type*} [Fintype G] [Fintype V] [Fintype C] {D b s : ℕ}
    (P : G → Equiv.Perm V) (J : Finset (G × V))
    (test : (↥(words G D) → Prop) → Prop)

def rejected : Finset V := univ.filter fun i => ¬test (fun w => path P w.val i = i)

/-- The conjunction of supported tests suffices, even with a variable FA gap. -/
theorem rejected_lower {ηDen : ℕ} (loss : V → ℝ)
    (hpass : ∀ i, test (fun w => path P w.val i = i) → loss i = 0)
    (hle : ∀ i, loss i ≤ 1)
    (hgap : (Fintype.card V : ℝ) ≤ ηDen * ∑ i, loss i)
    (hs : ηDen ≤ s) : Fintype.card V ≤ s * (rejected P test).card := by
  have ht : (∑ i, loss i) ≤ ((rejected P test).card : ℝ) := by
    calc
      _ ≤ ∑ i, if ¬test (fun w => path P w.val i = i) then (1:ℝ) else 0 := by
        apply sum_le_sum
        intro i _
        split
        · exact hle i
        · exact (hpass i (by tauto)).le
      _ = _ := by rw [sum_boole]; rfl
  have := hgap.trans (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg ηDen))
  exact (show Fintype.card V ≤ ηDen * (rejected P test).card by exact_mod_cast this).trans
    (Nat.mul_le_mul_right _ hs)

theorem slot_budget (hs : 0 < s) (hg : Fintype.card G ≤ s) (hw : (words G D).card ≤ s)
    (hJ : (Fintype.card G * Fintype.card V - J.card) * s^10 ≤
      2 * Fintype.card G * Fintype.card V) :
    (slots J D).card * s^8 ≤ 4 * Fintype.card V := by
  have hh : (short G D).card ≤ s := (card_filter_le _ _).trans hw
  rw [slots_card]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < s^2 by positivity)
  calc
    _ = 2 * ((Fintype.card G * Fintype.card V - J.card) * s^10) * (short G D).card := by ring
    _ ≤ 2 * (2 * s * Fintype.card V) * s :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (hJ.trans (by gcongr))) hh
    _ = _ := by ring

theorem many_moved {z : V → C} (hz : (eligible P J test z).Nonempty)
    (hw : (words G D).card ≤ s) (hgap : Fintype.card V ≤ s * (rejected P test).card)
    (hsmall : 2 * s * (unsafeRoots P J D).card ≤ Fintype.card V) :
    ∃ w ∈ words G D, ∃ T : Finset V, Fintype.card V ≤ 2 * s^2 * T.card ∧
      (∀ i ∈ T, path P w i ≠ i) ∧ z ∈ collisions C (path P w) T := by
  obtain ⟨l, hl⟩ := hz
  obtain ⟨a, ha, ht, _⟩ := (mem_filter.mp hl).2
  let A := rejected P test \ unsafeRoots P J D
  let tails (w : Word G) := univ.filter fun i => path P w i ≠ i ∧ z i = z (path P w i)
  have hsub : A ⊆ (words G D).biUnion tails := by
    intro i hi
    obtain ⟨hr, hu⟩ := mem_sdiff.mp hi
    by_contra hn
    apply (mem_filter.mp hr).2
    have he : (fun w : ↥(words G D) => path P w.val i = i) =
        (fun w => a i w.val = z i) := by
      funext w
      rw [safe_root P J ha hu _ w.prop]
      apply propext
      refine ⟨fun e => congrArg z e, fun e => ?_⟩
      by_contra hm
      exact hn (mem_biUnion.mpr ⟨w.val, w.prop, mem_filter.mpr ⟨mem_univ _, hm, e.symm⟩⟩)
    rw [he]
    exact ht i
  obtain ⟨w, hw', hmax⟩ := (words G D).exists_max_image (fun w => (tails w).card)
    ⟨[], by simp⟩
  have hcount : A.card ≤ s * (tails w).card :=
    (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ _ hmax).trans
      (Nat.mul_le_mul_right _ hw))
  refine ⟨w, hw', tails w, ?_, fun _ hi => (mem_filter.mp hi).2.1,
    mem_filter.mpr ⟨mem_univ _, fun _ hi => (mem_filter.mp hi).2.2⟩⟩
  have hcard : (rejected P test).card ≤ A.card + (unsafeRoots P J D).card :=
    card_le_card_sdiff_add_card
  have haux := hgap.trans (Nat.mul_le_mul_left s
    (hcard.trans (Nat.add_le_add_right hcount _)))
  nlinarith

theorem collision_union (hc : Fintype.card C = 2^b) (hs : 0 < s)
    (hw : (words G D).card ≤ s) (hn : 0 < Fintype.card V)
    (hb : 20 * s^2 * (1+s) ≤ b)
    (A : Finset (V → C))
    (hex : ∀ z ∈ A, ∃ w ∈ words G D, ∃ T : Finset V, Fintype.card V ≤ 2 * s^2 * T.card ∧
      (∀ i ∈ T, path P w i ≠ i) ∧ z ∈ collisions C (path P w) T) :
    (A.card : ℝ) / (Fintype.card (V → C) : ℝ) ≤
      (2:ℝ) ^ (-((b:ℝ) * Fintype.card V / (5 * (s:ℝ)^2))) := by
  let S := (words G D ×ˢ (univ : Finset V).powerset).filter fun p =>
    Fintype.card V ≤ 2 * s^2 * p.2.card ∧ ∀ i ∈ p.2, path P p.1 i ≠ i
  let events (p : Word G × Finset V) := collisions C (path P p.1) p.2
  have sub : A ⊆ S.biUnion events := by
    intro z hz
    obtain ⟨w, hw', T, ht, hm, h⟩ := hex z hz
    exact mem_biUnion.mpr ⟨(w,T), mem_filter.mpr ⟨mem_product.mpr
      ⟨hw', mem_powerset.mpr (subset_univ _)⟩, ht, hm⟩, h⟩
  have hS : S.card ≤ 2^(s + Fintype.card V) := by
    apply (card_filter_le _ _).trans
    rw [card_product, card_powerset, card_univ, pow_add]
    exact Nat.mul_le_mul_right _ (hw.trans (Nat.lt_two_pow_self).le)
  let x := (b:ℝ) * Fintype.card V
  have hcard : (A.card : ℝ) ≤ 2 ^ (s + Fintype.card V) *
      (2:ℝ) ^ (x - x / (4 * (s:ℝ)^2)) := by
    calc
      _ ≤ ↑(∑ p ∈ S, (events p).card) := by
        exact_mod_cast (card_le_card sub).trans card_biUnion_le
      _ ≤ ∑ _ ∈ S, (2:ℝ) ^ (x - x / (4 * (s:ℝ)^2)) := by
        rw [Nat.cast_sum]
        refine sum_le_sum fun p hp => ?_
        obtain ⟨ht,hm⟩ := (mem_filter.mp hp).2
        exact collision_rpow hc hs _ _ hm ht
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (by positivity)
  have hcost : (s:ℝ) + Fintype.card V ≤ x / (20 * (s:ℝ)^2) := by
    rw [le_div_iff₀ (by positivity)]
    unfold x
    exact_mod_cast calc
      (s + Fintype.card V) * (20 * s^2) ≤
          ((1+s)*Fintype.card V) * (20 * s^2) := by gcongr; nlinarith
      _ = (20 * s^2 * (1+s)) * Fintype.card V := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hb
  rw [Fintype.card_fun, hc, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat, div_le_iff₀ (by positivity)]
  apply hcard.trans
  rw [← Real.rpow_natCast 2 (s + Fintype.card V), Nat.cast_add,
      ← Real.rpow_add (by norm_num : (0:ℝ) < 2), ← Real.rpow_natCast 2 (b * Fintype.card V),
      Nat.cast_mul, ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  change _ ≤ -(x / _) + x
  exact (add_le_add_left hcost _).trans_eq (by ring)

/-- The event is *existence* of a legal word of labels. The same completion `P`
appears inside and outside the event. -/
theorem no_probability (hc : Fintype.card C = 2^b) (hs : 2 ≤ s)
    (hg : Fintype.card G ≤ s) (hw : (words G D).card ≤ s) (hn : 0 < Fintype.card V)
    (hb : 20 * s^2 * (1+s) ≤ b)
    (hJ : (Fintype.card G * Fintype.card V - J.card) * s^10 ≤
      2 * Fintype.card G * Fintype.card V)
    (hgap : Fintype.card V ≤ s * (rejected P test).card) :
    ((univ.filter fun z : V → C => (eligible P J test z).Nonempty).card : ℝ) /
        Fintype.card (V → C) ≤ (2:ℝ) ^ (-((b:ℝ) * Fintype.card V / (5 * (s:ℝ)^2))) := by
  have hs' : 0 < s := by omega
  apply collision_union P hc hs' hw hn hb
  intro z hz
  apply many_moved P J test (mem_filter.mp hz).2 hw hgap
  have hslot := slot_budget J hs' hg hw hJ
  have hpow : 8 * s ≤ s^8 := by
    rw [show (8:ℕ) = 7 + 1 from rfl, pow_succ]
    exact Nat.mul_le_mul_right _ (show 8 ≤ s^7 from
      le_trans (by decide : 8 ≤ 2^7) (Nat.pow_le_pow_left hs _))
  have hsub : (unsafeRoots P J D).card ≤ (slots J D).card := card_image_le
  have haux := (Nat.mul_le_mul hsub hpow).trans hslot
  nlinarith

/-- Joint multiplicity and collision estimate for the color rectangles. -/
theorem eligible_sum (hc : Fintype.card C = 2^b) (hs : 2 ≤ s)
    (hg : Fintype.card G ≤ s) (hw : (words G D).card ≤ s) (hn : 0 < Fintype.card V)
    (hb : 20 * s^2 * (1+s) ≤ b)
    (hJ : (Fintype.card G * Fintype.card V - J.card) * s^10 ≤
      2 * Fintype.card G * Fintype.card V)
    (hgap : Fintype.card V ≤ s * (rejected P test).card) :
    (∑ z : V → C, ((eligible P J test z).card : ℝ)) ≤
      Fintype.card (V → C) * (2:ℝ) ^ ((4 / (s:ℝ)^7 - 1 / (5 * (s:ℝ)^2)) * b * Fintype.card V) := by
  have hs' : 0 < s := by omega
  have hs₇ := (Nat.mul_le_mul_left (slots J D).card
    (Nat.pow_le_pow_right hs' (by decide : 7 ≤ 8))).trans (slot_budget J hs' hg hw hJ)
  have bound (z : V → C) : ((eligible P J test z).card : ℝ) ≤
      (2:ℝ) ^ (4 / (s:ℝ)^7 * b * Fintype.card V) := by
    have hz := eligible_card P J test z hc
    rw [← slots_card] at hz
    apply (show ((eligible P J test z).card : ℝ) ≤ (2:ℝ)^(b * (slots J D).card)
      by exact_mod_cast hz).trans
    rw [← Real.rpow_natCast, Nat.cast_mul, div_mul_eq_mul_div, div_mul_eq_mul_div]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (show b * (slots J D).card * s^7 ≤ 4*b*Fintype.card V by
      rw [mul_assoc]
      exact (Nat.mul_le_mul_left b hs₇).trans_eq (by ring))
  let S := univ.filter fun z : V → C => (eligible P J test z).Nonempty
  have h := no_probability P J test hc hs hg hw hn hb hJ hgap
  have hpos : 0 < Fintype.card (V → C) := by rw [Fintype.card_fun,hc]; positivity
  rw [div_le_iff₀ (by positivity)] at h
  rw [← sum_subset (subset_univ S) (fun z _ hz => by
    have he : ¬(eligible P J test z).Nonempty := fun hn => hz (mem_filter.mpr ⟨mem_univ _,hn⟩)
    simp [not_nonempty_iff_eq_empty.mp he])]
  apply (sum_le_sum (fun z _ => bound z)).trans
  rw [sum_const, nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq
  rw [mul_comm _ (Fintype.card (V → C) : ℝ), mul_assoc, ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  congr 2
  ring

end Soundness

section Completeness
variable {G V C : Type*} [Fintype G] [Fintype V] [Fintype C] {D : ℕ}

def proper (C : Type*) [Fintype C] (N : V → Finset V) (S : Finset V) : Finset (V → C) :=
  univ.filter fun z => ∀ i ∈ S, ∀ j ∈ S, j ∈ N i → i ≠ j → z i ≠ z j

/-- Expose a vertex by swapping in a fresh color. Saving the displaced color
makes the counting map injective even though all colorings have full domain. -/
theorem greedy_count (N : V → Finset V) (hsymm : ∀ i j, i ∈ N j → j ∈ N i)
    (hc : 0 < Fintype.card C) (hdeg : ∀ i, 2 * (N i).card ≤ Fintype.card C)
    (S : Finset V) : Fintype.card (V → C) ≤ (proper C N S).card * 2 ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp [proper]
  | @insert i S hi ih =>
    let choices (z : V → C) := ((N i).image z)ᶜ
    have hn (z : V → C) : Fintype.card C ≤ (choices z).card * 2 := by
      have hi' : ((N i).image z).card ≤ (N i).card := card_image_le
      have := hdeg i
      rw [show choices z = _ from rfl, card_compl]
      omega
    let swap : (Σ _ : V → C, C) → ((V → C) × C) :=
      fun p => (Function.update p.1 i p.2, p.1 i)
    have inj : Function.Injective swap := by
      apply Function.LeftInverse.injective
        (g := fun p => ⟨Function.update p.1 i p.2, p.1 i⟩)
      rintro ⟨z,c⟩
      simp [swap, Function.update_idem]
    have bound : ((proper C N S).sigma choices).card ≤
        (proper C N (insert i S) ×ˢ (univ : Finset C)).card := by
      apply card_le_card_of_injOn swap _ inj.injOn
      rintro ⟨z,c⟩ h
      obtain ⟨hz,hc'⟩ := mem_sigma.mp h
      have fresh (j : V) (hj : j ∈ N i) : c ≠ z j :=
        fun eq => (mem_compl.mp hc') (mem_image.mpr ⟨j,hj,eq.symm⟩)
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, mem_univ _⟩
      intro j hj k hk he hne
      change Function.update z i c j ≠ Function.update z i c k
      by_cases ej : j = i
      · subst j
        simpa [Function.update_of_ne hne.symm] using fresh k he
      by_cases ek : k = i
      · subst k
        simpa [Function.update_of_ne ej] using (fresh j (hsymm _ _ he)).symm
      rw [Function.update_of_ne ej, Function.update_of_ne ek]
      exact (mem_filter.mp hz).2 j ((mem_insert.mp hj).resolve_left ej)
        k ((mem_insert.mp hk).resolve_left ek) he hne
    rw [card_sigma, card_product, card_univ] at bound
    have hc' : (proper C N S).card ≤ (proper C N (insert i S)).card * 2 := by
      apply Nat.le_of_mul_le_mul_right _ hc
      calc
        _ = ∑ _ ∈ proper C N S, Fintype.card C := by simp
        _ ≤ ∑ z ∈ proper C N S, (choices z).card * 2 := sum_le_sum fun z _ => hn z
        _ ≤ _ := by rw [← sum_mul]; exact (Nat.mul_le_mul_right 2 bound).trans_eq (by ring)
    rw [card_insert_of_notMem hi, pow_succ]
    exact ih.trans ((Nat.mul_le_mul_right _ hc').trans_eq (by ring))

variable (P : G → Equiv.Perm V)

def honest (P : G → Equiv.Perm V) (z : V → C) : V → Word G → C :=
  fun i w => z (path P w i)

omit [Fintype C] in
theorem honest_transmits (D : ℕ) (z : V → C) :
    Transmits (move P) (covered P univ) D z (honest P z) :=
  ⟨fun _ => rfl, fun _ _ _ _ _ => rfl⟩

def faithful (D : ℕ) (C : Type*) [Fintype C] : Finset (V → C) :=
  univ.filter fun z => ∀ i, ∀ w ∈ words G D, honest P z i w = z i ↔ path P w i = i

theorem faithful_count (hc : 4 * (words G D).card ≤ Fintype.card C) :
    Fintype.card (V → C) ≤ (faithful P D C).card * 2 ^ Fintype.card V := by
  let W := words G D
  let N := fun i => (W.image fun w => path P w i) ∪ (W.image fun w => (path P w).symm i)
  have symm (i j) (h : i ∈ N j) : j ∈ N i := by
    rcases mem_union.mp h with h|h
    · obtain ⟨w,hw,rfl⟩ := mem_image.mp h
      exact mem_union_right _ (mem_image.mpr ⟨w,hw, (path P w).symm_apply_apply _⟩)
    · obtain ⟨w,hw,rfl⟩ := mem_image.mp h
      exact mem_union_left _ (mem_image.mpr ⟨w,hw, (path P w).apply_symm_apply _⟩)
  have deg (i : V) : 2 * (N i).card ≤ Fintype.card C := by
    have h : (N i).card ≤ W.card + W.card :=
      (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    change 4 * W.card ≤ _ at hc
    omega
  have hsub : proper C N univ ⊆ faithful P D C := by
    intro z hz
    refine mem_filter.mpr ⟨mem_univ _, fun i w hw => ⟨fun e => ?_, fun e => congrArg z e⟩⟩
    by_contra hn
    exact (mem_filter.mp hz).2 i (mem_univ _) _ (mem_univ _)
      (mem_union_left _ (mem_image.mpr ⟨w, hw, rfl⟩)) (Ne.symm hn) e.symm
  have hpos := card_pos.mpr (show (words G D).Nonempty from ⟨[], by simp⟩)
  simpa using (greedy_count N symm (by omega) deg univ).trans
    (Nat.mul_le_mul_right _ (card_le_card hsub))

end Completeness

#print axioms safe_root
#print axioms eligible_card
#print axioms collision_half
#print axioms no_probability
#print axioms eligible_sum
#print axioms faithful_count

end K2.Catalogue
