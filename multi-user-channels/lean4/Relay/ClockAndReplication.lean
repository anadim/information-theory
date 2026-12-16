module

public import K2.ZPCtoFA
public import IC.Registry
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Clocked actions and replication of a fixed port matching

K2 evaluates the rightmost letter first. Thus traversal by `a` then `c⁻¹`
is stored as the product `c⁻¹ a`. The clock is generator `g`; the number
of layers belongs to the witness, not the compiled test.
-/

@[expose] public section

namespace Relay.Clock

open SubgroupTestValue MIPRE.Tailored.Sofic.FiniteActionLemmas

variable {g q : ℕ} {T : SubgroupTestData}

/-- Out-of-range letters are identities in K2, including a former index `g`. -/
def letter (g : ℕ) (l : Letter) : Word :=
  if l.1 < g then
    bif l.2 then [l, (g, false)] else [(g, true), l]
  else []

def word (g : ℕ) (w : Word) : Word := w.flatMap (letter g)

/-- In the registry's traversal order the blocks occur in the original order,
including when forward and inverse letters are interleaved. -/
theorem traversal_word (g : ℕ) (w : Word) :
    K2.Catalogue.traversal (g + 1) (word g w) =
      (K2.Catalogue.traversal g w).flatMap fun l =>
        if l.2 then [(Fin.last g, false), (l.1.castSucc, true)]
        else [(l.1.castSucc, false), (Fin.last g, true)] := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    change K2.Catalogue.traversal (g + 1) (letter g l ++ word g w) = _
    rcases l with ⟨k, b⟩
    by_cases hk : k < g
    · cases b <;> simp [letter, K2.Catalogue.traversal, hk, Nat.lt_succ_of_lt hk, ih,
        Fin.last, Fin.castSucc]
    · simp [letter, hk, K2.Catalogue.traversal, ih]

theorem traversal_letter (a : Fin g) (inv : Bool) :
    K2.Catalogue.traversal (g + 1) (letter g (a.val, inv)) =
      if inv then [(Fin.last g, false), (a.castSucc, true)]
      else [(a.castSucc, false), (Fin.last g, true)] := by
  simpa [word, K2.Catalogue.traversal, a.isLt] using traversal_word g [(a.val, inv)]

abbrev test (T : SubgroupTestData) : SubgroupTestData where
  nGen := T.nGen + 1
  challenges := T.challenges.map fun c => (c.1, c.2.1.map (word T.nGen), c.2.2)

section Computability

open Primrec MIPRE.Tailored.Sofic.Measure

theorem primrec_letter : Primrec₂ letter :=
  (Primrec.ite (nat_lt.comp (fst.comp snd) fst) (Primrec.cond (snd.comp snd)
    (list_cons.comp snd (list_cons.comp (fst.pair (const false)) (const [])))
    (list_cons.comp (fst.pair (const true)) (list_cons.comp snd (const [])))) (const [])).to₂

theorem primrec_word : Primrec₂ word :=
  (list_flatMap snd (primrec_letter.comp (fst.comp fst) snd).to₂).to₂

theorem primrec_test : Primrec test := by
  have hc : Primrec fun T : SubgroupTestData => (test T).challenges :=
    list_map primrec_challenges ((fst.comp snd).pair
      ((list_map (fst.comp (snd.comp snd))
        (primrec_word.comp (primrec_nGen.comp (fst.comp fst)) snd).to₂).pair
          (snd.comp (snd.comp snd)))).to₂
  exact (Primrec.of_equiv_symm (e := SubgroupTestData.equivTuple)).comp
    ((succ.comp primrec_nGen).pair hc)

end Computability

@[simp] theorem totalWeight (T : SubgroupTestData) : (test T).totalWeight = T.totalWeight := by
  simp [SubgroupTestData.totalWeight, Function.comp_def]

theorem word_in_range {w : Word} {l : Letter} (h : l ∈ word g w) : l.1 < g + 1 := by
  obtain ⟨⟨k, b⟩, _, hl⟩ := List.mem_flatMap.mp h
  by_cases hk : k < g
  · cases b <;> simp [letter, hk] at hl <;> rcases hl with rfl | rfl <;> simp <;> omega
  · simp [letter, hk] at hl

theorem wellFormed (h : K2.FA.WellFormed T) : K2.FA.WellFormed (test T) := by
  refine ⟨Nat.succ_pos _, by rw [totalWeight]; exact h.weight_pos, ?_⟩
  intro c hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  constructor
  · intro w hw l hl
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw
    exact word_in_range hl
  · simpa only [List.length_map] using (h.in_range d hd).2

/-- Any clocked model induces an ordinary model on *the same* vertex set. -/
abbrev collapse (τ : FiniteAction (g + 1)) : FiniteAction g where
  N := τ.N
  N_pos := τ.N_pos
  σ a := (τ.σ (Fin.last g))⁻¹ * τ.σ a.castSucc

theorem letter_eq (τ : FiniteAction (g + 1)) (l : Letter) :
    τ.wordPerm (letter g l) = (collapse τ).letterPerm l := by
  rcases l with ⟨k, b⟩
  by_cases h : k < g
  · have h' : k < g + 1 := Nat.lt_succ_of_lt h
    cases b <;> simp [letter, h, h', FiniteAction.wordPerm, FiniteAction.letterPerm,
      collapse, Fin.last, Fin.castSucc, mul_inv_rev]
  · simp [letter, h, FiniteAction.letterPerm]

theorem word_eq (τ : FiniteAction (g + 1)) (w : Word) :
    τ.wordPerm (word g w) = (collapse τ).wordPerm w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    change τ.wordPerm (letter g l ++ word g w) = _
    rw [wordPerm_append, letter_eq, ih, wordPerm_cons]

private theorem passes_iff {σ : FiniteAction g} {τ : FiniteAction (g + 1)}
    {x : Fin σ.N} {y : Fin τ.N} (h : ∀ w, τ.InStab y (word g w) ↔ σ.InStab x w)
    (K : List Word) (C : List (List (ℕ × Bool))) :
    τ.Passes (K.map (word g)) C y ↔ σ.Passes K C x := by
  have hl (l : ℕ × Bool) : τ.LitHolds (K.map (word g)) y l ↔ σ.LitHolds K x l := by
    constructor
    · rintro ⟨hi, hb⟩
      refine ⟨by simpa using hi, ?_⟩
      rw [List.getElem_map] at hb
      exact (decide_eq_decide.mpr (h _)).symm.trans hb
    · rintro ⟨hi, hb⟩
      refine ⟨by simpa using hi, ?_⟩
      rw [List.getElem_map]
      exact (decide_eq_decide.mpr (h _)).trans hb
  simp only [FiniteAction.Passes, hl]

theorem passes_collapse (τ : FiniteAction (g + 1)) (K : List Word) (C : List (List (ℕ × Bool)))
    (y : Fin τ.N) : τ.Passes (K.map (word g)) C y ↔ (collapse τ).Passes K C y :=
  passes_iff (fun w => by unfold FiniteAction.InStab; rw [word_eq]) K C

theorem perfect_collapse_iff (τ : FiniteAction (test T).nGen) :
    K2.FA.Perfect (test T) τ ↔ K2.FA.Perfect T (collapse τ) := by
  simp only [K2.FA.Perfect, test, List.forall_mem_map, passes_collapse]

/-- For the unweighted NO promise, even the set of failing roots is unchanged. -/
theorem failingRoots_collapse (τ : FiniteAction (test T).nGen) :
    IC.Registry.failingRoots (test T) τ = IC.Registry.failingRoots T (collapse τ) := by
  ext i
  simp only [IC.Registry.failingRoots, Finset.mem_filter, Finset.mem_univ, true_and]
  apply not_iff_not.mp
  simp only [not_exists, not_and, List.forall_mem_map, passes_collapse]

theorem passProb_eq (τ : FiniteAction (g + 1)) (K : List Word) (C : List (List (ℕ × Bool))) :
    τ.passProb (K.map (word g)) C = (collapse τ).passProb K C := by
  have he := Finset.filter_congr (s := Finset.univ) fun y _ => passes_collapse τ K C y
  unfold FiniteAction.passProb
  rw [he]

theorem value_eq (T : SubgroupTestData) (τ : FiniteAction (test T).nGen) :
    (test T).value τ = T.value (collapse τ) := by
  unfold SubgroupTestData.value
  rw [totalWeight]
  simp only [test, List.map_map, Function.comp_def, passProb_eq]

theorem no {η : ℝ} (hgap : ∀ σ, η ≤ 1 - T.value σ) (τ : FiniteAction (test T).nGen) :
    η ≤ 1 - (test T).value τ := by
  rw [value_eq]
  exact hgap _

/-- The new generator rotates only the layer, leaving this coordinate unchanged. -/
def base (σ : FiniteAction g) (a : Fin (g + 1)) : Equiv.Perm (Fin σ.N) :=
  Fin.lastCases 1 σ.σ a

@[simp] theorem base_castSucc (σ : FiniteAction g) (a : Fin g) :
    base σ a.castSucc = σ.σ a := by simp [base]

@[simp] theorem base_last (σ : FiniteAction g) : base σ (Fin.last g) = 1 := by simp [base]

/-- Layer-major indexing makes the forward order the ordinary order on times. -/
abbrev layered (σ : FiniteAction g) (hq : 0 < q) : FiniteAction (g + 1) where
  N := q * σ.N
  N_pos := Nat.mul_pos hq σ.N_pos
  σ a := finProdFinEquiv.permCongr ((finRotate q).prodCongr (base σ a))

theorem layered_step (σ : FiniteAction g) (hq : 0 < q) (a : Fin (g + 1))
    (i : Fin q) (x : Fin σ.N) :
    (layered σ hq).σ a (finProdFinEquiv (i, x)) =
      finProdFinEquiv (finRotate q i, base σ a x) := by
  simp only [layered, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

theorem layered_lt (σ : FiniteAction g) (hq : 0 < q) (a : Fin (g + 1))
    (i : Fin q) (x : Fin σ.N) (hi : i.val + 1 < q) :
    finProdFinEquiv (i, x) < (layered σ hq).σ a (finProdFinEquiv (i, x)) := by
  have hrot : (finRotate q i).val = i.val + 1 := by
    cases q with
    | zero => omega
    | succ q =>
      apply coe_finRotate_of_ne_last
      rintro rfl
      simp at hi
  rw [layered_step]
  change x.val + σ.N * i.val < (base σ a x).val + σ.N * (finRotate q i).val
  rw [hrot, Nat.mul_succ]
  omega

theorem layered_wrap (σ : FiniteAction g) (q : ℕ) (a : Fin (g + 1)) (x : Fin σ.N) :
    (layered σ (Nat.succ_pos q)).σ a (finProdFinEquiv (Fin.last q, x)) =
      finProdFinEquiv ((0 : Fin (q + 1)), base σ a x) := by
  rw [layered_step, finRotate_last]

/-- Dropping the last layer of tails drops exactly the first layer of heads. -/
theorem layered_nonwrap_iff (σ : FiniteAction g) (hq : 0 < q) (a : Fin (g + 1))
    (t : Fin (q * σ.N)) :
    t.val < (q - 1) * σ.N ↔ σ.N ≤ ((layered σ hq).σ a t).val := by
  obtain ⟨⟨i, x⟩, rfl⟩ := (finProdFinEquiv (m := q) (n := σ.N)).surjective t
  rw [layered_step]
  cases q with
  | zero => omega
  | succ q =>
    change x.val + σ.N * i.val < q * σ.N ↔
      σ.N ≤ (base σ a x).val + σ.N * (finRotate (q + 1) i).val
    rw [Nat.mul_comm q]
    by_cases hi : i = Fin.last q
    · subst i
      rw [finRotate_last, Fin.val_last, Fin.val_zero, Nat.mul_zero]
      omega
    · have hm := Nat.mul_le_mul_left σ.N (show i.val + 1 ≤ q from Fin.val_lt_last hi)
      rw [Nat.mul_succ] at hm
      rw [coe_finRotate_of_ne_last hi, Nat.mul_succ]
      omega

/-- A time in the payload prefix has a strictly later head at every positive port. -/
theorem layered_forward (σ : FiniteAction g) (hq : 0 < q) (a : Fin (g + 1))
    (t : Fin (q * σ.N)) (ht : t.val < (q - 1) * σ.N) : t < (layered σ hq).σ a t := by
  obtain ⟨⟨i, x⟩, rfl⟩ := (finProdFinEquiv (m := q) (n := σ.N)).surjective t
  apply layered_lt
  change x.val + σ.N * i.val < (q - 1) * σ.N at ht
  by_contra h
  have hmul := Nat.mul_le_mul_right σ.N (show q - 1 ≤ i.val by omega)
  rw [Nat.mul_comm i.val] at hmul
  omega

/-- With at least two layers, the payload prefix is exactly the set of forward tails. -/
theorem layered_forward_iff (σ : FiniteAction g) (hq : 1 < q) (a : Fin (g + 1))
    (t : Fin (q * σ.N)) :
    t < (layered σ (Nat.lt_trans Nat.one_pos hq)).σ a t ↔ t.val < (q - 1) * σ.N := by
  have hq0 := Nat.lt_trans Nat.one_pos hq
  refine ⟨fun h => ?_, layered_forward σ hq0 a t⟩
  by_contra hlast
  have ht := (Nat.le_mul_of_pos_left σ.N (Nat.sub_pos_of_lt hq)).trans (not_lt.mp hlast)
  exact hlast ((layered_nonwrap_iff σ hq0 a t).mpr (ht.trans (Fin.lt_def.mp h).le))

/-- Count the strictly forward links of the copy-preserving YES routing. -/
theorem layered_forward_card (σ : FiniteAction g) (hq : 1 < q) (P : ℕ) :
    (Finset.univ.filter fun x : (Fin (q * σ.N) × Fin (g + 1)) × Fin P =>
      x.1.1 < (layered σ (Nat.lt_trans Nat.one_pos hq)).σ x.1.2 x.1.1).card =
        (q - 1) * σ.N * (g + 1) * P := by
  let cut : Fin (q * σ.N) := ⟨(q - 1) * σ.N,
    Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.lt_trans Nat.one_pos hq) Nat.one_pos) σ.N_pos⟩
  calc
    _ = ((Finset.Iio cut ×ˢ (Finset.univ : Finset (Fin (g + 1)))) ×ˢ
        (Finset.univ : Finset (Fin P))).card := by
      apply congrArg Finset.card
      ext x
      simpa only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, and_true,
        Finset.mem_Iio, Fin.lt_def, cut] using layered_forward_iff σ hq x.1.2 x.1.1
    _ = _ := by simp [cut]

/-- At any negative port after the first layer the inverse matching reads the past. -/
theorem layered_past (σ : FiniteAction g) (hq : 0 < q) (a : Fin (g + 1))
    (t : Fin (q * σ.N)) (ht : σ.N ≤ t.val) : ((layered σ hq).σ a).symm t < t := by
  obtain ⟨s, rfl⟩ := ((layered σ hq).σ a).surjective t
  rw [Equiv.symm_apply_apply]
  exact layered_forward σ hq a s ((layered_nonwrap_iff σ hq a s).mpr ht)

theorem collapse_layered_step (σ : FiniteAction g) (hq : 0 < q) (a : Fin g)
    (i : Fin q) (x : Fin σ.N) :
    (collapse (layered σ hq)).σ a (finProdFinEquiv (i, x)) =
      finProdFinEquiv (i, σ.σ a x) := by
  change (((layered σ hq).σ (Fin.last g))⁻¹ * (layered σ hq).σ a.castSucc) _ = _
  rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, layered_step, layered_step,
    base_castSucc, base_last, Equiv.Perm.one_apply]

private theorem collapse_layered_letter (σ : FiniteAction g) (hq : 0 < q) (l : Letter)
    (i : Fin q) (x : Fin σ.N) :
    (collapse (layered σ hq)).letterPerm l (finProdFinEquiv (i, x)) =
      finProdFinEquiv (i, σ.letterPerm l x) := by
  rcases l with ⟨k, b⟩
  by_cases h : k < g
  · cases b
    · simpa [FiniteAction.letterPerm, h] using collapse_layered_step σ hq ⟨k, h⟩ i x
    · simp only [FiniteAction.letterPerm, h, dite_true, ite_true, Equiv.Perm.inv_eq_iff_eq]
      rw [collapse_layered_step, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  · simp [FiniteAction.letterPerm, h]

theorem layered_word (σ : FiniteAction g) (hq : 0 < q) (w : Word) (i : Fin q) (x : Fin σ.N) :
    (layered σ hq).wordPerm (word g w) (finProdFinEquiv (i, x)) =
      finProdFinEquiv (i, σ.wordPerm w x) := by
  rw [word_eq]
  induction w with
  | nil => rfl
  | cons l w ih =>
    rw [wordPerm_cons, wordPerm_cons, Equiv.Perm.mul_apply, ih,
      collapse_layered_letter, Equiv.Perm.mul_apply]

theorem layered_passes (σ : FiniteAction g) (hq : 0 < q) (K : List Word) (C : List (List (ℕ × Bool)))
    (i : Fin q) (x : Fin σ.N) :
    (layered σ hq).Passes (K.map (word g)) C (finProdFinEquiv (i, x)) ↔ σ.Passes K C x := by
  apply passes_iff
  intro w
  unfold FiniteAction.InStab
  rw [layered_word σ hq w i x, Equiv.apply_eq_iff_eq, Prod.mk.injEq, and_iff_right rfl]

/-- The unweighted rejection count scales exactly, even if several supported
tests reject the same vertex. -/
theorem failingRoots_layered (σ : FiniteAction T.nGen) (hq : 0 < q) :
    (IC.Registry.failingRoots (test T) (layered σ hq)).card =
      q * (IC.Registry.failingRoots T σ).card := by
  have h : ((Finset.univ : Finset (Fin q)) ×ˢ IC.Registry.failingRoots T σ).card =
      (IC.Registry.failingRoots (test T) (layered σ hq)).card := by
    apply Finset.card_equiv finProdFinEquiv
    rintro ⟨i, x⟩
    simp only [IC.Registry.failingRoots, Finset.mem_product, Finset.mem_filter,
      Finset.mem_univ, true_and]
    apply not_iff_not.mp
    simp only [not_exists, not_and, List.forall_mem_map, layered_passes]
  simpa only [Finset.card_product, Finset.card_univ, Fintype.card_fin] using h.symm

theorem layered_passProb (σ : FiniteAction g) (hq : 0 < q) (K : List Word)
    (C : List (List (ℕ × Bool))) :
    (layered σ hq).passProb (K.map (word g)) C = σ.passProb K C := by
  have hc : (Finset.univ.filter ((layered σ hq).Passes (K.map (word g)) C)).card =
      ((Finset.univ : Finset (Fin q)) ×ˢ Finset.univ.filter (σ.Passes K C)).card := by
    symm
    apply Finset.card_equiv finProdFinEquiv
    rintro ⟨i, x⟩
    simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and, layered_passes]
  unfold FiniteAction.passProb
  rw [hc, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    show (layered σ hq).N = q * σ.N from rfl, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_left _ _ (Nat.cast_pos.mpr hq : (0 : ℝ) < q).ne']

/-- Even an imperfect witness keeps its exact weighted score for every layer count. -/
theorem layered_value (T : SubgroupTestData) (σ : FiniteAction T.nGen) (hq : 0 < q) :
    (test T).value (layered σ hq) = T.value σ := by
  unfold SubgroupTestData.value
  rw [totalWeight]
  simp only [test, List.map_map, Function.comp_def, layered_passProb]

/-- Collapse does not change the size. For the converse a single layer suffices
to preserve the score, without any claim of causal forwarding on that layer. -/
theorem no_at_size_iff {n : ℕ} {η : ℝ} :
    (∀ τ : FiniteAction (test T).nGen, τ.N = n → η ≤ 1 - (test T).value τ) ↔
    ∀ σ : FiniteAction T.nGen, σ.N = n → η ≤ 1 - T.value σ := by
  constructor
  · intro h σ hn
    rw [← layered_value T σ (by decide : 0 < 1)]
    exact h _ (show 1 * σ.N = n by rwa [one_mul])
  · intro h τ hn
    rw [value_eq]
    exact h _ hn

theorem no_iff {η : ℝ} :
    (∀ τ, η ≤ 1 - (test T).value τ) ↔ ∀ σ, η ≤ 1 - T.value σ :=
  ⟨fun h σ => (no_at_size_iff (T := T) (n := σ.N)).mp (fun τ _ => h τ) σ rfl, no⟩

theorem yes {σ : FiniteAction T.nGen} (hy : K2.FA.Perfect T σ) (hq : 0 < q) :
    K2.FA.Perfect (test T) (layered σ hq) := by
  rw [← IC.Registry.failingRoots_eq_empty_iff, ← Finset.card_eq_zero, failingRoots_layered,
    (IC.Registry.failingRoots_eq_empty_iff T σ).mpr hy, Finset.card_empty, mul_zero]

open IC.Registry (Challenge Port R labels modelMatching yes_model) in
/-- Fix the whole routing before choosing the challenges. Only the payload
prefix is forwarded, but registry labels agree even on the cyclic wrap. -/
theorem yes_ports {σ : FiniteAction T.nGen} (hy : K2.FA.Perfect T σ) (hq : 0 < q) (P : ℕ) :
    ∃ M : Equiv.Perm (Port (test T) (q * σ.N) × Fin P),
      (∀ x, M x = (((layered σ hq).σ x.1.2 x.1.1, x.1.2), x.2)) ∧
      (∀ x, x.1.1.val < (q - 1) * σ.N → x.1.1 < (M x).1.1) ∧
      (∀ y, σ.N ≤ y.1.1.val → (M.symm y).1.1 < y.1.1) ∧
      ∀ b, ∀ z : Fin (q * σ.N) → Challenge b, ∃ r : Fin (q * σ.N) → R (test T) b,
        ∀ x, labels z r false x.1 = labels z r true (M x).1 := by
  refine ⟨(modelMatching (layered σ hq)).prodCongr (Equiv.refl _), fun _ => rfl,
    fun x => layered_forward σ hq x.1.2 x.1.1, fun y => layered_past σ hq y.1.2 y.1.1, ?_⟩
  intro b z
  obtain ⟨r, hr⟩ := yes_model (T := test T) (layered σ hq) (yes hy hq) b z
  exact ⟨r, fun x => hr x.1⟩

/-- A single computable test per machine, with all cyclic block lengths in YES. -/
theorem halting_reduction :
    ∃ f : Nat.Partrec.Code → SubgroupTestData, Computable f ∧ Computable (test ∘ f) ∧
      ∀ c, K2.FA.WellFormed (test (f c)) ∧
        ((c.eval 0).Dom → ∃ σ : FiniteAction (f c).nGen,
          ∀ {q : ℕ} (hq : 0 < q), K2.FA.Perfect (test (f c)) (layered σ hq)) ∧
        (¬(c.eval 0).Dom → ∀ τ, 1 / 2 ≤ 1 - (test (f c)).value τ) := by
  obtain ⟨f, hf, hr⟩ := K2.FA.of_tailored_wellFormed TailoredGameValue.tailored_halting_reduction
  refine ⟨f, hf, primrec_test.to_comp.comp hf, fun c => ?_⟩
  obtain ⟨hw, hy, hn⟩ := hr c
  refine ⟨wellFormed hw, ?_, fun h => no (hn h)⟩
  intro h
  obtain ⟨σ, hσ⟩ := hy h
  exact ⟨σ, fun {_} hq => yes hσ hq⟩

end Relay.Clock

namespace Relay.Replication

open Finset

variable {V W : Type*} [Fintype V] [Fintype W] {P : ℕ}

/-- Counting all edges leaving `S` verifies Hall on the positive support of `m`. -/
theorem hall (m : V → W → ℕ) (hP : 0 < P)
    (row : ∀ i, ∑ j, m i j = P) (col : ∀ j, ∑ i, m i j = P) :
    ∃ e : V ≃ W, ∀ i, 0 < m i (e i) := by
  classical
  let adj (i : V) := univ.filter fun j => 0 < m i j
  have h (S : Finset V) : S.card ≤ (S.biUnion adj).card := by
    refine Nat.le_of_mul_le_mul_right ?_ hP
    calc
      S.card * P = ∑ i ∈ S, ∑ j ∈ S.biUnion adj, m i j := by
        symm
        apply sum_const_nat
        intro i hi
        refine (sum_subset (subset_univ _) ?_).trans (row i)
        intro j _ hj
        by_contra hne
        exact hj (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero hne⟩⟩)
      _ ≤ ∑ i, ∑ j ∈ S.biUnion adj, m i j := sum_le_sum_of_subset (subset_univ _)
      _ = (S.biUnion adj).card * P := by rw [sum_comm]; exact sum_const_nat fun j _ => col j
  obtain ⟨f, hf, hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' adj).mp h
  have hcard : Fintype.card V = Fintype.card W := by
    apply Nat.eq_of_mul_eq_mul_right hP
    calc
      _ = ∑ i, ∑ j, m i j := by simp [row]
      _ = _ := by rw [sum_comm]; simp [col]
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hcard⟩),
    fun i => (mem_filter.mp (hmem i)).2⟩

/-- Integer edge multiplicities of a regular bipartite multigraph are the sum
of exactly `P` perfect matchings, including repeated matchings when necessary. -/
theorem konig [DecidableEq W] (m : V → W → ℕ)
    (row : ∀ i, ∑ j, m i j = P) (col : ∀ j, ∑ i, m i j = P) :
    ∃ e : Fin P → (V ≃ W), ∀ i j, m i j = ∑ k, if e k i = j then 1 else 0 := by
  classical
  induction P generalizing m with
  | zero =>
    refine ⟨Fin.elim0, fun i j => ?_⟩
    simpa using (sum_eq_zero_iff.mp (row i) j (mem_univ _))
  | succ P ih =>
    obtain ⟨e, he⟩ := hall m (Nat.succ_pos P) row col
    let rest (i : V) (j : W) := m i j - if e i = j then 1 else 0
    have split (i : V) (j : W) : (if e i = j then 1 else 0) + rest i j = m i j := by
      apply Nat.add_sub_of_le
      split
      · next h => subst j; exact he i
      · exact Nat.zero_le _
    have hr (i : V) : ∑ j, rest i j = P := by
      have h := sum_congr (s₁ := univ) rfl fun j _ => split i j
      simp [sum_add_distrib, row] at h
      omega
    have hc (j : W) : ∑ i, rest i j = P := by
      have h := sum_congr (s₁ := univ) rfl fun i _ => split i j
      simp [sum_add_distrib, ← e.eq_symm_apply, col] at h
      omega
    obtain ⟨es, hes⟩ := ih rest hr hc
    refine ⟨Fin.cons e es, fun i j => ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ← hes, split]

/-- Forget copy numbers on both ends, not just on the positive side. -/
def multiplicity [DecidableEq W] (M : V × Fin P ≃ W × Fin P) (i : V) (j : W) : ℕ :=
  ∑ k : Fin P, if (M (i, k)).1 = j then 1 else 0

omit [Fintype V] in
theorem row_sum [DecidableEq W] (M : V × Fin P ≃ W × Fin P) (i : V) :
    ∑ j, multiplicity M i j = P := by
  unfold multiplicity
  rw [sum_comm]
  simp

theorem col_sum [DecidableEq W] (M : V × Fin P ≃ W × Fin P) (j : W) :
    ∑ i, multiplicity M i j = P := by
  let f (y : W × Fin P) : ℕ := if y.1 = j then 1 else 0
  calc
    _ = ∑ x, f (M x) := (Fintype.sum_prod_type _).symm
    _ = ∑ y, f y := M.sum_comp f
    _ = P := by rw [Fintype.sum_prod_type, sum_comm]; simp [f]

/-- Partition the actual edges, including parallel ones. At each tail `i`,
`copy i` bijects matching indices with its outgoing copy numbers. -/
theorem decompose_copies (M : V × Fin P ≃ W × Fin P) :
    ∃ (e : Fin P → (V ≃ W)) (copy : V → Equiv.Perm (Fin P)),
      ∀ i k, (M (i, copy i k)).1 = e k i := by
  classical
  obtain ⟨e, he⟩ := konig (multiplicity M) (row_sum M) (col_sum M)
  have hc (i : V) (j : W) :
      Fintype.card {k : Fin P // e k i = j} =
        Fintype.card {k : Fin P // (M (i, k)).1 = j} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, card_filter, card_filter]
    exact (he i j).symm
  let f i j := Fintype.equivOfCardEq (hc i j)
  exact ⟨e, fun i => Equiv.ofFiberEquiv (f i), fun i => Equiv.ofFiberEquiv_map (f i)⟩

/-- Local renumberings on both shores turn the original wiring into `P`
disjoint perfect matchings, without losing the identity of any parallel edge. -/
theorem decompose_wiring (M : V × Fin P ≃ W × Fin P) :
    ∃ (e : Fin P → (V ≃ W)) (tail : V → Equiv.Perm (Fin P)) (head : W → Equiv.Perm (Fin P)),
      ∀ i k, M (i, tail i k) = (e k i, head (e k i) k) := by
  obtain ⟨e, tail, he⟩ := decompose_copies M
  let f (j : W) (k : Fin P) := (M ((e k).symm j, tail ((e k).symm j) k)).2
  have hf (j : W) : Function.Injective (f j) := by
    intro k l h
    have hM : M ((e k).symm j, tail ((e k).symm j) k) =
        M ((e l).symm j, tail ((e l).symm j) l) :=
      Prod.ext (by simp only [he, Equiv.apply_symm_apply]) h
    obtain ⟨hi, hc⟩ := Prod.mk.inj (M.injective hM)
    rw [hi] at hc
    exact (tail _).injective hc
  refine ⟨e, tail, fun j => Equiv.ofBijective (f j) (Finite.injective_iff_bijective.mp (hf j)), ?_⟩
  intro i k
  refine Prod.ext (he i k) ?_
  change (M (i, tail i k)).2 = f (e k i) k
  simp only [f, Equiv.symm_apply_apply]

/-- One decomposition works for every edge cost, hence for every message at once. -/
theorem decompose (M : V × Fin P ≃ W × Fin P) :
    ∃ e : Fin P → (V ≃ W), ∀ (A : Type*) [AddCommMonoid A] (cost : V → W → A),
      ∑ x, cost x.1 (M x).1 = ∑ k, ∑ i, cost i (e k i) := by
  obtain ⟨e, copy, he⟩ := decompose_copies M
  refine ⟨e, fun A _ cost => ?_⟩
  rw [sum_comm, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  symm
  exact Fintype.sum_equiv (copy i) _ _ fun k => congrArg (cost i) (he i k).symm

open scoped Classical

variable {Ω L : Type*} [Fintype Ω]

noncomputable def mismatch (e : V ≃ W) (pos : V → L) (neg : W → L) : ℝ :=
  ∑ i, if pos i = neg (e i) then 0 else 1

omit [Fintype W] in
theorem mismatch_eq_card [DecidableEq L] (e : V ≃ W) (pos : V → L) (neg : W → L) :
    mismatch e pos neg = ((univ.filter fun i => pos i ≠ neg (e i)).card : ℝ) := by
  rw [mismatch, card_filter]
  push_cast
  exact sum_congr rfl fun i _ => by by_cases h : pos i = neg (e i) <;> simp [h]

/-- Section 8 indexes by negative copies `j`, with positive partner `i j`.
The registry instead indexes by positive ports. Label numbering is injective. -/
theorem mismatch_indexed {N : ℕ} {J : Type*} [DecidableEq J] (port : Fin N ≃ V × Fin P)
    (num : L ↪ J) (i : Equiv.Perm (Fin N)) (pos neg : V → L) :
    mismatch (port.permCongr i.symm) (pos ∘ Prod.fst) (neg ∘ Prod.fst) =
      ∑ j, if num (pos (port (i j)).1) = num (neg (port j).1) then (0 : ℝ) else 1 := by
  symm
  unfold mismatch
  refine Fintype.sum_equiv (i.trans port) _ _ fun j => ?_
  by_cases hj : pos (port (i j)).1 = neg (port j).1 <;> simp [Equiv.permCongr_apply, hj]

/-- The same `P` factors split the expected loss for every law and label alphabet. -/
theorem decompose_mismatch (M : V × Fin P ≃ W × Fin P) :
    ∃ e : Fin P → (V ≃ W), ∀ {Ω L : Type*} [Fintype Ω]
      (p : Ω → ℝ) (pos : Ω → V → L) (neg : Ω → W → L),
      (∑ ω, p ω * mismatch M (pos ω ∘ Prod.fst) (neg ω ∘ Prod.fst)) =
        ∑ k, ∑ ω, p ω * mismatch (e k) (pos ω) (neg ω) := by
  obtain ⟨e, he⟩ := decompose M
  refine ⟨e, ?_⟩
  intro Ω L _ p pos neg
  have hω (ω : Ω) : mismatch M (pos ω ∘ Prod.fst) (neg ω ∘ Prod.fst) =
      ∑ k, mismatch (e k) (pos ω) (neg ω) :=
    he ℝ fun i j => if pos ω i = neg ω j then 0 else 1
  simp_rw [hω, mul_sum]
  exact sum_comm

/-- The lower bound is for each fixed matching, not pointwise in the message.
No restriction on dependence between the two label lists is required. -/
theorem replicated_lower_bound {d : ℝ} (p : Ω → ℝ) (pos : Ω → V → L) (neg : Ω → W → L)
    (h : ∀ e : V ≃ W, d ≤ ∑ ω, p ω * mismatch e (pos ω) (neg ω))
    (M : V × Fin P ≃ W × Fin P) :
    d * P ≤ ∑ ω, p ω * mismatch M (pos ω ∘ Prod.fst) (neg ω ∘ Prod.fst) := by
  obtain ⟨e, he⟩ := decompose_mismatch M
  rw [he p pos neg]
  calc
    _ = ∑ _ : Fin P, d := by simp [mul_comm]
    _ ≤ _ := sum_le_sum fun k _ => h (e k)

omit [Fintype W] in
theorem mismatch_copies (P : ℕ) (e : V ≃ W) (pos : V → L) (neg : W → L) :
    mismatch (e.prodCongr (Equiv.refl (Fin P))) (pos ∘ Prod.fst) (neg ∘ Prod.fst) =
      mismatch e pos neg * P := by
  rw [mismatch, Fintype.sum_prod_type, mismatch, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  change (∑ _ : Fin P, if pos i = neg (e i) then (0 : ℝ) else 1) = _
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- Mixing copies cannot improve the best loss per copy. Conversely, lifting
any one matching without mixing realizes its exact loss on each copy. -/
theorem replicated_lower_bound_iff {d : ℝ} (hP : 0 < P) (p : Ω → ℝ)
    (pos : Ω → V → L) (neg : Ω → W → L) :
    (∀ M : V × Fin P ≃ W × Fin P,
      d * P ≤ ∑ ω, p ω * mismatch M (pos ω ∘ Prod.fst) (neg ω ∘ Prod.fst)) ↔
    ∀ e : V ≃ W, d ≤ ∑ ω, p ω * mismatch e (pos ω) (neg ω) := by
  refine ⟨fun h e => ?_, replicated_lower_bound p pos neg⟩
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hP : (0 : ℝ) < P)
  simpa only [mismatch_copies, ← mul_assoc, ← sum_mul] using h (e.prodCongr (Equiv.refl _))

theorem replicated_no (α : ℝ) (p : Ω → ℝ) (pos : Ω → V → L) (neg : Ω → W → L)
    (h : ∀ e : V ≃ W, 16 * α * Fintype.card V ≤ ∑ ω, p ω * mismatch e (pos ω) (neg ω))
    (M : V × Fin P ≃ W × Fin P) :
    16 * α * (Fintype.card V * P : ℕ) ≤
      ∑ ω, p ω * mismatch M (pos ω ∘ Prod.fst) (neg ω ∘ Prod.fst) := by
  rw [Nat.cast_mul, ← mul_assoc]
  exact replicated_lower_bound p pos neg h M

open IC.Registry (Challenge Port R alpha entropy labels law s)
open SubgroupTestValue (SubgroupTestData FiniteAction)

variable {T : SubgroupTestData} {n b : ℕ} {η ε : ℝ} {U : Type} [Fintype U]

section CollisionCode

open IC.Registry (challengeWidth challengeWidth_pos collision law_expect law_nonneg law_sum
  movedCount Query route)

private theorem entropy_le_encoding {A B : Type} [Fintype A] [Fintype B]
    {p : A → ℝ} (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (q : B → ℝ) (hq : ∀ y, 0 < q y) (hq1 : ∑ y, q y = 1)
    (f : A → B) (hf : Function.Injective f) :
    entropy p ≤ ∑ x, p x * -Real.logb 2 (q (f x)) := by
  have hs : ∑ x, q (f x) ≤ 1 := by
    rw [← hq1, ← sum_image hf.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => (hq y).le
  have h (x : A) : Real.negMulLog (p x) ≤ p x * -Real.log (q (f x)) + (q (f x) - p x) := by
    have hy := hq (f x)
    have he := Real.negMulLog_mul (p x / q (f x)) (q (f x))
    have hlog : Real.negMulLog (q (f x)) = q (f x) * -Real.log (q (f x)) := by
      rw [Real.negMulLog, neg_mul, mul_neg]
    rw [div_mul_cancel₀ _ hy.ne', hlog, ← mul_assoc, div_mul_cancel₀ _ hy.ne'] at he
    rw [he, add_comm]
    refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left
      (Real.negMulLog_le_one_sub_self (div_nonneg (hp x) hy.le)) hy.le).trans_eq ?_)
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hy.ne']
  have ht := sum_le_sum (s := univ) fun x _ => h x
  rw [sum_add_distrib, sum_sub_distrib, hp1] at ht
  simp only [entropy, Real.logb, ← neg_div, ← mul_div_assoc, ← sum_div]
  exact div_le_div_of_nonneg_right (by linarith only [ht, hs]) (Real.log_nonneg (by norm_num))

/-- A flag without a literal copies the already decoded symbol at `π i`. -/
private def mark (π : Equiv.Perm (Fin n)) (z : Fin n → Challenge b) (i : Fin n) :
    Option (Challenge b) :=
  if π i < i ∧ z (π i) = z i then none else some (z i)

private theorem mark_injective (π : Equiv.Perm (Fin n)) : Function.Injective (mark (b := b) π) := by
  intro x y h
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have he := congrFun h i
    unfold mark at he
    split_ifs at he with hx hy
    · exact hx.2.symm.trans ((ih _ hx.1).trans hy.2)
    all_goals first | contradiction | exact Option.some.inj he

/-- Encode once with `π` and once with `π⁻¹`. Each moved collision saves `b`
bits in exactly one encoding, and both encodings spend one flag per vertex. -/
theorem movedCount_bits (π : Equiv.Perm (Fin n)) (p : (Fin n → Challenge b) → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1) :
    b * (∑ z, p z * movedCount π z) ≤ 2 * (n * ((b : ℝ) + 1) - entropy p) := by
  let w : Option (Challenge b) → ℝ
    | none => 2⁻¹
    | some _ => (2 ^ (b + 1))⁻¹
  have hw (a) : 0 < w a := by cases a <;> simp only [w] <;> positivity
  have hw1 : ∑ a, w a = 1 := by
    simp only [Fintype.sum_option, w, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat, pow_succ]
    field_simp
    ring
  let score (e : Equiv.Perm (Fin n)) z i := -Real.logb 2 (w (mark e z i))
  have bound (e : Equiv.Perm (Fin n)) : entropy p ≤ ∑ z, p z * ∑ i, score e z i := by
    refine (entropy_le_encoding hp hp1 (fun y : Fin n → Option (Challenge b) => ∏ i, w (y i))
      (fun _ => prod_pos fun _ _ => hw _) ?_ _ (mark_injective e)).trans_eq ?_
    · rw [← Fintype.prod_sum (fun _ : Fin n => w)]
      simp [hw1]
    · refine sum_congr rfl fun z _ => ?_
      rw [Real.logb_prod _ _ (fun _ _ => (hw _).ne'), ← sum_neg_distrib]
  have cost (z : Fin n → Challenge b) (i : Fin n) :
      score π z i + score π.symm z (π i) = 2 * ((b : ℝ) + 1) - b * collision π z i := by
    simp only [score, mark, π.symm_apply_apply, collision, eq_comm (a := z i) (b := z (π i))]
    by_cases h : π i = i
    · simp [w, h, Real.logb_inv, Real.logb_pow]
      ring
    rcases lt_or_gt_of_ne h with hi | hi <;> by_cases hz : z (π i) = z i <;>
      simp [w, h, hi, hi.not_gt, hz, Real.logb_inv, Real.logb_pow] <;> ring
  have both (z : Fin n → Challenge b) :
      (∑ i, score π z i) + (∑ i, score π.symm z i) =
        2 * (n * ((b : ℝ) + 1)) - b * movedCount π z := by
    rw [← Equiv.sum_comp π (score π.symm z), ← sum_add_distrib]
    simp only [cost, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_sum, movedCount]
    ring
  have h := add_le_add (bound π) (bound π.symm)
  rw [← sum_add_distrib] at h
  simp_rw [← mul_add, both, mul_sub, mul_left_comm (p _) (b : ℝ)] at h
  rw [sum_sub_distrib, ← sum_mul, hp1, one_mul, ← mul_sum] at h
  linarith only [h]

/-- Empty queries never collide. Every other query pays for both encodings
from its one list entry and at least one letter in the size parameter. -/
private theorem collision_budget (hb : challengeWidth T ≤ b)
    (a : Fin T.nGen → Equiv.Perm (Fin n)) (p : U → ℝ) (hp : ∀ u, 0 ≤ p u)
    (hp1 : ∑ u, p u = 1) (Z : U → Fin n → Challenge b) :
    ∑ k, ∑ u, p u * movedCount (K2.Catalogue.path a (route T k)) (Z u) ≤
      (n * ((b : ℝ) + 1) - entropy (law p Z)) / 16 := by
  let D := n * ((b : ℝ) + 1) - entropy (law p Z)
  have cost (π : Equiv.Perm (Fin n)) : b * (∑ u, p u * movedCount π (Z u)) ≤ 2 * D := by
    rw [← law_expect p Z (movedCount π)]
    exact movedCount_bits π _ (law_nonneg hp Z) (law_sum hp1 Z)
  have hd : 0 ≤ D := by
    have h := cost (Equiv.refl _)
    simp [movedCount, collision] at h
    linarith only [h]
  have hlen : ∑ k : Query T, (1 + ((IC.Registry.W T).get k).length) ≤ s T := by
    have h := congrArg (fun ws : List SubgroupTestValue.Word => (ws.map List.length).sum)
      (List.ofFn_get (IC.Registry.W T))
    simp only [List.map_ofFn, List.sum_ofFn, Function.comp_def] at h
    rw [sum_add_distrib, h, IC.Registry.s_eq]
    simp [Query]
  have hk (k : Query T) :
      b * (∑ u, p u * movedCount (K2.Catalogue.path a (route T k)) (Z u)) ≤
        ((1 + ((IC.Registry.W T).get k).length : ℕ) : ℝ) * D := by
    by_cases h : ((IC.Registry.W T).get k).length = 0
    · unfold route
      rw [List.length_eq_zero_iff.mp h]
      simpa [K2.Catalogue.traversal, K2.Catalogue.path, movedCount, collision] using hd
    · refine (cost _).trans (mul_le_mul_of_nonneg_right ?_ hd)
      exact_mod_cast (show 2 ≤ 1 + ((IC.Registry.W T).get k).length by omega)
  have ht := sum_le_sum (s := univ) fun k _ => hk k
  rw [← mul_sum, ← sum_mul, ← Nat.cast_sum] at ht
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr ((challengeWidth_pos T).trans_le hb) : (0 : ℝ) < b)
  refine ht.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlen) hd).trans ?_)
  calc
    _ = (challengeWidth T : ℝ) * (D / 16) := by unfold challengeWidth; push_cast; ring
    _ ≤ (b : ℝ) * (D / 16) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) (by positivity)

/-- A linear entropy charge, valid even on a low-entropy conditional law.
The Hall factors and each repaired action are fixed before sampling `u`. -/
theorem registry_linear (hg : 0 < T.nGen) (hw : 0 < T.totalWeight) (hn : 0 < n)
    (hgap : ∀ σ : FiniteAction T.nGen, σ.N = n → η ≤ 1 - T.value σ)
    (hb : challengeWidth T ≤ b) (p : U → ℝ) (hp : ∀ u, 0 ≤ p u) (hp1 : ∑ u, p u = 1)
    (Z : U → Fin n → Challenge b) (r : U → Fin n → R T b) (M : Equiv.Perm (Port T n × Fin P)) :
    (η * n - (n * ((b : ℝ) + 1) - entropy (law p Z)) / 16) / s T * P ≤
      ∑ u, p u * mismatch M (labels (Z u) (r u) false ∘ Prod.fst)
        (labels (Z u) (r u) true ∘ Prod.fst) := by
  refine replicated_lower_bound p (fun u => labels (Z u) (r u) false)
    (fun u => labels (Z u) (r u) true) ?_ M
  intro e
  obtain ⟨a, ha⟩ := IC.Registry.pointwise_gap_at_size hg hw hn hgap e
  rw [div_le_iff₀ (Nat.cast_pos.mpr (IC.Registry.s_pos T)), mul_comm _ (s T : ℝ),
    sub_le_iff_le_add]
  refine le_trans ?_ (add_le_add le_rfl (collision_budget hb a p hp hp1 Z))
  calc
    _ = ∑ u, p u * (η * n) := by rw [← sum_mul, hp1, one_mul]
    _ ≤ ∑ u, p u * ((s T : ℝ) * IC.Registry.mismatch e (Z u) (r u) +
        ∑ k, movedCount (K2.Catalogue.path a (route T k)) (Z u)) :=
      sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (ha b (Z u) (r u)) (hp u)
    _ = _ := by
      simp only [mul_add, mul_sum, sum_add_distrib]
      rw [sum_comm (f := fun u k => p u * movedCount (K2.Catalogue.path a (route T k)) (Z u))]
      exact congrArg (· + _) (sum_congr rfl fun u _ => mul_left_comm _ _ _)

/-- A tape `x` may select the wiring, but the matching must then be fixed
over `u`. At the K2 half-gap only `H(Z | X) ≥ nb - n` is required, not a
high-entropy hypothesis on every individual tape. -/
theorem registry_no_conditional {X : Type} [Fintype X]
    (hg : 0 < T.nGen) (hw : 0 < T.totalWeight) (hn : 0 < n)
    (hgap : ∀ σ : FiniteAction T.nGen, σ.N = n → η ≤ 1 - T.value σ)
    (hb : challengeWidth T ≤ b) (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (q : X → U → ℝ) (hq : ∀ x u, 0 ≤ q x u) (hq1 : ∀ x, ∑ u, q x u = 1)
    (Z : X → U → Fin n → Challenge b) (r : X → U → Fin n → R T b)
    (hZ : n * ((b : ℝ) + 1) - 4 * η * n ≤ ∑ x, p x * entropy (law (q x) (Z x)))
    (M : X → Equiv.Perm (Port T n × Fin P)) :
    24 * alpha T η * (T.nGen * n * P : ℕ) ≤
      ∑ x, p x * ∑ u, q x u * mismatch (M x) (labels (Z x u) (r x u) false ∘ Prod.fst)
        (labels (Z x u) (r x u) true ∘ Prod.fst) := by
  refine le_trans ?_ (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (registry_linear hg hw hn hgap hb (q x) (hq x) (hq1 x) (Z x) (r x) (M x)) (hp x))
  simp only [← mul_assoc, ← mul_div_assoc, mul_sub, sum_sub_distrib, ← sum_mul, ← sum_div,
    hp1, one_mul]
  have hs : 0 < (s T : ℝ) := Nat.cast_pos.mpr (IC.Registry.s_pos T)
  calc
    _ = 3 * η * n / 4 / s T * P := by
      have hg' : 0 < (T.nGen : ℝ) := Nat.cast_pos.mpr hg
      unfold alpha
      push_cast
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith only [hZ]) hs.le) (Nat.cast_nonneg P)

end CollisionCode

/-- The manuscript counts a root once if any supported test fails. Each Hall
factor still acts on exactly `n` vertices, not `n * P` vertices. -/
theorem registry_no_of_failingRoots (hg : 0 < T.nGen) (hn : 0 < n)
    (hgap : ∀ σ : FiniteAction T.nGen, σ.N = n → η * σ.N ≤ ((IC.Registry.failingRoots T σ).card : ℝ))
    (hb : (s T : ℝ) / 2^b ≤ η / 8) (he : 2 * (s T : ℝ) * Real.sqrt ε ≤ η / 8)
    (p : U → ℝ) (hp : ∀ u, 0 ≤ p u) (hp1 : ∑ u, p u = 1)
    (Z : U → Fin n → Challenge b) (r : U → Fin n → R T b)
    (hZ : n * (b : ℝ) - n * ε ≤ entropy (law p Z)) (M : Equiv.Perm (Port T n × Fin P)) :
    24 * alpha T η * (T.nGen * n * P : ℕ) ≤
      ∑ u, p u * mismatch M (labels (Z u) (r u) false ∘ Prod.fst)
        (labels (Z u) (r u) true ∘ Prod.fst) := by
  rw [Nat.cast_mul, Nat.cast_mul, ← mul_assoc]
  refine replicated_lower_bound p (fun u => labels (Z u) (r u) false)
    (fun u => labels (Z u) (r u) true) ?_ M
  exact IC.Registry.no_mismatch_of_failingRoots hg hn hgap hb he p hp hp1 Z r hZ

theorem registry_no_at_size (hg : 0 < T.nGen) (hw : 0 < T.totalWeight) (hn : 0 < n)
    (hgap : ∀ σ : FiniteAction T.nGen, σ.N = n → η ≤ 1 - T.value σ)
    (hb : (s T : ℝ) / 2^b ≤ η / 8) (he : 2 * (s T : ℝ) * Real.sqrt ε ≤ η / 8)
    (p : U → ℝ) (hp : ∀ u, 0 ≤ p u) (hp1 : ∑ u, p u = 1)
    (Z : U → Fin n → Challenge b) (r : U → Fin n → R T b)
    (hZ : n * (b : ℝ) - n * ε ≤ entropy (law p Z)) (M : Equiv.Perm (Port T n × Fin P)) :
    24 * alpha T η * (T.nGen * n * P : ℕ) ≤
      ∑ u, p u * mismatch M (labels (Z u) (r u) false ∘ Prod.fst)
        (labels (Z u) (r u) true ∘ Prod.fst) :=
  registry_no_of_failingRoots hg hn (fun σ hσ => IC.Registry.failingRoots_gap hw (hgap σ hσ))
    hb he p hp hp1 Z r hZ M

/-- Replicated inequality (2) from the finite-action gap and challenge entropy,
for a fixed bijection that need not preserve copy numbers or generators. -/
theorem registry_no (hg : 0 < T.nGen) (hw : 0 < T.totalWeight) (hn : 0 < n)
    (hgap : ∀ σ, η ≤ 1 - T.value σ)
    (hb : (s T : ℝ) / 2^b ≤ η / 8) (he : 2 * (s T : ℝ) * Real.sqrt ε ≤ η / 8)
    (p : U → ℝ) (hp : ∀ u, 0 ≤ p u) (hp1 : ∑ u, p u = 1)
    (Z : U → Fin n → Challenge b) (r : U → Fin n → R T b)
    (hZ : n * (b : ℝ) - n * ε ≤ entropy (law p Z)) (M : Equiv.Perm (Port T n × Fin P)) :
    16 * alpha T η * (T.nGen * n * P : ℕ) ≤
      ∑ u, p u * mismatch M (labels (Z u) (r u) false ∘ Prod.fst)
        (labels (Z u) (r u) true ∘ Prod.fst) := by
  refine le_trans ?_ (registry_no_at_size hg hw hn (fun σ _ => hgap σ) hb he p hp hp1 Z r hZ M)
  have hη : 0 ≤ η := by linarith only [hb, show 0 ≤ (s T : ℝ) / 2^b by positivity]
  unfold alpha
  gcongr
  norm_num

end Relay.Replication

namespace Relay.Clock

open IC.Registry SubgroupTestValue
open scoped BigOperators

theorem epsilon_bound (T : SubgroupTestData) :
    2 * (s T : ℝ) * Real.sqrt (1 / (32 * (s T : ℝ))^2) ≤ (1 / 2 : ℝ) / 8 := by
  have hs : 0 < (s T : ℝ) := Nat.cast_pos.mpr (s_pos _)
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one, Real.sqrt_sq (by positivity)]
  field_simp
  norm_num

private theorem half_gap_epsilon (T : SubgroupTestData) :
    ((1 : ℝ) / 2 / (16 * (s T : ℝ)))^2 = 1 / (32 * (s T : ℝ))^2 := by
  rw [div_div, ← mul_assoc, div_pow, one_pow]
  norm_num

variable {T : SubgroupTestData} {n P N : ℕ} {Ω : Type} [Fintype Ω]

/-- Inequality (2) directly from the original unweighted promise. Only the
size `n` matters; all channel parameters use the substituted test. -/
theorem no_ports_of_failingRoots {η : ℝ} {b : ℕ} (hn : 0 < n)
    (hgap : ∀ σ : FiniteAction T.nGen, σ.N = n → η * σ.N ≤ ((failingRoots T σ).card : ℝ))
    (hb : (s (test T) : ℝ) / 2^b ≤ η / 8)
    (p : Ω → ℝ) (hp : ∀ u, 0 ≤ p u) (hp1 : ∑ u, p u = 1)
    (Z : Ω → Fin n → Challenge b) (r : Ω → Fin n → R (test T) b)
    (hZ : n * (b : ℝ) - n * (η / (16 * (s (test T) : ℝ)))^2 ≤ entropy (law p Z))
    (M : Equiv.Perm (Port (test T) n × Fin P)) :
    16 * alpha (test T) η * ((test T).nGen * n * P : ℕ) ≤
      ∑ u, p u * Replication.mismatch M (labels (Z u) (r u) false ∘ Prod.fst)
        (labels (Z u) (r u) true ∘ Prod.fst) := by
  have hη : 0 ≤ η := by linarith only [hb, show 0 ≤ (s (test T) : ℝ) / 2^b by positivity]
  have he : 2 * (s (test T) : ℝ) * Real.sqrt ((η / (16 * (s (test T) : ℝ)))^2) ≤ η / 8 := by
    have hs : 0 < (s (test T) : ℝ) := Nat.cast_pos.mpr (s_pos _)
    rw [Real.sqrt_sq (by positivity)]
    field_simp
    linarith only
  refine le_trans ?_ (Replication.registry_no_of_failingRoots (Nat.succ_pos _) hn ?_
    hb he p hp hp1 Z r hZ M)
  · unfold alpha
    gcongr
    norm_num
  · intro τ hτ
    rw [failingRoots_collapse]
    exact hgap (collapse τ) hτ

/-- Decode the Hall factor with the fewest failing roots, not the factor
cheapest on a sampled message. The resulting original action works for every
width and law, with no gap assumption and no increase in the number of sites. -/
theorem decode_replicated_matching (hn : 0 < n) (hP : 0 < P)
    (M : Equiv.Perm (Port (test T) n × Fin P)) :
    ∃ σ : FiniteAction T.nGen, σ.N = n ∧
      ∀ {b : ℕ} {ε : ℝ} {U : Type} [Fintype U] (p : U → ℝ),
        (∀ u, 0 ≤ p u) → ∑ u, p u = 1 →
        ∀ (Z : U → Fin n → Challenge b) (r : U → Fin n → R (test T) b),
          n * (b : ℝ) - n * ε ≤ entropy (law p Z) →
          ((failingRoots T σ).card : ℝ) ≤
            s (test T) * (∑ u, p u * Replication.mismatch M
              (labels (Z u) (r u) false ∘ Prod.fst) (labels (Z u) (r u) true ∘ Prod.fst)) / P +
            (W (test T)).length * (n * (((2 : ℝ)^b)⁻¹ + 2 * Real.sqrt ε)) := by
  obtain ⟨e, he⟩ := Replication.decompose_mismatch M
  choose τ hsize hbound using fun k =>
    IC.Registry.matching_decodes_action (T := test T) (Nat.succ_pos _) hn (e k)
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ
    (fun j => (failingRoots (test T) (τ j)).card) ⟨⟨0, hP⟩, Finset.mem_univ _⟩
  refine ⟨collapse (τ k), hsize k, ?_⟩
  intro b ε U _ p hp hp1 Z r hZ
  have h := Finset.sum_le_sum (s := Finset.univ) fun j hj =>
    (Nat.cast_le.mpr (hk j hj)).trans (hbound j p hp hp1 Z r hZ)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at h
  rw [← failingRoots_collapse, he p (fun u => labels (Z u) (r u) false)
    (fun u => labels (Z u) (r u) true), ← sub_le_iff_le_add, le_div_iff₀ (Nat.cast_pos.mpr hP),
    mul_comm, mul_sub, sub_le_iff_le_add]
  exact h

/-- Neither adding the clock nor mixing the copies can create perfect
agreement at a new size. One Hall factor works for all challenge words. -/
theorem replicated_agreement_iff {b : ℕ} (hn : 0 < n) (hb : 0 < b) (hP : 0 < P) :
    (∃ M : Equiv.Perm (Port (test T) n × Fin P), ∀ z : Fin n → Challenge b,
      ∃ r : Fin n → R (test T) b, ∀ x, labels z r false x.1 = labels z r true (M x).1) ↔
    ∃ σ : FiniteAction T.nGen, σ.N = n ∧ K2.FA.Perfect T σ := by
  have h := all_agree_iff_perfect (T := test T) (Nat.succ_pos _) hn hb
  constructor
  · rintro ⟨M, hM⟩
    obtain ⟨e, copy, he⟩ := Replication.decompose_copies M
    let k : Fin P := ⟨0, hP⟩
    have agree (z : Fin n → Challenge b) :
        ∃ r : Fin n → R (test T) b, ∀ i, labels z r false i = labels z r true (e k i) := by
      obtain ⟨r, hr⟩ := hM z
      exact ⟨r, fun i => by rw [← he i k]; exact hr (i, copy i k)⟩
    obtain ⟨τ, hτ, hy⟩ := h.mp ⟨e k, agree⟩
    exact ⟨collapse τ, hτ, (perfect_collapse_iff τ).mp hy⟩
  · rintro ⟨σ, hσ, hy⟩
    obtain ⟨m, hm⟩ := h.mpr ⟨layered σ (Nat.succ_pos 0), (one_mul σ.N).trans hσ, yes hy _⟩
    refine ⟨m.prodCongr (Equiv.refl _), fun z => ?_⟩
    obtain ⟨r, hr⟩ := hm z
    exact ⟨r, fun x => hr x.1⟩

variable [Nonempty Ω]

/-- Inequality (2) for a uniform message. Count individual bad links, even
when several copies of the same port go to the same underlying head. -/
theorem no_ports_count {η : ℝ} {b : ℕ} (hn : 0 < n)
    (hgap : ∀ σ : FiniteAction T.nGen, σ.N = n → η * σ.N ≤ ((failingRoots T σ).card : ℝ))
    (hb : (s (test T) : ℝ) / 2^b ≤ η / 8)
    (Z : Ω → Fin n → Challenge b) (r : Ω → Fin n → R (test T) b)
    (hZ : n * (b : ℝ) - n * (η / (16 * (s (test T) : ℝ)))^2 ≤ entropy (law (uniform Ω) Z))
    (M : Equiv.Perm (Port (test T) n × Fin P)) :
    16 * alpha (test T) η * Fintype.card (Port (test T) n × Fin P) ≤
      𝔼 u, ((Finset.univ.filter fun x => labels (Z u) (r u) false x.1 ≠
        labels (Z u) (r u) true (M x).1).card : ℝ) := by
  have h := no_ports_of_failingRoots hn hgap hb (uniform Ω) (fun u => (uniform_pos u).le)
    (uniform_sum Ω) Z r hZ M
  rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul _ (Fintype.card Ω : ℝ)]
  simpa only [Port, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm n (test T).nGen,
    uniform, ← Finset.mul_sum, Replication.mismatch_eq_card, Function.comp_apply] using h

private def labelNumber {L : ℕ} : Fin L ↪ ℕ :=
  ⟨fun l => l.val + 1, fun _ _ h => Fin.ext (Nat.succ.inj h)⟩

/-- Section 8 pairs negative index `j` with positive index `i j`. The fixed
positive-to-negative wiring in (2) therefore uses the inverse permutation. -/
theorem no_ports_indexed {η : ℝ} {b : ℕ} (hn : 0 < n)
    (hgap : ∀ σ : FiniteAction T.nGen, σ.N = n → η * σ.N ≤ ((failingRoots T σ).card : ℝ))
    (hb : (s (test T) : ℝ) / 2^b ≤ η / 8)
    (Z : Ω → Fin n → Challenge b) (r : Ω → Fin n → R (test T) b)
    (hZ : n * (b : ℝ) - n * (η / (16 * (s (test T) : ℝ)))^2 ≤ entropy (law (uniform Ω) Z))
    (port : Fin N ≃ Port (test T) n × Fin P) (i : Equiv.Perm (Fin N)) :
    16 * alpha (test T) η * N ≤ 𝔼 u, ∑ j,
      if (labels (Z u) (r u) false (port (i j)).1).val + 1 =
          (labels (Z u) (r u) true (port j).1).val + 1 then (0 : ℝ) else 1 := by
  have h := no_ports_count hn hgap hb Z r hZ (port.permCongr i.symm)
  rw [Fintype.card_congr port.symm, Fintype.card_fin] at h
  refine h.trans_eq (Finset.expect_congr rfl fun u _ => ?_)
  have he := Replication.mismatch_indexed port labelNumber i
    (labels (Z u) (r u) false) (labels (Z u) (r u) true)
  rw [Replication.mismatch_eq_card] at he
  exact he

/-- At the printed width `16s`, losing up to one challenge bit per vertex
still leaves a `24 α N` obstruction for any fixed copy-mixing bijection. -/
theorem no_ports_one_bit (hw : 0 < T.totalWeight) (hn : 0 < n)
    (hgap : ∀ σ : FiniteAction T.nGen, σ.N = n → (1 / 2 : ℝ) ≤ 1 - T.value σ)
    (Z : Ω → Fin n → Challenge (challengeWidth (test T)))
    (r : Ω → Fin n → R (test T) (challengeWidth (test T)))
    (hZ : n * (challengeWidth (test T) : ℝ) - n ≤ entropy (law (uniform Ω) Z))
    (port : Fin N ≃ Port (test T) n × Fin P) (i : Equiv.Perm (Fin N)) :
    24 * alpha (test T) (1 / 2) * N ≤ 𝔼 u, ∑ j,
      if (labels (Z u) (r u) false (port (i j)).1).val + 1 =
          (labels (Z u) (r u) true (port j).1).val + 1 then (0 : ℝ) else 1 := by
  have h := Replication.registry_no_conditional (T := test T) (Nat.succ_pos _) (by rwa [totalWeight])
    hn (no_at_size_iff.mpr hgap) le_rfl (fun _ : Unit => 1) (fun _ => zero_le_one) (by simp)
    (fun _ => uniform Ω) (fun _ u => (uniform_pos u).le) (fun _ => uniform_sum _)
    (fun _ => Z) (fun _ => r) (by simp only [Fintype.sum_unique, one_mul]; linarith only [hZ])
    (fun _ => port.permCongr i.symm)
  simp only [Fintype.sum_unique, one_mul] at h
  have hN : (test T).nGen * n * P = N := by
    simpa only [Port, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm n (test T).nGen]
      using Fintype.card_congr port.symm
  unfold uniform at h
  rw [hN, ← Finset.mul_sum] at h
  rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul _ (Fintype.card Ω : ℝ)]
  refine h.trans_eq (congrArg (_ * ·) (Finset.sum_congr rfl fun u _ => ?_))
  exact Replication.mismatch_indexed port labelNumber i
    (labels (Z u) (r u) false) (labels (Z u) (r u) true)

/-- K2's half-gap at the code's own blocklength, in the orientation and
one-based label numbering of the relay converse. -/
theorem no_ports_at_size (hw : 0 < T.totalWeight) (hn : 0 < n)
    (hgap : ∀ σ : FiniteAction T.nGen, σ.N = n → (1 / 2 : ℝ) ≤ 1 - T.value σ)
    (Z : Ω → Fin n → Challenge (challengeWidth (test T)))
    (r : Ω → Fin n → R (test T) (challengeWidth (test T)))
    (hZ : n * (challengeWidth (test T) : ℝ) - n * (1 / (32 * (s (test T) : ℝ))^2) ≤
      entropy (law (uniform Ω) Z))
    (port : Fin N ≃ Port (test T) n × Fin P) (i : Equiv.Perm (Fin N)) :
    24 * alpha (test T) (1 / 2) * N ≤ 𝔼 u, ∑ j,
      if (labels (Z u) (r u) false (port (i j)).1).val + 1 =
          (labels (Z u) (r u) true (port j).1).val + 1 then (0 : ℝ) else 1 := by
  have hs : 1 ≤ (s (test T) : ℝ) := by exact_mod_cast s_pos _
  have hε : 1 / (32 * (s (test T) : ℝ))^2 ≤ 1 :=
    (div_le_one (by positivity)).mpr (one_le_pow₀ (by linarith))
  exact no_ports_one_bit hw hn hgap Z r
    ((sub_le_sub_left (mul_le_of_le_one_right (Nat.cast_nonneg _) hε) _).trans hZ) port i

/-- Inequality (2) with `ε = 1/(32s)²`. `port` can be any fixed flattening. -/
theorem no_ports (hw : 0 < T.totalWeight) (hn : 0 < n)
    (hgap : ∀ σ, (1 / 2 : ℝ) ≤ 1 - T.value σ)
    (Z : Ω → Fin n → Challenge (challengeWidth (test T)))
    (r : Ω → Fin n → R (test T) (challengeWidth (test T)))
    (hZ : n * (challengeWidth (test T) : ℝ) - n * (1 / (32 * (s (test T) : ℝ))^2) ≤
      entropy (law (uniform Ω) Z))
    (port : Fin N ≃ Port (test T) n × Fin P) (i : Equiv.Perm (Fin N)) :
    16 * alpha (test T) (1 / 2) * N ≤ 𝔼 u, ∑ j,
      if (labels (Z u) (r u) false (port (i j)).1).val + 1 =
          (labels (Z u) (r u) true (port j).1).val + 1 then (0 : ℝ) else 1 := by
  refine no_ports_indexed hn (fun σ _ => failingRoots_gap hw (hgap σ))
    (challengeWidth_bound _) Z r ?_ port i
  rwa [half_gap_epsilon]

/-- Sections 1-2 as one reduction. The test is fixed before the witness size,
layer count and replication factor. In NO no preservation of copies is assumed. -/
theorem halting_port_reduction :
    ∃ f : Nat.Partrec.Code → SubgroupTestData, Computable f ∧ ∀ c,
      let T := f c
      K2.FA.WellFormed T ∧
      ((c.eval 0).Dom → ∃ d : ℕ, 0 < d ∧ ∀ q, 0 < q → ∀ P,
        ∃ M : Equiv.Perm (Port T (q * d) × Fin P),
          (∀ x, (M x).1.2 = x.1.2 ∧ (M x).2 = x.2 ∧
            (x.1.1.val < (q - 1) * d ↔ d ≤ (M x).1.1.val)) ∧
          (∀ x, x.1.1.val < (q - 1) * d → x.1.1 < (M x).1.1) ∧
          (∀ y, d ≤ y.1.1.val → (M.symm y).1.1 < y.1.1) ∧
          ∀ b, ∀ z : Fin (q * d) → Challenge b, ∃ r : Fin (q * d) → R T b,
            ∀ x, labels z r false x.1 = labels z r true (M x).1) ∧
      (¬(c.eval 0).Dom → ∀ n, 0 < n → ∀ (P : ℕ) (Ω : Type) [Fintype Ω] (p : Ω → ℝ),
        (∀ u, 0 ≤ p u) → ∑ u, p u = 1 →
        ∀ (Z : Ω → Fin n → Challenge (challengeWidth T)) (r : Ω → Fin n → R T (challengeWidth T)),
          n * (challengeWidth T : ℝ) - n * (1 / (32 * (s T : ℝ))^2) ≤ entropy (law p Z) →
          ∀ M : Equiv.Perm (Port T n × Fin P), 16 * alpha T (1 / 2) * (T.nGen * n * P : ℕ) ≤
            ∑ u, p u * Replication.mismatch M (labels (Z u) (r u) false ∘ Prod.fst)
              (labels (Z u) (r u) true ∘ Prod.fst)) := by
  obtain ⟨f, hf, hr⟩ := K2.FA.of_tailored_wellFormed TailoredGameValue.tailored_halting_reduction
  refine ⟨test ∘ f, primrec_test.to_comp.comp hf, fun c => ?_⟩
  obtain ⟨hw, hy, hn⟩ := hr c
  have hw' := wellFormed hw
  refine ⟨hw', ?_, ?_⟩
  · intro hh
    obtain ⟨σ, hσ⟩ := hy hh
    refine ⟨σ.N, σ.N_pos, fun q hq P => ?_⟩
    obtain ⟨M, hM, hfwd, hpast, hagree⟩ := yes_ports hσ hq P
    refine ⟨M, fun x => ?_, hfwd, hpast, hagree⟩
    rw [hM]
    exact ⟨rfl, rfl, layered_nonwrap_iff σ hq x.1.2 x.1.1⟩
  · intro hh n hn' P Ω _ p hp hp1 Z r hZ M
    refine no_ports_of_failingRoots (T := f c) hn'
      (fun σ _ => failingRoots_gap hw.weight_pos (hn hh σ))
      (challengeWidth_bound _) p hp hp1 Z r ?_ M
    rwa [half_gap_epsilon]

end Relay.Clock

/-- info: 'Relay.Clock.layered_forward_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Relay.Clock.layered_forward_card

/-- info: 'Relay.Replication.konig' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Relay.Replication.konig

/-- info: 'Relay.Replication.decompose_wiring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Relay.Replication.decompose_wiring

/-- info: 'Relay.Replication.replicated_lower_bound_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Relay.Replication.replicated_lower_bound_iff

/-- info: 'Relay.Clock.no_ports_of_failingRoots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Relay.Clock.no_ports_of_failingRoots

/-- info: 'Relay.Clock.no_ports_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Relay.Clock.no_ports_count

/-- info: 'Relay.Clock.no_ports_indexed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Relay.Clock.no_ports_indexed

/-- info: 'Relay.Clock.no_ports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Relay.Clock.no_ports

/-- info: 'Relay.Clock.decode_replicated_matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Relay.Clock.decode_replicated_matching

/-- info: 'Relay.Clock.replicated_agreement_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Relay.Clock.replicated_agreement_iff

/-- info: 'Relay.Replication.registry_no_conditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Relay.Replication.registry_no_conditional

/-- info: 'Relay.Clock.no_ports_at_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Relay.Clock.no_ports_at_size

/-- info: 'Relay.Clock.halting_port_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Relay.Clock.halting_port_reduction
