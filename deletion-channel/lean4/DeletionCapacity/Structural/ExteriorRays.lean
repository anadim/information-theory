import DeletionCapacity.Structural.CommonExterior
import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order

/-! Construction of the two-ray measures from the stationary cylinder axioms. -/

namespace DeletionCapacity.Structural

open MeasureTheory MeasurableSpace Finset
open scoped ENNReal

set_option autoImplicit false

/-- Both rays are indexed starting next to the slot (the left marker has
already been removed). The left ray runs backwards in raw time. -/
def Rays := (ℕ → Bool) × (ℕ → Bool)

namespace Rays

instance : TopologicalSpace Rays :=
  inferInstanceAs (TopologicalSpace ((ℕ → Bool) × (ℕ → Bool)))

instance : CompactSpace Rays :=
  inferInstanceAs (CompactSpace ((ℕ → Bool) × (ℕ → Bool)))

private def read : ℕ → (ℕ → Bool) → Word
  | 0, _ => []
  | n+1, f => f 0 :: read n (fun i => f (i+1))

private def pad : Word → ℕ → Bool
  | [], _ => false
  | a :: _, 0 => a
  | _ :: w, n+1 => pad w n

private theorem read_length (n : ℕ) (f : ℕ → Bool) : (read n f).length = n := by
  induction n generalizing f <;> simp [read, *]

private theorem read_pad (x y : Word) : read x.length (pad (x ++ y)) = x := by
  induction x <;> simp [read, pad, *]

private theorem shorter {l n : ℕ} {f g : ℕ → Bool}
    (hl : l ≤ n) (h : read n f = read n g) : read l f = read l g := by
  induction l generalizing n f g with
  | zero => rfl
  | succ l ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [read, List.cons.injEq] at h ⊢
      exact ⟨h.1, ih (Nat.le_of_succ_le_succ hl) h.2⟩

private theorem read_clopen (n : ℕ) (x : Word) :
    IsClopen {f : ℕ → Bool | read n f = x} := by
  induction n generalizing x with
  | zero =>
    cases x
    · simpa [read] using (isClopen_univ : IsClopen (Set.univ : Set (ℕ → Bool)))
    · simpa [read] using (isClopen_empty : IsClopen (∅ : Set (ℕ → Bool)))
  | succ n ih =>
    cases x with
    | nil => simpa [read] using (isClopen_empty : IsClopen (∅ : Set (ℕ → Bool)))
    | cons b x =>
      have hc : Continuous (fun f : ℕ → Bool => fun i : ℕ => f (i+1)) :=
        continuous_pi fun _ => continuous_apply _
      simp only [read, List.cons.injEq]
      exact ((isClopen_discrete {b}).preimage (continuous_apply 0)).inter ((ih x).preimage hc)

def past (l : ℕ) (ω : Rays) := (read l ω.1).reverse
def future (r : ℕ) (ω : Rays) := read r ω.2
def rect (x y : Word) : Set Rays := {ω | past x.length ω = x ∧ future y.length ω = y}

theorem full : rect [] [] = Set.univ := Set.eq_univ_of_forall fun _ => ⟨rfl, rfl⟩

private theorem past_len (l : ℕ) (ω : Rays) : (past l ω).length = l := by
  simp [past, read_length]

private theorem future_len (r : ℕ) (ω : Rays) : (future r ω).length = r :=
  read_length _ _

private theorem past_short {l n : ℕ} {ω η : Rays} (hl : l ≤ n) (h : past n ω = past n η) :
    past l ω = past l η := congrArg List.reverse (shorter hl (List.reverse_injective h))

private def Level (l r : ℕ) (s : Set Rays) : Prop :=
  ∀ ω η : Rays, past l ω = past l η → future r ω = future r η → (ω ∈ s ↔ η ∈ s)

private theorem Level.mono {l r n m : ℕ} {s : Set Rays} (h : Level l r s)
    (hl : l ≤ n) (hr : r ≤ m) : Level n m s :=
  fun ω η hp hf => h ω η (past_short hl hp) (shorter hr hf)

private theorem rect_level (x y : Word) : Level x.length y.length (rect x y) := by
  intro ω η hp hf
  simp only [rect, Set.mem_ofPred_eq, hp, hf]

private def windows : Set (Set Rays) := {s | ∃ l r, Level l r s}

private theorem joint {s t : Set Rays} (hs : s ∈ windows) (ht : t ∈ windows) :
    ∃ l r, Level l r s ∧ Level l r t := by
  obtain ⟨a, b, h⟩ := hs
  obtain ⟨c, d, g⟩ := ht
  exact ⟨max a c, max b d, h.mono (le_max_left ..) (le_max_left ..),
    g.mono (le_max_right ..) (le_max_right ..)⟩

private theorem window_ring : IsSetRing windows where
  empty_mem := ⟨0, 0, fun _ _ _ _ => Iff.rfl⟩
  union_mem := by
    intro s t hs ht
    obtain ⟨l, r, h, g⟩ := joint hs ht
    exact ⟨l, r, fun ω η a b => or_congr (h ω η a b) (g ω η a b)⟩
  sdiff_mem := by
    intro s t hs ht
    obtain ⟨l, r, h, g⟩ := joint hs ht
    exact ⟨l, r, fun ω η a b => and_congr (h ω η a b) (not_congr (g ω η a b))⟩

private theorem partition {s : Set Rays} (hs : s ∈ windows) :
    ∃ I : Finset (Word × Word), (I : Set (Word × Word)).PairwiseDisjoint
      (fun p => rect p.1 p.2) ∧ s = ⋃ p ∈ I, rect p.1 p.2 := by
  classical
  obtain ⟨l, r, h⟩ := hs
  let I := ((words l) ×ˢ (words r)).filter (fun p => ∃ ω ∈ s, past l ω = p.1 ∧ future r ω = p.2)
  have mem (p : Word × Word) : p ∈ I ↔ (p.1.length = l ∧ p.2.length = r) ∧
      ∃ ω ∈ s, past l ω = p.1 ∧ future r ω = p.2 := by simp [I]
  refine ⟨I, ?_, ?_⟩
  · intro p hp q hq hne
    obtain ⟨a,b⟩ := ((mem p).mp hp).1
    obtain ⟨c,d⟩ := ((mem q).mp hq).1
    apply Set.disjoint_left.mpr
    intro ω h₁ h₂
    simp only [rect, Set.mem_ofPred_eq, a, b, c, d] at h₁ h₂
    exact hne (Prod.ext (h₁.1.symm.trans h₂.1) (h₁.2.symm.trans h₂.2))
  · ext ω
    simp only [Set.mem_iUnion, rect, Set.mem_ofPred_eq, mem]
    constructor
    · intro hω
      exact ⟨(past l ω, future r ω), ⟨⟨past_len .., future_len ..⟩, ω, hω, rfl, rfl⟩,
        by simp [past_len, future_len]⟩
    · rintro ⟨p, ⟨⟨a,b⟩, η, hη, c, d⟩, e, f⟩
      rw [a] at e
      rw [b] at f
      exact (h _ _ (c.trans e.symm) (d.trans f.symm)).mp hη

private theorem clopen {s : Set Rays} (hs : s ∈ windows) : IsClopen s := by
  obtain ⟨I, _, rfl⟩ := partition hs
  apply isClopen_biUnion_finset
  rintro ⟨x, y⟩ _
  have h : rect x y = {ω : Rays | read x.length ω.1 = x.reverse} ∩
      {ω : Rays | read y.length ω.2 = y} := by
    ext ω
    simp [rect, past, future, List.reverse_eq_iff]
  rw [h]
  exact ((read_clopen _ _).preimage continuous_fst).inter
    ((read_clopen _ _).preimage continuous_snd)

private def rectangles : Set (Set Rays) := {s | s = ∅ ∨ ∃ x y, s = rect x y}

private theorem subset_windows : rectangles ⊆ windows := by
  rintro _ (rfl | ⟨x, y, rfl⟩)
  · exact window_ring.empty_mem
  · exact ⟨_, _, rect_level x y⟩

private theorem semiring : IsSetSemiring rectangles where
  empty_mem := Or.inl rfl
  inter_mem := by
    rintro _ (rfl | ⟨x, y, rfl⟩) _ (rfl | ⟨u, v, rfl⟩)
    · exact Or.inl (Set.empty_inter _)
    · exact Or.inl (Set.empty_inter _)
    · exact Or.inl (Set.inter_empty _)
    rcases (rect x y ∩ rect u v).eq_empty_or_nonempty with he | ⟨ω, h₁, h₂⟩
    · exact Or.inl he
    let l := max x.length u.length
    let r := max y.length v.length
    refine Or.inr ⟨past l ω, future r ω, ?_⟩
    ext η
    change η ∈ rect x y ∩ rect u v ↔ past (past l ω).length η = _ ∧ future (future r ω).length η = _
    rw [past_len, future_len]
    constructor
    · rintro ⟨h₃, h₄⟩
      constructor
      · unfold l
        rcases max_choice x.length u.length with e | e
        · rw [e]; exact h₃.1.trans h₁.1.symm
        · rw [e]; exact h₄.1.trans h₂.1.symm
      · unfold r
        rcases max_choice y.length v.length with e | e
        · rw [e]; exact h₃.2.trans h₁.2.symm
        · rw [e]; exact h₄.2.trans h₂.2.symm
    · rintro ⟨a,b⟩
      exact ⟨((rect_level x y).mono (le_max_left ..) (le_max_left ..) η ω a b).mpr h₁,
        ((rect_level u v).mono (le_max_right ..) (le_max_right ..) η ω a b).mpr h₂⟩
  sdiff_eq_sUnion' := by
    classical
    intro s hs t ht
    obtain ⟨I, hI, e⟩ := partition (window_ring.sdiff_mem (subset_windows hs) (subset_windows ht))
    let f (p : Word × Word) := rect p.1 p.2
    refine ⟨I.image f, ?_, ?_, ?_⟩
    · intro w hw
      obtain ⟨p, _, rfl⟩ := mem_image.mp hw
      exact Or.inr ⟨_, _, rfl⟩
    · intro a ha b hb hne
      obtain ⟨p, hp, rfl⟩ := mem_image.mp ha
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hb
      exact hI hp hq (fun he => hne (congrArg f he))
    · rw [coe_image, Set.sUnion_image]
      exact e

instance : MeasurableSpace Rays := generateFrom windows

private theorem generates : generateFrom windows = generateFrom rectangles := by
  refine le_antisymm (generateFrom_le ?_) (generateFrom_mono subset_windows)
  intro s hs
  obtain ⟨I, _, rfl⟩ := partition hs
  exact MeasurableSet.biUnion (f := fun p : Word × Word => rect p.1 p.2)
    I.finite_toSet.countable (fun p _ => measurableSet_generateFrom (Or.inr ⟨p.1, p.2, rfl⟩))

private structure Weights where
  f : Word → Word → ℝ
  nonneg : ∀ x y, 0 ≤ f x y
  left : ∀ x y, f (false :: x) y + f (true :: x) y = f x y
  right : ∀ x y, f x (y ++ [false]) + f x (y ++ [true]) = f x y

namespace Weights

variable (W : Weights)

private def point (x y : Word) : Rays := (pad x.reverse, pad y)

private theorem point_ext (x y a b : Word) :
    past x.length (point (a ++ x) (y ++ b)) = x ∧
    future y.length (point (a ++ x) (y ++ b)) = y := by
  constructor
  · simpa only [past, point, List.reverse_append, List.length_reverse, List.reverse_reverse] using
      congrArg List.reverse (read_pad x.reverse a.reverse)
  · exact read_pad y b

open scoped Classical in
private noncomputable def mass (l r : ℕ) (s : Set Rays) :=
  ∑ x ∈ words l, ∑ y ∈ words r, if point x y ∈ s then W.f x y else 0

private theorem mass_left {l r : ℕ} {s : Set Rays} (hs : Level l r s) :
    W.mass (l+1) r s = W.mass l r s := by
  classical
  rw [mass, mass, sum_words_succ]
  apply sum_congr rfl
  intro x hx
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro y hy
  have h (b : Bool) : point (b :: x) y ∈ s ↔ point x y ∈ s := by
    have h₁ := point_ext x y [b] []
    have h₂ := point_ext x y [] []
    simp only [List.append_nil, List.singleton_append, List.nil_append, mem_words.mp hx,
      mem_words.mp hy] at h₁ h₂
    exact hs _ _ (h₁.1.trans h₂.1.symm) (h₁.2.trans h₂.2.symm)
  by_cases hp : point x y ∈ s <;> simp [h, hp, W.left]

private theorem mass_right {l r : ℕ} {s : Set Rays} (hs : Level l r s) :
    W.mass l (r+1) s = W.mass l r s := by
  classical
  unfold mass
  apply sum_congr rfl
  intro x hx
  rw [sum_words_snoc]
  apply sum_congr rfl
  intro y hy
  have h (b : Bool) : point x (y ++ [b]) ∈ s ↔ point x y ∈ s := by
    have h₁ := point_ext x y [] [b]
    have h₂ := point_ext x y [] []
    simp only [List.append_nil, List.nil_append, mem_words.mp hx, mem_words.mp hy] at h₁ h₂
    exact hs _ _ (h₁.1.trans h₂.1.symm) (h₁.2.trans h₂.2.symm)
  by_cases hp : point x y ∈ s <;> simp [h, hp, W.right]

private theorem refine_mass {l r n m : ℕ} {s : Set Rays} (hs : Level l r s)
    (hl : l ≤ n) (hr : r ≤ m) : W.mass n m s = W.mass l r s := by
  trans W.mass n r s
  · induction m, hr using Nat.le_induction with
    | base => rfl
    | succ m hm ih => exact (W.mass_right (hs.mono hl hm)).trans ih
  · induction n, hl using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (W.mass_left (hs.mono hn le_rfl)).trans ih

open scoped Classical in
private noncomputable def value (s : Set Rays) :=
  if hs : ∃ l r, Level l r s then ENNReal.ofReal (W.mass hs.choose hs.choose_spec.choose s) else 0

private theorem value_eq {l r : ℕ} {s : Set Rays} (h : Level l r s) :
    W.value s = ENNReal.ofReal (W.mass l r s) := by
  have hs : ∃ n m, Level n m s := ⟨l, r, h⟩
  rw [value, dite_eq_left hs]
  have ha := W.refine_mass hs.choose_spec.choose_spec (le_max_left _ l) (le_max_left _ r)
  rw [← ha, W.refine_mass h (le_max_right ..) (le_max_right ..)]

private theorem mass_nonneg (l r : ℕ) (s : Set Rays) : 0 ≤ W.mass l r s := by
  unfold mass
  refine sum_nonneg fun x _ => sum_nonneg fun y _ => ?_
  split
  · exact W.nonneg _ _
  · exact le_rfl

private noncomputable def content : AddContent ℝ≥0∞ windows :=
  window_ring.addContent_of_union W.value (by
    rw [W.value_eq (show Level 0 0 ∅ from fun _ _ _ _ => Iff.rfl)]
    simp [mass]) (by
      classical
      intro s t hs ht hd
      obtain ⟨l, r, h, g⟩ := joint hs ht
      have hu : Level l r (s ∪ t) := fun ω η a b => or_congr (h ω η a b) (g ω η a b)
      rw [W.value_eq hu, W.value_eq h, W.value_eq g,
        ← ENNReal.ofReal_add (W.mass_nonneg ..) (W.mass_nonneg ..)]
      apply congrArg ENNReal.ofReal
      simp only [mass, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      by_cases ha : point x y ∈ s
      · simp [ha, Set.disjoint_left.mp hd ha]
      · simp [ha])

private theorem sigma : W.content.IsSigmaSubadditive := by
  intro f hf h
  obtain ⟨I, hI⟩ := (clopen h).isClosed.isCompact.elim_finite_subcover f
    (fun i => (clopen (hf i)).isOpen) Set.Subset.rfl
  have g : ∀ i ∈ I, f i ∈ windows := fun i _ => hf i
  exact (addContent_mono window_ring.isSetSemiring h (window_ring.biUnion_mem I g) hI).trans
    ((addContent_biUnion_le window_ring g).trans (ENNReal.sum_le_tsum _))

private noncomputable def measure : Measure Rays :=
  W.content.measure window_ring.isSetSemiring le_rfl W.sigma

private theorem measure_rect (x y : Word) :
    W.measure (rect x y) = ENNReal.ofReal (W.f x y) := by
  classical
  rw [measure, AddContent.measure_eq _ _ rfl _ (show rect x y ∈ windows from
    ⟨_, _, rect_level x y⟩)]
  change W.value (rect x y) = _
  rw [W.value_eq (rect_level x y)]
  apply congrArg ENNReal.ofReal
  unfold mass
  rw [sum_eq_single_of_mem x (mem_words.mpr rfl)]
  · rw [sum_eq_single_of_mem y (mem_words.mpr rfl)]
    · exact ite_eq_left (by simpa [rect] using point_ext x y [] [])
    · intro v hv hne
      have ht := (point_ext x v [] []).2
      simp only [List.nil_append, List.append_nil, mem_words.mp hv] at ht
      exact ite_eq_right fun h => hne (ht.symm.trans h.2)
  · intro u hu hne
    apply sum_eq_zero
    intro v _
    have ht := (point_ext u v [] []).1
    simp only [List.nil_append, List.append_nil, mem_words.mp hu] at ht
    exact ite_eq_right fun h => hne (ht.symm.trans h.1)

private theorem finite : IsFiniteMeasure W.measure :=
  ⟨by rw [← full, W.measure_rect]; exact ENNReal.ofReal_lt_top⟩

private theorem real_rect (x y : Word) : W.measure.real (rect x y) = W.f x y := by
  rw [measureReal_def, W.measure_rect, ENNReal.toReal_ofReal (W.nonneg ..)]

end Weights

private noncomputable def independent (μ : StationaryLaw) (z : Word) : Weights where
  f := reference μ z
  nonneg x y := mul_nonneg (div_nonneg (μ.nonneg _) (μ.nonneg _)) (μ.nonneg _)
  left x y := by simp only [reference, ← add_mul, ← add_div, List.cons_append, μ.left]
  right x y := by simp only [reference, ← mul_add, μ.right]

private noncomputable def actual (μ : StationaryLaw) (z w : Word) : Weights where
  f := exterior μ z w
  nonneg x y := div_nonneg (μ.nonneg _) (μ.nonneg _)
  left x y := by simp only [exterior, ← add_div, List.cons_append, μ.left]
  right x y := by
    simp only [exterior, ← add_div, ← List.append_assoc, μ.right]

/-- No realization or density hypothesis is needed for the two-ray law. -/
noncomputable def model (μ : StationaryLaw) (z : Word) : ExteriorModel μ z Rays where
  rect := rect
  full := full
  semiring := semiring
  generates := generates
  base := (independent μ z).measure
  slot w := (actual μ z w).measure
  finite_base := (independent μ z).finite
  finite_slot w := (actual μ z w).finite
  base_apply := (independent μ z).real_rect
  slot_apply w := (actual μ z w).real_rect

end Rays

end DeletionCapacity.Structural
