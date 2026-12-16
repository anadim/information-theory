import BdcUpper.Converse

namespace BdcUpper
open BDCFormal Finset

inductive Tree where
  | leaf
  | fork (zero one : Tree)

def Tree.words : Tree → List (List Bool)
  | .leaf => [[]]
  | .fork l r => l.words.map (false :: ·) ++ r.words.map (true :: ·)

def Tree.select : Tree → List Bool → List Bool
  | .leaf, _ => []
  | .fork l r, x => if x.headD false then true :: r.select x.tail else false :: l.select x.tail

def Fits : List Bool → List Bool → Prop
  | [], _ => True
  | a::w, x => a = x.headD false ∧ Fits w x.tail

def Compatible : List Bool → List Bool → Prop
  | [], _ | _, [] => True
  | a::u, b::v => a = b ∧ Compatible u v

theorem Tree.select_spec (t : Tree) (x : List Bool) :
    t.select x ∈ t.words ∧ Fits (t.select x) x := by
  induction t generalizing x with
  | leaf => simp [Tree.select, Tree.words, Fits]
  | fork l r hl hr =>
    cases hb : x.headD false
    · obtain ⟨hm,hf⟩ := hl x.tail
      rw [Tree.select, hb]
      exact ⟨List.mem_append_left _ (List.mem_map.mpr ⟨_, hm, rfl⟩), hb.symm, hf⟩
    · obtain ⟨hm,hf⟩ := hr x.tail
      rw [Tree.select, hb]
      exact ⟨List.mem_append_right _ (List.mem_map.mpr ⟨_, hm, rfl⟩), hb.symm, hf⟩

theorem fits_compatible (u v x : List Bool) (hu : Fits u x) (hv : Fits v x) :
    Compatible u v := by
  induction u generalizing v x with
  | nil => trivial
  | cons a t ih =>
    cases v with
    | nil => trivial
    | cons b w => exact ⟨hu.1.trans hv.1.symm, ih w x.tail hu.2 hv.2⟩

noncomputable def adj {I : Type*} (p : Anchor) (o : Observer I) :
    List Bool → (I → ℝ) → I → ℝ
  | [], f => f
  | a::w, f => adj p o w (operator p o a f)

theorem strip_window {I : Type*} (p : Anchor) (o : Observer I) (w x : List Bool)
    (hw : Fits w x) (f : I → ℝ) :
    ∃ t, see p o x f = see p o t (adj p o w f) := by
  induction w generalizing x f with
  | nil => exact ⟨x, rfl⟩
  | cons a w ih =>
    obtain ⟨t,ht⟩ := ih x.tail hw.2 (operator p o a f)
    exact ⟨t, (see_peel p o x f).trans (by rw [← hw.1]; exact ht)⟩

structure Adaptive (I : Type*) where
  tree : Tree
  obs : Observer I
  q : I → BinaryCode
  r : List Bool → Bool → I → BinaryCode
  v : List Bool → ℝ

/-- Multiple compatible successor leaves are deliberately permitted. A complete
prefix tree alone need not define a deterministic transition on its leaves. -/
def Adaptive.rows {I : Type*} (A : Adaptive I) (p : Anchor) (θ : ℝ) : Prop :=
  ∀ s ∈ A.tree.words, ∀ b t, t ∈ A.tree.words → Compatible (b::s) t → ∀ i,
    adj p A.obs s (localCost p A.obs A.q (A.r s b) b) i + A.v t - A.v s ≤ θ

theorem Adaptive.word_bound {I : Type*} (A : Adaptive I) (p : Anchor) {θ B : ℝ}
    (h : A.rows p θ) (hb : ∀ s ∈ A.tree.words, |A.v s| ≤ B) (x : List Bool) :
    scoreAt p A.obs A.q x ≤ x.length * θ + 2*B := by
  have hi (w : List Bool) : scoreAt p A.obs A.q w + A.v (A.tree.select w) ≤
      w.length * θ + A.v (A.tree.select []) := by
    induction w with
    | nil =>
      simpa [scoreAt, mean_nil, outputCost] using (traceLaw p []).entropy_nonneg
    | cons b w ih =>
      let s := A.tree.select w
      let t := A.tree.select (b::w)
      let f := localCost p A.obs A.q (A.r s b) b
      have hs := A.tree.select_spec w
      have ht := A.tree.select_spec (b::w)
      have hc : Compatible (b::s) t := fits_compatible _ _ (b::w) ⟨rfl,hs.2⟩ ht.2
      obtain ⟨tail,he⟩ := strip_window p A.obs s w hs.2 f
      have hh : see p A.obs tail (adj p A.obs s f) ≤ θ - A.v t + A.v s := by
        unfold see mean
        apply (expect_mono _ _).trans_eq (expect_const _ _)
        intro y
        linarith [h s hs.1 b t ht.1 hc (A.obs.read y.val)]
      have hd := score_cons p A.obs A.q b w (A.r s b)
      change scoreAt p A.obs A.q (b::w) ≤ scoreAt p A.obs A.q w + see p A.obs w f at hd
      rw [he] at hd
      change scoreAt p A.obs A.q w + A.v s ≤ _ at ih
      change scoreAt p A.obs A.q (b::w) + A.v t ≤ _
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith
  linarith [hi x,(abs_le.mp (hb _ (A.tree.select_spec x).1)).1,
    (abs_le.mp (hb _ (A.tree.select_spec []).1)).2]

theorem Adaptive.ambient {I : Type*} (A : Adaptive I) (p : Anchor) {θ B : ℝ}
    (h : A.rows p θ) (hb : ∀ s ∈ A.tree.words, |A.v s| ≤ B) :
    AmbientEnvelope p θ B := by
  intro n
  refine ⟨wordLaw (outputCost A.obs A.q) n, wordLaw_pos _ _, fun x => ?_⟩
  rw [wordLaw_div]
  simp only [thinOutput, expect, Law.map_expectation,
    Law.entropy_map_injective _ _ (Output.weaken_injective x.property)]
  exact add_le_add (A.word_bound p h hb x.val)
    (Real.log_le_log (part_pos _ _) (output_partition A.obs A.q n))

end BdcUpper
