import Marton.TwoLaw
import Mathlib.Tactic.FinCases

/-! The seven-layer pre-elimination constraints. Pair `i` means the
pair *omitting* receiver `i`. The common layer is the selector of a
`Mix`. Write h = g - b for the entropy budget left after redundancy:
the singleton covering rows imply b ≥ 0, since they condition on all
higher levels. Conditional row noise cancels in each inequality. -/

noncomputable section
open Finset
namespace Marton
open Sig
abbrev Tri := Fin 3
def Order3 (i j k : Tri) := i ≠ j ∧ i ≠ k ∧ j ≠ k

theorem Order3.swap {i j k : Tri} (h : Order3 i j k) : Order3 i k j :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

theorem Order3.rot {i j k : Tri} (h : Order3 i j k) : Order3 j k i :=
  ⟨h.2.2, h.1.symm, h.2.1.symm⟩

theorem Order3.sum {i j k : Tri} (h : Order3 i j k) (f : Tri → ℝ) :
    ∑ a, f a = f i + f j + f k := by
  have e : (univ : Finset Tri) = {i,j,k} := by
    symm
    apply eq_of_subset_of_card_le (subset_univ _)
    simp [h.1,h.2.1,h.2.2]
  rw [e]; simp [h.1,h.2.1,h.2.2, add_assoc]

theorem Order3.cases {i j k a b c : Tri} (h : Order3 i j k) (g : Order3 a b c) :
    (a=i ∧ b=j ∧ c=k) ∨ (a=i ∧ b=k ∧ c=j) ∨ (a=j ∧ b=i ∧ c=k) ∨
    (a=j ∧ b=k ∧ c=i) ∨ (a=k ∧ b=i ∧ c=j) ∨ (a=k ∧ b=j ∧ c=i) := by
  unfold Order3 at *
  revert i j k a b c
  decide +kernel

structure Layers (X : Type) where
  Ω : Type
  [fin : Fintype Ω]
  p : Dist Ω
  x : Ω → X
  P : Tri → Sig Ω
  U : Tri → Sig Ω

attribute [instance] Layers.fin

structure Ledger where
  r : Tri → ℝ
  s : Tri → ℝ
  h : Tri → ℝ
  g : Tri → ℝ

def Ledger.base (L : Ledger) := ∑ i, (L.r i + L.s i)

namespace Seven
variable {X : Type} [Fintype X]
abbrev Law (X : Type) := Mix (Layers X)

def prior (c : Layers X) := c.p.map c.x
def root (C : Law X) (Y : Sig X) :=
  Y.I (C.prior prior) - C.E (fun c => Y.I (prior c))

theorem root_nn (C : Law X) (Y : Sig X) : 0 ≤ root C Y :=
  sub_nonneg.mpr (C.cut _ _)

def post (C : Law X) (Y : Sig X) (i j k : Tri) :=
  C.E fun c => (Y.pull c.x).av (c.P j ⋈ c.P k ⋈ c.U i).I c.p

def room (C : Law X) (Y : Sig X) (L : Ledger) (i j k : Tri) :=
  L.h i + L.g j + L.g k - (L.r i + L.s j + L.s k) - post C Y i j k

/-- The three subcollection sizes for each covering level, and the
nonroot downward-closed packing errors. Permuting j,k tests both pairs. -/
def Rows (C : Law X) (Y : Sig X) (L : Ledger) (i j k : Tri) : Prop :=
  L.g i ≤ C.E (fun c => (c.P i).I c.p) ∧
  L.g i + L.g j ≤ C.E (fun c => (c.P i ⋈ c.P j).I c.p) ∧
  L.g i + L.g j + L.g k ≤ C.E (fun c => (c.P i ⋈ c.P j ⋈ c.P k).I c.p) ∧
  L.h i ≤ C.E (fun c => (c.P j ⋈ c.P k ⋈ c.P i).av (c.U i).I c.p) ∧
  L.h i + L.h j ≤ C.E (fun c => (c.P j ⋈ c.P k ⋈ c.P i).av (c.U i ⋈ c.U j).I c.p) ∧
  L.h i + L.h j + L.h k ≤
    C.E (fun c => (c.P j ⋈ c.P k ⋈ c.P i).av (c.U i ⋈ c.U j ⋈ c.U k).I c.p) ∧
  L.r i ≤ L.h i - C.E (fun c => (c.P j ⋈ c.P k ⋈ Y.pull c.x).av (c.U i).I c.p) ∧
  L.r i + L.s j ≤ L.h i + L.g j -
    C.E (fun c => (c.P k ⋈ Y.pull c.x).av (c.P j ⋈ c.U i).I c.p) ∧
  0 ≤ room C Y L i j k

def Valid (W : Tri → Sig X) (C : Law X) (L : Ledger) : Prop :=
  (∀ i, 0 ≤ L.r i ∧ 0 ≤ L.s i) ∧
  ∀ i j k, Order3 i j k → Rows C (W i) L i j k

/-- The error containing the root is the remaining packing row. -/
def Allowed (W : Tri → Sig X) (C : Law X) (L : Ledger) (t : ℝ) : Prop :=
  Valid W C L ∧ 0 ≤ t ∧ ∀ i j k, Order3 i j k → t ≤ root C (W i) + room C (W i) L i j k

def sums (W : Tri → Sig X) : Set ℝ :=
  {m | ∃ (C : Law X) (L : Ledger) (t : ℝ), Allowed W C L t ∧ m = L.base + t}

theorem decoded {W : Tri → Sig X} {C : Law X} {L : Ledger} {t : ℝ} (a : Allowed W C L t)
    {i j k : Tri} (h : Order3 i j k) :
    t + L.r i + L.s j + L.s k ≤ (W i).I (C.prior prior) := by
  have g := (a.1.2 j k i h.rot).2.1
  have u := (a.1.2 i j k h).2.2.2.1
  have top := a.2.2 i j k h
  let A (c : Layers X) := c.P j ⋈ c.P k
  have e : L.h i ≤ C.E (fun c => (A c).av (c.U i).I c.p) :=
    u.trans (C.mono fun c => by rw [prod_av]; exact av_av_le' _ _ _ _)
  have b : L.g j + L.g k + L.h i ≤ C.E (fun c => (A c ⋈ c.U i).I c.p) := by
    simp only [chain (A _) _, Mix.E_add]
    exact add_le_add g e
  have d : C.E (fun c => (A c ⋈ c.U i).I c.p) - post C (W i) i j k ≤
      C.E (fun c => (W i).I (prior c)) := by
    unfold post; rw [← Mix.E_sub]
    apply C.mono; intro c
    rw [prior, ← pull_I]
    exact (cor_comm (A c ⋈ c.U i) ((W i).pull c.x) c.p).le.trans (cor_le _ _ _)
  unfold room root at top
  linarith

theorem bounded (W : Tri → Sig X) : BddAbove (sums W) := by
  refine ⟨∑ i, (Fintype.card (W i).Out : ℝ), ?_⟩
  rintro _ ⟨C,L,t,h,rfl⟩
  have d {i j k : Tri} (o : Order3 i j k) := (decoded h o).trans (I_card _ _)
  have g : Order3 0 1 2 := by unfold Order3; decide
  rw [Ledger.base, g.sum, g.sum (fun i => (Fintype.card (W i).Out : ℝ))]
  linarith [d g,d g.rot,d g.rot.rot,h.2.1,(h.1.1 0).2,(h.1.1 1).2,(h.1.1 2).2]

def combine (A B : Ledger) (t : ℝ) : Ledger :=
  ⟨fun i => t * A.r i + (1-t) * B.r i, fun i => t * A.s i + (1-t) * B.s i,
   fun i => t * A.h i + (1-t) * B.h i, fun i => t * A.g i + (1-t) * B.g i⟩

theorem combine_base (A B : Ledger) (t : ℝ) :
    (combine A B t).base = t * A.base + (1-t) * B.base := by
  simp only [Ledger.base, combine, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl; intros; ring

omit [Fintype X] in
theorem combine_valid {W : Tri → Sig X} {C D : Law X} {A B : Ledger}
    (ha : Valid W C A) (hb : Valid W D B) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Valid W (Mix.blend t ht C D) (combine A B t) := by
  have h := ht.1
  have h' := sub_nonneg.mpr ht.2
  constructor
  · exact fun i => ⟨add_nonneg (mul_nonneg h (ha.1 i).1) (mul_nonneg h' (hb.1 i).1),
      add_nonneg (mul_nonneg h (ha.1 i).2) (mul_nonneg h' (hb.1 i).2)⟩
  intro i j k o
  obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉⟩ := ha.2 i j k o
  obtain ⟨b₁,b₂,b₃,b₄,b₅,b₆,b₇,b₈,b₉⟩ := hb.2 i j k o
  have mix {a b c d : ℝ} (x : a ≤ b) (y : c ≤ d) :=
    add_le_add (mul_le_mul_of_nonneg_left x h) (mul_le_mul_of_nonneg_left y h')
  unfold room post at a₉ b₉
  simp only [Rows, room, post, combine, Mix.blend_E]
  exact ⟨mix a₁ b₁, by linarith only [mix a₂ b₂], by linarith only [mix a₃ b₃],
    mix a₄ b₄, by linarith only [mix a₅ b₅], by linarith only [mix a₆ b₆],
    by linarith only [mix a₇ b₇], by linarith only [mix a₈ b₈],
    by linarith only [mix a₉ b₉]⟩

theorem combine_root (C D : Law X) (Y : Sig X) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t * root C Y + (1-t) * root D Y ≤ root (Mix.blend t ht C D) Y := by
  unfold root
  rw [Mix.blend_E]
  linarith only [Mix.blend_cut t ht C D prior Y]

end Seven

variable {X : Type} [Fintype X]

def M₁_seven (W : Tri → Sig X) := sSup (Seven.sums W)

theorem Seven.allowed_sum {W : Tri → Sig X} {C : Seven.Law X} {L : Ledger} {t : ℝ}
    (a : Seven.Allowed W C L t) : L.base + t ≤ M₁_seven W :=
  le_csSup (Seven.bounded W) ⟨C,L,t,a,rfl⟩

end Marton
