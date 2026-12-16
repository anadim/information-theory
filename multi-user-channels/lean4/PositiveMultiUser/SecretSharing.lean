module

public import PositiveMultiUser.CutInformation
public import PositiveMultiUser.Picard

/-!
# Realizing all up-set indicators by binary secret sharing

A time slot is allocated to each minimal authorized set. The shared bit
is the XOR of the shares in every slot. For an unauthorized observation,
translating one unobserved mask in *each* slot gives a single permutation
of the entire random tape, preserving the whole observed word.
-/

@[expose] public section

noncomputable section

namespace PositiveMultiUser.UpSetCutTest

open Finset
open scoped Classical

variable {d : ℕ} {A : Fin d → Type} {T U Ω : Type}

abbrev Letter (A : Fin d → Type) := (i : Fin d) → A i
abbrev Word (A : Fin d → Type) (T : Type) := T → Letter A
abbrev View (A : Fin d → Type) (T : Type) (S : Term d) := T → (i : ↥S.val) → A i

def project (S : Term d) (x : Word A T) : View A T S := fun t i => x t i

theorem project_mono {S R : Term d} (hs : S ≤ R) (x y : Word A T)
    (h : project R x = project R y) : project S x = project S y := by
  funext t i
  exact congrFun (congrFun h t) (⟨i.val, (show S.val ⊆ R.val from hs) i.property⟩ : ↥R.val)

def cutInfo [Fintype Ω] (p : Law Ω) (Y : Ω → Word A T) (Z : Ω → Word A U) (S : Term d) :=
  info p (fun w => project S (Y w)) (fun w => project S (Z w))

theorem cutInfo_mono [Fintype Ω] (p : Law Ω) (Y : Ω → Word A T) (Z : Ω → Word A U) :
    Monotone (cutInfo p Y Z) := by
  intro S R h
  exact info_mono p _ _ _ _ (fun i k => project_mono h (Y i) (Y k))
    (fun i k => project_mono h (Z i) (Z k))

theorem cutInfo_bounds [Fintype Ω] (p : Law Ω) (Y : Ω → Word A T) (Z : Ω → Word A U) (S : Term d) :
    0 ≤ cutInfo p Y Z S ∧ cutInfo p Y Z S ≤ info p Y Z :=
  ⟨info_nonneg p _ _, info_mono p _ _ Y Z (fun _ _ => congrArg (project S))
    (fun _ _ => congrArg (project S))⟩

namespace Sharing

abbrev Slot (D : Finset (Term d)) := {M : Term d // Minimal (· ∈ D) M}
abbrev Masks (D : Finset (Term d)) := Slot D → Fin d → Bit

theorem slots_le_generators (U : Finset (Term d)) :
    Fintype.card (Slot (Picard.extend U)) ≤ U.card := by
  have mem (m : Slot (Picard.extend U)) : m.val ∈ U := by
    obtain ⟨i, hi, hle⟩ := (mem_filter.mp m.property.prop).2
    have he : i ∈ Picard.extend U := mem_filter.mpr ⟨mem_univ _, i, hi, le_rfl⟩
    exact m.property.eq_of_le he hle ▸ hi
  let f (m : Slot (Picard.extend U)) : ↥U := ⟨m.val, mem m⟩
  rw [← Fintype.card_coe]
  exact Fintype.card_le_of_injective f fun _ _ h =>
    Subtype.ext (congrArg (fun x : ↥U => x.val) h)

def pivot (M : Term d) := M.val.min' M.property

/-- The pivot's own mask cancels, leaving the XOR of the other masks
with the secret. All nonparticipants send the constant symbol zero. -/
def share (M : Term d) (b : Bit) (z : Fin d → Bit) (i : Fin d) : Bit :=
  if i ∈ M.val then z i + (if pivot M = i then b - ∑ k ∈ M.val, z k else 0) else 0

theorem xor_shares (M : Term d) (b : Bit) (z : Fin d → Bit) :
    ∑ i ∈ M.val, share M b z i = b := by
  have h : pivot M ∈ M.val := min'_mem _ _
  unfold share
  rw [sum_ite_of_true (fun _ hi => hi), sum_add_distrib, sum_ite_eq, ite_eq_left h]
  abel

theorem mask_shift {M : Term d} {i k : Fin d} (hk : k ∈ M.val) (hi : k ≠ i)
    (b c : Bit) (z : Fin d → Bit) :
    share M b z i = share M c (fun j => z j + if k = j then c - b else 0) i := by
  have he : ∑ j ∈ M.val, (z j + if k = j then c - b else 0) =
      (∑ j ∈ M.val, z j) + (c - b) := by
    rw [sum_add_distrib, sum_ite_eq, ite_eq_left hk]
  have hs : c - ((∑ j ∈ M.val, z j) + (c - b)) = b - ∑ j ∈ M.val, z j := by abel
  simp only [share, he, hs, ite_eq_right hi, add_zero]

variable (D : Finset (Term d)) (symbol : ∀ i, Bit ↪ A i)

def encode (b : Bit) (z : Masks D) : Word A (Slot D) :=
  fun M i => symbol i (share M.val b (z M) i)

def observe (S : Term d) (b : Bit) (z : Masks D) := project S (encode D symbol b z)

theorem recover {S : Term d} (hS : S ∈ D) (b c : Bit) (z w : Masks D)
    (he : observe D symbol S b z = observe D symbol S c w) : b = c := by
  obtain ⟨M, hMS, hmin⟩ := D.exists_le_minimal hS
  let m : Slot D := ⟨M, hmin⟩
  rw [← xor_shares M b (z m), ← xor_shares M c (w m)]
  apply sum_congr rfl
  intro i hi
  exact (symbol i).injective
    (congrFun (congrFun he m) (⟨i, (show M.val ⊆ S.val from hMS) hi⟩ : ↥S.val))

theorem hidden (hD : Upper D) {S : Term d} (hS : S ∉ D) (b c : Bit) (x : View A (Slot D) S) :
    mass (uniform (Masks D)) (observe D symbol S b) x =
      mass (uniform (Masks D)) (observe D symbol S c) x := by
  have missing (m : Slot D) : ∃ k ∈ m.val.val, k ∉ S.val :=
    not_subset.mp fun h => hS (hD m.val m.property.prop S h)
  choose k hk hs using missing
  let shift : Masks D := fun m i => if k m = i then c - b else 0
  apply mass_uniform_perm _ _ (Equiv.addRight shift) _ x
  intro z
  funext m i
  have hki : k m ≠ i.val := fun h => hs m (h.symm ▸ i.property)
  exact congrArg (symbol i.val) (mask_shift (hk m) hki b c (z m))

theorem indicator (hD : Upper D) (hne : D.Nonempty) :
    let X := encode D symbol
    let p := common (uniform (Masks D))
    info p (readL X) (readR X) = 1 ∧
      ∀ S, cutInfo p (readL X) (readR X) S = if S ∈ D then 1 else 0 := by
  constructor
  · obtain ⟨S, hS⟩ := hne
    exact info_recovered _ _ fun b c z w he =>
      recover D symbol hS b c z w (congrArg (project S) he)
  · intro S
    change info (common (uniform (Masks D))) (readL (observe D symbol S))
      (readR (observe D symbol S)) = _
    split
    · exact info_recovered _ _ (recover D symbol ‹S ∈ D›)
    · exact info_hidden _ _ (hidden D symbol hD ‹S ∉ D›)

end Sharing

/-- A genuine cut law on any fixed full product with nontrivial coordinates.
Both halves have exactly one time coordinate per minimal set. -/
theorem indicator_law (A : Fin d → Type) [∀ i, Fintype (A i)] [∀ i, Nontrivial (A i)]
    {D : Finset (Term d)} (hD : Upper D) (hne : D.Nonempty) :
    ∃ (Ω T : Type) (_ : Fintype Ω) (_ : Fintype T) (_ : Nonempty T)
      (p : Law Ω) (Y Z : Ω → Word A T), Fintype.card T = Fintype.card (Sharing.Slot D) ∧
      info p Y Z = 1 ∧ ∀ S, cutInfo p Y Z S = if S ∈ D then 1 else 0 := by
  have h (i : Fin d) : Nonempty (Bit ↪ A i) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin]
      exact Fintype.one_lt_card)
  let symbol (i) := Classical.choice (h i)
  obtain ⟨S, hS⟩ := hne
  obtain ⟨M, _, hM⟩ := D.exists_le_minimal hS
  let T := Sharing.Slot D
  let X := Sharing.encode D symbol
  exact ⟨Bit × Sharing.Masks D × Sharing.Masks D, T, inferInstance, inferInstance, ⟨⟨M, hM⟩⟩,
    common (uniform (Sharing.Masks D)), readL X, readR X, rfl,
    Sharing.indicator D symbol hD ⟨S, hS⟩⟩

#print axioms project_mono
#print axioms cutInfo_mono
#print axioms cutInfo_bounds
#print axioms Sharing.slots_le_generators
#print axioms Sharing.xor_shares
#print axioms Sharing.mask_shift
#print axioms Sharing.recover
#print axioms Sharing.hidden
#print axioms Sharing.indicator
#print axioms indicator_law

end PositiveMultiUser.UpSetCutTest
