module

public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card

-- Keep PFR private: its probability declarations overlap with full Mathlib.
-- Files combining this theorem with MIPRE must also start with `module`.
import PFR.Main

public section

open scoped Pointwise

namespace K2

/-- Binary polynomial Freiman-Ruzsa in the form used by Broadcast core, section 4.1. -/
theorem binaryPFR {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]
    {A : Set G} {K : ℝ} (hne : A.Nonempty) (hfin : A.Finite)
    (hd : (A + A).ncard ≤ K * A.ncard) :
    ∃ (H : Submodule (ZMod 2) G) (c : Set G), c.Finite ∧ (H : Set G).Finite ∧
      (c.ncard : ℝ) ≤ 2 * K ^ 12 ∧ (H : Set G).ncard ≤ A.ncard ∧ A ⊆ c + H := by
  obtain ⟨H, c, hc, hH, hcard, hsize, hcover⟩ := PFR_conjecture' hne hfin hd
  refine ⟨H, c, hc, hH, ?_, hsize, hcover⟩
  simpa only [Nat.card_coe_set_eq, Real.rpow_ofNat] using hcard.le

/-- The group formulation does not require a chosen vector space structure. -/
theorem binaryPFR_addSubgroup {G : Type*} [AddCommGroup G] (h2 : ∀ x : G, 2 • x = 0)
    {A : Set G} {K : ℝ} (hne : A.Nonempty) (hfin : A.Finite)
    (hd : (A + A).ncard ≤ K * A.ncard) :
    ∃ (H : AddSubgroup G) (c : Set G), c.Finite ∧ (H : Set G).Finite ∧
      (c.ncard : ℝ) ≤ 2 * K ^ 12 ∧ (H : Set G).ncard ≤ A.ncard ∧ A ⊆ c + H := by
  let : Module (ZMod 2) G := AddCommGroup.zmodModule h2
  obtain ⟨H, c, hc, hH, hcard, hsize, hcover⟩ := binaryPFR hne hfin hd
  exact ⟨H.toAddSubgroup, c, hc, hH, hcard, hsize, hcover⟩

end K2

/-- info: 'K2.binaryPFR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms K2.binaryPFR

/-- info: 'K2.binaryPFR_addSubgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms K2.binaryPFR_addSubgroup

end
