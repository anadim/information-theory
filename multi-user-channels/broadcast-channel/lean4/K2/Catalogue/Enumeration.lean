module

public import K2.Catalogue
import K2.PartitionSum

@[expose] public section

/-! A single enumeration works for both branches. The common YES strategy
uses only the mean-square check. One fixed index represents any given
quadratic directory, simultaneously at all repetition lengths. -/

open scoped Classical
noncomputable section

namespace K2.Catalogue

open SubgroupTestValue (SubgroupTestData FiniteAction)
open Printer

set_option synthInstance.maxSize 1536

theorem Printer.family_val (T : SubgroupTestData) (k n : ℕ) :
    (family T k).val n = ((candidate T k).ratGame (accepts T)).val n :=
  PartitionSum.table_val (R := family T k) (candidate T k) (accepts T)
    (ask (number T) _ _).symm (hands (number T) _).symm
    (reply (number T) T _).symm (hands (number T) _).symm (fun _ _ _ _ => rfl) n

theorem enumeration :
    ∃ G : SubgroupTestData → ℕ → RatFreeGame, Computable₂ G ∧
      ∀ T : SubgroupTestData,
        (∀ σ : FiniteAction T.nGen,
          (∀ c ∈ T.challenges, 0 < c.1 → ∀ i, σ.Passes c.2.1 c.2.2 i) →
          ∀ k, (u T.nGen (width T 2) : ℝ)^σ.N ≤ (G T k).val σ.N) ∧
        (∀ C : SourceBook T 2, ∃ k, ∀ n, (G T k).val n = (C.table.ratGame (accepts T)).val n) := by
  refine ⟨family,primrec_family.to_comp,fun T => ⟨?_,?_⟩⟩
  · intro σ hy k
    exact (candidate_yes T σ hy k).trans_eq (family_val T k σ.N).symm
  · intro C
    obtain ⟨k,hk⟩ := candidate_covers C
    exact ⟨k,fun n => by rw [family_val, hk]⟩

#print axioms Printer.family_val
#print axioms enumeration

end K2.Catalogue
