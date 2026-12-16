import BdcUpper.FoldedBelow22Parts.Base
import DeletionCapacity.Upper.Packed

namespace DeletionCapacity.Upper.High
open BdcUpper FoldedBelow22 FoldedBelow22Bank

private def packing : Packing := ⟨100, 2^40⟩

private theorem shift : ∀ a i, (data.base.obs.put a i).val = (if a then 64 else 0) + i.val / 2 :=
  by decide +kernel

def test (i : ℕ) : Bool :=
  let u := Fin.ofNat 3467 i
  decide (geom u) && packing.test (k := 6) data hv 241659904 (high u)

theorem sound (i : ℕ) (h : test i = true) : cell i := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, packing.test_sound (k := 6) data hv shift hget h.2⟩

end DeletionCapacity.Upper.High
