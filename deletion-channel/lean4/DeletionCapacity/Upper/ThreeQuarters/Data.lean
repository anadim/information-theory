import DeletionCapacity.Upper.ThreeQuarters.Codes
import DeletionCapacity.Upper.ThreeQuarters.Geometry
import DeletionCapacity.Upper.ThreeQuarters.Table0
import DeletionCapacity.Upper.ThreeQuarters.Table1
import DeletionCapacity.Upper.ThreeQuarters.Table2
import DeletionCapacity.Upper.ThreeQuarters.Table3
import DeletionCapacity.Upper.ThreeQuarters.Table4
import DeletionCapacity.Upper.ThreeQuarters.Table5
import DeletionCapacity.Upper.ThreeQuarters.Table6
import DeletionCapacity.Upper.ThreeQuarters.Table7
import DeletionCapacity.Upper.ThreeQuarters.Table8
import DeletionCapacity.Upper.ThreeQuarters.Table9
import DeletionCapacity.Upper.ThreeQuarters.Table10
import DeletionCapacity.Upper.ThreeQuarters.Table11

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.ThreeQuarters
open BdcUpper BDCFormal

def values (i : Nat) : Nat := (if i/256 < 6 then (if i/256 < 3 then (if i/256 < 1 then block0 i else (if i/256 < 2 then block1 i else block2 i)) else (if i/256 < 4 then block3 i else (if i/256 < 5 then block4 i else block5 i))) else (if i/256 < 9 then (if i/256 < 7 then block6 i else (if i/256 < 8 then block7 i else block8 i)) else (if i/256 < 10 then block9 i else (if i/256 < 11 then block10 i else block11 i))))
def cert : Trie 7 3001 1073741824 where
  grid := ⟨3, 1, by decide +kernel, by decide +kernel, log0, log1, by decide +kernel, by decide +kernel⟩
  bank := bank
  spec := ⟨136, moves, 2^48, 2415211054, 38837405⟩
  q := 0xfe1f83e87c0f61e83c8780ee1d83a8740e61c8388700de1b83686c0d61a8348680ce198328640c6188308600be1782e85c0b61682c8580ae1582a8540a61482885009e1382684c0961282484808e118228440861082084007e0f81e83c0760e81c83806e0d81a8340660c81883005e0b81682c0560a81482804e098128240460881082003e0780e81c0360680c81802e0580a8140260480881001e0380680c0160280480800e0180280400600800800
  miss := 128
  hp := values
  rp i b := (values i) >>> (8192 + (if b then 1408 else 0))
  raw i := digits (depth i.val) (rawCode i.val)
  idx := lookup
  next i a := (a, Fin.ofNat 3001 (if a then succ1 i.val else succ0 i.val))
  init := ⟨0, by decide +kernel⟩
  depth := 40

theorem ready : cert.Ready where
  pos := by decide +kernel
  costs := costs
  copy := valid
  initial := by decide +kernel
  offset := by decide +kernel
  limV := by decide +kernel
  limC := by decide +kernel
  put := by decide +kernel
  out := by decide +kernel

def cell (i : Nat) : Prop := cert.test i = true
theorem sound (i : Nat) (ok : cert.test i = true) : cell i := ok

end DeletionCapacity.Upper.ThreeQuarters
