import DeletionCapacity.Upper.BelowFifth.Codes
import DeletionCapacity.Upper.BelowFifth.Geometry
import DeletionCapacity.Upper.BelowFifth.Table0
import DeletionCapacity.Upper.BelowFifth.Table1
import DeletionCapacity.Upper.BelowFifth.Table2
import DeletionCapacity.Upper.BelowFifth.Table3
import DeletionCapacity.Upper.BelowFifth.Table4
import DeletionCapacity.Upper.BelowFifth.Table5
import DeletionCapacity.Upper.BelowFifth.Table6
import DeletionCapacity.Upper.BelowFifth.Table7
import DeletionCapacity.Upper.BelowFifth.Table8
import DeletionCapacity.Upper.BelowFifth.Table9
import DeletionCapacity.Upper.BelowFifth.Table10
import DeletionCapacity.Upper.BelowFifth.Table11
import DeletionCapacity.Upper.BelowFifth.Table12
import DeletionCapacity.Upper.BelowFifth.Table13
import DeletionCapacity.Upper.BelowFifth.Table14
import DeletionCapacity.Upper.BelowFifth.Table15
import DeletionCapacity.Upper.BelowFifth.Table16
import DeletionCapacity.Upper.BelowFifth.Table17
import DeletionCapacity.Upper.BelowFifth.Table18
import DeletionCapacity.Upper.BelowFifth.Table19
import DeletionCapacity.Upper.BelowFifth.Table20
import DeletionCapacity.Upper.BelowFifth.Table21
import DeletionCapacity.Upper.BelowFifth.Table22
import DeletionCapacity.Upper.BelowFifth.Table23
import DeletionCapacity.Upper.BelowFifth.Table24
import DeletionCapacity.Upper.BelowFifth.Table25

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
noncomputable section
namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BDCFormal

def values (i : Nat) : Nat := (if i/256 < 13 then (if i/256 < 6 then (if i/256 < 3 then (if i/256 < 1 then block0 i else (if i/256 < 2 then block1 i else block2 i)) else (if i/256 < 4 then block3 i else (if i/256 < 5 then block4 i else block5 i))) else (if i/256 < 9 then (if i/256 < 7 then block6 i else (if i/256 < 8 then block7 i else block8 i)) else (if i/256 < 11 then (if i/256 < 10 then block9 i else block10 i) else (if i/256 < 12 then block11 i else block12 i)))) else (if i/256 < 19 then (if i/256 < 16 then (if i/256 < 14 then block13 i else (if i/256 < 15 then block14 i else block15 i)) else (if i/256 < 17 then block16 i else (if i/256 < 18 then block17 i else block18 i))) else (if i/256 < 22 then (if i/256 < 20 then block19 i else (if i/256 < 21 then block20 i else block21 i)) else (if i/256 < 24 then (if i/256 < 23 then block22 i else block23 i) else (if i/256 < 25 then block24 i else block25 i)))))
def cert : Trie 8 6500 1073741824 where
  grid := ⟨4, 1, by decide +kernel, by decide +kernel, log0, log1, by decide +kernel, by decide +kernel⟩
  bank := bank
  spec := ⟨152, moves, 2^48, 2686515051, 29695720⟩
  q := 0xff0fe0fd0fc0fb0fa0f90f80f70f60f50f40f30f20f10f00ef0ee0ed0ec0eb0ea0e90e80e70e60e50e40e30e20e10e00df0de0dd0dc0db0da0d90d80d70d60d50d40d30d20d10d00cf0ce0cd0cc0cb0ca0c90c80c70c60c50c40c30c20c10c00bf0be0bd0bc0bb0ba0b90b80b70b60b50b40b30b20b10b00af0ae0ad0ac0ab0aa0a90a80a70a60a50a40a30a20a10a009f09e09d09c09b09a09909809709609509409309209109008f08e08d08c08b08a08908808708608508408308208108007f07e07d07c07b07a07907807707607507407307207107006f06e06d06c06b06a06906806706606506406306206106005f05e05d05c05b05a05905805705605505405305205105004f04e04d04c04b04a04904804704604504404304204104003f03e03d03c03b03a03903803703603503403303203103002f02e02d02c02b02a02902802702602502402302202102001f01e01d01c01b01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001000
  miss := 256
  hp := values
  rp i b := (values i) >>> (16384 + (if b then 3072 else 0))
  raw i := digits (depth i.val) (rawCode i.val)
  idx := lookup
  next i a := (a, Fin.ofNat 6500 (if a then succ1 i.val else succ0 i.val))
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

end DeletionCapacity.Upper.BelowFifth
