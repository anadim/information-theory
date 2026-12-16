import DeletionCapacity.Upper.SmallDCells
import DeletionCapacity.Upper.SmallD05Codes
import DeletionCapacity.Upper.SmallD05Table0
import DeletionCapacity.Upper.SmallD05Table1
import DeletionCapacity.Upper.SmallD05Table2
import DeletionCapacity.Upper.SmallD05Table3
import DeletionCapacity.Upper.SmallD05Table4
import DeletionCapacity.Upper.SmallD05Table5

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000
noncomputable section
namespace DeletionCapacity.Upper.SmallD05
open BdcUpper BDCFormal

open SmallD
def values (i : Nat) := (if i/384 < 3 then (if i/384 < 1 then block0 i else (if i/384 < 2 then block1 i else block2 i)) else (if i/384 < 4 then block3 i else (if i/384 < 5 then block4 i else block5 i)))
def grid : Grid 1073741824 := ⟨1, 19, by decide, by decide, log0, log1, by decide +kernel, by decide +kernel⟩
def input : SmallD.Data := ⟨19, 4263082380, 546699004, bank.tbl0, bank.tbl1, 0x7f07e07d07c07b07a07907807707607507407307207107006f06e06d06c06b06a06906806706606506406306206106005f05e05d05c05b05a05905805705605505405305205105004f04e04d04c04b04a04904804704604504404304204104003f03e03d03c03b03a03903803703603503403303203103002f02e02d02c02b02a02902802702602502402302202102001f01e01d01c01b01a01901801701601501401301201101000f00e00d00c00b00a009008007006005004003002001000, values⟩
def cert := input.trie grid
theorem ready : cert.Ready where
  pos := by decide
  costs := costs
  copy := SmallD.valid
  initial := by decide +kernel
  offset := by decide +kernel
  limV := by decide +kernel
  limC := by decide +kernel
  put := by decide +kernel
  out := by decide +kernel

def cell (i : Nat) : Prop := cert.test i = true
theorem sound (i : Nat) (ok : input.wide grid i = true) : cell i :=
  input.wide_sound grid rfl rfl i ok

end DeletionCapacity.Upper.SmallD05
