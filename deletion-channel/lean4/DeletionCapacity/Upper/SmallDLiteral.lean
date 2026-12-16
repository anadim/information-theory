import BdcUpper.FastTrace

/-! Big-endian base-64 numerals without padding. This elaborator returns
only a `Nat` literal; the kernel still checks every certificate inequality. -/

namespace DeletionCapacity.Upper.SmallDLiteral
open Lean

private def decode (c : Nat) : Option Nat :=
  if 65 ≤ c && c ≤ 90 then some (c-65) else
  if 97 ≤ c && c ≤ 122 then some (c-71) else
  if 48 ≤ c && c ≤ 57 then some (c+4) else
  if c == 43 then some 62 else if c == 47 then some 63 else none

elab "bank64% " s:str : term => do
  let mut n := 0
  let mut chunk := 0
  let mut count := 0
  for b in s.getString.toUTF8 do
    let some v := decode b.toNat | throwError "bad base64 digit"
    chunk := (chunk <<< 6) + v
    count := count + 6
    if count == 60 then
      n := (n <<< 60) + chunk
      count := 0
      chunk := 0
  return mkRawNatLit ((n <<< count) + chunk)

end DeletionCapacity.Upper.SmallDLiteral
