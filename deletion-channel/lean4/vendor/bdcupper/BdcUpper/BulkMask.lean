import BdcUpper.TailBulk

namespace BdcUpper
open Bulk

theorem Bulk.digit_testBit (w x i j : Nat) :
    (digit (2^w) x i).testBit j = (decide (j<w) && x.testBit (w*i+j)) := by
  simp [digit, ← pow_mul, ← Nat.shiftRight_eq_div_pow, Nat.testBit_mod_two_pow]

theorem Bulk.digit_and (w x y i : Nat) :
    digit (2^w) (x &&& y) i = (digit (2^w) x i &&& digit (2^w) y i) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [digit_testBit, Nat.testBit_and]
  cases decide (j<w) <;> simp

theorem BulkInput.limit_by_mask {N : Nat} (s : BulkInput) (h : s.limit < s.radix)
    (ok : s.digits &&& enc s.radix N (fun _ => s.limit) = s.digits)
    (i : Fin N) : digit s.radix s.digits i.val ≤ s.limit := by
  have hl := congrArg (fun x => digit s.radix x i.val) ok
  change digit (2^s.width) (s.digits &&& enc s.radix N (fun _ => s.limit)) i.val =
    digit (2^s.width) s.digits i.val at hl
  rw [digit_and] at hl
  change digit s.radix s.digits i.val &&& digit s.radix (enc s.radix N (fun _ => s.limit)) i.val =
    digit s.radix s.digits i.val at hl
  rw [show digit s.radix (enc s.radix N (fun _ => s.limit)) i.val = s.limit from
    digit_enc s.radix N (pow_pos (by decide : 0<2) _) _ (fun _ _ => h) i.val i.isLt] at hl
  calc
    _ = _ := hl.symm
    _ ≤ _ := Nat.and_le_right

end BdcUpper
