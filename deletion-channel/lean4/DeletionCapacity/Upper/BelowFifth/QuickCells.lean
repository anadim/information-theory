import DeletionCapacity.Upper.BelowFifth.Data

namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper

private def get (x i : Nat) := Nat.mod (Nat.shiftRight x (Nat.mul 12 i)) 4096

private def getCost (tbl i : Nat) :=
  Nat.mod (Nat.shiftRight tbl (Nat.mul 40 (Nat.mod i 4096))) 1099511627776

private def val (x i : Nat) :=
  Nat.mod (Nat.shiftRight x (Nat.mul 32 i)) 4294967296

private def choose (r flag i : Nat) : Nat :=
  if Nat.div i 256 == flag then get r (Nat.mod i 256) else 256

private def charge (r flag half col i : Nat) : Nat :=
  Nat.add (Nat.mul 4 (getCost bank.tbl0 (choose r flag i)))
    (Nat.mul 1 (Nat.add (getCost bank.tbl1 (choose r flag (Nat.add half (Nat.div i 2))))
      (getCost col (get cert.q (Nat.div i 2)))))

def quick (i : Nat) : Bool :=
  let u : Fin 6500 := ⟨i%6500, Nat.mod_lt _ (by decide)⟩
  let h := val (values u.val)
  let j := (cert.next u false).2.val
  let k := (cert.next u true).2.val
  decide (cert.geom u) &&
  FastRows.test cert.spec 8 4 1 (cert.raw u) (cert.rest u false)
    (charge (cert.rp u.val false) 0 0 bank.tbl0) (val (values j)) h &&
  FastRows.test cert.spec 8 4 1 (cert.raw u) (cert.rest u true)
    (charge (cert.rp u.val true) 1 256 bank.tbl1) (fun t => val (values k) (Nat.sub 511 t)) h

theorem quick_sound (i : Nat) (ok : quick i = true) : cell i := ok

end DeletionCapacity.Upper.BelowFifth
