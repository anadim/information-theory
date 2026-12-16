import DeletionCapacity.Upper.ThreeQuarters.Data

namespace DeletionCapacity.Upper.ThreeQuarters
open BdcUpper

private def get (x i : Nat) := Nat.mod (Nat.shiftRight x (Nat.mul 11 i)) 2048

private def getCost (tbl i : Nat) :=
  Nat.mod (Nat.shiftRight tbl (Nat.mul 40 (Nat.mod i 2048))) 1099511627776

private def val (x i : Nat) :=
  Nat.mod (Nat.shiftRight x (Nat.mul 32 i)) 4294967296

private def choose (r flag i : Nat) : Nat :=
  if Nat.div i 128 == flag then get r (Nat.mod i 128) else 128

private def charge (r flag half col i : Nat) : Nat :=
  Nat.add (Nat.mul 3 (getCost bank.tbl0 (choose r flag i)))
    (Nat.mul 1 (Nat.add (getCost bank.tbl1 (choose r flag (Nat.add half (Nat.div i 2))))
      (getCost col (get cert.q (Nat.div i 2)))))

def quick (i : Nat) : Bool :=
  let u : Fin 3001 := ⟨i%3001, Nat.mod_lt _ (by decide)⟩
  let h := val (values u.val)
  let j := (cert.next u false).2.val
  let k := (cert.next u true).2.val
  decide (cert.geom u) &&
  FastRows.test cert.spec 7 3 1 (cert.raw u) (cert.rest u false)
    (charge (cert.rp u.val false) 0 0 bank.tbl0) (val (values j)) h &&
  FastRows.test cert.spec 7 3 1 (cert.raw u) (cert.rest u true)
    (charge (cert.rp u.val true) 1 128 bank.tbl1) (fun t => val (values k) (Nat.sub 255 t)) h

theorem quick_sound (i : Nat) (ok : quick i = true) : cell i := ok

end DeletionCapacity.Upper.ThreeQuarters
