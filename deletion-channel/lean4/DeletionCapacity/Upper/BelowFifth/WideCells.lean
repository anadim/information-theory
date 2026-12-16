import DeletionCapacity.Upper.BelowFifth.PackedCells

/-! Repack the 32-bit potentials without an individual division per lane.
The finite tests follow every interval back through the nine masked shifts,
including the reversed order used on a change of colour. -/

namespace DeletionCapacity.Upper.BelowFifth
open BdcUpper BdcUpper.Bulk

set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000

namespace Expansion

def piece (x i : Nat) := Nat.land (Nat.shiftRight x i) 4294967295

theorem piece_and (x y i : Nat) :
    piece (x &&& y) i = piece x i &&& piece y i := by
  simp only [piece, Nat.land_eq, Nat.shiftRight_eq', Nat.shiftRight_and_distrib]
  rw [Nat.and_assoc, Nat.and_assoc, ← Nat.and_assoc (4294967295 : Nat),
    Nat.and_comm (4294967295 : Nat), Nat.and_assoc, Nat.and_self]

theorem piece_or (x y i : Nat) :
    piece (x ||| y) i = piece x i ||| piece y i := by
  simp only [piece, Nat.land_eq, Nat.shiftRight_eq', Nat.shiftRight_or_distrib, Nat.and_or_distrib_right]

theorem piece_slide (x i s : Nat) (h : s ≤ i) :
    piece (x <<< s) i = piece x (i-s) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [piece, Nat.shiftRight_eq', Nat.shiftRight_add, Nat.add_sub_cancel_left]
  rw [show (x <<< s) >>> s = x by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mul_div_cancel _ (by positivity)]]

def follow : Shuffle.Plan → Nat → Nat → Bool
  | [], i, j => i == j
  | m::l, i, j =>
    if piece m.stay i == 4294967295 && piece m.copy i == 0 then follow l i j
    else if piece m.stay i == 0 && piece m.copy i == 4294967295 && m.stride ≤ i then
      follow l (i-m.stride) j
    else false

theorem follow_ok (l : Shuffle.Plan) (x i j : Nat) (ok : follow l i j = true) :
    piece (QuickRows.run 1 l x) i = piece x j := by
  rw [QuickRows.run_eq]
  have all (a k : Nat) : piece a k &&& 4294967295 = piece a k := by
    simp only [piece, Nat.land_eq, Nat.and_assoc, Nat.and_self]
  induction l generalizing i with
  | nil =>
    simp only [follow, beq_iff_eq] at ok
    rw [ok, Shuffle.run]
  | cons m l ih =>
    simp only [follow, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    rw [Shuffle.run]
    simp only [piece_or, piece_and, Nat.one_mul]
    split at ok
    next h => rw [h.1, h.2, all, Nat.and_zero, Nat.or_zero, ih _ ok]
    next =>
      split at ok
      next h =>
        rw [h.1.1, h.1.2, Nat.and_zero, Nat.zero_or, all, piece_slide _ _ _ h.2, ih _ ok]
      next => contradiction

def mask (rev : Bool) (h : Nat) : Shuffle.Move :=
  let ones := (2^(152*512)-1)/(2^(304*h)-1)
  let low := ((2^(32*h)-1)*ones) <<< (if rev then 32*(512-h) else 0)
  ⟨(if rev then 184 else 120)*h, low, low <<< (152*h)⟩

def moves (rev : Bool) : Shuffle.Plan :=
  [1,2,4,8,16,32,64,128,256].map (mask rev)

def off (rev : Bool) := if rev then 32*511 else 0
def atIndex (rev : Bool) (i : Nat) := if rev then 511-i else i

theorem routed (rev : Bool) : allBelow (fun i =>
    follow (moves rev) (off rev + 152*i) (32*atIndex rev i)) 512 = true := by
  cases rev <;> decide +kernel

def strip := QuickRows.pack 152 (fun _ => 4294967295) 64

def repack (rev : Bool) (x : Nat) :=
  Nat.land (Nat.shiftRight (QuickRows.run 1 (moves rev) x) (off rev)) strip

def get (x i : Nat) := Nat.mod (Nat.shiftRight x (Nat.mul 32 i)) 4294967296

theorem repack_eq (rev : Bool) (x : Nat) :
    repack rev x = enc (2^152) 512 (fun i => get x (atIndex rev i)) := by
  have strip_eq : strip = enc (2^152) 512 (fun _ => 2^32-1) := by
    rw [strip, QuickRows.pack_eq]
    rfl
  have fits : ∀ i < 512, (fun _ : Nat => 2^32-1) i < 2^152 := by decide +kernel
  have h : repack rev x < (2^152)^512 := by
    apply lt_of_le_of_lt Nat.and_le_right
    rw [strip_eq]
    exact enc_lt _ _ (by positivity) _ fits
  have e (n : Nat) (hn : n ≤ 512) :
      enc (2^152) n (digit (2^152) (repack rev x)) =
        enc (2^152) n (fun i => get x (atIndex rev i)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [enc, enc, ih (by omega)]
      congr 2
      have he := follow_ok (moves rev) x _ _ (allBelow_sound _ (routed rev) hn)
      rw [repack, Nat.land_eq, digit_and, strip_eq, digit_enc _ 512 (by positivity) _ fits n hn]
      rw [Nat.and_two_pow_sub_one_eq_mod, digit, Nat.mod_mod_of_dvd _
        (Nat.pow_dvd_pow 2 (by decide : 32 ≤ 152)), ← pow_mul, ← Nat.shiftRight_eq_div_pow,
        Nat.shiftRight_eq', ← Nat.shiftRight_add]
      simp only [piece, Nat.land_eq, Nat.shiftRight_eq', show (4294967295 : Nat) = 2^32-1 by decide,
        Nat.and_two_pow_sub_one_eq_mod] at he
      exact he
  simpa only [enc_digits, Nat.mod_eq_of_lt h] using e 512 le_rfl

end Expansion

open QuickRows Expansion

private def cmp (a b : Nat) :=
  let m := pack 152 (fun _ => 2^151 - 1) 64
  decide (Nat.add a (Nat.land (Nat.sub b a) m) = b)

private theorem cmp_eq (a b : Nat) : cmp a b = FastRows.compare 152 512 a b := by
  rw [cmp, FastRows.compare, pack_eq]
  rfl

private def fastRow (x y : List Bool) (f : Nat) (rev : Bool) (g h : Nat) : Bool :=
  let s := cert.spec
  let b := 2^s.width
  let dx := 5^x.length
  let dy := 5^y.length
  let dc := 5^(x.length+1)
  let z := 5^(x.length+1-y.length)
  let c := dx*s.bias + dc*s.target
  let a := applyWord s x f
  let v := applyWord s y (repack rev g)
  decide (z*dy = dc ∧ dx*s.limit < b ∧ dy*s.limit < b ∧
    dx*s.limit + z*(dy*s.limit) + b/2 < b ∧ c + dc*s.limit < b) &&
  cmp (a + z*v) (c * pack s.width (fun _ => 1) 64 + dc * repack false h)

private theorem fastRow_eq (x y : List Bool) (f : Nat) (rev : Bool) (g h : Nat) :
    fastRow x y f rev g h = QuickRows.test cert.spec x y f
      (fun i => Expansion.get g (atIndex rev i)) (Expansion.get h) := by
  simp only [fastRow, QuickRows.test, cmp_eq, repack_eq, pack_eq]
  rfl

private def lookupCost (tbl r i : Nat) :=
  Nat.land (Nat.shiftRight tbl (Nat.mul 40 (Nat.land (Nat.shiftRight r (Nat.mul 12 i)) 4095)))
    1099511627775

private def packedCharge (w r : Nat) (b : Bool) (col : Nat) :=
  let base := Nat.pow 2 w
  let fill := Nat.mul ((bank.tbl0 >>> 10240) % 1099511627776) (pack w (fun _ => 1) 32)
  let active := pack w (lookupCost bank.tbl0 r) 32
  let del := if b then Nat.add fill (Nat.shiftLeft active (Nat.mul w 256))
    else Nat.add active (Nat.shiftLeft fill (Nat.mul w 256))
  let keep := Nat.add (pack (2*w) (lookupCost bank.tbl1 r) 32)
    (pack (2*w) (lookupCost col cert.q) 32)
  Nat.add (Nat.mul 4 del) (Nat.mul (Nat.add 1 base) keep)

def wide (i : Nat) : Bool :=
  let u : Fin 6500 := ⟨i%6500, Nat.mod_lt _ (by decide)⟩
  let j := (cert.next u false).2.val
  let k := (cert.next u true).2.val
  decide (cert.geom u) &&
  fastRow (cert.raw u) (cert.rest u false)
    (packedCharge cert.spec.width (cert.rp u.val false) false bank.tbl0)
    false (values j) (values u.val) &&
  fastRow (cert.raw u) (cert.rest u true)
    (packedCharge cert.spec.width (cert.rp u.val true) true bank.tbl1)
    true (values k) (values u.val)

theorem wide_sound (i : Nat) (ok : wide i = true) : cell i := by
  simp only [wide, fastRow_eq] at ok
  exact packed_sound i ok

end DeletionCapacity.Upper.BelowFifth
