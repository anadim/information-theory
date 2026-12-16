import DeletionCapacity.Upper.BelowFifth.QuickCells

/-! The 512-lane instance. Use primitive shifts on eight lanes at a time,
and expand the 256 keep costs in pairs. The resulting test implies the
original `quick` by exact equalities, including the original carry checks. -/

namespace DeletionCapacity.Upper
open BdcUpper BdcUpper.Bulk

set_option exponentiation.threshold 512

namespace QuickRows

def block (w : Nat) (f : Nat → Nat) (i : Nat) :=
  Nat.add (Nat.add (f i) (Nat.shiftLeft (f (Nat.add i 1)) w))
    (Nat.add (Nat.shiftLeft (f (Nat.add i 2)) (Nat.mul w 2))
      (Nat.add (Nat.shiftLeft (f (Nat.add i 3)) (Nat.mul w 3))
        (Nat.add (Nat.shiftLeft (f (Nat.add i 4)) (Nat.mul w 4))
          (Nat.add (Nat.shiftLeft (f (Nat.add i 5)) (Nat.mul w 5))
            (Nat.add (Nat.shiftLeft (f (Nat.add i 6)) (Nat.mul w 6))
              (Nat.shiftLeft (f (Nat.add i 7)) (Nat.mul w 7)))))))

theorem block_eq (w : Nat) (f : Nat → Nat) (i : Nat) :
    block w f i = enc (2^w) 8 (fun j => f (i+j)) := by
  simp only [block, Nat.add_eq, Nat.mul_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq,
    pow_mul, enc, Nat.add_zero, pow_zero, one_mul, zero_add, pow_one]
  ring

def pack (w : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => Nat.add (pack w f n)
      (Nat.shiftLeft (block w f (Nat.mul 8 n)) (Nat.mul w (Nat.mul 8 n)))

theorem pack_eq (w : Nat) (f : Nat → Nat) (n : Nat) :
    pack w f n = enc (2^w) (8*n) f := by
  induction n with
  | zero => simp [pack, enc]
  | succ n ih =>
    rw [Nat.mul_succ, enc_split, pack, ih, block_eq]
    change _ + (enc _ _ _ <<< (w*(8*n))) = _
    rw [Nat.shiftLeft_eq, pow_mul, Nat.mul_comm (enc ..)]
    rfl

def run (w : Nat) : Shuffle.Plan → Nat → Nat
  | [], x => x
  | m::l, x =>
    let v := run w l x
    Nat.lor (Nat.land v m.stay) (Nat.land (Nat.shiftLeft v (Nat.mul w m.stride)) m.copy)

theorem run_eq (w : Nat) (l : Shuffle.Plan) (x : Nat) :
    run w l x = Shuffle.run w l x := by
  induction l with
  | nil => rfl
  | cons m l ih => rw [run, Shuffle.run, ih]; rfl

def applyWord (s : FastRows.Spec) : List Bool → Nat → Nat
  | [], x => x
  | a::l, x =>
    let y := if a then Nat.shiftRight x (Nat.mul s.width 256) else x
    applyWord s l (Nat.add (Nat.mul 4 x)
      (Nat.mod (run s.width s.moves y) (Nat.pow (Nat.pow 2 s.width) 512)))

theorem calc_eq (s : FastRows.Spec) (l : List Bool) (x : Nat) :
    applyWord s l x = Shuffle.calcFast s.width 8 4 1 s.moves l x := by
  induction l generalizing x with
  | nil => rfl
  | cons m l ih =>
    rw [applyWord, Shuffle.calcFast, Shuffle.step]
    rw [ih, run_eq, one_mul]
    rfl

def test (s : FastRows.Spec) (x y : List Bool) (f : Nat) (g h : Nat → Nat) : Bool :=
  let b := 2^s.width
  let dx := 5^x.length
  let dy := 5^y.length
  let dc := 5^(x.length+1)
  let z := 5^(x.length+1-y.length)
  let c := dx*s.bias + dc*s.target
  let a := applyWord s x f
  let v := applyWord s y (pack s.width g 64)
  decide (z*dy = dc ∧ dx*s.limit < b ∧ dy*s.limit < b ∧
    dx*s.limit + z*(dy*s.limit) + b/2 < b ∧ c + dc*s.limit < b) &&
  FastRows.compare s.width 512 (a + z*v)
    (c * pack s.width (fun _ => 1) 64 + dc * pack s.width h 64)

theorem test_eq (s : FastRows.Spec) (x y : List Bool) (f g h : Nat → Nat) :
    test s x y (enc (2^s.width) 512 f) g h = FastRows.test s 8 4 1 x y f g h := by
  have rep (c : Nat) : c * enc (2^s.width) 512 (fun _ => 1) =
      enc (2^s.width) 512 (fun _ => c) := by
    simpa only [Nat.mul_one, Nat.zero_mul, Nat.add_zero] using
      (enc_linear (2^s.width) 512 c 0 (fun _ => 1) (fun _ => 1)).symm
  simp only [test, pack_eq, calc_eq, show 8*64 = 512 by decide, rep]
  rfl

end QuickRows

namespace BelowFifth
open QuickRows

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

private theorem divNat (m n : ℕ) : Nat.div m n = m/n := rfl
private theorem modNat (m n : ℕ) : Nat.mod m n = m%n := rfl

private theorem enc_match {b n : Nat} {f g : Nat → Nat} (h : ∀ i < n, f i = g i) :
    enc b n f = enc b n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [enc, enc, ih fun i hi => h i (by omega), h n (by omega)]

private theorem expand (b n : Nat) (f : Nat → Nat) :
    enc b (2*n) (fun i => f (i/2)) = (1+b)*enc (b^2) n f := by
  induction n with
  | zero => simp [enc]
  | succ n ih =>
    rw [Nat.mul_succ, enc, enc, ih, enc]
    rw [show (2*n+1)/2 = n by omega, show 2*n/2 = n by omega, pow_succ b (2*n), ← pow_mul]
    ring

private theorem flat (w n c : Nat) :
    enc (2^w) n (fun _ => c) = c * enc (2^w) n (fun _ => 1) := by
  simpa only [Nat.mul_one, Nat.zero_mul, Nat.add_zero] using
    enc_linear (2^w) n c 0 (fun _ => 1) (fun _ => 1)

private def lookupCost (tbl r i : Nat) :=
  Nat.land (Nat.shiftRight tbl (Nat.mul 40 (Nat.land (Nat.shiftRight r (Nat.mul 12 i)) 4095)))
    1099511627775

private theorem lookupCost_eq (tbl r i : Nat) :
    lookupCost tbl r i = getCost tbl (get r i) := by
  change (tbl >>> (40*((r >>> (12*i)) &&& (2^12-1)))) &&& (2^40-1) =
    (tbl >>> (40*((r >>> (12*i)) % 2^12 % 2^12))) % 2^40
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

private def packedCharge (w r : Nat) (b : Bool) (col : Nat) :=
  let base := Nat.pow 2 w
  let fill := Nat.mul (getCost bank.tbl0 256) (pack w (fun _ => 1) 32)
  let active := pack w (lookupCost bank.tbl0 r) 32
  let del := if b then Nat.add fill (Nat.shiftLeft active (Nat.mul w 256))
    else Nat.add active (Nat.shiftLeft fill (Nat.mul w 256))
  let keep := Nat.add (pack (2*w) (lookupCost bank.tbl1 r) 32)
    (pack (2*w) (lookupCost col cert.q) 32)
  Nat.add (Nat.mul 4 del) (Nat.mul (Nat.add 1 base) keep)

private theorem packedCharge_eq (w r : Nat) (b : Bool) (col : Nat) :
    packedCharge w r b col = enc (2^w) 512 (charge r b.toNat (if b then 256 else 0) col) := by
  let F := fun i => getCost bank.tbl0 (choose r b.toNat i)
  let G := fun i => lookupCost bank.tbl1 r i + lookupCost col cert.q i
  have eq : enc (2^w) 512 (charge r b.toNat (if b then 256 else 0) col) =
      4 * enc (2^w) 512 F + (1+2^w)*enc ((2^w)^2) 256 G := by
    rw [← expand (2^w) 256, ← one_mul (enc (2^w) (2*256) (fun i => G (i/2))), ← enc_linear]
    apply enc_match
    intro i hi
    simp only [charge, F, G, lookupCost_eq, Nat.add_eq, Nat.mul_eq, divNat,
      Nat.one_mul, choose, modNat]
    cases b <;> simp [show i/2/256 = 0 by omega, show (256+i/2)/256 = 1 by omega,
      show (256+i/2)%256 = i/2 by omega, show i/2%256 = i/2 by omega]
  have keep :
      enc ((2^w)^2) 256 G = enc ((2^w)^2) 256 (lookupCost bank.tbl1 r) +
        enc ((2^w)^2) 256 (lookupCost col cert.q) := by
    simpa only [G, one_mul] using enc_linear ((2^w)^2) 256 1 1
      (lookupCost bank.tbl1 r) (lookupCost col cert.q)
  rw [eq, keep, show 512 = 256+256 by decide, enc_split (2^w) 256 256 F]
  have lo : enc (2^w) 256 F = enc (2^w) 256
      (if b then fun _ => getCost bank.tbl0 256 else lookupCost bank.tbl0 r) := by
    apply enc_match
    intro i hi
    cases b <;> simp [F, choose, divNat, modNat, hi, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, lookupCost_eq]
  have hi : enc (2^w) 256 (fun i => F (256+i)) = enc (2^w) 256
      (if b then lookupCost bank.tbl0 r else fun _ => getCost bank.tbl0 256) := by
    apply enc_match
    intro i hi
    cases b <;> simp [F, choose, divNat, modNat, show (256+i)/256 = 1 by omega,
      show (256+i)%256 = i by omega, lookupCost_eq]
  rw [lo, hi]
  cases b <;>
    simp only [packedCharge, pack_eq, Nat.add_eq, Nat.mul_eq, Nat.pow_eq, Nat.shiftLeft_eq',
      Nat.shiftLeft_eq, Bool.false_eq_true, ite_false, ite_true, flat w 256 (getCost bank.tbl0 256),
      show 8 * 32 = 256 by decide, Nat.mul_comm 2 w, pow_mul] <;> ring

def packed (i : Nat) : Bool :=
  let u : Fin 6500 := ⟨i%6500, Nat.mod_lt _ (by decide)⟩
  let h := val (values u.val)
  let j := (cert.next u false).2.val
  let k := (cert.next u true).2.val
  decide (cert.geom u) &&
  QuickRows.test cert.spec (cert.raw u) (cert.rest u false)
    (packedCharge cert.spec.width (cert.rp u.val false) false bank.tbl0) (val (values j)) h &&
  QuickRows.test cert.spec (cert.raw u) (cert.rest u true)
    (packedCharge cert.spec.width (cert.rp u.val true) true bank.tbl1)
    (fun t => val (values k) (Nat.sub 511 t)) h

theorem packed_sound (i : Nat) (ok : packed i = true) : cell i := by
  simp only [packed, packedCharge_eq, QuickRows.test_eq] at ok
  exact quick_sound i ok

end BelowFifth
end DeletionCapacity.Upper
