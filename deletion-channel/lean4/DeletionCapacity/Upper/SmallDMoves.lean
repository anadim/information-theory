import DeletionCapacity.Upper.BelowFifth.WideCells

/-! Shared 256-lane adjoint and expansion of the compressed terminal
potentials. All routes, including those under reflection, are checked. -/

namespace DeletionCapacity.Upper.SmallD
open BdcUpper BdcUpper.Bulk QuickRows
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000

def mask (h : Nat) : Shuffle.Move :=
  let ones := (2^(192*256)-1)/(2^(384*h)-1)
  let low := (2^(192*h)-1)*ones
  ⟨(h+1)/2, low, low <<< (192*h)⟩

def moves : Shuffle.Plan :=
  [1,2,4,8,16,32,64,128].map mask

theorem valid : Shuffle.Valid 192 7 moves := Shuffle.valid_of_test (by decide +kernel)

def act (keep : Nat) : List Bool → Nat → Nat
  | [], x => x
  | b::l, x =>
    let y := if b then Nat.shiftRight x 24576 else x
    act keep l (Nat.add x (Nat.mul keep
      (Nat.mod (run 192 moves y) (Nat.pow (Nat.pow 2 192) 256))))

theorem act_eq (keep : Nat) (w : List Bool) (x : Nat) :
    act keep w x = Shuffle.calcFast 192 7 1 keep moves w x := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih =>
    rw [act,Shuffle.calcFast,Shuffle.step,ih,run_eq,Nat.one_mul]
    rfl

theorem enc_match {b n : Nat} {f g : Nat → Nat} (h : ∀ i < n, f i = g i) :
    enc b n f = enc b n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [enc,enc,ih fun i hi => h i (by omega),h n (by omega)]

theorem flat (b n c : Nat) :
    enc b n (fun _ => c) = c * enc b n (fun _ => 1) := by
  simpa only [Nat.mul_one,Nat.zero_mul,Nat.add_zero] using
    enc_linear b n c 0 (fun _ => 1) (fun _ => 1)

theorem twice (b n : Nat) (f : Nat → Nat) :
    enc b (2*n) (fun i => f (i/2)) = (1+b)*enc (b^2) n f := by
  induction n with
  | zero => simp [enc]
  | succ n ih =>
    rw [Nat.mul_succ,enc,enc,ih,enc]
    rw [show (2*n+1)/2 = n by omega,show 2*n/2 = n by omega,pow_succ b (2*n),← pow_mul]
    ring

def cmp (a b : Nat) :=
  let m := pack 192 (fun _ => 2^191-1) 32
  decide (Nat.add a (Nat.land (Nat.sub b a) m) = b)

theorem cmp_eq (a b : Nat) : cmp a b = FastRows.compare 192 256 a b := by
  rw [cmp,FastRows.compare,pack_eq]
  rfl

namespace Expand
open BelowFifth.Expansion (follow follow_ok get)

def stage (rev : Bool) (h : Nat) : Shuffle.Move :=
  let ones := (2^(192*256)-1)/(2^(384*h)-1)
  let low := ((2^(32*h)-1)*ones) <<< (if rev then 32*(256-h) else 0)
  ⟨(if rev then 224 else 160)*h, low, low <<< (192*h)⟩

def plan (rev : Bool) : Shuffle.Plan :=
  [1,2,4,8,16,32,64,128].map (stage rev)

def offset (rev : Bool) := if rev then 32*255 else 0
def idx (rev : Bool) (i : Nat) := if rev then 255-i else i

theorem routed (rev : Bool) : allBelow (fun i =>
    follow (plan rev) (offset rev + 192*i) (32*idx rev i)) 256 = true := by
  cases rev <;> decide +kernel

def strip := pack 192 (fun _ => 4294967295) 32

def repack (rev : Bool) (x : Nat) :=
  Nat.land (Nat.shiftRight (run 1 (plan rev) x) (offset rev)) strip

theorem repack_eq (rev : Bool) (x : Nat) :
    repack rev x = enc (2^192) 256 (fun i => get x (idx rev i)) := by
  have strip_eq : strip = enc (2^192) 256 (fun _ => 2^32-1) := by
    rw [strip,pack_eq]
    rfl
  have fits : ∀ i < 256, (fun _ : Nat => 2^32-1) i < 2^192 := by decide +kernel
  have h : repack rev x < (2^192)^256 := by
    apply lt_of_le_of_lt Nat.and_le_right
    rw [strip_eq]
    exact enc_lt _ _ (by positivity) _ fits
  rw [← Nat.mod_eq_of_lt h,← enc_digits]
  apply enc_match
  intro n hn
  have he := follow_ok (plan rev) x _ _ (allBelow_sound _ (routed rev) hn)
  rw [repack,Nat.land_eq,digit_and,strip_eq,digit_enc _ 256 (by positivity) _ fits n hn,
    Nat.and_two_pow_sub_one_eq_mod,digit,Nat.mod_mod_of_dvd _
      (Nat.pow_dvd_pow 2 (by decide : 32 ≤ 192)),← pow_mul,← Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq',← Nat.shiftRight_add]
  simp only [BelowFifth.Expansion.piece,Nat.land_eq,Nat.shiftRight_eq',
    show (4294967295 : Nat) = 2^32-1 by decide,Nat.and_two_pow_sub_one_eq_mod] at he
  exact he

end Expand

end DeletionCapacity.Upper.SmallD
