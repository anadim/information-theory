import DeletionCapacity.Upper.SmallDMoves

/-! Each large-bank terminal price is shared by 32 consecutive registers.
The posterior and action charges are still tested on all 4096 registers. -/

namespace DeletionCapacity.Upper.SmallDSharp
open BdcUpper BdcUpper.Bulk QuickRows
open SmallD (enc_match flat)
open BelowFifth.Expansion (get)
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000

def ones (n : Nat) := ((2^192)^n-1)/(2^192-1)

theorem ones_eq (n : Nat) : ones n = enc (2^192) n (fun _ => 1) := by
  let b := 2^192
  have hb : 1 < b := by decide
  have h : enc b n (fun _ => 1) * (b-1) + 1 = b^n := by
    induction n with
    | zero => simp [enc]
    | succ n ih =>
      rw [enc,mul_one,add_mul,add_right_comm,ih,add_comm,← mul_add_one,
        Nat.sub_add_cancel hb.le,pow_succ]
  change (b^n-1)/(b-1) = _
  rw [← h,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by omega)]

private theorem repeated (b k n : Nat) (hk : 0 < k) (f : Nat → Nat) :
    enc b (k*n) (fun i => f (i/k)) = enc (b^k) n f * enc b k (fun _ => 1) := by
  induction n with
  | zero => simp [enc]
  | succ n ih =>
    have h : enc b k (fun i => f ((k*n+i)/k)) = enc b k (fun _ => f n) := by
      apply enc_match
      intro i hi
      rw [Nat.mul_add_div hk,Nat.div_eq_of_lt hi,Nat.add_zero]
    rw [Nat.mul_succ,enc_split,ih,h,flat _ _ (f n),enc,← pow_mul]
    ring

def inflated (x : Nat) := enc (2^32) 4096 (fun i => get x (i/32))

def value (rev : Bool) (x i : Nat) := lane 32 (inflated x) (if rev then 4095-i else i)

def repack (rev : Bool) (x : Nat) :=
  Nat.mul (pack 6144 (fun j => get x (if rev then 127-j else j)) 16) (ones 32)

theorem repack_eq (rev : Bool) (x : Nat) :
    repack rev x = enc (2^192) 4096 (value rev x) := by
  have read (i : Nat) (hi : i < 4096) : lane 32 (inflated x) i = get x (i/32) := by
    rw [lane,Nat.shiftRight_eq_div_pow,pow_mul]
    exact digit_enc (2^32) 4096 (by positivity) (fun j => get x (j/32))
      (fun _ _ => Nat.mod_lt _ (by decide : 0 < 4294967296)) i hi
  rw [repack, Nat.mul_eq, pack_eq, ones_eq, show 8*16 = 128 by decide,
    show (2:Nat)^6144 = (2^192)^32 from (pow_mul _ 192 32),← repeated _ 32 128 (by decide)]
  apply enc_match
  intro i hi
  rw [value,read _ (by split <;> omega)]
  cases rev <;> simp [show (4095-i)/32 = 127-i/32 by omega]

def mask (h : Nat) : Shuffle.Move :=
  let lo := ((2^(192*4096)-1)/(2^(384*h)-1))*(2^(192*h)-1)
  ⟨(h+1)/2,lo,lo <<< (192*h)⟩

def moves : Shuffle.Plan := [1,2,4,8,16,32,64,128,256,512,1024,2048].map mask

private def slot (x i : Nat) := Nat.land (Nat.shiftRight x (Nat.mul 192 i)) (2^192-1)

private def route : Shuffle.Plan → Nat → Option Nat
  | [], i => some i
  | m::l, i =>
    let a := slot m.stay i
    let b := slot m.copy i
    if a = 2^192-1 ∧ b = 0 then route l i
    else if a = 0 ∧ b = 2^192-1 ∧ m.stride ≤ i then route l (i-m.stride)
    else none

private theorem route_eq (l : Shuffle.Plan) (i : Nat) :
    route l i = Shuffle.source 192 l i := by
  have e (x j : Nat) : slot x j = digit (2^192) x j := by
    change (x >>> (192*j)) &&& (2^192-1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul,digit]
  induction l generalizing i with
  | nil => rfl
  | cons m l ih => simp only [route,Shuffle.source,e,ih]

theorem valid : Shuffle.Valid 192 11 moves := by
  have h : allBelow (fun i => decide (route moves i = some (i/2))) 4096 = true := by
    decide +kernel
  intro i hi
  rw [← route_eq]
  exact of_decide_eq_true (allBelow_sound _ h hi)

theorem put_opp (a : Bool) (i : Fin (2*2^11)) :
    (Trie.reg 11).put (!a) (Trie.opp i) = Trie.opp ((Trie.reg 11).put a i) := by
  apply Fin.ext
  cases a <;> simp [Trie.reg,Trie.opp] <;> omega

def act (keep : Nat) : List Bool → Nat → Nat
  | [], x => x
  | b::l, x =>
    let y := if b then Nat.shiftRight x 393216 else x
    act keep l (Nat.add x (Nat.mul keep
      (Nat.mod (run 192 moves y) (Nat.pow (Nat.pow 2 192) 4096))))

theorem act_eq (keep : Nat) (w : List Bool) (x : Nat) :
    act keep w x = Shuffle.calcFast 192 11 1 keep moves w x := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih =>
    rw [act,Shuffle.calcFast,Shuffle.step,ih,run_eq,Nat.one_mul]
    rfl

def cmp (a b : Nat) :=
  let m := Nat.mul (2^192/2-1) (ones 4096)
  decide (Nat.add a (Nat.land (Nat.sub b a) m) = b)

theorem cmp_eq (a b : Nat) : cmp a b = FastRows.compare 192 4096 a b := by
  rw [cmp,FastRows.compare,ones_eq,flat (2^192) 4096 (2^192/2-1)]
  rfl

end DeletionCapacity.Upper.SmallDSharp
