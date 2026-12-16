import DeletionCapacity.Upper.SmallDSharpMoves
import DeletionCapacity.Upper.SmallDSharpGeometry

/-! The large prices use 14-bit selectors. Check the two expanded
predictor columns once, not once per raw word. -/

namespace DeletionCapacity.Upper.SmallDSharp
open BdcUpper BdcUpper.Bulk QuickRows
open SmallD (enc_match flat twice)
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000000

structure Data where
  keep : Nat
  bias : Nat
  target : Nat
  tbl0 : Nat
  tbl1 : Nat
  pred : Nat
  values : Nat → Nat

namespace Data
variable (D : Data)

def spec : FastRows.Spec := ⟨192,moves,2^48,D.bias,D.target⟩
def selectors (i : Nat) (b : Bool) := D.values i >>> (4096 + (if b then 28672 else 0))
def raw (u : Fin 4453) := digits (depth u.val) (rawCode u.val)
def dest (u : Fin 4453) (b : Bool) : Trie.W 4453 :=
  (b,Fin.ofNat 4453 (if b then succ1 u.val else succ0 u.val))

def trie (grid : Grid 1073741824) : Trie 11 4453 1073741824 where
  grid := grid
  bank := ⟨14,D.tbl0,D.tbl1⟩
  spec := D.spec
  q := D.pred
  miss := 2048
  hp i := inflated (D.values i)
  rp := D.selectors
  raw := raw
  idx := lookup
  next := dest
  init := ⟨0,by decide⟩
  depth := 30

private def key (r i : Nat) := lane 14 r i
private def price (tbl i : Nat) := lane 40 tbl (i%16384)

private def choose (r flag i : Nat) : Nat :=
  if i/2048 == flag then key r (i%2048) else 2048

private def charge (r flag half col i : Nat) :=
  1 * price D.tbl0 (choose r flag i) + D.keep *
    (price D.tbl1 (choose r flag (half + i/2)) + price col (key D.pred (i/2)))

private def lookupCost (tbl r i : Nat) :=
  Nat.land (Nat.shiftRight tbl (Nat.mul 40 (Nat.land (Nat.shiftRight r (Nat.mul 14 i)) 16383)))
    1099511627775

private theorem lookupCost_eq (tbl r i : Nat) : lookupCost tbl r i = price tbl (key r i) := by
  change (tbl >>> (40*((r >>> (14*i)) &&& (2^14-1)))) &&& (2^40-1) =
    (tbl >>> (40*((r >>> (14*i)) % 2^14 % 2^14))) % 2^40
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod]

def Output (c0 c1 : Nat) : Prop :=
  c0 = pack 384 (lookupCost D.tbl0 D.pred) 256 ∧
  c1 = pack 384 (lookupCost D.tbl1 D.pred) 256

instance (c0 c1 : Nat) : Decidable (D.Output c0 c1) := by unfold Output; infer_instance

private def packedCharge (r : Nat) (b : Bool) (c : Nat) :=
  let fill := Nat.mul (price D.tbl0 2048) (ones 2048)
  let active := pack 192 (lookupCost D.tbl0 r) 256
  let del := if b then Nat.add fill (Nat.shiftLeft active 393216)
    else Nat.add active (Nat.shiftLeft fill 393216)
  let keep := Nat.add (pack 384 (lookupCost D.tbl1 r) 256) c
  Nat.add del (Nat.mul D.keep (Nat.mul (Nat.add 1 (Nat.pow 2 192)) keep))

private theorem packedCharge_eq (r : Nat) (b : Bool) (col : Nat) :
    D.packedCharge r b (pack 384 (lookupCost col D.pred) 256) =
      enc (2^192) 4096 (D.charge r b.toNat (if b then 2048 else 0) col) := by
  let F := fun i => price D.tbl0 (choose r b.toNat i)
  let G := fun i => lookupCost D.tbl1 r i + lookupCost col D.pred i
  have eq : enc (2^192) 4096 (D.charge r b.toNat (if b then 2048 else 0) col) =
      enc (2^192) 4096 F + D.keep*((1+2^192)*enc ((2^192)^2) 2048 G) := by
    rw [← twice (2^192) 2048, ← one_mul (enc (2^192) 4096 F),← enc_linear]
    apply enc_match
    intro i hi
    simp only [charge,F,G,lookupCost_eq,one_mul,choose]
    cases b <;> simp [show i/2/2048 = 0 by omega,show (2048+i/2)/2048 = 1 by omega,
      show (2048+i/2)%2048 = i/2 by omega,show i/2%2048 = i/2 by omega]
  have keep : enc ((2^192)^2) 2048 G = enc ((2^192)^2) 2048 (lookupCost D.tbl1 r) +
      enc ((2^192)^2) 2048 (lookupCost col D.pred) := by
    simpa only [G,one_mul] using enc_linear ((2^192)^2) 2048 1 1
      (lookupCost D.tbl1 r) (lookupCost col D.pred)
  rw [eq,keep,show 4096 = 2048+2048 by decide, enc_split (2^192) 2048 2048 F]
  have lo : enc (2^192) 2048 F = enc (2^192) 2048
      (if b then fun _ => price D.tbl0 2048 else lookupCost D.tbl0 r) := by
    apply enc_match
    intro i hi
    cases b <;> simp [F,choose,hi,Nat.div_eq_of_lt hi,Nat.mod_eq_of_lt hi,lookupCost_eq]
  have hi : enc (2^192) 2048 (fun i => F (2048+i)) = enc (2^192) 2048
      (if b then lookupCost D.tbl0 r else fun _ => price D.tbl0 2048) := by
    apply enc_match
    intro i hi
    cases b <;> simp [F,choose,show (2048+i)/2048 = 1 by omega,
      show (2048+i)%2048 = i by omega,lookupCost_eq]
  rw [lo,hi]
  cases b <;>
    simp only [packedCharge,pack_eq,ones_eq,Nat.add_eq,Nat.mul_eq,Nat.pow_eq,Nat.shiftLeft_eq',
      Nat.shiftLeft_eq,Bool.false_eq_true,ite_false,ite_true,flat (2^192) 2048 (price D.tbl0 2048),
      show 8*256 = 2048 by decide,← pow_mul] <;> rw [Nat.mul_comm _ (2^393216)]

private def fastRow (x y : List Bool) (f : Nat) (rev : Bool) (g h : Nat) : Bool :=
  let d := 1+D.keep
  let dx := d^x.length
  let dy := d^y.length
  let dc := d^(x.length+1)
  let z := d^(x.length+1-y.length)
  let c := dx*D.bias + dc*D.target
  let a := act D.keep x f
  let v := act D.keep y (repack rev g)
  decide (z*dy = dc ∧ dx*2^48 < 2^192 ∧ dy*2^48 < 2^192 ∧
    dx*2^48 + z*(dy*2^48) + 2^192/2 < 2^192 ∧ c + dc*2^48 < 2^192) &&
  cmp (a + z*v) (c * ones 4096 + dc * repack false h)

private theorem fastRow_eq (x y : List Bool) (f : Nat → Nat) (rev : Bool) (g h : Nat) :
    D.fastRow x y (enc (2^192) 4096 f) rev g h = FastRows.test D.spec 11 1 D.keep x y
      f (value rev g) (value false h) := by
  have rep (c : Nat) : c * enc (2^192) 4096 (fun _ => 1) = enc (2^192) 4096 (fun _ => c) :=
    (flat _ _ _).symm
  simp only [fastRow,FastRows.test,act_eq,repack_eq,ones_eq,cmp_eq,spec,
    show 2*2^11 = 4096 by decide,rep]
  rfl

def wide (grid : Grid 1073741824) (c0 c1 i : Nat) : Bool :=
  let u : Fin 4453 := ⟨i%4453,Nat.mod_lt _ (by decide)⟩
  let j := (dest u false).2.val
  let k := (dest u true).2.val
  decide ((D.trie grid).geom u) &&
  D.fastRow (raw u) ((D.trie grid).rest u false)
    (D.packedCharge (D.selectors u.val false) false c0) false (D.values j) (D.values u.val) &&
  D.fastRow (raw u) ((D.trie grid).rest u true)
    (D.packedCharge (D.selectors u.val true) true c1) true (D.values k) (D.values u.val)

theorem wide_sound (grid : Grid 1073741824) (hd : grid.drop = 1) (hk : grid.keep = D.keep)
    {c0 c1 : Nat} (out : D.Output c0 c1)
    (i : Nat) (ok : D.wide grid c0 c1 i = true) : (D.trie grid).test i = true := by
  have e : (D.trie grid).grid = grid := rfl
  have cf (u : Fin 4453) (b : Bool) : (D.trie grid).coeff u b =
      D.charge (D.selectors u.val b) b.toNat (if b then 2048 else 0)
        (if b then D.tbl1 else D.tbl0) := by
    funext i
    simp only [Trie.coeff,e,hd,hk]
    rfl
  simp only [wide,out.1,out.2,packedCharge_eq,fastRow_eq] at ok
  simp only [Trie.test,Trie.rows,e,hd,hk,cf]
  exact ok

end Data
end DeletionCapacity.Upper.SmallDSharp
