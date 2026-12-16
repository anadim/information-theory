import DeletionCapacity.Upper.SmallDMoves
import DeletionCapacity.Upper.SmallDGeometry

/-! Both low-deletion anchors have the same geometry. Only the two
codebooks, channel weights and terminal potentials differ. -/

namespace DeletionCapacity.Upper.SmallD
open BdcUpper BdcUpper.Bulk QuickRows Expand
open BelowFifth.Expansion (get)
set_option maxHeartbeats 500000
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

def selectors (i : Nat) (b : Bool) := D.values i >>> (8192 + (if b then 1536 else 0))
def raw (u : Fin 2282) := digits (depth u.val) (rawCode u.val)
def dest (u : Fin 2282) (b : Bool) : Trie.W 2282 :=
  (b,Fin.ofNat 2282 (if b then succ1 u.val else succ0 u.val))

def trie (grid : Grid 1073741824) : Trie 7 2282 1073741824 where
  grid := grid
  bank := ⟨12,D.tbl0,D.tbl1⟩
  spec := D.spec
  q := D.pred
  miss := 128
  hp := D.values
  rp := D.selectors
  raw := raw
  idx := lookup
  next := dest
  init := ⟨0,by decide⟩
  depth := 25

private def key (r i : Nat) := Nat.mod (Nat.shiftRight r (Nat.mul 12 i)) 4096

private def price (tbl i : Nat) :=
  Nat.mod (Nat.shiftRight tbl (Nat.mul 40 (Nat.mod i 4096))) 1099511627776

private def choose (r flag i : Nat) : Nat :=
  if Nat.div i 128 == flag then key r (Nat.mod i 128) else 128

private def charge (r flag half col i : Nat) : Nat :=
  Nat.add (Nat.mul 1 (price D.tbl0 (choose r flag i)))
    (Nat.mul D.keep (Nat.add (price D.tbl1 (choose r flag (Nat.add half (Nat.div i 2))))
      (price col (key D.pred (Nat.div i 2)))))

private def lookupCost (tbl r i : Nat) :=
  Nat.land (Nat.shiftRight tbl (Nat.mul 40 (Nat.land (Nat.shiftRight r (Nat.mul 12 i)) 4095)))
    1099511627775

private theorem lookupCost_eq (tbl r i : Nat) : lookupCost tbl r i = price tbl (key r i) := by
  change (tbl >>> (40*((r >>> (12*i)) &&& (2^12-1)))) &&& (2^40-1) =
    (tbl >>> (40*((r >>> (12*i)) % 2^12 % 2^12))) % 2^40
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod]

private def packedCharge (r : Nat) (b : Bool) (col : Nat) :=
  let fill := Nat.mul (price D.tbl0 128) (pack 192 (fun _ => 1) 16)
  let active := pack 192 (lookupCost D.tbl0 r) 16
  let del := if b then Nat.add fill (Nat.shiftLeft active 24576)
    else Nat.add active (Nat.shiftLeft fill 24576)
  let keep := Nat.add (pack 384 (lookupCost D.tbl1 r) 16)
    (pack 384 (lookupCost col D.pred) 16)
  Nat.add del (Nat.mul D.keep (Nat.mul (Nat.add 1 (Nat.pow 2 192)) keep))

private theorem divNat (m n : ℕ) : Nat.div m n = m/n := rfl
private theorem modNat (m n : ℕ) : Nat.mod m n = m%n := rfl

private theorem packedCharge_eq (r : Nat) (b : Bool) (col : Nat) :
    D.packedCharge r b col =
      enc (2^192) 256 (D.charge r b.toNat (if b then 128 else 0) col) := by
  let F := fun i => price D.tbl0 (choose r b.toNat i)
  let G := fun i => lookupCost D.tbl1 r i + lookupCost col D.pred i
  have eq : enc (2^192) 256 (D.charge r b.toNat (if b then 128 else 0) col) =
      enc (2^192) 256 F + D.keep*((1+2^192)*enc ((2^192)^2) 128 G) := by
    rw [← twice (2^192) 128, ← one_mul (enc (2^192) 256 F),← enc_linear]
    apply enc_match
    intro i hi
    simp only [charge,F,G,lookupCost_eq,Nat.add_eq,Nat.mul_eq,divNat,one_mul,choose,modNat]
    cases b <;> simp [show i/2/128 = 0 by omega,show (128+i/2)/128 = 1 by omega,
      show (128+i/2)%128 = i/2 by omega,show i/2%128 = i/2 by omega]
  have keep : enc ((2^192)^2) 128 G = enc ((2^192)^2) 128 (lookupCost D.tbl1 r) +
      enc ((2^192)^2) 128 (lookupCost col D.pred) := by
    simpa only [G,one_mul] using enc_linear ((2^192)^2) 128 1 1
      (lookupCost D.tbl1 r) (lookupCost col D.pred)
  rw [eq,keep,show 256 = 128+128 by decide, enc_split (2^192) 128 128 F]
  have lo : enc (2^192) 128 F = enc (2^192) 128
      (if b then fun _ => price D.tbl0 128 else lookupCost D.tbl0 r) := by
    apply enc_match
    intro i hi
    cases b <;> simp [F,choose,divNat,modNat,hi,Nat.div_eq_of_lt hi,Nat.mod_eq_of_lt hi,lookupCost_eq]
  have hi : enc (2^192) 128 (fun i => F (128+i)) = enc (2^192) 128
      (if b then lookupCost D.tbl0 r else fun _ => price D.tbl0 128) := by
    apply enc_match
    intro i hi
    cases b <;> simp [F,choose,divNat,modNat,show (128+i)/128 = 1 by omega,
      show (128+i)%128 = i by omega,lookupCost_eq]
  rw [lo,hi]
  cases b <;>
    simp only [packedCharge,pack_eq,Nat.add_eq,Nat.mul_eq,Nat.pow_eq,Nat.shiftLeft_eq',
      Nat.shiftLeft_eq,Bool.false_eq_true,ite_false,ite_true,flat (2^192) 128 (price D.tbl0 128),
      show 8*16 = 128 by decide,← pow_mul] <;> rw [Nat.mul_comm _ (2^24576)]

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
  cmp (a + z*v) (c * pack 192 (fun _ => 1) 32 + dc * repack false h)

private theorem fastRow_eq (x y : List Bool) (f : Nat → Nat) (rev : Bool) (g h : Nat) :
    D.fastRow x y (enc (2^192) 256 f) rev g h = FastRows.test D.spec 7 1 D.keep x y
      f (fun i => get g (idx rev i)) (fun i => get h (idx false i)) := by
  have rep (c : Nat) : c * enc (2^192) 256 (fun _ => 1) = enc (2^192) 256 (fun _ => c) :=
    (flat _ _ _).symm
  simp only [fastRow,FastRows.test,act_eq,repack_eq,pack_eq,cmp_eq,spec,
    show 8*32 = 256 by decide,show 2*2^7 = 256 by decide,rep]
  rfl

def wide (grid : Grid 1073741824) (i : Nat) : Bool :=
  let u : Fin 2282 := ⟨i%2282,Nat.mod_lt _ (by decide)⟩
  let j := (dest u false).2.val
  let k := (dest u true).2.val
  decide ((D.trie grid).geom u) &&
  D.fastRow (raw u) ((D.trie grid).rest u false)
    (D.packedCharge (D.selectors u.val false) false D.tbl0) false (D.values j) (D.values u.val) &&
  D.fastRow (raw u) ((D.trie grid).rest u true)
    (D.packedCharge (D.selectors u.val true) true D.tbl1) true (D.values k) (D.values u.val)

theorem wide_sound (grid : Grid 1073741824) (hd : grid.drop = 1) (hk : grid.keep = D.keep)
    (i : Nat) (ok : D.wide grid i = true) : (D.trie grid).test i = true := by
  have e : (D.trie grid).grid = grid := rfl
  have cf (u : Fin 2282) (b : Bool) : (D.trie grid).coeff u b =
      D.charge (D.selectors u.val b) b.toNat (if b then 128 else 0)
        (if b then D.tbl1 else D.tbl0) := by
    funext i
    simp only [Trie.coeff,e,hd,hk]
    rfl
  simp only [wide,packedCharge_eq,fastRow_eq] at ok
  simp only [Trie.test,Trie.rows,e,hd,hk,cf]
  exact ok

end Data
end DeletionCapacity.Upper.SmallD
