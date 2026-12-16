import DeletionCapacity.Upper.Shuffle
import DeletionCapacity.Upper.Packed

/-! Check a whole terminal vector by one integer equality. The gap is masked
before adding it back, so a borrow across lanes cannot certify a false row. -/

namespace DeletionCapacity.Upper.FastRows
open BdcUpper BdcUpper.Bulk

def compare (w n x y : ℕ) : Bool :=
  let m := enc (2^w) n (fun _ => 2^w / 2 - 1)
  decide (x + ((y - x) &&& m) = y)

theorem compare_sound {w n : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ i < n, f i + 2^w / 2 < 2^w) (hg : ∀ i < n, g i < 2^w)
    (ok : compare w n (enc (2^w) n f) (enc (2^w) n g) = true)
    (i : ℕ) (hi : i < n) : f i ≤ g i := by
  let b := 2^w
  let m := enc b n (fun _ => b / 2 - 1)
  let z := (enc b n g - enc b n f) &&& m
  have hb : 0 < b := by unfold b; positivity
  have hm : ∀ j < n, (fun _ : ℕ => b / 2 - 1) j < b := fun _ _ => by dsimp; omega
  have hz : z < b^n := lt_of_le_of_lt Nat.and_le_right (enc_lt b n hb _ hm)
  have lim (j : ℕ) (hj : j < n) : digit b z j ≤ b/2 := by
    unfold z b
    rw [digit_and]
    exact (Nat.and_le_right.trans_eq (digit_enc _ n hb _ hm j hj)).trans (Nat.sub_le _ _)
  have eq : enc b n f + z = enc b n g := of_decide_eq_true ok
  have eq' : enc b n (fun j => 1*f j + 1*digit b z j) = enc b n g := by
    rw [enc_linear, one_mul, one_mul, enc_digits, Nat.mod_eq_of_lt hz, eq]
  have lt (j : ℕ) (hj : j < n) : 1*f j + 1*digit b z j < b := by
    rw [one_mul, one_mul]
    exact (Nat.add_le_add_left (lim j hj) _).trans_lt (hf j hj)
  have e := congrArg (fun x => digit b x i) eq'
  rw [digit_enc _ n hb _ lt _ hi, digit_enc _ n hb _ hg _ hi, one_mul, one_mul] at e
  omega

structure Spec where
  width : ℕ
  moves : Shuffle.Plan
  limit : ℕ
  bias : ℕ
  target : ℕ

variable (s : Spec)

def test (k p u : ℕ) (x y : List Bool) (f g h : ℕ → ℕ) : Bool :=
  let b := 2^s.width
  let n := 2 * 2^k
  let dx := (p+u)^x.length
  let dy := (p+u)^y.length
  let dc := (p+u)^(x.length+1)
  let z := (p+u)^(x.length+1-y.length)
  let c := dx*s.bias + dc*s.target
  let a := Shuffle.calcFast s.width k p u s.moves x (enc b n f)
  let v := Shuffle.calcFast s.width k p u s.moves y (enc b n g)
  decide (z*dy = dc ∧ dx*s.limit < b ∧ dy*s.limit < b ∧
    dx*s.limit + z*(dy*s.limit) + b/2 < b ∧ c + dc*s.limit < b) &&
    compare s.width n (a + z*v) (enc b n (fun _ => c) + dc * enc b n h)

theorem sound {k p u : ℕ} (ok : Shuffle.Valid s.width k s.moves) (hd : 0 < p+u)
    (x y : List Bool) (f g h : ℕ → ℕ)
    (hf : ∀ i < 2 * 2^k, f i ≤ s.limit) (hg : ∀ i < 2 * 2^k, g i ≤ s.limit)
    (hh : ∀ i < 2 * 2^k, h i ≤ s.limit)
    (pass : test s k p u x y f g h = true) :
    let b := 2^s.width
    let n := 2 * 2^k
    let dx := (p+u)^x.length
    let dy := (p+u)^y.length
    let dc := (p+u)^(x.length+1)
    let a := calculate b k p u x (enc b n f)
    let v := calculate b k p u y (enc b n g)
    dx*s.limit < b ∧ dy*s.limit < b ∧
    ∀ i < n, digit b a i * dy + digit b v i * dc ≤
      (dx*s.bias + dc*s.target + dc*h i) * dy := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at pass
  obtain ⟨⟨he, fx, fy, lhs, rhs⟩, pass⟩ := pass
  let b := 2^s.width
  let n := 2 * 2^k
  let dx := (p+u)^x.length
  let dy := (p+u)^y.length
  let dc := (p+u)^(x.length+1)
  let z := (p+u)^(x.length+1-y.length)
  let c := dx*s.bias + dc*s.target
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨ea,ha⟩ := calc_enc b k p u s.limit hb hd x f hf fx
  obtain ⟨ev,hv⟩ := calc_enc b k p u s.limit hb hd y g hg fy
  let A := forwards p u (2^k) x f
  let V := forwards p u (2^k) y g
  rw [Shuffle.calc_eq ok p u _ hd x f hf fx, Shuffle.calc_eq ok p u _ hd y g hg fy,
    ea, ev] at pass
  have pass' : compare s.width n (enc b n (fun i => 1*A i + z*V i))
      (enc b n (fun i => 1*c + dc*h i)) = true := by
    rw [enc_linear, enc_linear, one_mul, one_mul]
    exact pass
  have L (i : ℕ) (hi : i < n) : 1*A i + z*V i + b/2 < b := by
    rw [one_mul]
    exact (Nat.add_le_add_right (Nat.add_le_add (ha i hi)
      (Nat.mul_le_mul_left z (hv i hi))) _).trans_lt lhs
  have R (i : ℕ) (hi : i < n) : 1*c + dc*h i < b := by
    rw [one_mul]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left dc (hh i hi)) _).trans_lt rhs
  refine ⟨fx, fy, ?_⟩
  intro i hi
  have e := compare_sound L R pass' i hi
  simp only [one_mul] at e
  rw [ea, ev, digit_enc _ _ hb _ (fun j hj => (ha j hj).trans_lt fx) _ hi,
    digit_enc _ _ hb _ (fun j hj => (hv j hj).trans_lt fy) _ hi]
  have t := Nat.mul_le_mul_right dy e
  rw [add_mul, mul_comm z, mul_assoc, show z*dy = dc from he] at t
  exact t

theorem row {k S : ℕ} {W : Type*} (D : TailIntData (2 * 2^k) S W)
    (shift : ∀ a i, (D.base.obs.put a i).val = (if a then 2^k else 0) + i.val/2)
    (ok : Shuffle.Valid s.width k s.moves)
    (target : D.base.target = s.target)
    (w : W) (a : Bool) (f : ℕ → ℕ) (v : W → ℕ → ℕ)
    (coeff : ∀ i, D.base.coeff (D.raw w) a i ≤ -(s.bias : ℤ) + (f i.val : ℤ))
    (get : ∀ t i, (D.h t).get i = (v t i.val : ℤ))
    (hf : ∀ i < 2 * 2^k, f i ≤ s.limit)
    (hv : ∀ t i, i < 2 * 2^k → v t i ≤ s.limit)
    (pass : test s k D.base.grid.drop D.base.grid.keep (D.raw w) (D.exitWord w a)
      f (v (D.next w a)) (v w) = true) : D.row w a := by
  let b := 2^s.width
  let n := 2 * 2^k
  let g := D.base.grid
  let x := D.raw w
  let y := D.exitWord w a
  let t := D.next w a
  let c : BulkInput := ⟨s.width, enc b n f, s.limit, -(s.bias : ℤ)⟩
  let p : BulkInput := ⟨s.width, enc b n (v t), s.limit, 0⟩
  obtain ⟨fx,fy,fin⟩ := sound s ok g.den_pos x y f (v t) (v w) hf (hv t) (hv w) pass
  have hb : 0 < b := by unfold b; positivity
  have hl : s.limit < b := (Nat.le_mul_of_pos_left _ (pow_pos g.den_pos x.length)).trans_lt fx
  have h₁ (i : ℕ) (hi : i < n) := (hf i hi).trans_lt hl
  have h₂ (i : ℕ) (hi : i < n) := (hv t i hi).trans_lt hl
  have ec (i : Fin n) : digit c.radix c.digits i.val = f i.val :=
    digit_enc b n hb _ h₁ _ i.isLt
  have ep (i : Fin n) : digit p.radix p.digits i.val = v t i.val :=
    digit_enc b n hb _ h₂ _ i.isLt
  refine D.row_of_bulk shift w a c p _ _ ?_ ?_ (fun i => (ec i).trans_le (hf _ i.isLt))
    (fun i => (ep i).trans_le (hv t _ i.isLt))
    ⟨enc_lt _ _ hb _ h₁, enc_lt _ _ hb _ h₂⟩ ⟨fx,fy⟩ ⟨rfl,rfl⟩ ?_
  · intro i
    rw [BulkInput.start, ec]
    exact coeff i
  · intro i
    rw [BulkInput.start, ep, get]
    simp [p,t]
  · intro i
    have h := Int.ofNat_le.mpr (fin i.val i.isLt)
    simp only [BulkInput.finish, target, get, c, p, BulkInput.radix, b, n, t, Grid.den,
      Int.mul_zero, Int.zero_add]
    dsimp only [g,x,y,t] at h
    push_cast at h ⊢
    linarith only [h]

end DeletionCapacity.Upper.FastRows
