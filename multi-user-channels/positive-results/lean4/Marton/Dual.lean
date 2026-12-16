import Marton.Tariff

/-! Kernel checker for affine duals. Each vertex has a list of
nonnegative integer multipliers. Interpolating both the rows and the
multipliers gives three square terms and three mixed terms. We check
the sign of every coefficient, including the mixed terms. -/

noncomputable section
namespace Marton.Cert

structure Line where
  cost : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  u : ℕ
  v : ℕ
  w : ℕ

namespace Line
def zero : Line := ⟨0,0,0,0,0,0,0,0,0,0⟩
def plus (L R : Line) : Line :=
  ⟨L.cost+R.cost,L.x+R.x,L.y+R.y,L.z+R.z,L.a+R.a,L.b+R.b,L.c+R.c,
    L.u+R.u,L.v+R.v,L.w+R.w⟩
def times (n : ℕ) (L : Line) : Line :=
  ⟨n*L.cost,n*L.x,n*L.y,n*L.z,n*L.a,n*L.b,n*L.c,n*L.u,n*L.v,n*L.w⟩

def val (L : Line) (F : Failure) : ℝ :=
  L.x*F.r 0 + L.y*F.r 1 + L.z*F.r 2 +
    ((L.a:ℝ)-L.u)*F.e 0 + ((L.b:ℝ)-L.v)*F.e 1 + ((L.c:ℝ)-L.w)*F.e 2 - L.cost*F.m

theorem plus_val (L R : Line) (F : Failure) :
    (L.plus R).val F = L.val F + R.val F := by
  simp only [plus,val,Nat.cast_add]; ring

theorem times_val (n : ℕ) (L : Line) (F : Failure) :
    (times n L).val F = n * L.val F := by
  simp only [times,val,Nat.cast_mul]; ring

def good (L : Line) : Prop :=
  11*L.cost+1 ≤ 18*L.x ∧ 11*L.cost+1 ≤ 18*L.y ∧ 11*L.cost+1 ≤ 18*L.z ∧
  L.u ≤ L.a ∧ L.v ≤ L.b ∧ L.w ≤ L.c

instance (L : Line) : Decidable L.good := by unfold good; infer_instance

theorem positive {L : Line} (h : L.good) (F : Failure) : 0 < L.val F := by
  obtain ⟨x,y,z,u,v,w⟩ := h
  have x' : 11*(L.cost:ℝ)+1 ≤ 18*L.x := by exact_mod_cast x
  have y' : 11*(L.cost:ℝ)+1 ≤ 18*L.y := by exact_mod_cast y
  have z' : 11*(L.cost:ℝ)+1 ≤ 18*L.z := by exact_mod_cast z
  unfold val
  linarith only [F.rp,mul_le_mul_of_nonneg_left F.small (Nat.cast_nonneg L.cost),
    mul_le_mul_of_nonneg_right x' (F.rn 0),mul_le_mul_of_nonneg_right y' (F.rn 1),
    mul_le_mul_of_nonneg_right z' (F.rn 2),
    mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr u) (F.en 0),
    mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr v) (F.en 1),
    mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr w) (F.en 2)]

def put (dir : Dir) (x y z a b d : ℕ) : Line :=
  match dir with
  | .first => ⟨denom,x,y,z,0,a,b,d,0,0⟩
  | .second => ⟨denom,y,x,z,a,0,b,0,d,0⟩
  | .third => ⟨denom,y,z,x,a,b,0,0,0,d⟩

theorem put_val (dir : Dir) (x y z a b d : ℕ) (F : Failure) :
    (put dir x y z a b d).val F = pay F.r F.e dir.i dir.j dir.k x y z a b d - denom*F.m := by
  cases dir <;> simp only [val,put,pay,Dir.i,Dir.j,Dir.k,Nat.cast_zero] <;> ring

end Line

def Ticket.line (t : Ticket) (P : Vertex) :=
  Line.put t.dir (t.x P) (t.left+t.cross) (t.right+t.cross) (t.a P) (t.b P) (t.d P)

theorem Patch.line_bound (L : Patch) {F : Failure} (h : Located F L.A L.B L.C L.w)
    (t : Ticket) :
    L.w.mix ((t.line L.A).val F) ((t.line L.B).val F) ((t.line L.C).val F) ≤ 0 := by
  let q := ((t.left+t.cross : ℕ) : ℝ)*F.r t.dir.j + ((t.right+t.cross : ℕ) : ℝ)*F.r t.dir.k -
    denom*F.m
  have z := L.w.constant q
  have f := L.sound h t
  simp only [Ticket.line,Line.put_val]
  unfold q Bary.mix at z
  unfold pay val Bary.mix at *
  linarith only [z,f]

def aggregate : List Ticket → Vertex → Line
  | [], _ => Line.zero
  | t :: l, P => (Line.times t.weight (t.line P)).plus (aggregate l P)

theorem Patch.dual_bound (L : Patch) {F : Failure} (h : Located F L.A L.B L.C L.w)
    (l : List Ticket) :
    L.w.mix ((aggregate l L.A).val F) ((aggregate l L.B).val F) ((aggregate l L.C).val F) ≤ 0 := by
  induction l with
  | nil => simp [aggregate,Line.zero,Line.val,Bary.mix]
  | cons t l ih =>
    simp only [aggregate, Line.plus_val, Line.times_val]
    have u := mul_le_mul_of_nonneg_left (L.line_bound h t) (Nat.cast_nonneg t.weight)
    unfold Bary.mix at *
    linarith only [ih,u]

def Checked (A B C : Vertex) (l m n : List Ticket) : Prop :=
  (aggregate l A).good ∧ (aggregate m B).good ∧ (aggregate n C).good ∧
  ((aggregate l B).plus (aggregate m A)).good ∧
  ((aggregate m C).plus (aggregate n B)).good ∧
  ((aggregate n A).plus (aggregate l C)).good

instance (A B C : Vertex) (l m n : List Ticket) : Decidable (Checked A B C l m n) := by
  unfold Checked; infer_instance

private theorem quadratic (w : Bary) {x y z a b c d e f : ℝ}
    (u : w.mix x a f ≤ 0) (v : w.mix d y b ≤ 0) (t : w.mix c e z ≤ 0)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (ha : 0 < a+d) (hb : 0 < b+e)
    (hc : 0 < c+f) : False := by
  have p := mul_le_mul_of_nonneg_left u w.ha
  have q := mul_le_mul_of_nonneg_left v w.hb
  have r := mul_le_mul_of_nonneg_left t w.hc
  have pos : 0 < w.a^2*x + w.b^2*y + w.c^2*z := by
    have x' := mul_nonneg (sq_nonneg w.a) hx.le
    have y' := mul_nonneg (sq_nonneg w.b) hy.le
    have z' := mul_nonneg (sq_nonneg w.c) hz.le
    rcases w.ha.eq_or_lt with h|h
    · rcases w.hb.eq_or_lt with k|k
      · have g : 0 < w.c := by linarith [w.total]
        linarith [mul_pos (pow_pos g 2) hz]
      · linarith [mul_pos (pow_pos k 2) hy]
    · linarith [mul_pos (pow_pos h 2) hx]
  unfold Bary.mix at p q r
  linarith only [pos,p,q,r,mul_nonneg (mul_nonneg w.ha w.hb) ha.le,
    mul_nonneg (mul_nonneg w.hb w.hc) hb.le,mul_nonneg (mul_nonneg w.hc w.ha) hc.le]

theorem check {A B C : Vertex} (l m n : List Ticket) (h : Checked A B C l m n) :
    Reject A B C := by
  intro F w hw
  let L : Patch := ⟨A,B,C,w⟩
  obtain ⟨x,y,z,u,v,t⟩ := h
  exact quadratic w (L.dual_bound hw l) (L.dual_bound hw m) (L.dual_bound hw n)
    (Line.positive x F) (Line.positive y F) (Line.positive z F)
    (by rw [← Line.plus_val]; exact Line.positive u F)
    (by rw [← Line.plus_val]; exact Line.positive v F)
    (by rw [← Line.plus_val]; exact Line.positive t F)

end Marton.Cert
