import Marton.Triangle

/-! Encoding of the rational dual rows. The common denominator
3 * 2^20 is a multiple of 48 (coordinates) and 16^2 (pair grid).
The upward rounding uses only natural-number arithmetic. -/

noncomputable section
namespace Marton.Cert

def denom : ℕ := 3145728

def tariff (x g : ℕ) : ℕ :=
  let l := (128*x)^128
  let u := (128*x+g)^128
  g + g*l/(u-l) + 1 - x

private theorem round_up (x g l u : ℕ) (h : l < u) :
    let d := g + g*l/(u-l) + 1 - x
    g ≤ x+d ∧ (x+d)*l ≤ (x+d-g)*u := by
  let d := g + g*l/(u-l) + 1 - x
  have e : g*l/(u-l)+1+g ≤ x+d := by unfold d; omega
  have b : g ≤ x+d := (Nat.le_add_left g _).trans e
  have a := Nat.lt_mul_div_succ (g*l) (Nat.sub_pos_of_lt h)
  have f := Nat.mul_le_mul_left (u-l)
    (show g*l/(u-l)+1 ≤ x+d-g by omega)
  have t := a.le.trans f
  rw [Nat.sub_mul] at t
  have v := Nat.mul_le_mul_right (x+d-g) h.le
  have y := Nat.add_le_of_le_sub v t
  have he : x+d = g+(x+d-g) := by omega
  refine ⟨b,?_⟩
  calc
    (x+d)*l = g*l+l*(x+d-g) := by
      rw [mul_comm l,← add_mul,← he]
    _ ≤ u*(x+d-g) := y
    _ = _ := Nat.mul_comm _ _

theorem tariff_ok (x g : ℕ) (hg : 0 < g) : Debit x g (tariff x g) := by
  have h := Nat.pow_lt_pow_left (show 128*x < 128*x+g by omega) (show 128 ≠ 0 by decide)
  have hr := round_up x g _ _ h
  have a : g ≤ x + tariff x g := hr.1
  apply Debit.certify (by positivity) (by positivity) (by exact_mod_cast a)
  have he : (x+tariff x g)*(128*x)^128 ≤ (x+tariff x g-g)*(128*x+g)^128 := hr.2
  have b := Nat.cast_le (α := ℝ) |>.mpr he
  push_cast [Nat.cast_sub a] at b
  exact b

inductive Dir where
  | first | second | third

def Dir.i : Dir → Tri | .first => 0 | .second => 1 | .third => 2
def Dir.j : Dir → Tri | .first => 1 | .second => 0 | .third => 0
def Dir.k : Dir → Tri | .first => 2 | .second => 2 | .third => 1

theorem Dir.order (q : Dir) : Order3 q.i q.j q.k := by
  cases q <;> unfold Order3 <;> decide

structure Ticket where
  dir : Dir
  step : Fin 15
  plain : Bool
  weight : ℕ

namespace Ticket
variable (t : Ticket)
def v : ℝ := ((t.step.val : ℝ)+1)/16
def left := (t.step.val+1)^2 * 12288
def right := (15-t.step.val)^2 * 12288
def cross := (t.step.val+1)*(15-t.step.val)*24576
def x (P : Vertex) := if t.plain then 0 else P.atIdx t.dir.i * 65536
def a (P : Vertex) := if t.plain then t.left else min t.left (P.atIdx t.dir.j * 65536)
def b (P : Vertex) := if t.plain then t.right else min t.right (P.atIdx t.dir.k * 65536)
def g (P : Vertex) := t.cross + max (t.left - t.a P) (t.right - t.b P)
def d (P : Vertex) := if t.plain then 0 else tariff (t.x P) (t.g P)

theorem interval : t.v ∈ Set.Icc (0:ℝ) 1 := by
  have h : (t.step.val : ℝ) < 15 := by exact_mod_cast t.step.isLt
  unfold v; constructor <;> first | positivity | linarith

theorem left_eq : (t.left : ℝ) = denom * t.v^2 := by
  unfold left denom v; push_cast; ring
theorem right_eq : (t.right : ℝ) = denom * (1-t.v)^2 := by
  unfold right denom v
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub t.step.isLt.le]; push_cast; ring
theorem cross_eq : (t.cross : ℝ) = denom * (2*t.v*(1-t.v)) := by
  unfold cross denom v
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub t.step.isLt.le]; push_cast; ring

theorem pos_g (P : Vertex) : 0 < t.g P := by
  have h : 0 < 15-t.step.val := Nat.sub_pos_of_lt t.step.isLt
  unfold g cross; positivity

end Ticket

structure Patch where
  A : Vertex
  B : Vertex
  C : Vertex
  w : Bary

def Patch.val (L : Patch) (f : Vertex → ℕ) : ℝ := L.w.mix (f L.A) (f L.B) (f L.C)

theorem Patch.mono (L : Patch) {f g : Vertex → ℕ} (h : ∀ P, f P ≤ g P) :
    L.val f ≤ L.val g := L.w.mono (Nat.cast_le.mpr (h _)) (Nat.cast_le.mpr (h _))
      (Nat.cast_le.mpr (h _))

theorem Patch.const (L : Patch) (n : ℕ) : L.val (fun _ => n) = n := L.w.constant _

theorem Patch.price (L : Patch) {F : Failure} (h : Located F L.A L.B L.C L.w)
    (i : Tri) : L.val (fun P => P.atIdx i * 65536) = denom * F.p i := by
  have a := congrArg (· * (65536:ℝ)) (h i)
  unfold val Bary.mix denom
  push_cast
  unfold Bary.mix at a
  linarith only [a]

theorem Patch.debit (L : Patch) (t : Ticket) (h : t.plain = false) :
    Debit (L.val t.x) (L.val t.g) (L.val t.d) := by
  have z (P : Vertex) : Debit (t.x P) (t.g P) (t.d P) := by
    rw [Ticket.d,h]; exact tariff_ok _ _ (t.pos_g P)
  exact (((z L.A).scale L.w.ha).add ((z L.B).scale L.w.hb)).add ((z L.C).scale L.w.hc)

theorem Patch.gamma (L : Patch) (t : Ticket) :
    t.cross + (t.left:ℝ) - L.val t.a ≤ L.val t.g ∧
      t.cross + (t.right:ℝ) - L.val t.b ≤ L.val t.g := by
  have e (P : Vertex) : t.left+t.cross ≤ t.g P + t.a P ∧
      t.right+t.cross ≤ t.g P + t.b P := by unfold Ticket.g; omega
  have z (u v : Vertex → ℕ) : L.val (fun P => u P + v P) = L.val u + L.val v := by
    unfold val Bary.mix; push_cast; ring
  have a := L.mono (f := fun _ => t.left+t.cross) (g := fun P => t.g P+t.a P)
    (fun P => (e P).1)
  have b := L.mono (f := fun _ => t.right+t.cross) (g := fun P => t.g P+t.b P)
    (fun P => (e P).2)
  rw [z t.g t.a, L.const, Nat.cast_add] at a
  rw [z t.g t.b, L.const, Nat.cast_add] at b
  constructor <;> linarith

theorem Patch.sound (L : Patch) {F : Failure} (h : Located F L.A L.B L.C L.w)
    (t : Ticket) :
    pay F.r F.e t.dir.i t.dir.j t.dir.k (L.val t.x) (t.left+t.cross : ℕ)
      (t.right+t.cross : ℕ) (L.val t.a) (L.val t.b) (L.val t.d) ≤ denom * F.m := by
  have D : (0:ℝ) < denom := by unfold denom; norm_num
  rw [Nat.cast_add,Nat.cast_add,t.left_eq,t.right_eq,t.cross_eq]
  cases ht : t.plain with
  | true =>
    have a := mul_le_mul_of_nonneg_left (F.tests.plain _ _ _ t.dir.order _ t.interval) D.le
    rw [show t.x = fun _ => 0 by funext P; simp [Ticket.x,ht],
      show t.a = fun _ => t.left by funext P; simp [Ticket.a,ht],
      show t.b = fun _ => t.right by funext P; simp [Ticket.b,ht],
      show t.d = fun _ => 0 by funext P; simp [Ticket.d,ht]]
    simp only [Patch.const,Nat.cast_zero,t.left_eq,t.right_eq]
    unfold pay at *
    linarith only [a]
  | false =>
    have x : L.val t.x = denom * F.p t.dir.i := by
      rw [show t.x = fun P => P.atIdx t.dir.i * 65536 by funext P; simp [Ticket.x,ht]]
      exact L.price h t.dir.i
    have a : L.val t.a ≤ denom * F.p t.dir.j := by
      rw [← L.price h t.dir.j]
      apply L.mono; intro P; simp only [Ticket.a,ht,Bool.false_eq_true,↓reduceIte]
      exact min_le_right _ _
    have b : L.val t.b ≤ denom * F.p t.dir.k := by
      rw [← L.price h t.dir.k]
      apply L.mono; intro P; simp only [Ticket.b,ht,Bool.false_eq_true,↓reduceIte]
      exact min_le_right _ _
    have a' : L.val t.a ≤ t.left := by
      rw [← L.const t.left]
      apply L.mono; intro P; simp only [Ticket.a,ht,Bool.false_eq_true,↓reduceIte]
      exact min_le_left _ _
    have b' : L.val t.b ≤ t.right := by
      rw [← L.const t.right]
      apply L.mono; intro P; simp only [Ticket.b,ht,Bool.false_eq_true,↓reduceIte]
      exact min_le_left _ _
    have g := L.gamma t
    rw [t.left_eq,t.right_eq,t.cross_eq] at g
    rw [t.left_eq] at a'
    rw [t.right_eq] at b'
    have db := (L.debit t ht).scale (inv_pos.mpr D).le
    rw [x, inv_mul_cancel_left₀ D.ne'] at db
    have u := F.tests.split _ _ _ t.dir.order _ t.interval
      (L.val t.a / denom) (L.val t.b / denom) ((denom:ℝ)⁻¹ * L.val t.g) ((denom:ℝ)⁻¹ * L.val t.d)
      ((div_le_iff₀' D).mpr a) ((div_le_iff₀' D).mpr a') ((div_le_iff₀' D).mpr b)
      ((div_le_iff₀' D).mpr b')
      (by rw [← div_eq_inv_mul]; field_simp; linarith only [g.1])
      (by rw [← div_eq_inv_mul]; field_simp; linarith only [g.2]) db
    rw [x]
    unfold pay at u ⊢
    rw [← div_eq_inv_mul] at u
    field_simp at u
    linarith only [u]

end Marton.Cert
