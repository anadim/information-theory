import Marton.Tests

/-! A closed triangulation of the sorted price simplex. Vertex coordinates
are in forty-eighths. No claim about coverage is inferred from area. -/

noncomputable section
namespace Marton.Cert

structure Failure where
  p : Tri → ℝ
  r : Tri → ℝ
  e : Tri → ℝ
  m : ℝ
  pn : ∀ i, 0 ≤ p i
  pt : p 0 + p 1 + p 2 = 1
  rn : ∀ i, 0 ≤ r i
  en : ∀ i, 0 ≤ e i
  rp : 0 < r 0 + r 1 + r 2
  ep : 0 < e 0 + e 1 + e 2
  small : m ≤ 11/18 * (r 0 + r 1 + r 2)
  tests : Tests p r e m

structure Vertex where
  x : ℕ
  y : ℕ
  z : ℕ
  deriving DecidableEq

def Vertex.atIdx (A : Vertex) (i : Tri) : ℕ :=
  if i = 0 then A.x else if i = 1 then A.y else A.z

structure Bary where
  a : ℝ
  b : ℝ
  c : ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b
  hc : 0 ≤ c
  total : a+b+c = 1

def Bary.mix (w : Bary) (x y z : ℝ) := w.a*x + w.b*y + w.c*z
theorem Bary.constant (w : Bary) (x : ℝ) : w.mix x x x = x := by
  unfold mix; rw [← add_mul, ← add_mul,w.total,one_mul]

theorem Bary.mono (w : Bary) {x y z x' y' z' : ℝ}
    (h : x ≤ x') (k : y ≤ y') (l : z ≤ z') : w.mix x y z ≤ w.mix x' y' z' :=
  add_le_add (add_le_add (mul_le_mul_of_nonneg_left h w.ha)
    (mul_le_mul_of_nonneg_left k w.hb)) (mul_le_mul_of_nonneg_left l w.hc)

def Located (F : Failure) (A B C : Vertex) (w : Bary) :=
  ∀ i, w.mix (A.atIdx i) (B.atIdx i) (C.atIdx i) = 48 * F.p i

def Reject (A B C : Vertex) := ∀ F w, Located F A B C w → False

def Mid (A B C : Vertex) : Prop := ∀ i, A.atIdx i + B.atIdx i = 2 * C.atIdx i
instance (A B C : Vertex) : Decidable (Mid A B C) := by unfold Mid; infer_instance

theorem Mid.real {A B C : Vertex} (h : Mid A B C) (i : Tri) :
    (A.atIdx i : ℝ) + B.atIdx i = 2 * C.atIdx i := by exact_mod_cast h i

theorem subdivide {A B C : Vertex} (D E G : Vertex)
    (md : Mid A B D) (me : Mid B C E) (mg : Mid C A G)
    (ha : Reject A D G) (hb : Reject D B E) (hc : Reject G E C) (hm : Reject D E G) :
    Reject A B C := by
  intro F w h
  have a := w.ha
  have b := w.hb
  have c := w.hc
  have t := w.total
  by_cases u : 1 ≤ 2*w.a
  · refine ha F ⟨2*w.a-1,2*w.b,2*w.c,by linarith,by linarith,by linarith,by linarith⟩ ?_
    intro i
    rw [← h i]
    simp only [Bary.mix]
    linear_combination (A.atIdx i : ℝ) * t - w.b * md.real i - w.c * mg.real i
  by_cases v : 1 ≤ 2*w.b
  · refine hb F ⟨2*w.a,2*w.b-1,2*w.c,by linarith,by linarith,by linarith,by linarith⟩ ?_
    intro i
    rw [← h i]
    simp only [Bary.mix]
    linear_combination (B.atIdx i : ℝ) * t - w.a * md.real i - w.c * me.real i
  by_cases z : 1 ≤ 2*w.c
  · refine hc F ⟨2*w.a,2*w.b,2*w.c-1,by linarith,by linarith,by linarith,by linarith⟩ ?_
    intro i
    rw [← h i]
    simp only [Bary.mix]
    linear_combination (C.atIdx i : ℝ) * t - w.a * mg.real i - w.b * me.real i
  refine hm F ⟨w.a+w.b-w.c,w.b+w.c-w.a,w.c+w.a-w.b,
    by linarith,by linarith,by linarith,by linarith⟩ ?_
  intro i
  rw [← h i]
  simp only [Bary.mix]
  linear_combination -(w.a+w.b-w.c)/2 * md.real i - (w.b+w.c-w.a)/2 * me.real i -
    (w.c+w.a-w.b)/2 * mg.real i

def Entire := Reject ⟨48,0,0⟩ ⟨24,24,0⟩ ⟨16,16,16⟩

theorem sorted (cover : Entire) (F : Failure) (u : F.p 1 ≤ F.p 0) (v : F.p 2 ≤ F.p 1) :
    False := by
  have t := F.pt
  refine cover F ⟨F.p 0-F.p 1,2*(F.p 1-F.p 2),3*F.p 2,
    by linarith, by linarith, by linarith [F.pn 2], by linarith⟩ ?_
  intro i; fin_cases i <;> norm_num [Vertex.atIdx, Bary.mix] <;> ring

private theorem sort3 (p : Tri → ℝ) :
    ∃ i j k, Order3 i j k ∧ p j ≤ p i ∧ p k ≤ p j := by
  rcases le_total (p 1) (p 0) with h|h
  · rcases le_total (p 2) (p 1) with g|g
    · exact ⟨0,1,2,by unfold Order3; decide,h,g⟩
    rcases le_total (p 2) (p 0) with f|f
    · exact ⟨0,2,1,by unfold Order3; decide,f,g⟩
    · exact ⟨2,0,1,by unfold Order3; decide,f,h⟩
  · rcases le_total (p 2) (p 0) with g|g
    · exact ⟨1,0,2,by unfold Order3; decide,h,g⟩
    rcases le_total (p 2) (p 1) with f|f
    · exact ⟨1,2,0,by unfold Order3; decide,f,g⟩
    · exact ⟨2,1,0,by unfold Order3; decide,f,h⟩

theorem impossible (cover : Entire) (F : Failure) : False := by
  obtain ⟨i,j,k,o,a,b⟩ := sort3 F.p
  let f (t : Tri) := if t=0 then i else if t=1 then j else k
  have sel {l m n : Tri} (g : Order3 l m n) : Order3 (f l) (f m) (f n) := by
    have std : Order3 0 1 2 := by unfold Order3; decide
    rcases std.cases g with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact o
    · exact o.swap
    · exact o.rot.swap
    · exact o.rot
    · exact o.rot.rot
    · exact o.rot.rot.swap
  have eq (r : Tri → ℝ) : r (f 0) + r (f 1) + r (f 2) = r 0 + r 1 + r 2 := by
    change r i+r j+r k = _
    rw [← o.sum,Fin.sum_univ_succ,Fin.sum_univ_two]
    simp [add_assoc]
  apply sorted cover (F := {
    p := fun l => F.p (f l)
    r := fun l => F.r (f l)
    e := fun l => F.e (f l)
    m := F.m
    pn := fun _ => F.pn _
    pt := (eq _).trans F.pt
    rn := fun _ => F.rn _
    en := fun _ => F.en _
    rp := by rw [eq]; exact F.rp
    ep := by rw [eq]; exact F.ep
    small := by rw [eq]; exact F.small
    tests := ⟨fun _ _ _ h => F.tests.plain _ _ _ (sel h),
      fun _ _ _ h => F.tests.split _ _ _ (sel h)⟩ })
  · exact a
  · exact b

end Marton.Cert
