import Marton.Operational

/-! The two-receiver one-letter formula. `Mix` is the common cloud T.
Given its letter, a latent finite space generates U, V and X. In
particular any joint law can be used by taking the tuple as latent state. -/

noncomputable section
open Finset
namespace Marton
open Sig

structure Cell (X : Type) where
  Ω : Type
  [fin : Fintype Ω]
  p : Dist Ω
  x : Ω → X
  U : Sig Ω
  V : Sig Ω

attribute [instance] Cell.fin
abbrev Cloud (X : Type) := Mix (Cell X)

variable {X : Type} [Fintype X]
namespace Cell

def prior (c : Cell X) := c.p.map c.x
def cut (Y : Sig X) (c : Cell X) := (Y.pull c.x).I c.p
def remY (Y : Sig X) (c : Cell X) := c.U.av (Y.pull c.x).I c.p
def remZ (Z : Sig X) (c : Cell X) := c.V.av (Z.pull c.x).I c.p
def cost (c : Cell X) := c.U.cor c.V c.p

end Cell

namespace Cloud
open Cell

def total (C : Cloud X) (Y : Sig X) := Y.I (C.prior Cell.prior)
def capY (C : Cloud X) (Y : Sig X) := C.total Y - C.E (remY Y)
def capZ (C : Cloud X) (Z : Sig X) := C.total Z - C.E (remZ Z)
def privateY (C : Cloud X) (Y : Sig X) := C.E (cut Y) - C.E (remY Y)
def privateZ (C : Cloud X) (Z : Sig X) := C.E (cut Z) - C.E (remZ Z)
def branchY (C : Cloud X) (Y Z : Sig X) := C.capY Y + C.privateZ Z - C.E cost
def branchZ (C : Cloud X) (Y Z : Sig X) := C.capZ Z + C.privateY Y - C.E cost
def score (C : Cloud X) (Y Z : Sig X) := min (C.branchY Y Z) (C.branchZ Y Z)

theorem covers (C : Cloud X) (Y : Sig X) : C.E (cut Y) ≤ C.total Y := by
  have h : cut Y = fun c => Y.I c.prior := funext fun c => pull_I Y c.x c.p
  rw [h]; exact C.cut Cell.prior Y

theorem score_formula (C : Cloud X) (Y Z : Sig X) : C.score Y Z =
    min (C.total Y - C.E (cut Y)) (C.total Z - C.E (cut Z)) +
      C.privateY Y + C.privateZ Z - C.E cost := by
  unfold score branchY branchZ capY capZ privateY privateZ
  rw [← min_add_add_right, ← min_add_add_right, ← min_sub_sub_right]
  congr 1 <;> ring

theorem score_le (C : Cloud X) (Y Z : Sig X) :
    C.score Y Z ≤ (Fintype.card Y.Out : ℝ) + Fintype.card Z.Out := by
  have h₁ : 0 ≤ C.E (remY Y) := C.nn fun c => av_nn _ (I_nn _) _
  have h₂ : 0 ≤ C.E (remZ Z) := C.nn fun c => av_nn _ (I_nn _) _
  have hc : 0 ≤ C.E cost := C.nn fun c => cor_nn _ _ _
  have hy : C.total Y ≤ Fintype.card Y.Out := I_card _ _
  have hz : C.total Z ≤ Fintype.card Z.Out := I_card _ _
  unfold score branchY capY privateZ
  exact (min_le_left _ _).trans (by linarith [C.covers Z])

theorem cap_sum (C : Cloud X) (Y Z : Sig X) :
    C.score Y Z ≤ C.capY Y + C.capZ Z := by
  have hc : 0 ≤ C.E cost := C.nn fun _ => cor_nn _ _ _
  refine (min_le_left _ _).trans ?_
  unfold branchY privateZ capZ; linarith [C.covers Z]

theorem blend (C D : Cloud X) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (Y Z : Sig X) :
    let E : Cloud X := Mix.blend t ht C D
    t * C.capY Y + (1-t) * D.capY Y ≤ E.capY Y ∧
    t * C.capZ Z + (1-t) * D.capZ Z ≤ E.capZ Z ∧
    t * C.branchY Y Z + (1-t) * D.branchY Y Z ≤ E.branchY Y Z ∧
    t * C.branchZ Y Z + (1-t) * D.branchZ Y Z ≤ E.branchZ Y Z := by
  have h (W : Sig X) : t * C.total W + (1-t) * D.total W ≤ total (Mix.blend t ht C D) W :=
    Mix.blend_cut t ht C D Cell.prior W
  simp only [capY, capZ, branchY, branchZ, privateY, privateZ, Mix.blend_E]
  exact ⟨by linarith [h Y], by linarith [h Z], by linarith [h Y], by linarith [h Z]⟩

def flip (C : Cloud X) : Cloud X :=
  ⟨C.Idx, C.w, fun i => { C.draw i with U := (C.draw i).V, V := (C.draw i).U }⟩

omit [Fintype X] in
theorem flip_cost (C : Cloud X) : C.flip.E cost = C.E cost :=
  C.w.E_congr fun _ _ => cor_comm _ _ _

theorem flip_Y (C : Cloud X) (Y Z : Sig X) : C.flip.branchY Z Y = C.branchZ Y Z := by
  rw [branchY, branchZ, flip_cost]; rfl

theorem flip_Z (C : Cloud X) (Y Z : Sig X) : C.flip.branchZ Z Y = C.branchY Y Z := by
  rw [branchY, branchZ, flip_cost]; rfl

end Cloud

def M₁ (Y Z : Sig X) : ℝ := sSup (Set.range fun C : Cloud X => C.score Y Z)

theorem score_le_M₁ (C : Cloud X) (Y Z : Sig X) : C.score Y Z ≤ M₁ Y Z := by
  exact le_csSup (s := Set.range fun D : Cloud X => D.score Y Z)
    ⟨_, Set.forall_mem_range.mpr (fun D => D.score_le Y Z)⟩ ⟨C,rfl⟩

/-- Raw Marton region with both individual caps and the sum cap. -/
def rawRegion (Y Z : Sig X) : Set (ℝ × ℝ) :=
  {r | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ ∃ C : Cloud X,
    r.1 ≤ C.capY Y ∧ r.2 ≤ C.capZ Z ∧ r.1 + r.2 ≤ C.score Y Z}

def region (Y Z : Sig X) := closure (convexHull ℝ (rawRegion Y Z))

def ray (θ s : ℝ) := (θ*s, (1-θ)*s)
def Mθ (Y Z : Sig X) (θ : ℝ) := sSup {s : ℝ | ray θ s ∈ region Y Z}

theorem region_sum {Y Z : Sig X} {r} (h : r ∈ region Y Z) : r.1 + r.2 ≤ M₁ Y Z := by
  let S : Set (ℝ × ℝ) := {q | q.1 + q.2 ≤ M₁ Y Z}
  have hc : Convex ℝ S := by
    intro a ha b hb s t hs ht he
    change s * a.1 + t * b.1 + (s * a.2 + t * b.2) ≤ _
    calc
      _ = s * (a.1+a.2) + t * (b.1+b.2) := by ring
      _ ≤ s * M₁ Y Z + t * M₁ Y Z :=
        add_le_add (mul_le_mul_of_nonneg_left ha hs) (mul_le_mul_of_nonneg_left hb ht)
      _ = _ := by rw [← add_mul, he, one_mul]
  have hs : rawRegion Y Z ⊆ S := by
    rintro q ⟨_,_,C,_,_,hC⟩; exact hC.trans (score_le_M₁ _ _ _)
  exact closure_minimal (convexHull_min hs hc)
    (isClosed_le (by fun_prop) continuous_const) h

theorem ray_le {Y Z : Sig X} {θ s : ℝ} (h : ray θ s ∈ region Y Z) : s ≤ Mθ Y Z θ := by
  refine le_csSup (s := {b : ℝ | ray θ b ∈ region Y Z}) ?_ h
  refine ⟨M₁ Y Z, fun b hb => ?_⟩
  have e := region_sum (show ray θ b ∈ region Y Z from hb)
  unfold ray at e; dsimp at e; linarith

namespace Code
open Cell
variable {ι : Type} (c : Code X ι) (W : ι → Sig X)

def cloud (S U V : Fin c.n → Sig c.Ω) : Cloud X :=
  Mix.bind (Dist.unif _ c.hn) fun i =>
    Mix.observe c.p (S i) fun q => ⟨c.Ω, q, c.x i, U i, V i⟩

theorem cloud_cut (S U V : Fin c.n → Sig c.Ω) (Y : Sig X) :
    bank (fun i => Y.pull (c.x i)) c.p / c.n ≤ (c.cloud S U V).total Y := by
  have e : (c.cloud S U V).prior Cell.prior =
      (Dist.unif _ c.hn).bind fun i => c.p.map (c.x i) := by
    rw [cloud, Mix.bind_prior]
    congr 1
    funext i; exact Mix.observe_prior _ _ _ _ (c.x i) fun _ => rfl
  rw [Cloud.total, e]
  simpa only [Dist.unif_E, bank, pull_I] using
    (Dist.unif _ c.hn).I_bind (fun i => c.p.map (c.x i)) Y

omit [Fintype X] in
theorem cloud_E (S U V : Fin c.n → Sig c.Ω) (f : Cell X → ℝ) :
    (c.cloud S U V).E f =
      (∑ i, (S i).av (fun q => f ⟨c.Ω, q, c.x i, U i, V i⟩) c.p) / c.n := by
  rw [cloud, Mix.bind_E, Dist.unif_E]; rfl

theorem dir_cloud (i j : ι) (h : i ≠ j) :
    let v := c.profile W
    ∃ C : Cloud X, rates v i ≤ C.capY (W i) ∧ cuts v j ≤ C.capZ (W j) ∧
      rates v i + rates v j ≤ C.branchY (W i) (W j) ∧
      cuts v j ≤ C.branchZ (W i) (W j) := by
  let S := side (c.Y W i) (c.Y W j) (c.M i)
  let U : Fin c.n → Sig c.Ω := fun _ => nil _
  let V := fun t => see (c.x t)
  let C := c.cloud S U V
  have hy : cuts (c.profile W) i ≤ C.total (W i) := c.cloud_cut S U V _
  have hz : cuts (c.profile W) j ≤ C.total (W j) := c.cloud_cut S U V _
  have f (k : ι) : C.E (cut (W k)) = residual S (c.Y W k) c.p / c.n := by
    unfold C; rw [cloud_E]; rfl
  have a : C.E (remY (W i)) = C.E (cut (W i)) := by
    simp only [C, cloud_E, remY, cut, U, nil_av]
  have b : C.E (remZ (W j)) = 0 := by
    have h0 (t : Fin c.n) (q : Dist c.Ω) :
        (V t).av (c.Y W j t).I q = 0 :=
      see_av_zero _ _ _ fun _ _ e => congrArg (W j).row e
    change (c.cloud S U V).E (remZ _) = 0
    rw [cloud_E]
    change (∑ t, (S t).av (fun q => (V t).av (c.Y W j t).I q) c.p) / _ = _
    simp only [h0, av_const, sum_const_zero, zero_div]
  have d : C.E cost = 0 := by
    simp [C, cloud_E, cost, U, cor, show (nil c.Ω).I = fun _ => 0 from funext nil_I]
  have e : rates (c.profile W) i ≤ cuts (c.profile W) i - C.E (cut (W i)) := by
    rw [f]; unfold rates cuts profile
    dsimp only; rw [← sub_div]
    exact div_le_div_of_nonneg_right (side_individual _ _ _ _) c.npos.le
  have g : rates (c.profile W) i + rates (c.profile W) j ≤
      cuts (c.profile W) i + C.E (cut (W j)) - C.E (cut (W i)) := by
    rw [f, f]; unfold rates cuts profile
    dsimp only; rw [← add_div, ← add_div, ← sub_div]
    exact div_le_div_of_nonneg_right (dir_plain _ _ _ _ _ (c.indep i j h)) c.npos.le
  refine ⟨C, ?_⟩
  simp only [Cloud.capY, Cloud.capZ, Cloud.branchY, Cloud.branchZ, Cloud.privateY,
    Cloud.privateZ, a, b, d]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem switched (i j : ι) (hij : i ≠ j) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let v := c.profile W
    let r := rates v i
    let s := rates v j
    ∃ C : Cloud X, r ≤ C.capY (W i) ∧ s ≤ C.capZ (W j) ∧
      min (t*(r+s) + (1-t)*cuts v i) (t*cuts v j + (1-t)*(r+s)) ≤ C.score (W i) (W j) := by
  obtain ⟨A,a,b,d,e⟩ := c.dir_cloud W i j hij
  obtain ⟨B,g,k,l,m⟩ := c.dir_cloud W j i (Ne.symm hij)
  obtain ⟨u,v,w,z⟩ := Cloud.blend A B.flip ht (W i) (W j)
  rw [Cloud.flip_Y] at w
  rw [Cloud.flip_Z] at z
  have ht' := sub_nonneg.mpr ht.2
  have h₁ : rates (c.profile W) i ≤ B.flip.capY (W i) := (c.bounds W i).2.1.trans k
  have h₂ := (c.bounds W j).2.1.trans b
  refine ⟨Mix.blend t ht A B.flip, ?_, ?_, min_le_min ?_ ?_⟩
  · apply le_trans _ u
    linarith only [mul_le_mul_of_nonneg_left a ht.1, mul_le_mul_of_nonneg_left h₁ ht']
  · apply le_trans _ v
    change _ ≤ _ + (1-t) * B.capY (W j)
    linarith only [mul_le_mul_of_nonneg_left h₂ ht.1, mul_le_mul_of_nonneg_left g ht']
  · exact le_trans (add_le_add (mul_le_mul_of_nonneg_left d ht.1)
      (mul_le_mul_of_nonneg_left m ht')) w
  · rw [add_comm (rates (c.profile W) j)] at l
    exact le_trans (add_le_add (mul_le_mul_of_nonneg_left e ht.1)
      (mul_le_mul_of_nonneg_left l ht')) z

end Code
end Marton
