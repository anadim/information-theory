import Marton.Arms
import Marton.Simultaneous

/-! Conditional two-user trials above a common root. -/

noncomputable section
open Finset
namespace Marton
open Sig
variable {X : Type} [Fintype X]

def V (v a b c : ℝ) := v^2*a + (1-v)^2*b + 2*v*(1-v)*c

theorem pair_floor {a b c m v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) (ha : a ≤ m) (hb : b ≤ m)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, min (t*c + (1-t)*a) (t*b+(1-t)*c) ≤ m) :
    V v a b c ≤ m := by
  unfold V
  by_cases hc : c ≤ m
  · linarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg v),
      mul_le_mul_of_nonneg_left hb (sq_nonneg (1-v)),
      mul_le_mul_of_nonneg_left hc
        (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hv.1) (sub_nonneg.mpr hv.2))]
  have d : 0 < 2*c-a-b := by linarith
  have t : (c-a)/(2*c-a-b) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (by linarith) d.le,(div_le_one d).mpr (by linarith)⟩
  have e : c^2 - a*b ≤ m*(2*c-a-b) := by
    have z := div_mul_cancel₀ (c-a) d.ne'
    rcases min_le_iff.mp (h _ t) with u|u
    · linarith only [mul_le_mul_of_nonneg_right u d.le,
        congrArg (fun x => (c-a)*x) z]
    · linarith only [mul_le_mul_of_nonneg_right u d.le,
        congrArg (fun x => (c-b)*x) z]
  apply le_of_mul_le_mul_right _ d
  linarith only [e, sq_nonneg ((2*c-a-b)*v - (c-b))]

namespace Arm
variable {W : Tri → Sig X} {i j k : Tri}

def A (Y Z : Sig X) (C : Trial X) := C.E (pair Y) + C.E (left Y) + C.E (right Z)
def B (Y Z : Sig X) (C : Trial X) := C.E (pair Z) + C.E (left Y) + C.E (right Z)

def Offer (W : Tri → Sig X) (_i j k : Tri) (g : Tri → ℝ) (a b : ℝ) : Prop :=
  ∃ C : Trial X, (∀ l, g l ≤ root (W l) C) ∧ C.E cost = 0 ∧
    a ≤ A (W j) (W k) C ∧ b ≤ B (W j) (W k) C

theorem offer_bound {g : Tri → ℝ} {a b : ℝ} (h : Offer W i j k g a b)
    (o : Order3 i j k) {p} (hp : Seven.Price W p) :
    min a b ≤ M₁_seven W - p.E g := by
  obtain ⟨C,hg,hc,ha,hb⟩ := h
  have nn : C.E cost ≤ C.E (left (W j)) + C.E (right (W k)) := by
    rw [hc]
    exact add_nonneg (C.nn fun _ => av_nn _ (cor_nn _ _) _)
      (C.nn fun _ => av_nn _ (cor_nn _ _) _)
  obtain ⟨L,hL,e⟩ := realise W C o nn
  have low : min a b ≤ L.base := by
    rw [e,payoff,hc,sub_zero,← min_add_add_right,← min_add_add_right]
    exact min_le_min ha hb
  have pr := hp _ _ hL
  have f : p.E g ≤ p.E (fun l => Seven.root (C.map (toSeven i j k)) (W l)) := p.E_mono hg
  linarith

theorem offer_mix {g : Tri → ℝ} {a b d e : ℝ} (h : Offer W i j k g a b)
    (h' : Offer W i j k g d e) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Offer W i j k g (t*a+(1-t)*d) (t*b+(1-t)*e) := by
  obtain ⟨C,u,x,y,z⟩ := h
  obtain ⟨D,v,x',y',z'⟩ := h'
  have hs := sub_nonneg.mpr ht.2
  refine ⟨Mix.blend t ht C D,fun l => ?_,by rw [Mix.blend_E,x,x'];ring,?_,?_⟩
  · have a₁ := mul_le_mul_of_nonneg_left (u l) ht.1
    have a₂ := mul_le_mul_of_nonneg_left (v l) hs
    unfold root at *
    rw [Mix.blend_E]
    linarith only [a₁,a₂,Mix.blend_cut t ht C D prior (W l)]
  · unfold A at *
    simp only [Mix.blend_E]
    linarith only [mul_le_mul_of_nonneg_left y ht.1,mul_le_mul_of_nonneg_left y' hs]
  · unfold B at *
    simp only [Mix.blend_E]
    linarith only [mul_le_mul_of_nonneg_left z ht.1,mul_le_mul_of_nonneg_left z' hs]

def swap (a : Arm X) : Arm X := ⟨{a.toCell with U := a.V, V := a.U}, a.P⟩

theorem offer_swap {g : Tri → ℝ} {a b : ℝ} (h : Offer W i k j g a b) :
    Offer W i j k g b a := by
  obtain ⟨C,u,x,y,z⟩ := h
  refine ⟨C.map swap,u,?_,?_,?_⟩
  · rw [Mix.map_E, ← x]
    congr 1; funext q
    change q.P.av (q.V.cor q.U) q.p = _
    rw [funext (cor_comm q.V q.U)]; rfl
  · change b ≤ C.E (pair (W j)) + C.E (right (W j)) + C.E (left (W k))
    unfold B at z; linarith
  · change a ≤ C.E (pair (W k)) + C.E (right (W j)) + C.E (left (W k))
    unfold A at y; linarith

theorem saturated_bound {u : Profile Tri} (hu : u ∈ profiles W) (o : Order3 i j k)
    (hj : cuts u j = rates u j) (hk : cuts u k = rates u k)
    (hM : 0 ≤ M₁_seven W) : rates u j + rates u k ≤ M₁_seven W := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨C,ha,hb,hc⟩ := saturated W hu o.2.2 hj hk (show 0 < ε/3 by positivity)
  let T : Trial X := C.map fun c => ⟨c,nil _⟩
  have e : T.E cost = C.E Cell.cost := by
    unfold T; rw [Mix.map_E]; simp only [cost,nil_av]; rfl
  have a : T.E (left (W j)) = C.privateY (W j) := by
    unfold T Cloud.privateY; rw [Mix.map_E,← Mix.E_sub]
    congr 1; funext c
    rw [left,nil_av,cor_comm]; rfl
  have b : T.E (right (W k)) = C.privateZ (W k) := by
    unfold T Cloud.privateZ; rw [Mix.map_E,← Mix.E_sub]
    congr 1; funext c
    rw [right,nil_av,cor_comm]; rfl
  by_cases d : T.E cost ≤ T.E (left (W j)) + T.E (right (W k))
  · obtain ⟨L,hL,hbase⟩ := realise W T o d
    have h := Seven.allowed_sum (t := 0) (C := T.map (toSeven i j k)) (L := L) (W := W)
      ⟨hL,le_rfl,fun l m n q => add_nonneg (Seven.root_nn _ _) (hL.2 l m n q).2.2.2.2.2.2.2.2⟩
    have r : 0 ≤ min (T.E (pair (W j))) (T.E (pair (W k))) :=
      le_min (T.nn fun _ => cor_nn _ _ _) (T.nn fun _ => cor_nn _ _ _)
    unfold payoff at hbase; linarith
  · linarith

end Arm

namespace Code
variable (c : Code X Tri) (W : Tri → Sig X) (G : Sig c.Ω)

def res (i : Tri) := G.av (bank (c.Y W i)) c.p / c.n
def credit (i : Tri) := cuts (c.profile W) i - c.res W G i

omit [Fintype X] in
theorem credit_nn (i : Tri) : 0 ≤ c.credit W G i :=
  sub_nonneg.mpr (div_le_div_of_nonneg_right (av_bank_le _ _ _) c.npos.le)

def arm (S : Fin c.n → Sig c.Ω) : Arm.Trial X :=
  Mix.bind (Dist.unif _ c.hn) fun i =>
    Mix.observe c.p G fun q =>
      ⟨⟨c.Ω,q,c.x i,nil _,see (c.x i)⟩,S i⟩

theorem arm_E (S : Fin c.n → Sig c.Ω) (f : Arm X → ℝ) :
    (c.arm G S).E f =
      (∑ i, G.av (fun q => f ⟨⟨c.Ω,q,c.x i,nil _,see (c.x i)⟩,S i⟩) c.p) / c.n := by
  rw [arm,Mix.bind_E,Dist.unif_E]; rfl

theorem arm_credit (S : Fin c.n → Sig c.Ω) (i : Tri) :
    c.credit W G i ≤ Arm.root (W i) (c.arm G S) := by
  have e : (c.arm G S).prior Arm.prior =
      (Dist.unif _ c.hn).bind fun t => c.p.map (c.x t) := by
    rw [arm, Mix.bind_prior]
    congr 1
    funext t; exact Mix.observe_prior _ _ _ _ (c.x t) fun _ => rfl
  rw [Arm.root,e,arm_E,credit,res,av_bank]
  apply sub_le_sub
  · have h := (Dist.unif _ c.hn).I_bind (fun t => c.p.map (c.x t)) (W i)
    rw [Dist.unif_E] at h
    simpa only [cuts,profile,bank,Y,pull_I] using h
  · apply le_of_eq
    congr 1; apply sum_congr rfl; intro t _
    exact congrArg (fun f => G.av f c.p) (funext (pull_I (W i) (c.x t))).symm

theorem arm_offer (i j k : Tri) (S : Fin c.n → Sig c.Ω) {d : ℝ}
    (h : d ≤ c.res W G j + G.av (residual S (c.Y W k)) c.p / c.n -
      G.av (residual S (c.Y W j)) c.p / c.n) :
    Arm.Offer W i j k (c.credit W G) d (c.res W G k) := by
  let T := c.arm G S
  have no (A : Sig c.Ω) : (nil c.Ω).cor A = fun _ => 0 := by
    funext q; rw [cor,nil_I,av_nil_I,sub_zero]
  have u : T.E Arm.cost = 0 := by
    simp [T,arm_E,Arm.cost,no]
  have a : T.E (Arm.left (W j)) = 0 := by
    simp [T,arm_E,Arm.left,no]
  have b : T.E (Arm.right (W k)) = G.av (residual S (c.Y W k)) c.p / c.n := by
    have f (t : Fin c.n) : (see (c.x t)).cor (c.Y W k t) = (c.Y W k t).I := by
      funext q
      rw [cor_comm,cor,see_av_zero (c.x t) (c.Y W k t) q (fun _ _ e => congrArg (W k).row e),
        sub_zero]
    unfold T; rw [arm_E]
    change (∑ t, G.av ((S t).av ((see (c.x t)).cor (c.Y W k t))) c.p) / _ = _
    simp only [f]
    exact congrArg (· / (c.n : ℝ)) (av_sum G (fun t => (S t).av (c.Y W k t).I) c.p).symm
  have e (l : Tri) : T.E (Arm.pair (W l)) =
      c.res W G l - G.av (residual S (c.Y W l)) c.p / c.n := by
    unfold T; rw [arm_E, res, ← sub_div, ← av_sub]
    unfold Sig.residual bank
    simp only [← sum_sub_distrib]
    rw [av_sum G (fun t q => (c.Y W l t).I q - (S t).av (c.Y W l t).I q)]
    congr 1; apply sum_congr rfl
    intro t _
    change G.av ((S t).cor (c.Y W l t)) _ = _
    rw [funext (cor_comm (S t) (c.Y W l t))]; rfl
  refine ⟨T,c.arm_credit W G S,u,?_,?_⟩
  · rw [Arm.A,a,b,e]; linarith
  · rw [Arm.B,a,b,e]; linarith

def pairRate (j k : Tri) := rates (c.profile W) j + rates (c.profile W) k -
  (c.M j ⋈ c.M k).cor G c.p / c.n

theorem offer_dir (i j k : Tri) (hj : j ≠ k) :
    Arm.Offer W i j k (c.credit W G) (c.pairRate W G j k) (c.res W G k) := by
  apply c.arm_offer W G i j k (side (c.Y W j) (c.Y W k) (c.M j))
  unfold pairRate rates profile res; dsimp only
  rw [← add_div, ← sub_div, ← add_div, ← sub_div]
  exact div_le_div_of_nonneg_right (direction _ _ _ _ _ _ (c.indep j k hj)) c.npos.le

theorem offer_single (i j k : Tri) :
    Arm.Offer W i j k (c.credit W G) (c.res W G k) (c.res W G k) := by
  apply c.arm_offer W G i j k (fun _ => nil _)
  have e (l : Tri) : residual (fun _ => nil c.Ω) (c.Y W l) = bank (c.Y W l) := by
    funext q; simp [Sig.residual,bank]
  rw [e,e]; unfold res; linarith

theorem priced_pair {p} (hp : Seven.Price W p) {i j k : Tri} (o : Order3 i j k)
    {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) :
    p.E (c.credit W G) + V v (c.res W G j) (c.res W G k) (c.pairRate W G j k) ≤ M₁_seven W := by
  rw [add_comm, ← le_sub_iff_add_le]
  apply pair_floor hv
  · simpa using Arm.offer_bound (Arm.offer_swap (c.offer_single W G i k j)) o hp
  · simpa using Arm.offer_bound (c.offer_single W G i j k) o hp
  intro t ht
  have h := c.offer_dir W G i k j o.2.2.symm
  have e : c.pairRate W G k j = c.pairRate W G j k := by
    unfold pairRate cor; rw [funext (prod_I_comm (c.M k) (c.M j)),add_comm]
  rw [e] at h
  exact Arm.offer_bound
    (Arm.offer_mix (c.offer_dir W G i j k o.2.2) (Arm.offer_swap h) ht) o hp

end Code
end Marton
