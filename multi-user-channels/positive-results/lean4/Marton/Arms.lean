import Marton.Price

/-! Embed the root / one pair / two satellites construction into all
seven layers. A zero-rate layer need not be removed from any error set. -/

noncomputable section
namespace Marton
open Sig
def Mix.map {α β : Type*} (C : Mix α) (f : α → β) : Mix β :=
  ⟨C.Idx,C.w,fun i => f (C.draw i)⟩
theorem Mix.map_E {α β : Type*} (C : Mix α) (f : α → β) (g : β → ℝ) :
    (C.map f).E g = C.E (fun a => g (f a)) := rfl

structure Arm (X : Type) extends Cell X where
  P : Sig Ω

namespace Arm
variable {X : Type} [Fintype X]

abbrev Trial (X : Type) := Mix (Arm X)
def prior (a : Arm X) := a.toCell.prior
abbrev toSeven (i j k : Tri) (a : Arm X) : Layers X :=
  ⟨a.Ω, a.p, a.x, fun l => if l = i then a.P else nil _,
    fun l => if l = j then a.U else if l = k then a.V else nil _⟩

def book (i j k : Tri) (e f g r s t : ℝ) : Ledger :=
  ⟨fun l => if l=j then r else if l=k then s else 0, fun l => if l=i then t else 0,
   fun l => if l=j then e else if l=k then f else 0, fun l => if l=i then g else 0⟩

def root (Y : Sig X) (C : Trial X) := Y.I (C.prior prior) - C.E (fun a => Y.I (prior a))
def pair (Y : Sig X) (a : Arm X) := a.P.cor (Y.pull a.x) a.p
def left (Y : Sig X) (a : Arm X) := a.P.av (a.U.cor (Y.pull a.x)) a.p
def right (Y : Sig X) (a : Arm X) := a.P.av (a.V.cor (Y.pull a.x)) a.p
def cost (a : Arm X) := a.P.av (a.U.cor a.V) a.p

private theorem av_nil {Ω} [Fintype Ω] (f : Dist Ω → ℝ) : (nil Ω).av f = f :=
  funext (nil_av _)

private theorem zero_av {Ω} [Fintype Ω] (A : Sig Ω) :
    A.av (nil Ω).I = (nil Ω).I := by funext p; rw [av_nil_I,nil_I]

private theorem merge {Ω} [Fintype Ω] (A B : Sig Ω) (f : Dist Ω → ℝ) :
    (A ⋈ B).av f = A.av (B.av f) := funext (prod_av _ _ _)

private theorem post_chain {Ω} [Fintype Ω] (P U Y : Sig Ω) (p : Dist Ω) :
    Y.av (P ⋈ U).I p = Y.av P.I p + P.av (Y.av U.I) p := by rw [av_chain, av_comm]

omit [Fintype X] in
private theorem joint_swap (C : Trial X) :
    C.E (fun a => a.P.av (a.V ⋈ a.U).I a.p) = C.E (fun a => a.P.av (a.U ⋈ a.V).I a.p) := by
  congr 1; funext a; rw [funext (prod_I_comm a.V a.U)]

omit [Fintype X] in
set_option maxHeartbeats 1800000 in
theorem embed (W : Tri → Sig X) (C : Trial X) {i j k : Tri} (o : Order3 i j k)
    {e f r s t : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (eu : e ≤ C.E (fun a => a.P.av a.U.I a.p))
    (ev : f ≤ C.E (fun a => a.P.av a.V.I a.p))
    (ej : e+f ≤ C.E (fun a => a.P.av (a.U ⋈ a.V).I a.p))
    (ru : r ≤ e - C.E (fun a => a.P.av ((W j).pull a.x |>.av a.U.I) a.p))
    (rv : s ≤ f - C.E (fun a => a.P.av ((W k).pull a.x |>.av a.V.I) a.p))
    (tj : t ≤ C.E (pair (W j))) (tk : t ≤ C.E (pair (W k))) :
    Seven.Valid W (C.map (toSeven i j k))
      (book i j k e f (C.E (fun a => a.P.I a.p)) r s t) := by
  constructor
  · intro l
    simp only [book]
    split_ifs <;> exact ⟨by linarith, by linarith⟩
  have pf (Y : Sig X) :
      C.E (pair Y) = C.E (fun a => a.P.I a.p) -
        C.E (fun a => (Y.pull a.x).av a.P.I a.p) :=
    C.E_sub _ _
  rw [pf] at tj tk
  have ej' : f+e ≤ C.E (fun a => a.P.av (a.V ⋈ a.U).I a.p) := by
    rw [joint_swap,add_comm]; exact ej
  simp only [post_chain, Mix.E_add] at ej ej'
  intro a b c h
  rcases o.cases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  all_goals
    simp only [Seven.Rows, Seven.room, Seven.post, book, Mix.map_E, toSeven,
      o.1,o.1.symm,o.2.1,o.2.1.symm,o.2.2.symm, ↓reduceIte, merge, av_nil, zero_av,
      chain, nil_I, post_chain, Mix.E_add, Mix.E_const, add_zero, zero_add,
      sub_self, le_refl, true_and, and_true]
    repeat' first | apply And.intro | assumption | exact le_rfl | linarith only [ru,rv,tj,tk,eu,ev,ej,ej']

def payoff (Y Z : Sig X) (C : Trial X) :=
  min (C.E (pair Y)) (C.E (pair Z)) + C.E (left Y) + C.E (right Z) - C.E cost

omit [Fintype X] in
theorem realise (W : Tri → Sig X) (C : Trial X) {i j k : Tri} (o : Order3 i j k)
    (h : C.E cost ≤ C.E (left (W j)) + C.E (right (W k))) :
    ∃ L, Seven.Valid W (C.map (toSeven i j k)) L ∧ L.base = payoff (W j) (W k) C := by
  let b := min (C.E cost) (C.E (left (W j)))
  let d := C.E cost - b
  let e := C.E (fun a => a.P.av a.U.I a.p)
  let f := C.E (fun a => a.P.av a.V.I a.p)
  let r := C.E (left (W j)) - b
  let s := C.E (right (W k)) - d
  let t := min (C.E (pair (W j))) (C.E (pair (W k)))
  have hb : 0 ≤ b := le_min (C.nn fun _ => av_nn _ (cor_nn _ _) _)
    (C.nn fun _ => av_nn _ (cor_nn _ _) _)
  have hd : 0 ≤ d := sub_nonneg.mpr (min_le_left _ _)
  have hr : 0 ≤ r := sub_nonneg.mpr (min_le_right _ _)
  have hs : 0 ≤ s := by
    have u : 0 ≤ C.E (right (W k)) := C.nn fun _ => av_nn _ (cor_nn _ _) _
    unfold s d b; rcases le_total (C.E cost) (C.E (left (W j))) with g|g
    · rw [min_eq_left g]; linarith
    · rw [min_eq_right g]; linarith
  have ht : 0 ≤ t := le_min (C.nn fun _ => cor_nn _ _ _) (C.nn fun _ => cor_nn _ _ _)
  have a : C.E (left (W j)) =
      e - C.E (fun a => a.P.av (((W j).pull a.x).av a.U.I) a.p) := by
    rw [show left (W j) = fun a => a.P.av (a.U.cor ((W j).pull a.x)) a.p by rfl]
    simp only [av_cor, Mix.E_sub, e]
  have z : C.E (right (W k)) =
      f - C.E (fun a => a.P.av (((W k).pull a.x).av a.V.I) a.p) := by
    rw [show right (W k) = fun a => a.P.av (a.V.cor ((W k).pull a.x)) a.p by rfl]
    simp only [av_cor, Mix.E_sub, f]
  have g : C.E cost = e+f - C.E (fun a => a.P.av (a.U ⋈ a.V).I a.p) := by
    unfold e f; rw [← Mix.E_add, ← Mix.E_sub]
    congr 1; funext q
    rw [cost, funext (cor_comm q.U q.V), av_cor, av_chain]; ring
  refine ⟨book i j k (e-b) (f-d) (C.E fun a => a.P.I a.p) r s t,
    embed W C o hr hs ht (sub_le_self _ hb) (sub_le_self _ hd)
      ?_ ?_ ?_ (min_le_left _ _) (min_le_right _ _), ?_⟩
  · unfold d; linarith only [g]
  · unfold r; linarith only [a]
  · unfold s; linarith only [z]
  · rw [Ledger.base, o.sum]
    simp only [book,o.1,o.1.symm,o.2.1,o.2.1.symm,o.2.2.symm, ↓reduceIte]
    unfold payoff r s t d
    ring

end Arm
end Marton
