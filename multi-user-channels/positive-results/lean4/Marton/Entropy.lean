import Marton.TwoLaw

/-! Shannon entropy formulas for the posterior calculus. All entropies
and operational rates use the same unit (nats). -/

noncomputable section
namespace Marton
open Sig

namespace Sig
variable {Ω : Type} [Fintype Ω] (A B : Sig Ω) (p : Dist Ω)

def H := (A.out p).H
def noise := p.E fun i => (A.row i).H
def mi := A.H p + B.H p - (A ⋈ B).H p

theorem H_eq : A.H p = A.I p + A.noise p := (sub_add_cancel _ _).symm

theorem av_H : B.av A.H p = B.av A.I p + A.noise p := by
  rw [funext (A.H_eq), av_add]
  exact congrArg (B.av A.I p + ·) (B.av_E p fun i => (A.row i).H)

theorem prod_noise : (A ⋈ B).noise p = A.noise p + B.noise p := by
  simp only [noise, prod, Dist.joint_H, Dist.E_const, Dist.E_add]

theorem cor_entropy : A.cor B p = A.H p - B.av A.H p := by
  rw [av_H,H_eq,cor]; ring

theorem cor_mutual : A.cor B p = A.mi B p := by
  rw [cor_comm,cor_entropy,mi]
  unfold H av
  rw [out_prod,Dist.joint_H]; ring

/-- Zero information here means factorization of the joint probability mass,
including on letters of probability zero. -/
theorem cor_zero_iff : A.cor B p = 0 ↔
    ∀ a b, (A ⋈ B).out p (a,b) = A.out p a * B.out p b := by
  let q := fun a => B.out (A.post p a)
  have mean : (A.out p).bind q = B.out p :=
    Dist.ext fun b => A.av_E p (fun i => B.row i b)
  have eq : A.cor B p = 0 ↔ ∀ a, A.out p a ≠ 0 → ∀ b, A.out p b ≠ 0 → q a = q b := by
    rw [cor_comm,cor_entropy,sub_eq_zero,← Dist.bind_H_eq,mean]; rfl
  rw [eq,out_prod]
  change _ ↔ ∀ a b, A.out p a * q a b = A.out p a * B.out p b
  constructor
  · intro h a b
    by_cases ha : A.out p a = 0
    · simp [ha]
    have e : B.out p b = q a b := by
      rw [← mean]
      exact ((A.out p).E_congr (g := fun _ => q a b)
        (fun z hz => by rw [h z hz a ha])).trans ((A.out p).E_const _)
    rw [e]
  · intro h a ha b hb
    exact Dist.ext fun i => (mul_left_cancel₀ ha (h a i)).trans (mul_left_cancel₀ hb (h b i)).symm

end Sig

variable {X : Type} [Fintype X]

/-- I(T;Y), using the conditional input laws indexed by the selector T. -/
def Mix.info {α : Type*} (C : Mix α) (q : α → Dist X) (Y : Sig X) :=
  Y.H (C.prior q) - C.E (fun a => Y.H (q a))

theorem Mix.info_eq {α : Type*} (C : Mix α) (q : α → Dist X) (Y : Sig X) :
    C.info q Y = Y.I (C.prior q) - C.E (fun a => Y.I (q a)) := by
  have e : Y.noise (C.prior q) = C.E (fun a => Y.noise (q a)) :=
    C.w.bind_E (fun i => q (C.draw i)) (fun x => (Y.row x).H)
  simp only [info,H_eq,Mix.E_add,e]; ring

namespace Cloud
open Cell
variable (C : Cloud X) (Y Z : Sig X)

/-- The two individual caps and the sum cap on the *same* finite law.
The conditional mutual informations are averages over the cloud. -/
theorem entropy_formula :
    let u := C.E fun c => c.U.mi (Y.pull c.x) c.p
    let v := C.E fun c => c.V.mi (Z.pull c.x) c.p
    C.capY Y = C.info Cell.prior Y + u ∧
    C.capZ Z = C.info Cell.prior Z + v ∧
    C.score Y Z = min (C.info Cell.prior Y) (C.info Cell.prior Z) + u + v -
      C.E (fun c => c.U.mi c.V c.p) := by
  have e (W : Sig X) : C.info Cell.prior W = C.total W - C.E (cut W) := by
    rw [Mix.info_eq,show cut W = fun c => W.I c.prior from funext fun c => pull_I W c.x c.p]
    rfl
  have u : C.privateY Y = C.E (fun c => c.U.mi (Y.pull c.x) c.p) := by
    rw [privateY,← Mix.E_sub]
    congr 1; funext c; rw [← cor_mutual,cor_comm]; rfl
  have v : C.privateZ Z = C.E (fun c => c.V.mi (Z.pull c.x) c.p) := by
    rw [privateZ,← Mix.E_sub]
    congr 1; funext c; rw [← cor_mutual,cor_comm]; rfl
  dsimp only
  rw [← u,← v,e,e,score_formula,show (cost : Cell X → ℝ) = fun c => c.U.mi c.V c.p from
    funext fun c => cor_mutual _ _ _]
  unfold capY capZ privateY privateZ
  exact ⟨by ring, by ring, rfl⟩

end Cloud
end Marton
