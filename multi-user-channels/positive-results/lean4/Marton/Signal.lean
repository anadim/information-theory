import Marton.Basic

/-! A signal is a finite stochastic matrix. Juxtaposing signals always uses
independent randomness conditional on their common input. `av` applies a
functional to the posterior and averages over the observation. -/

noncomputable section
open Finset
namespace Marton

structure Sig (X : Type) where
  Out : Type
  [fin : Fintype Out]
  row : X → Dist Out

attribute [instance] Sig.fin

namespace Sig
variable {X Y : Type} [Fintype X] [Fintype Y]

abbrev pull (A : Sig Y) (x : X → Y) : Sig X := ⟨A.Out, fun i => A.row (x i)⟩
abbrev see (f : X → Y) : Sig X := ⟨Y, fun i => Dist.pure (f i)⟩
abbrev nil (X : Type) : Sig X := see fun _ => ()
abbrev prod (A B : Sig X) : Sig X :=
  ⟨A.Out × B.Out, fun i => (A.row i).joint fun _ => B.row i⟩
scoped infixl:65 " ⋈ " => Marton.Sig.prod

def out (A : Sig X) (p : Dist X) : Dist A.Out := p.bind A.row
def I (A : Sig X) (p : Dist X) : ℝ := (A.out p).H - p.E fun i => (A.row i).H

def post (A : Sig X) (p : Dist X) (o : A.Out) : Dist X :=
  if h : A.out p o = 0 then p
  else
    { mass := fun i => p i * A.row i o / A.out p o
      nn := fun i => div_nonneg (mul_nonneg (p.nn i) ((A.row i).nn o)) ((A.out p).nn o)
      total := by simp only [div_eq_mul_inv, ← sum_mul]; exact mul_inv_cancel₀ h }

def av (A : Sig X) (f : Dist X → ℝ) (p : Dist X) : ℝ :=
  (A.out p).E fun o => f (A.post p o)

def cor (A B : Sig X) (p : Dist X) : ℝ := A.I p - B.av A.I p

theorem I_nn (A : Sig X) (p : Dist X) : 0 ≤ A.I p :=
  sub_nonneg.mpr (p.bind_H A.row)

theorem I_card (A : Sig X) (p : Dist X) : A.I p ≤ Fintype.card A.Out :=
  (sub_le_self _ (p.E_nonneg fun i => (A.row i).H_nn)).trans (A.out p).H_card

theorem I_zero (A : Sig X) (p : Dist X) : A.I p = 0 ↔
    ∀ i, p i ≠ 0 → ∀ j, p j ≠ 0 → A.row i = A.row j := by
  rw [I, sub_eq_zero]; exact p.bind_H_eq A.row

@[simp] theorem pull_I (A : Sig Y) (x : X → Y) (p : Dist X) :
    (A.pull x).I p = A.I (p.map x) := by
  have h : (A.pull x).out p = A.out (p.map x) := by
    apply Dist.ext; intro i
    exact (Dist.map_E p x fun j => A.row j i).symm
  rw [I, I, h, Dist.map_E]

theorem see_I (x : X → Y) (p : Dist X) : (see x).I p = (p.map x).H := by
  unfold I
  have h : p.E (fun i => ((see x).row i).H) = 0 := by simp [see]
  rw [h, sub_zero]; rfl

@[simp] theorem nil_I (p : Dist X) : (nil X).I p = 0 :=
  (I_zero _ _).mpr fun _ _ _ _ => rfl

theorem bayes (A : Sig X) (p : Dist X) (o : A.Out) (i : X) :
    A.out p o * A.post p o i = p i * A.row i o := by
  unfold post
  split
  next h =>
    have h₀ : p.E (fun j => A.row j o) = 0 := h
    rw [h, zero_mul]
    by_cases hi : p i = 0
    · rw [hi, zero_mul]
    · rw [(p.E_eq_zero (fun j => (A.row j).nn o)).mp h₀ i hi, mul_zero]
  next h => exact mul_div_cancel₀ _ h

theorem av_mono (A : Sig X) {f g : Dist X → ℝ} (h : ∀ q, f q ≤ g q) (p : Dist X) :
    A.av f p ≤ A.av g p := (A.out p).E_mono fun _ => h _

theorem av_nn (A : Sig X) {f : Dist X → ℝ} (h : ∀ q, 0 ≤ f q) (p : Dist X) :
    0 ≤ A.av f p := (A.out p).E_nonneg fun _ => h _

@[simp] theorem av_const (A : Sig X) (c : ℝ) (p : Dist X) :
    A.av (fun _ => c) p = c := Dist.E_const _ _

theorem av_add (A : Sig X) (f g : Dist X → ℝ) (p : Dist X) :
    A.av (fun q => f q + g q) p = A.av f p + A.av g p := Dist.E_add _ _ _

theorem av_sub (A : Sig X) (f g : Dist X → ℝ) (p : Dist X) :
    A.av (fun q => f q - g q) p = A.av f p - A.av g p := Dist.E_sub _ _ _

theorem av_mul (A : Sig X) (c : ℝ) (f : Dist X → ℝ) (p : Dist X) :
    A.av (fun q => c * f q) p = c * A.av f p := Dist.E_mul _ _ _

theorem av_E (A : Sig X) (p : Dist X) (f : X → ℝ) :
    A.av (fun q => q.E f) p = p.E f := by
  simp only [av, Dist.E, mul_sum, ← mul_assoc, bayes]
  rw [sum_comm]
  simp only [← sum_mul, ← mul_sum, Dist.total, mul_one]

theorem av_I_le (A B : Sig X) (p : Dist X) : A.av B.I p ≤ B.I p := by
  have h : (A.out p).bind (fun o => B.out (A.post p o)) = B.out p := by
    apply Dist.ext; intro i
    exact A.av_E p (fun j => B.row j i)
  have e := (A.out p).bind_H (fun o => B.out (A.post p o))
  rw [h] at e
  unfold I
  rw [av_sub, av_E]
  exact sub_le_sub e le_rfl

theorem cor_nn (A B : Sig X) (p : Dist X) : 0 ≤ A.cor B p :=
  sub_nonneg.mpr (av_I_le _ _ _)

theorem out_prod (A B : Sig X) (p : Dist X) :
    (A ⋈ B).out p = (A.out p).joint fun o => B.out (A.post p o) := by
  apply Dist.ext; rintro ⟨o, t⟩
  change p.E (fun i => A.row i o * B.row i t) =
    A.out p o * (A.post p o).E (fun i => B.row i t)
  simp only [Dist.E, mul_sum, ← mul_assoc, bayes]

theorem chain (A B : Sig X) (p : Dist X) :
    (A ⋈ B).I p = A.I p + A.av B.I p := by
  have e (i : X) : ((A ⋈ B).row i).H = (A.row i).H + (B.row i).H := by
    change ((A.row i).joint (fun _ => B.row i)).H = _
    rw [Dist.joint_H, Dist.E_const]
  unfold I
  simp only [out_prod, Dist.joint_H, e, Dist.E_add, av_sub, av_E]
  unfold av; ring

theorem prod_I_comm (A B : Sig X) (p : Dist X) :
    (A ⋈ B).I p = (B ⋈ A).I p := by
  have h (i : X) : ((A ⋈ B).row i).H = ((B ⋈ A).row i).H := by
    apply Fintype.sum_equiv (Equiv.prodComm A.Out B.Out)
    intro o
    exact congrArg Real.negMulLog (mul_comm (A.row i o.1) (B.row i o.2))
  unfold I; simp only [h]
  congr 1
  apply Fintype.sum_equiv (Equiv.prodComm A.Out B.Out)
  intro o
  apply congrArg Real.negMulLog
  exact p.E_congr fun i _ => mul_comm (A.row i o.1) (B.row i o.2)

theorem cor_comm (A B : Sig X) (p : Dist X) : A.cor B p = B.cor A p := by
  unfold cor; linarith [A.chain B p, B.chain A p, A.prod_I_comm B p]

theorem cor_le (A B : Sig X) (p : Dist X) : A.cor B p ≤ A.I p :=
  sub_le_self _ (B.av_nn A.I_nn p)

theorem prod_av (A B : Sig X) (f : Dist X → ℝ) (p : Dist X) :
    (A ⋈ B).av f p = A.av (B.av f) p := by
  unfold av
  rw [out_prod, Dist.joint_E]
  apply Dist.E_congr; intro o ho
  apply Dist.E_congr; intro t ht
  apply congrArg f
  apply Dist.ext; intro i
  apply mul_left_cancel₀ (mul_ne_zero ho ht)
  have e := (A ⋈ B).bayes p (o, t) i
  rw [out_prod] at e
  refine e.trans ?_
  change p i * (A.row i o * B.row i t) = _ * _ * _
  rw [mul_assoc (A.out p o), bayes, ← mul_assoc (A.out p o), bayes, mul_assoc]

theorem av_comm (A B : Sig X) (f : Dist X → ℝ) (p : Dist X) :
    A.av (B.av f) p = B.av (A.av f) p := by
  rw [← prod_av, ← prod_av]
  apply Fintype.sum_equiv (Equiv.prodComm A.Out B.Out)
  intro o
  have e : (A ⋈ B).out p o = (B ⋈ A).out p o.swap :=
    p.E_congr fun i _ => mul_comm (A.row i o.1) (B.row i o.2)
  change (A ⋈ B).out p o * _ = (B ⋈ A).out p o.swap * f ((B ⋈ A).post p o.swap)
  rw [← e]
  by_cases h : (A ⋈ B).out p o = 0
  · simp [h]
  congr 2
  apply congrArg f
  apply Dist.ext; intro i
  apply mul_left_cancel₀ h
  rw [bayes, e, bayes]
  exact congrArg (p i * ·) (mul_comm (A.row i o.1) (B.row i o.2))

theorem av_av_le (A B C : Sig X) (p : Dist X) : A.av (B.av C.I) p ≤ B.av C.I p := by
  rw [av_comm]; exact B.av_mono (A.av_I_le C) p

theorem av_av_le' (A B C : Sig X) (p : Dist X) : A.av (B.av C.I) p ≤ A.av C.I p :=
  A.av_mono (B.av_I_le C) p

theorem av_dpi (A B C : Sig X) (p : Dist X) (h : A.av B.I p = 0) :
    A.av C.I p ≤ B.av C.I p := by
  have hc := A.av_mono (fun q => (cor_comm C B q).le.trans (cor_le B C q)) p
  unfold cor at hc
  rw [av_sub, h] at hc
  linarith [av_av_le A B C p]

theorem see_av_zero (x : X → Y) (A : Sig X) (p : Dist X)
    (h : ∀ i j, x i = x j → A.row i = A.row j) : (see x).av A.I p = 0 := by
  classical
  rw [av, Dist.E_eq_zero _ (fun _ => I_nn _ _)]
  intro o ho
  have e (i : X) (hi : (see x).post p o i ≠ 0) : x i = o := by
    by_contra hx
    have he := (see x).bayes p o i
    have h0 : (see x).row i o = 0 := ite_eq_right (Ne.symm hx)
    rw [h0, mul_zero] at he
    exact mul_ne_zero ho hi he
  exact (A.I_zero _).mpr fun i hi j hj => h i j ((e i hi).trans (e j hj).symm)

@[simp] theorem see_av_self (x : X → Y) (p : Dist X) : (see x).av (see x).I p = 0 :=
  see_av_zero x _ _ fun _ _ h => congrArg Dist.pure h

@[simp] theorem nil_av (f : Dist X → ℝ) (p : Dist X) : (nil X).av f p = f p := by
  have e : (nil X).out p () = 1 := by
    simpa using (show ∑ o : Unit, (nil X).out p o = 1 from ((nil X).out p).total)
  have h : (nil X).post p () = p := by
    apply Dist.ext; intro i
    have a := (nil X).bayes p () i
    have b : (nil X).row i () = 1 := ite_eq_left rfl
    rwa [b, e, one_mul, mul_one] at a
  change (∑ o : Unit, (nil X).out p o * f ((nil X).post p o)) = _
  simp [e, h]

end Sig
end Marton
