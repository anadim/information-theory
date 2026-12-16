module

public import K2.Catalogue.Scalar
public import K2.Defs

@[expose] public section

/-! Encode the typed one-use table on finite ordinals, preserving every
repeated-game strategy value in both directions. -/

open Finset
open scoped Classical
noncomputable section

namespace K2.Catalogue

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 600000

def encode (X : Type) [Fintype X] (n : ℕ) : (Fin n → X) ≃ (Fin n → Fin (Fintype.card X)) :=
  (Equiv.refl (Fin n)).arrowCongr (Fintype.equivFin X)

def strategy (X A : Type) [Fintype X] [Fintype A] (n : ℕ) :
    ((Fin n → X) → Fin n → A) ≃
      ((Fin n → Fin (Fintype.card X)) → Fin n → Fin (Fintype.card A)) :=
  (encode X n).arrowCongr (encode A n)

theorem decode_strategy {X A : Type} [Fintype X] [Fintype A] {n : ℕ}
    (f : (Fin n → X) → Fin n → A) (x : Fin n → Fin (Fintype.card X)) (i : Fin n) :
    (Fintype.equivFin A).symm (strategy X A n f x i) = f ((encode X n).symm x) i :=
  (Fintype.equivFin A).symm_apply_apply _

namespace PortTest

variable {G H C : Type} [Fintype G] [Fintype H] [Fintype C] {D : ℕ}
    (M : PortTest (Label G C D) H) (test : (↥(words G D) → Prop) → Prop)

def score (n : ℕ) (f : (Fin n → AliceQ G C H) → Fin n → AliceA G C H D)
    (g : (Fin n → Hands G H) → Fin n → Hands G H) : ℝ :=
  avg (fun p : Questions G (Fin n) C H =>
    ∏ i, (M.payoff test (p.1 i) (p.2 i) (f p.1 i) (g p.2 i) : ℝ))

variable [Nonempty H] [Nonempty C]

def ratGame : RatFreeGame where
  qA := Fintype.card (AliceQ G C H)
  qB := Fintype.card (Hands G H)
  aA := Fintype.card (AliceA G C H D)
  aB := Fintype.card (Hands G H)
  qA_pos := Fintype.card_pos
  qB_pos := Fintype.card_pos
  aA_pos := Fintype.card_pos
  aB_pos := Fintype.card_pos
  payoff x y a b := M.payoff test ((Fintype.equivFin _).symm x) ((Fintype.equivFin _).symm y)
    ((Fintype.equivFin _).symm a) ((Fintype.equivFin _).symm b)
  payoff_nonneg _ _ _ _ := M.payoff_nonneg _ _ _ _ _
  payoff_le_one _ _ _ _ := M.payoff_le_one _ _ _ _ _

theorem stratVal_eq (n : ℕ) (f : (Fin n → AliceQ G C H) → Fin n → AliceA G C H D)
    (g : (Fin n → Hands G H) → Fin n → Hands G H) :
    (M.ratGame test).stratVal n (strategy _ _ n f) (strategy _ _ n g) = M.score test n f g := by
  let E := (encode (AliceQ G C H) n).prodCongr (encode (Hands G H) n)
  unfold RatFreeGame.stratVal score
  rw [avg_equiv E, avg, Fintype.sum_prod_type]
  congr 1
  · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_fin, ← mul_pow, Nat.cast_pow]
    rfl
  · apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    apply prod_congr rfl
    intro i _
    exact congrArg (fun a : ℚ => (a : ℝ))
      (congrArg₂ (M.payoff test ((E.symm (x,y)).1 i) ((E.symm (x,y)).2 i))
        (decode_strategy f x i) (decode_strategy g y i))

theorem score_le_val (n : ℕ) (f : (Fin n → AliceQ G C H) → Fin n → AliceA G C H D)
    (g : (Fin n → Hands G H) → Fin n → Hands G H) :
    M.score test n f g ≤ (M.ratGame test).val n :=
  (M.stratVal_eq test n f g).symm.le.trans ((M.ratGame test).stratVal_le_val n _ _)

theorem val_le (n : ℕ) {r : ℝ} (h : ∀ f g, M.score test n f g ≤ r) :
    (M.ratGame test).val n ≤ r := by
  refine csSup_le ((M.ratGame test).val_nonempty n) ?_
  rintro _ ⟨f,g,rfl⟩
  obtain ⟨f',rfl⟩ := (strategy (AliceQ G C H) (AliceA G C H D) n).surjective f
  obtain ⟨g',rfl⟩ := (strategy (Hands G H) (Hands G H) n).surjective g
  rw [stratVal_eq]
  exact h f' g'

end PortTest

variable {K H J G C : Type} [Field K] [Fintype K] [AddCommGroup H] [Module K H]
    [Fintype J] [Nonempty J] [Fintype H] [Fintype G] [Fintype C] [Nonempty C] {D n : ℕ}

theorem yes_score (B : Pairing K (H × H)) (U : Label G C D → J → Equiv.Perm (H × H))
    (θ : Label G C D → J → Target K) (P : G → Equiv.Perm (Fin n))
    (test : (↥(words G D) → Prop) → Prop)
    (hy : ∀ i, test (fun w => path P w.val i = i))
    (hc : 4 * (words G D).card ≤ Fintype.card C) (hH : 2 ≤ Fintype.card (H × H)) :
    benchmark (price K J) (Fintype.card G) ^ n ≤ ((B.scalar U θ).ratGame test).val n := by
  apply le_trans _ ((B.scalar U θ).score_le_val test n (report P D) (opposite P))
  have h := honest_benchmark B U θ P test hy hc hH
  rw [Fintype.card_fin] at h
  apply h.trans_eq
  unfold PortTest.score
  exact congrArg (fun inst : Fintype (Questions G (Fin n) C H) =>
    @avg _ inst ((B.scalar U θ).honestPay P test)) (Subsingleton.elim _ _)

#print axioms PortTest.stratVal_eq
#print axioms PortTest.val_le
#print axioms yes_score

end K2.Catalogue
