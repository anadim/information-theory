module

public import K2.Catalogue.Colour

@[expose] public section

/-! The one-use game, and the honest strategy at an arbitrary finite action.
Packing is a bijection on *questions*, separate from the verifier's tests. -/

open Finset
open scoped Classical
noncomputable section

namespace K2.Catalogue

set_option synthInstance.maxSize 512

def avg {X : Type} [Fintype X] (f : X → ℝ) : ℝ :=
  (Fintype.card X : ℝ)⁻¹ * ∑ x, f x

section Average
variable {X Y : Type} [Fintype X] [Fintype Y]

theorem avg_equiv (e : X ≃ Y) (f : X → ℝ) : avg f = avg (fun y => f (e.symm y)) := by
  rw [avg, avg, Fintype.card_congr e, Equiv.sum_comp]

theorem avg_prod (f : X × Y → ℝ) : avg f = avg (fun x => avg (fun y => f (x,y))) := by
  unfold avg
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← mul_sum]
  simp only [mul_inv, mul_assoc]

theorem avg_pi [DecidableEq X] (f : X → Y → ℝ) :
    avg (fun a : X → Y => ∏ x, f x (a x)) = ∏ x, avg (f x) := by
  unfold avg
  rw [Fintype.card_fun, Nat.cast_pow, ← inv_pow, prod_mul_distrib, prod_const, card_univ,
    Fintype.prod_sum]

theorem avg_mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => h x) (by positivity)

theorem avg_nonneg {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f :=
  mul_nonneg (by positivity) (sum_nonneg fun x _ => h x)

theorem avg_lower {f : X → ℝ} {S : Finset X} {b : ℝ} (hf : ∀ x, 0 ≤ f x)
    (hb : ∀ x ∈ S, b ≤ f x) :
    (S.card : ℝ) / Fintype.card X * b ≤ avg f := by
  rw [avg, div_eq_inv_mul, mul_assoc, ← nsmul_eq_mul, ← sum_const]
  exact mul_le_mul_of_nonneg_left ((sum_le_sum hb).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) fun x _ _ => hf x)) (by positivity)

end Average

structure PortTest (L H : Type) where
  pay : L → (H × H) → (H × H) → ℚ
  nonneg : ∀ l x y, 0 ≤ pay l x y
  le_one : ∀ l x y, pay l x y ≤ 1

abbrev Hands (G H : Type) := G → H × H
abbrev Chart (G C : Type) [Fintype G] (D : ℕ) := ↥(words G D) → C
abbrev AliceQ (G C H : Type) := C × Hands G H
abbrev AliceA (G C H : Type) [Fintype G] (D : ℕ) := Chart G C D × Hands G H
abbrev Trial (H : Type) := (H × H) × (H × H)

variable {G C H V : Type} [Fintype G] {D : ℕ}

def portLabel (a : Chart G C D) (l : Letter G) : Label G C D :=
  let here := fun w : ↥(short G D) => a ⟨w.val, (mem_words _).mpr ((mem_short _).mp w.prop).le⟩
  let there := fun w : ↥(short G D) => a ⟨l :: w.val, (mem_words _).mpr ((mem_short _).mp w.prop)⟩
  if l.2 then (l.1,there,here) else (l.1,here,there)

def legal (test : (↥(words G D) → Prop) → Prop) (z : C) (a : Chart G C D) : Prop :=
  a ⟨[], by simp⟩ = z ∧ test (fun w => a w = z)

namespace PortTest

variable (M : PortTest (Label G C D) H) (test : (↥(words G D) → Prop) → Prop)

/-- Bob anchors the opposite physical slot at each sign. Only the local
color chart is inspected; no routing is supplied to this verifier. -/
def payoff (x : AliceQ G C H) (y : Hands G H) (a : AliceA G C H D) (b : Hands G H) : ℚ :=
  if legal test x.1 a.1 then
    ∏ g, M.pay (portLabel a.1 (g,false)) ((x.2 g).1, (a.2 g).1) ((b g).1, (y g).1) *
      M.pay (portLabel a.1 (g,true)) ((a.2 g).2, (x.2 g).2) ((y g).2, (b g).2)
  else 0

theorem payoff_nonneg (x : AliceQ G C H) (y : Hands G H) (a : AliceA G C H D) (b : Hands G H) :
    0 ≤ M.payoff test x y a b := by
  unfold payoff
  split
  · exact prod_nonneg fun _ _ => mul_nonneg (M.nonneg _ _ _) (M.nonneg _ _ _)
  · exact le_rfl

theorem payoff_le_one (x : AliceQ G C H) (y : Hands G H) (a : AliceA G C H D) (b : Hands G H) :
    M.payoff test x y a b ≤ 1 := by
  unfold payoff
  split
  · exact prod_le_one₀ (fun _ _ => mul_nonneg (M.nonneg _ _ _) (M.nonneg _ _ _))
      (fun _ _ => (mul_le_of_le_one_left (M.nonneg _ _ _) (M.le_one _ _ _)).trans (M.le_one _ _ _))
  · exact zero_le_one

end PortTest

variable (P : G → Equiv.Perm V)

def opposite (x : V → Hands G H) (i : V) : Hands G H :=
  fun g => ((x (P g i) g).2, (x ((P g).symm i) g).1)

def report (D : ℕ) (x : V → AliceQ G C H) (i : V) : AliceA G C H D :=
  (fun w => (x (path P w.val i)).1, opposite P (fun j => (x j).2) i)

abbrev Questions (G V C H : Type) := (V → AliceQ G C H) × (V → Hands G H)
abbrev Packed (G V C H : Type) := (V → C) × (G × V → Trial H)

def pack : Questions G V C H ≃ Packed G V C H where
  toFun p := (fun i => (p.1 i).1, fun e =>
    ((((p.1 e.2).2 e.1).1, ((p.1 (P e.1 e.2)).2 e.1).2),
      ((p.2 (P e.1 e.2) e.1).2, (p.2 e.2 e.1).1)))
  invFun p := (fun i => (p.1 i, fun g => ((p.2 (g,i)).1.1, (p.2 (g,(P g).symm i)).1.2)),
    fun i g => ((p.2 (g,i)).2.2, (p.2 (g,(P g).symm i)).2.1))
  left_inv p := by simp
  right_inv p := by simp

namespace PortTest

variable [Fintype V] (M : PortTest (Label G C D) H)
  (test : (↥(words G D) → Prop) → Prop)

def honestPay (p : Questions G V C H) : ℝ :=
  ∏ i, (M.payoff test (p.1 i) (p.2 i) (report P D p.1 i) (opposite P p.2 i) : ℝ)

def edge (M : PortTest (Label G C D) H) (l : Label G C D) (t : Trial H) : ℝ :=
  (M.pay l t.1 t.2 : ℝ)^2

theorem honestPay_nonneg (p : Questions G V C H) : 0 ≤ M.honestPay P test p :=
  prod_nonneg fun _ _ => Rat.cast_nonneg.mpr (M.payoff_nonneg _ _ _ _ _)

variable [Fintype C]

theorem honest_product (hy : ∀ i, test (fun w => path P w.val i = i))
    {z : V → C} (hz : z ∈ faithful P D C) (t : G × V → Trial H) :
    M.honestPay P test ((pack P).symm (z,t)) =
      ∏ e, M.edge (labels D (honest P z) (e.1,false) e.2) (t e) := by
  let L := labels D (honest P z)
  let f (g : G) (i : V) : ℝ := M.pay (L (g,false) i) (t (g,i)).1 (t (g,i)).2
  have matchL (g : G) (i : V) : L (g,true) i = L (g,false) ((P g).symm i) := by
    have h := (transmits_iff P univ (z := z) (a := honest P z) (D := D) (fun _ => rfl)).mp
      (honest_transmits P D z) g ((P g).symm i) (mem_univ _)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  let p : Questions G V C H := (pack P).symm (z,t)
  have hlegal (i : V) : legal test (p.1 i).1 (report P D p.1 i).1 := by
    refine ⟨rfl, ?_⟩
    have he : (fun w : ↥(words G D) => (report P D p.1 i).1 w = (p.1 i).1) =
        (fun w => path P w.val i = i) :=
      funext fun w => propext ((mem_filter.mp hz).2 i w.val w.prop)
    rw [he]
    exact hy i
  have local_eq (i : V) :
      (M.payoff test (p.1 i) (p.2 i) (report P D p.1 i) (opposite P p.2 i) : ℝ) =
      ∏ g, f g i * f g ((P g).symm i) := by
    rw [payoff, ite_eq_left (hlegal i), Rat.cast_prod]
    apply prod_congr rfl
    intro g _
    rw [Rat.cast_mul]
    change (M.pay (L (g,false) i) _ _ : ℝ) * (M.pay (L (g,true) i) _ _ : ℝ) = _
    rw [matchL]
    simp only [f, p, report, opposite, pack, Equiv.coe_fn_symm_mk, Equiv.symm_apply_apply]
  change (∏ i, (M.payoff test (p.1 i) (p.2 i) (report P D p.1 i) (opposite P p.2 i) : ℝ)) = _
  simp_rw [local_eq]
  rw [prod_comm, Fintype.prod_prod_type]
  apply prod_congr rfl
  intro g _
  change (∏ i, f g i * f g ((P g).symm i)) = ∏ i, f g i ^ 2
  rw [prod_mul_distrib, Equiv.prod_comp (P g).symm (f g), prod_pow, sq]

theorem honest_score [Fintype H] [Nonempty C]
    (hy : ∀ i, test (fun w => path P w.val i = i))
    (hc : 4 * (words G D).card ≤ Fintype.card C)
    {a : ℝ} (ha : 0 ≤ a) (he : ∀ l, a ≤ avg (M.edge l)) :
    (2:ℝ)⁻¹ ^ Fintype.card V * a ^ (Fintype.card G * Fintype.card V) ≤
      avg (M.honestPay P test) := by
  have hprob : (2:ℝ)⁻¹ ^ Fintype.card V ≤
      ((faithful P D C).card : ℝ) / Fintype.card (V → C) := by
    rw [inv_pow, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast faithful_count P hc
  rw [avg_equiv (pack P), avg_prod]
  apply (mul_le_mul_of_nonneg_right hprob (pow_nonneg ha _)).trans
  apply avg_lower (fun z => avg_nonneg fun t => M.honestPay_nonneg P test _)
  intro z hz
  simp_rw [M.honest_product P test hy hz]
  refine le_trans ?_ (avg_pi (fun e : G × V =>
    M.edge (labels D (honest P z) (e.1,false) e.2))).symm.le
  rw [← Fintype.card_prod, ← card_univ, ← prod_const]
  exact prod_le_prod₀ (fun _ _ => ha) fun _ _ => he _

end PortTest

#print axioms PortTest.honest_score

end K2.Catalogue
