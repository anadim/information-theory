module

public import IC.RegistryCoupling

@[expose] public section

/-!
# The relay information budget and the common-tape comparison

The underlying sample spaces here are finite and uniform: the message, the
fresh tape, or their product. Random variables need not themselves be uniform.
All entropies are in bits.
-/

namespace Relay.Budget

open Finset
open scoped BigOperators

section Entropy

noncomputable section
open scoped Classical

variable {Ω A B C E : Type} [Fintype Ω]

def fiber (X : Ω → A) (x : A) : Finset Ω := {i | X i = x}

@[simp] theorem mem_fiber {X : Ω → A} {x : A} {i : Ω} :
    i ∈ fiber X x ↔ X i = x := by simp [fiber]

theorem fiber_pos (X : Ω → A) (i : Ω) :
    0 < ((fiber X (X i)).card : ℝ) := by
  exact_mod_cast card_pos.mpr (show (fiber X (X i)).Nonempty from ⟨i, by simp⟩)

def H (X : Ω → A) : ℝ :=
  𝔼 i, (Real.log (Fintype.card Ω) - Real.log (fiber X (X i)).card) / Real.log 2

def condH (X : Ω → A) (Y : Ω → B) : ℝ :=
  H (fun i => (X i, Y i)) - H Y

def info (X : Ω → A) (Y : Ω → B) : ℝ := H Y - condH Y X

theorem logTwo_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem H_le_of_factors (X : Ω → A) (Y : Ω → B)
    (h : ∀ i j, Y i = Y j → X i = X j) : H X ≤ H Y := by
  refine expect_le_expect fun i _ => div_le_div_of_nonneg_right
    (sub_le_sub_left (Real.log_le_log (fiber_pos Y i) ?_) _) logTwo_pos.le
  exact_mod_cast card_le_card (show fiber Y (Y i) ⊆ fiber X (X i) from
    fun j hj => mem_fiber.mpr (h j i (mem_fiber.mp hj)))

theorem H_congr (X : Ω → A) (Y : Ω → B)
    (h : ∀ i j, X i = X j ↔ Y i = Y j) : H X = H Y :=
  le_antisymm (H_le_of_factors X Y fun i j => (h i j).mpr)
    (H_le_of_factors Y X fun i j => (h i j).mp)

theorem H_comm (X : Ω → A) (Y : Ω → B) :
    H (fun i => (X i, Y i)) = H (fun i => (Y i, X i)) :=
  H_congr _ _ fun i j => by simp [and_comm]

theorem info_comm (X : Ω → A) (Y : Ω → B) : info X Y = info Y X := by
  rw [info, info, condH, condH, H_comm]
  ring

theorem H_equiv {Ω' : Type} [Fintype Ω'] (e : Ω ≃ Ω') (X : Ω' → A) :
    H (fun i => X (e i)) = H X := by
  refine Fintype.expect_equiv e _ _ fun i => ?_
  have he : (fiber (fun j => X (e j)) (X (e i))).card = (fiber X (X (e i))).card :=
    card_equiv e (by intro j; simp)
  rw [he, Fintype.card_congr e]

@[simp] theorem H_const (x : A) : H (fun _ : Ω => x) = 0 := by
  simp [H, fiber]

theorem H_id [Nonempty Ω] : H (@id Ω) = Real.log (Fintype.card Ω) / Real.log 2 := by
  have hf (i : Ω) : fiber id i = {i} := by ext; simp
  simp [H, hf]

theorem condH_nonneg (X : Ω → A) (Y : Ω → B) : 0 ≤ condH X Y :=
  sub_nonneg.mpr (H_le_of_factors _ _ fun _ _ h => congrArg Prod.snd h)

theorem condH_const (X : Ω → A) (y : B) : condH X (fun _ => y) = H X := by
  rw [condH, H_const, sub_zero]
  exact H_congr _ _ fun i j => by simp

theorem condH_chain (X : Ω → A) (Y : Ω → B) (Z : Ω → C) :
    condH (fun i => (X i, Y i)) Z =
      condH X (fun i => (Y i, Z i)) + condH Y Z := by
  unfold condH
  rw [H_congr (fun i => ((X i, Y i), Z i)) (fun i => (X i, Y i, Z i))
    (by intro i j; simp [and_assoc])]
  ring

def law (X : Ω → A) (Y : Ω → B) (y : B) (x : A) : ℝ :=
  𝔼 i ∈ fiber Y y, if X i = x then (1 : ℝ) else 0

theorem law_eq (X : Ω → A) (Y : Ω → B) (y : B) (x : A) :
    law X Y y x = ((fiber (fun i => (X i, Y i)) (x, y)).card : ℝ) /
      (fiber Y y).card := by
  rw [law, expect_eq_sum_div_card, sum_boole]
  congr 3
  ext i
  simp [and_comm]

theorem law_nonneg (X : Ω → A) (Y : Ω → B) (y : B) (x : A) : 0 ≤ law X Y y x := by
  rw [law_eq]
  positivity

theorem law_pos (X : Ω → A) (Y : Ω → B) (i : Ω) : 0 < law X Y (Y i) (X i) := by
  rw [law_eq]
  exact div_pos (fiber_pos (fun j => (X j, Y j)) i) (fiber_pos Y i)

theorem condH_eq (X : Ω → A) (Y : Ω → B) :
    condH X Y = 𝔼 i, -Real.log (law X Y (Y i) (X i)) / Real.log 2 := by
  rw [condH, H, H, ← expect_sub_distrib]
  refine expect_congr rfl fun i _ => ?_
  rw [law_eq, Real.log_div (fiber_pos (fun j => (X j, Y j)) i).ne' (fiber_pos Y i).ne']
  ring

theorem expect_condition (Y : Ω → B) (f : Ω → ℝ) :
    (𝔼 i, 𝔼 j ∈ fiber Y (Y i), f j) = 𝔼 i, f i := by
  let s := univ.image Y
  have hy : ∀ i ∈ (univ : Finset Ω), Y i ∈ s := fun i hi => mem_image_of_mem Y hi
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card univ f]
  congr 1
  rw [← sum_fiberwise_of_maps_to hy, ← sum_fiberwise_of_maps_to hy f]
  refine sum_congr rfl fun y hy' => ?_
  obtain ⟨k, _, rfl⟩ := mem_image.mp hy'
  change (∑ i ∈ fiber Y (Y k), 𝔼 j ∈ fiber Y (Y i), f j) = ∑ i ∈ fiber Y (Y k), f i
  calc
    _ = ∑ _i ∈ fiber Y (Y k), 𝔼 j ∈ fiber Y (Y k), f j :=
      sum_congr rfl fun i hi => by rw [mem_fiber.mp hi]
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, expect_eq_sum_div_card,
        mul_div_cancel₀ _ (fiber_pos Y k).ne']

theorem expect_fiber_law [Fintype A] (X : Ω → A) (Y : Ω → B) (y : B) (f : B → A → ℝ) :
    (𝔼 i ∈ fiber Y y, f (Y i) (X i)) = ∑ x, law X Y y x * f y x := by
  simp only [law, expect_mul, ← expect_sum_comm]
  refine expect_congr rfl fun j hj => ?_
  simp [mem_fiber.mp hj, ite_mul]

theorem expect_law [Fintype A] (X : Ω → A) (Y : Ω → B) (f : B → A → ℝ) :
    (𝔼 i, f (Y i) (X i)) = 𝔼 i, ∑ x, law X Y (Y i) x * f (Y i) x := by
  rw [← expect_condition Y (fun i => f (Y i) (X i))]
  exact expect_congr rfl fun i _ => expect_fiber_law X Y (Y i) f

theorem law_sum [Fintype A] (X : Ω → A) (Y : Ω → B) (i : Ω) :
    ∑ x, law X Y (Y i) x = 1 := by
  have h : (fiber Y (Y i)).Nonempty := ⟨i, by simp⟩
  simp [law, ← expect_sum_comm, h]

private theorem cross_term {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : 0 < p → 0 < q) :
    p * (-Real.log p / Real.log 2) ≤
      p * (-Real.log q / Real.log 2) + (q - p) / Real.log 2 := by
  rcases hp.eq_or_lt with rfl | hp
  · simpa using div_nonneg hq logTwo_pos.le
  have ht := Real.log_le_sub_one_of_pos (div_pos (h hp) hp)
  rw [Real.log_div (h hp).ne' hp.ne'] at ht
  have hm := mul_le_mul_of_nonneg_right ht hp.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hp.ne'] at hm
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) logTwo_pos.le

theorem condH_le_score [Fintype A] (X : Ω → A) (Y : Ω → B) (q : B → A → ℝ)
    (hq : ∀ i x, 0 ≤ q (Y i) x) (hs : ∀ i, ∑ x, q (Y i) x = 1)
    (hp : ∀ i, 0 < q (Y i) (X i)) :
    condH X Y ≤ 𝔼 i, -Real.log (q (Y i) (X i)) / Real.log 2 := by
  rw [condH_eq, expect_law X Y (fun y x => -Real.log (law X Y y x) / Real.log 2),
    expect_law X Y (fun y x => -Real.log (q y x) / Real.log 2)]
  refine expect_le_expect fun i _ => ?_
  have hb (x : A) : 0 < law X Y (Y i) x → 0 < q (Y i) x := by
    intro h
    rw [law_eq] at h
    have hc : (fiber (fun j => (X j, Y j)) (x, Y i)).Nonempty := by
      apply card_pos.mp
      by_contra! he
      simp [Nat.eq_zero_of_le_zero he] at h
    obtain ⟨j, hj⟩ := hc
    simp only [mem_fiber, Prod.mk.injEq] at hj
    rw [← hj.1, ← hj.2]
    exact hp j
  refine (sum_le_sum (s := univ) fun x _ =>
    cross_term (law_nonneg X Y (Y i) x) (hq i x) (hb x)).trans ?_
  rw [sum_add_distrib, ← sum_div, sum_sub_distrib, hs, law_sum]
  simp

theorem condH_comp_le [Fintype A] (X : Ω → A) (Y : Ω → B) (g : B → C) :
    condH X Y ≤ condH X (fun i => g (Y i)) := by
  rw [condH_eq X (fun i => g (Y i))]
  exact condH_le_score X Y (fun y => law X (fun i => g (Y i)) (g y))
    (fun _ _ => law_nonneg ..) (law_sum X (fun i => g (Y i)))
    (law_pos X (fun i => g (Y i)))

theorem condH_le_H [Fintype A] (X : Ω → A) (Y : Ω → B) : condH X Y ≤ H X :=
  (condH_comp_le X Y (fun _ => ())).trans_eq (condH_const X ())

theorem H_pair_le [Fintype A] (X : Ω → A) (Y : Ω → B) :
    H (fun i => (X i, Y i)) ≤ H X + H Y :=
  sub_le_iff_le_add.mp (condH_le_H X Y)

theorem H_le_log_card [Nonempty Ω] [Fintype A] (X : Ω → A) :
    H X ≤ Real.log (Fintype.card A) / Real.log 2 := by
  let : Nonempty A := Nonempty.map X inferInstance
  have hc : 0 < (Fintype.card A : ℝ) := by positivity
  have hb := condH_le_score X (fun _ => ()) (fun _ _ => (Fintype.card A : ℝ)⁻¹)
    (fun _ _ => by positivity) (fun _ => by simp [hc.ne']) (fun _ => by positivity)
  simpa [condH_const, Real.log_inv, Fintype.expect_const] using hb

theorem log_card_pow {A : Type} [Fintype A] {n : ℕ} (h : Fintype.card A = 2 ^ n) :
    Real.log (Fintype.card A) / Real.log 2 = n := by
  rw [h, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, mul_div_cancel_right₀ _ logTwo_pos.ne']

theorem H_le_bits [Nonempty Ω] [Fintype A] (X : Ω → A) {n : ℕ}
    (h : Fintype.card A ≤ 2 ^ n) : H X ≤ n := by
  let : Nonempty A := Nonempty.map X inferInstance
  refine (H_le_log_card X).trans ?_
  apply (div_le_iff₀ logTwo_pos).mpr
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) (by exact_mod_cast h)

theorem condH_law [Fintype A] (X : Ω → A) (Y : Ω → B) :
    condH X Y = 𝔼 i, (∑ x, Real.negMulLog (law X Y (Y i) x)) / Real.log 2 := by
  rw [condH_eq, expect_law X Y (fun y x => -Real.log (law X Y y x) / Real.log 2)]
  simp only [sum_div, ← mul_div_assoc, Real.negMulLog, mul_neg, neg_mul]

theorem H_law [Nonempty Ω] [Fintype A] (X : Ω → A) :
    H X = (∑ x, Real.negMulLog (∑ i, if X i = x then
      (Fintype.card Ω : ℝ)⁻¹ else 0)) / Real.log 2 := by
  rw [← condH_const X (), condH_law, Fintype.expect_const]
  simp [law, fiber, expect_eq_sum_div_card, ← sum_filter, div_eq_mul_inv]

variable {T : Type} [Fintype T] [Nonempty T]

theorem H_fst [Nonempty Ω] (X : Ω → A) : H (fun p : Ω × T => X p.1) = H X := by
  have hf (x : A) : fiber (fun p : Ω × T => X p.1) x = fiber X x ×ˢ univ := by
    ext; simp
  rw [H, H, ← univ_product_univ, expect_product]
  refine expect_congr rfl fun i _ => ?_
  simp only [hf, card_product, card_univ, Fintype.card_prod, Nat.cast_mul,
    Real.log_mul (fiber_pos X i).ne' (by positivity : (Fintype.card T : ℝ) ≠ 0),
    Real.log_mul (by positivity : (Fintype.card Ω : ℝ) ≠ 0)
      (by positivity : (Fintype.card T : ℝ) ≠ 0), Fintype.expect_const]
  ring

/-- Condition on a control, not necessarily on the complete message. The same
independent uniform tape is used for every control value. -/
theorem condH_control (C : Ω → B) (D : B → T → A) :
    condH (fun p : Ω × T => D (C p.1) p.2) (fun p => C p.1) = 𝔼 i, H (D (C i)) := by
  let X (p : Ω × T) := D (C p.1) p.2
  let Y (p : Ω × T) := C p.1
  have hf (b : B) : fiber Y b = fiber C b ×ˢ (univ : Finset T) := by
    ext; simp [Y]
  have hg (b : B) (a : A) :
      fiber (fun p => (X p, Y p)) (a, b) = fiber C b ×ˢ fiber (D b) a := by
    ext p
    simp [X, Y]
    constructor
    · rintro ⟨h, e⟩
      exact ⟨e, e ▸ h⟩
    · rintro ⟨e, h⟩
      exact ⟨by rw [e, h], e⟩
  change condH X Y = _
  rw [condH_eq, ← univ_product_univ, expect_product]
  refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => ?_
  rw [law_eq, hg, hf, card_product, card_product, card_univ, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_left _ _ (fiber_pos C i).ne',
    Real.log_div (fiber_pos (D (C i)) j).ne' (by positivity : (Fintype.card T : ℝ) ≠ 0)]
  simp

theorem condH_message (X : Ω → T → A) :
    condH (fun p : Ω × T => X p.1 p.2) Prod.fst = 𝔼 i, H (X i) :=
  condH_control id X

/-- Reveal whether the decoder was correct. Only an error requires a further
message description, and the flag costs nothing for an exact decoder. -/
theorem decoding_entropy [Fintype A] [Nonempty A] [DecidableEq A]
    (X : Ω → A) (Y : Ω → B) (dec : B → A) :
    condH X Y ≤ H (fun i => decide (dec (Y i) = X i)) +
      (𝔼 i, if dec (Y i) = X i then (0 : ℝ) else 1) * Real.logb 2 (Fintype.card A) := by
  let ok (i : Ω) := decide (dec (Y i) = X i)
  let q (p : Bool × B) (a : A) :=
    if p.1 then (if dec p.2 = a then (1 : ℝ) else 0) else (Fintype.card A : ℝ)⁻¹
  have hq (p : Bool × B) (a : A) : 0 ≤ q p a := by
    unfold q
    split_ifs <;> positivity
  have hs (p : Bool × B) : ∑ a, q p a = 1 := by
    by_cases h : p.1 = true <;> simp [q, h, (by positivity : (Fintype.card A : ℝ) ≠ 0)]
  have hp (i : Ω) : 0 < q (ok i, Y i) (X i) := by
    by_cases h : dec (Y i) = X i <;> simp [q, ok, h, Fintype.card_pos]
  have he (i : Ω) : -Real.log (q (ok i, Y i) (X i)) / Real.log 2 =
      (if dec (Y i) = X i then (0 : ℝ) else 1) * Real.logb 2 (Fintype.card A) := by
    by_cases h : dec (Y i) = X i <;> simp [q, ok, h, Real.logb, Real.log_inv]
  have hb := condH_le_score X (fun i => (ok i, Y i)) q (fun _ => hq _) (fun _ => hs _) hp
  simp_rw [he, ← expect_mul] at hb
  have hc : condH X Y ≤ condH (fun i => (X i, ok i)) Y :=
    sub_le_sub (H_le_of_factors _ _ (fun _ _ e =>
      congrArg (fun p : (A × Bool) × B => (p.1.1, p.2)) e)) le_rfl
  rw [condH_chain] at hc
  exact hc.trans ((add_le_add hb (condH_le_H ok Y)).trans_eq (add_comm _ _))

/-- Fano for the information in (6). The operational tape may be indexed
differently from the table bits. Only the decoder's estimate must factor
through the reindexed destination output; no inverse output encoding is needed. -/
theorem tape_fano {K : ℕ} (hK : 0 < K) {R : Type} [Fintype R] (e : R ≃ T)
    (Y : Fin K × T → A) (guess : Fin K × R → Fin K)
    (hguess : ∀ x y, Y (x.1, e x.2) = Y (y.1, e y.2) → guess x = guess y)
    {pe : ℝ} (hpe : pe = 𝔼 x, if guess x = x.1 then (0 : ℝ) else 1) :
    (1 - pe) * Real.logb 2 K ≤ info Prod.fst Y + 1 := by
  let : Nonempty (Fin K) := Fin.pos_iff_nonempty.mp hK
  let E := Equiv.prodCongr (Equiv.refl (Fin K)) e
  have hf : guess.FactorsThrough (Y ∘ E) := fun x y => hguess x y
  obtain ⟨dec, hd⟩ := (Function.factorsThrough_iff guess).mp hf
  have herr : pe = 𝔼 x, if dec (Y x) = x.1 then (0 : ℝ) else 1 :=
    hpe.trans (Fintype.expect_equiv E _ _ (by intro x; rw [hd]; rfl))
  have hc := decoding_entropy Prod.fst Y dec
  rw [← herr, Fintype.card_fin] at hc
  have hb := H_le_bits (fun x => decide (dec (Y x) = x.1)) (n := 1) (by simp)
  rw [Nat.cast_one] at hb
  have hm : H (Prod.fst : Fin K × T → Fin K) = Real.logb 2 K := by
    exact (H_fst (T := T) (@id (Fin K))).trans (by rw [H_id, Fintype.card_fin, Real.logb])
  rw [info_comm, info, hm]
  linarith only [hc, hb]

/-- The gain from revealing the message instead of the public observation
is exactly the information the readout gives about the hidden control. -/
theorem control_charge_eq [Nonempty Ω] (C : Ω → B) (D : B → T → A) (Z : Ω → E) :
    condH (fun p : Ω × T => D (C p.1) p.2) (fun p => Z p.1) - (𝔼 i, H (D (C i))) =
      condH C Z - condH (fun p : Ω × T => C p.1) (fun p => (D (C p.1) p.2, Z p.1)) := by
  let X (p : Ω × T) := D (C p.1) p.2
  let C' (p : Ω × T) := C p.1
  let Z' (p : Ω × T) := Z p.1
  have hc : condH C' Z' = condH C Z := by
    unfold condH C' Z'
    rw [H_fst (fun i => (C i, Z i)), H_fst Z]
  have hd : condH X (fun p => (C' p, Z' p)) = 𝔼 i, H (D (C i)) :=
    condH_control (fun i => (C i, Z i)) (fun c => D c.1)
  have hs : condH (fun p => (X p, C' p)) Z' = condH (fun p => (C' p, X p)) Z' := by
    unfold condH
    exact congrArg (· - H Z') (H_congr _ _ fun i j => by simp only [Prod.mk.injEq, and_comm])
  rw [condH_chain, condH_chain, hc, hd] at hs
  change condH X Z' - _ = condH C Z - condH C' (fun p => (X p, Z' p))
  linarith only [hs]

theorem control_charge_cond [Nonempty Ω] (C : Ω → B) (D : B → T → A) (Z : Ω → E) :
    condH (fun p : Ω × T => D (C p.1) p.2) (fun p => Z p.1) - condH C Z ≤
      𝔼 i, H (D (C i)) := by
  rw [sub_le_comm, control_charge_eq]
  exact sub_le_self _ (condH_nonneg _ _)

/-- The charge for all information carried by an arbitrary hidden control. -/
theorem control_charge [Nonempty Ω] [Fintype A] (C : Ω → B) (D : B → T → A) (Z : Ω → E) :
    condH (fun p : Ω × T => D (C p.1) p.2) (fun p => Z p.1) - H C ≤
      𝔼 i, H (D (C i)) := by
  rw [← condH_control C D]
  conv_rhs => rw [condH, H_fst]
  exact sub_le_sub ((condH_le_H _ _).trans
    (H_le_of_factors _ _ fun _ _ h => congrArg Prod.fst h)) le_rfl

theorem pair_comparison [Fintype A] [Fintype B]
    (X : Ω → A) (Y : Ω → B) (D : Ω → C) (E' : Ω → E) :
    H (fun i => (X i, Y i)) ≤
      H (fun i => (D i, E' i)) + condH X D + condH Y E' := by
  let Z := fun i => (D i, E' i)
  have h1 : condH X (fun i => (Y i, Z i)) ≤ condH X D :=
    condH_comp_le X (fun i => (Y i, Z i)) (fun p => p.2.1)
  have h2 : condH Y Z ≤ condH Y E' := condH_comp_le Y Z Prod.snd
  have h3 := H_le_of_factors (fun i => (X i, Y i)) (fun i => ((X i, Y i), Z i))
    (fun _ _ h => congrArg Prod.fst h)
  have h4 := condH_chain X Y Z
  change H (fun i => ((X i, Y i), Z i)) - H Z = _ at h4
  change _ ≤ H Z + _ + _
  linarith

end
end Entropy

/-! ## Fixed private slots and the two nonzero matching weights -/

abbrev Word (N : ℕ) := Fin N → Fin 4
abbrev Slot (m w J : ℕ) := Fin (J * m) ⊕ Fin (J * w)
abbrev Pos (m w J : ℕ) := (Fin 4 × Fin (J * m)) ⊕ (Fin (J * w) × Bool)
abbrev Table (m w J : ℕ) := Pos m w J → Bool
abbrev Tape (N m w J : ℕ) := Fin N × Pos m w J → Bool
abbrev Readout (N m w J : ℕ) := Fin N → Slot m w J → Bool

section Probe

variable {N m w J : ℕ}

theorem card_pos_type (m w J : ℕ) : Fintype.card (Pos m w J) = J * (4 * m + 2 * w) := by
  simp [Pos]
  ring

theorem card_slot (m w J : ℕ) : Fintype.card (Slot m w J) = J * (m + w) := by
  simp [Slot, Nat.mul_add]

theorem card_readout (N m w J : ℕ) :
    Fintype.card (Readout N m w J) = 2 ^ (N * (J * (m + w))) := by
  unfold Readout
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, card_slot,
    Fintype.card_bool, ← pow_mul, mul_comm _ N]

theorem card_word (N : ℕ) : Fintype.card (Word N) = 2 ^ (2 * N) := by
  simp [Word, pow_mul]

/-- The two bits indicating the sides of `02|13` and `03|12`, respectively.
The matching `01|23` has zero weight and needs no slots. -/
def side02 (a : Fin 4) : Bool := decide (a = 1 ∨ a = 3)
def side03 (a : Fin 4) : Bool := decide (a = 1 ∨ a = 2)

def t (w ell : ℕ) (a b : Fin 4) : ℕ :=
  (if side02 a = side02 b then 0 else ell) +
  (if side03 a = side03 b then 0 else w - ell)

def d (m w ell : ℕ) (a b : Fin 4) : ℕ := (if a = b then 0 else m) + t w ell a b

@[simp] theorem t_self (w ell : ℕ) (a : Fin 4) : t w ell a a = 0 := by simp [t]
@[simp] theorem d_self (m w ell : ℕ) (a : Fin 4) : d m w ell a a = 0 := by simp [d]

theorem t_le {ell : ℕ} (h : ell ≤ w) (a b : Fin 4) : t w ell a b ≤ w := by
  unfold t
  split_ifs <;> omega

theorem d_le {ell : ℕ} (h : ell ≤ w) (a b : Fin 4) : d m w ell a b ≤ m + w := by
  unfold d
  split <;> exact Nat.add_le_add (by omega) (t_le h a b)

def shared (J ell : ℕ) (a : Fin 4) (k : Fin (J * w)) : Bool :=
  if k.val < J * ell then side02 a else side03 a

def position (ell : ℕ) (a : Fin 4) : Slot m w J → Pos m w J
  | .inl k => .inl (a, k)
  | .inr k => .inr (k, shared J ell a k)

def slot : Pos m w J → Slot m w J
  | .inl p => .inl p.2
  | .inr p => .inr p.1

@[simp] theorem slot_position (ell : ℕ) (a : Fin 4) (k : Slot m w J) :
    slot (position ell a k) = k := by cases k <;> rfl

def probe (ell : ℕ) (a : Fin 4) (x : Table m w J) : Slot m w J → Bool :=
  fun k => x (position ell a k)

def read (labels : Fin N → ℕ) (s : Word N) (x : Tape N m w J) : Readout N m w J :=
  fun i => probe (labels i) (s i) (fun k => x (i, k))

theorem hamming_sum {I A : Type} [Fintype I] [DecidableEq A] (x y : I → A) :
    hammingDist x y = ∑ i, if x i = y i then 0 else 1 := by
  simp only [hammingDist, card_filter, ne_eq, ite_not]

theorem d_sum_change_le (m : ℕ) (p : Fin N → ℕ) (hp : ∀ i, p i ≤ w) (s s' v v' : Word N) :
    (∑ i, (d m w (p i) (v i) (v' i) : ℝ)) ≤
      (∑ i, (d m w (p i) (s i) (s' i) : ℝ)) +
        ((m : ℝ) + w) * ((hammingDist s v : ℝ) + hammingDist s' v') := by
  simp only [hamming_sum, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_one,
    ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hu : (d m w (p i) (v i) (v' i) : ℝ) ≤ (m : ℝ) + w := by
    exact_mod_cast d_le (m := m) (hp i) (v i) (v' i)
  have hn : 0 ≤ (d m w (p i) (s i) (s' i) : ℝ) := by positivity
  split_ifs with hx hy
  · simp [hx, hy]
  all_goals linarith only [hu, hn, Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) w]

theorem position_dist (m w J ell ell' : ℕ) (a b : Fin 4) :
    hammingDist (position (m := m) (w := w) (J := J) ell a) (position ell' b) =
      (if a = b then 0 else J * m) +
        hammingDist (shared (w := w) J ell a) (shared J ell' b) := by
  rw [hamming_sum, hamming_sum, Fintype.sum_sum_type]
  by_cases h : a = b <;> simp [position, h]

theorem shared_dist (J : ℕ) {ell : ℕ} (he : ell ≤ w) (a b : Fin 4) :
    hammingDist (shared (w := w) J ell a) (shared J ell b) = J * t w ell a b := by
  let p (i : Fin (J * w)) := i.val < J * ell
  have hc : #{i | p i} = J * ell := by
    rw [show #{i | p i} = min (J * w) (J * ell) from Fin.card_filter_val_lt,
      min_eq_right (Nat.mul_le_mul_left J he)]
  have hd : #{i | ¬ p i} = J * (w - ell) := by
    have h := card_filter_add_card_filter_not (s := univ) p
    rw [card_univ, Fintype.card_fin, hc] at h
    rw [Nat.mul_sub]
    omega
  rw [hamming_sum, ← sum_filter_add_sum_filter_not _ p]
  have ha : ∀ i ∈ univ.filter p, (if shared J ell a i = shared J ell b i then (0 : ℕ) else 1) =
      (if side02 a = side02 b then 0 else 1) := by
    intro i hi
    simp [shared, show i.val < J * ell from (mem_filter.mp hi).2]
  have hb : ∀ i ∈ univ.filter (fun i => ¬ p i),
      (if shared J ell a i = shared J ell b i then (0 : ℕ) else 1) =
      (if side03 a = side03 b then 0 else 1) := by
    intro i hi
    simp [shared, show ¬ i.val < J * ell from (mem_filter.mp hi).2]
  rw [sum_congr rfl ha, sum_congr rfl hb, sum_const, sum_const, hc, hd]
  unfold t
  split_ifs <;> simp [Nat.mul_add]

theorem position_dist_same (m J : ℕ) {ell : ℕ} (he : ell ≤ w) (a b : Fin 4) :
    hammingDist (position (m := m) (w := w) (J := J) ell a) (position ell b) =
      J * d m w ell a b := by
  rw [position_dist, shared_dist J he, d, Nat.mul_add]
  split <;> simp

def location (labels : Fin N → ℕ) (s : Word N)
    (k : Fin N × Slot m w J) : Fin N × Pos m w J :=
  (k.1, position (labels k.1) (s k.1) k.2)

theorem location_left (labels : Fin N → ℕ) (s : Word N) :
    Function.LeftInverse (fun k : Fin N × Pos m w J => (k.1, slot k.2))
      (location labels s) := by
  intro k
  simp [location]

def positions (m w J : ℕ) (labels : Fin N → ℕ) (s : Word N) : Finset (Fin N × Pos m w J) :=
  univ.image (location labels s)

theorem card_positions (m w J : ℕ) (labels : Fin N → ℕ) (s : Word N) :
    (positions m w J labels s).card = N * (J * (m + w)) := by
  rw [positions, card_image_of_injective _ (location_left _ _).injective, card_univ,
    Fintype.card_prod, Fintype.card_fin, card_slot]

theorem read_eq_iff (labels : Fin N → ℕ) (s : Word N) (x y : Tape N m w J) :
    read labels s x = read labels s y ↔ ∀ k ∈ positions m w J labels s, x k = y k := by
  constructor
  · intro h k hk
    obtain ⟨⟨i, j⟩, _, rfl⟩ := mem_image.mp hk
    exact congrFun (congrFun h i) j
  · intro h
    funext i j
    exact h (location labels s (i, j)) (mem_image_of_mem _ (mem_univ _))

/-- Split the fresh tape into probe bits in readout order and the untouched
bits. The inverse uses the same slot projection for every label. -/
def splitRead (m w J : ℕ) (l : Fin N → ℕ) (s : Word N) :
    Tape N m w J ≃ Readout N m w J × ({k // k ∉ positions m w J l s} → Bool) where
  toFun x := (read l s x, fun k => x k)
  invFun y k := if h : k ∈ positions m w J l s then y.1 k.1 (slot k.2) else y.2 ⟨k, h⟩
  left_inv x := by
    funext k
    dsimp only
    split
    · next h =>
        obtain ⟨⟨i, j⟩, _, rfl⟩ := mem_image.mp h
        simp [read, probe, location]
    · rfl
  right_inv y := by
    refine Prod.ext ?_ ?_
    · funext i j
      have h : (i, position (l i) (s i) j) ∈ positions m w J l s :=
        mem_image_of_mem (location l s) (mem_univ (i, j))
      simp only [read, probe, dite_eq_left h, slot_position]
    · funext k
      simp only [dite_eq_right k.property]

private theorem union_sections {I Q : Type} [Fintype I] [DecidableEq Q]
    (f g : I → Q) (r : Q → I) (hf : Function.LeftInverse r f) (hg : Function.LeftInverse r g) :
    (univ.image f ∪ univ.image g).card = Fintype.card I + hammingDist f g := by
  let s := univ.filter (fun i => f i ≠ g i)
  have hu : univ.image f ∪ univ.image g = univ.image f ∪ s.image g := by
    apply Subset.antisymm
    · refine union_subset subset_union_left ?_
      intro k hk
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
      by_cases he : f i = g i
      · exact mem_union_left _ (mem_image.mpr ⟨i, hi, he⟩)
      · exact mem_union_right _ (mem_image_of_mem g (mem_filter.mpr ⟨hi, he⟩))
    · exact union_subset_union Subset.rfl (image_mono g (filter_subset _ _))
  have hd : Disjoint (univ.image f) (s.image g) := by
    refine disjoint_left.mpr fun k hk hk' => ?_
    obtain ⟨i, _, rfl⟩ := mem_image.mp hk
    obtain ⟨j, hj, hj'⟩ := mem_image.mp hk'
    have he : j = i := by rw [← hg j, hj', hf i]
    subst j
    exact (mem_filter.mp hj).2 hj'.symm
  rw [hu, card_union_of_disjoint hd, card_image_of_injective _ hf.injective,
    card_image_of_injective _ hg.injective, card_univ]
  rfl

def probeSet (m w J ell : ℕ) (a : Fin 4) : Finset (Pos m w J) :=
  univ.image (position ell a)

theorem card_probeSet (m w J ell : ℕ) (a : Fin 4) :
    (probeSet m w J ell a).card = J * (m + w) := by
  have hr : Function.LeftInverse slot (position (m := m) (w := w) (J := J) ell a) :=
    slot_position ell a
  rw [probeSet, card_image_of_injective _ hr.injective, card_univ, card_slot]

theorem probe_union_coarse (m w J ell ell' : ℕ) (a b : Fin 4) :
    let base := J * (m + w) + (if a = b then 0 else J * m)
    base ≤ (probeSet m w J ell a ∪ probeSet m w J ell' b).card ∧
      (probeSet m w J ell a ∪ probeSet m w J ell' b).card ≤ base + J * w := by
  dsimp only
  rw [probeSet, probeSet, union_sections _ _ slot (slot_position _ _) (slot_position _ _),
    card_slot, position_dist, ← add_assoc]
  exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left
    (hammingDist_le_card_fintype.trans_eq (Fintype.card_fin _)) _⟩

theorem probe_union_fine (m J : ℕ) {ell : ℕ} (he : ell ≤ w) (a b : Fin 4) :
    (probeSet m w J ell a ∪ probeSet m w J ell b).card = J * (m + w) + J * d m w ell a b := by
  rw [probeSet, probeSet, union_sections _ _ slot (slot_position _ _) (slot_position _ _),
    card_slot, position_dist_same m J he]

def unionSize (m w J : ℕ) (l l' : Fin N → ℕ) (s s' : Word N) : ℕ :=
  (positions m w J l s ∪ positions m w J l' s').card

theorem union_size (m w J : ℕ) (l l' : Fin N → ℕ) (s s' : Word N) :
    unionSize m w J l l' s s' = N * (J * (m + w)) +
      ∑ i, hammingDist (position (m := m) (w := w) (J := J) (l i) (s i))
        (position (l' i) (s' i)) := by
  rw [unionSize, positions, positions,
    union_sections _ _ _ (location_left _ _) (location_left _ _), Fintype.card_prod,
    Fintype.card_fin, card_slot, hamming_sum, Fintype.sum_prod_type]
  simp [hamming_sum, location]

/-- Even across label changes, all uncertainty about the overlap is confined
to the shared slots. The private contribution is exactly `J*m` per mismatch. -/
theorem union_private_shared (m w J : ℕ) (l l' : Fin N → ℕ) (s s' : Word N) :
    unionSize m w J l l' s s' = N * (J * (m + w)) + J * m * hammingDist s s' +
      ∑ i, hammingDist (shared (w := w) J (l i) (s i)) (shared J (l' i) (s' i)) := by
  rw [union_size]
  simp_rw [position_dist, sum_add_distrib]
  have he : (∑ i, if s i = s' i then 0 else J * m) = J * m * hammingDist s s' := by
    rw [hamming_sum, mul_sum]
    simp [mul_ite]
  rw [he, ← add_assoc]

theorem union_coarse (m w J : ℕ) (l l' : Fin N → ℕ) (s s' : Word N) :
    N * (J * (m + w)) + J * m * hammingDist s s' ≤ unionSize m w J l l' s s' ∧
    unionSize m w J l l' s s' ≤
      N * (J * (m + w)) + J * m * hammingDist s s' + N * (J * w) := by
  rw [union_private_shared]
  refine ⟨Nat.le_add_right _ _, Nat.add_le_add_left ?_ _⟩
  simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => hammingDist_le_card_fintype
      (x := shared (w := w) J (l i) (s i)) (y := shared J (l' i) (s' i)))

theorem union_fine (m J : ℕ) (l : Fin N → ℕ) (hl : ∀ i, l i ≤ w) (s s' : Word N) :
    unionSize m w J l l s s' = N * (J * (m + w)) + J * ∑ i, d m w (l i) (s i) (s' i) := by
  rw [union_size, mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ => position_dist_same m J (hl i) _ _)

end Probe

section Matchings

def mate (i : Fin 3) : Fin 4 → Fin 4 :=
  if i = 0 then ![1, 0, 3, 2] else if i = 1 then ![2, 3, 0, 1] else ![3, 2, 1, 0]

theorem mate_involutive : ∀ i a, mate i (mate i a) = a := by decide
theorem mate_ne : ∀ i a, mate i a ≠ a := by decide

def matching (i : Fin 3) : Equiv.Perm (Fin 4) :=
  ⟨mate i, mate i, mate_involutive i, mate_involutive i⟩

private def kind (a b : Fin 4) : Fin 3 :=
  if side02 a = side02 b then 1 else if side03 a = side03 b then 2 else 0

private def weight (w ell : ℕ) (i : Fin 3) : ℕ :=
  if i = 0 then w else if i = 1 then w - ell else ell

private theorem kind_mate : ∀ i a, kind a (mate i a) = i := by decide

private theorem t_kind {w ell : ℕ} (he : ell ≤ w) {a b : Fin 4} (h : a ≠ b) :
    t w ell a b = weight w ell (kind a b) := by
  have hinj : ∀ x y, side02 x = side02 y → side03 x = side03 y → x = y := by decide
  by_cases h2 : side02 a = side02 b
  · have h3 : side03 a ≠ side03 b := fun hx => h (hinj a b h2 hx)
    simp [t, weight, kind, h2, h3]
  · by_cases h3 : side03 a = side03 b <;> simp [t, weight, kind, h2, h3]
    omega

theorem t_mate_sum {w ell : ℕ} (he : ell ≤ w) (a : Fin 4) :
    (∑ i, t w ell a (mate i a)) = 2 * w := by
  simp_rw [fun i => t_kind he (mate_ne i a).symm, kind_mate]
  rw [Fin.sum_univ_three]
  simp [weight]
  omega

private theorem perm_kind (σ : Equiv.Perm (Fin 4)) (i : Fin 3) (a : Fin 4) :
    kind (σ a) (σ (mate i a)) = kind (σ 0) (σ (mate i 0)) := by
  have hc : ∀ a b c d, (a ≠ b ∧ a ≠ c ∧ a ≠ d) ∧ (b ≠ c ∧ b ≠ d ∧ c ≠ d) →
      kind a b = kind c d := by
    intro x
    fin_cases x <;> decide
  by_cases h : a = 0
  · rw [h]
  by_cases h' : a = mate i 0
  · rw [h', mate_involutive]
    exact (show ∀ a b, kind a b = kind b a by decide) _ _
  have hm : Function.Involutive (mate i) := mate_involutive i
  exact hc _ _ _ _ ⟨⟨σ.injective.ne (mate_ne i a).symm, σ.injective.ne h, σ.injective.ne h'⟩,
    σ.injective.ne (fun e => h' (by rw [← e, hm a])), σ.injective.ne (hm.injective.ne h),
    σ.injective.ne (mate_ne i 0).symm⟩

private theorem winning_weight {w ell ell' : ℕ} (h : 0 < ell) (h' : 0 < ell')
    (hw : ell + ell' < w) (f : Fin 3 → Fin 3) (hf : Function.Injective f) :
    ∃ i, weight w ell' (f i) + (if ell = ell' then 0 else 1) ≤ weight w ell i := by
  have hs : (∑ i, weight w ell i) = ∑ i, weight w ell' (f i) := by
    rw [Fintype.sum_bijective f (Finite.injective_iff_bijective.mp hf)
      (fun i => weight w ell' (f i)) (weight w ell') (fun _ => rfl),
      Fin.sum_univ_three, Fin.sum_univ_three]
    simp [weight]
    omega
  by_contra! hn
  apply (ne_of_lt (a := ∑ i, weight w ell i) (b := ∑ i, weight w ell' (f i)) ?_) hs
  refine sum_lt_sum (fun i _ => ?_) ⟨2, mem_univ _, ?_⟩
  · specialize hn i
    split_ifs at hn <;> omega
  · specialize hn 2
    by_cases he : ell = ell'
    · simpa [he] using hn
    · simp [weight, he] at hn ⊢
      split_ifs at * <;> omega

/-- (4): a single perfect matching works for every symbol, even after an
arbitrary relabelling of the four symbols at the other end. -/
theorem label_separation {w ell ell' : ℕ} (h : 0 < ell) (h' : 0 < ell')
    (hw : ell + ell' < w) (σ : Equiv.Perm (Fin 4)) :
    ∃ π : Equiv.Perm (Fin 4), Function.Involutive π ∧ (∀ a, π a ≠ a) ∧
      ∀ a, t w ell' (σ a) (σ (π a)) + (if ell = ell' then 0 else 1) ≤ t w ell a (π a) := by
  let f (i : Fin 3) := kind (σ 0) (σ (mate i 0))
  have hi : Function.Injective f := by
    have hk : ∀ a b c, a ≠ b → a ≠ c → kind a b = kind a c → b = c := by decide
    intro i j hij
    have hm := σ.injective (hk _ _ _ (σ.injective.ne (mate_ne i 0).symm)
      (σ.injective.ne (mate_ne j 0).symm) hij)
    rw [← kind_mate i 0, ← kind_mate j 0, hm]
  obtain ⟨i, hi⟩ := winning_weight h h' hw f hi
  refine ⟨matching i, mate_involutive i, mate_ne i, fun a => ?_⟩
  change t w ell' (σ a) (σ (mate i a)) + _ ≤ t w ell a (mate i a)
  rw [t_kind (by omega : ell ≤ w) (mate_ne i a).symm,
    t_kind (by omega : ell' ≤ w) (σ.injective.ne (mate_ne i a).symm),
    perm_kind, kind_mate]
  exact hi

end Matchings

/-! ## Two messages, one arbitrary relay function -/

section CommonTape

variable {N m w J : ℕ}

private theorem restrict_bits {Q : Type} [Fintype Q] [DecidableEq Q] (U : Finset Q) :
    H (fun x : Q → Bool => fun k : U => x k) = U.card := by
  let e := Equiv.piEquivPiSubtypeProd (fun k => k ∈ U) (fun _ => Bool)
  calc
    _ = H (fun p : (U → Bool) × ({k // k ∉ U} → Bool) => p.1) := H_equiv e Prod.fst
    _ = H (@id (U → Bool)) := H_fst id
    _ = _ := by rw [H_id]; apply log_card_pow; simp

private theorem project_eq {Q : Type} (U : Finset Q) (x y : Q → Bool) :
    (fun k : U => x k) = (fun k : U => y k) ↔ ∀ k ∈ U, x k = y k := by
  rw [funext_iff]
  exact ⟨fun h k hk => h ⟨k, hk⟩, fun h k => h k k.property⟩

theorem read_uniform (l : Fin N → ℕ) (s : Word N) (a : Readout N m w J) :
    (𝔼 x : Tape N m w J, if read l s x = a then (1 : ℝ) else 0) =
      ((2 : ℝ) ^ (N * (J * (m + w))))⁻¹ := by
  let : Fintype ({k // k ∉ positions m w J l s} → Bool) := Fintype.ofFinite _
  calc
    _ = 𝔼 y : Readout N m w J × ({k // k ∉ positions m w J l s} → Bool),
        if y.1 = a then (1 : ℝ) else 0 :=
      Fintype.expect_equiv (splitRead m w J l s) _ _ (fun _ => rfl)
    _ = 𝔼 y : Readout N m w J, if y = a then (1 : ℝ) else 0 := by
      rw [← univ_product_univ, expect_product]
      exact expect_congr rfl fun y _ =>
        Fintype.expect_const (ι := {k // k ∉ positions m w J l s} → Bool)
          (if y = a then (1 : ℝ) else 0)
    _ = _ := by rw [Fintype.expect_eq_sum_div_card, card_readout]; simp [one_div]

/-- Uniformity holds conditional on *each* message, even after applying its
payload permutation. This makes no assertion conditional on the relay read. -/
theorem pad_uniform_given_message {M : Type} [Fintype M] (p : M → Fin N → ℕ)
    (S : M → Word N) (pad : M → Equiv.Perm (Readout N m w J)) (u : M) (a : Readout N m w J) :
    law (fun z : M × Tape N m w J => pad z.1 (read (p z.1) (S z.1) z.2)) Prod.fst u a =
      ((2 : ℝ) ^ (N * (J * (m + w))))⁻¹ := by
  classical
  have hf : fiber (Prod.fst : M × Tape N m w J → M) u = {u} ×ˢ univ := by
    ext; simp only [mem_fiber, mem_product, mem_singleton, mem_univ, and_true]
  rw [law, hf, expect_product, expect_singleton]
  simp only [← Equiv.eq_symm_apply]
  exact read_uniform _ _ _

theorem H_read (m w J : ℕ) (l : Fin N → ℕ) (s : Word N) :
    H (read (m := m) (w := w) (J := J) l s) = ↑(N * (J * (m + w))) := by
  let : Fintype ({k // k ∉ positions m w J l s} → Bool) := Fintype.ofFinite _
  calc
    _ = H (Prod.fst : Readout N m w J × ({k // k ∉ positions m w J l s} → Bool) → _) :=
      H_equiv (splitRead m w J l s) Prod.fst
    _ = H (@id (Readout N m w J)) := H_fst id
    _ = _ := by rw [H_id, log_card_pow (card_readout N m w J)]

theorem H_read_pair (m w J : ℕ) (p p' : Fin N → ℕ) (s s' : Word N) :
    H (fun x : Tape N m w J => (read p s x, read p' s' x)) = unionSize m w J p p' s s' := by
  rw [unionSize, ← restrict_bits]
  refine H_congr _ _ fun x y => ?_
  rw [Prod.mk.injEq, read_eq_iff, read_eq_iff, project_eq, forall_mem_union]

theorem H_relay_pair_le {Ω : Type} [Fintype Ω] [Nonempty Ω] (F : Ω → Tape N m w J)
    (q q' : Fin N → ℕ) (r r' : Word N) :
    H (fun x => (read q r (F x), read q' r' (F x))) ≤ unionSize m w J q q' r r' := by
  let U := positions m w J q r ∪ positions m w J q' r'
  refine (H_le_of_factors _ (fun x => fun k : U => F x k) ?_).trans
    (H_le_bits _ (n := U.card) (by simp))
  intro x y h
  rw [Prod.mk.injEq, read_eq_iff, read_eq_iff]
  exact forall_mem_union.mp ((project_eq U (F x) (F y)).mp h)

noncomputable def charge (F : Tape N m w J → Tape N m w J)
    (p q : Fin N → ℕ) (s r : Word N) : ℝ :=
  condH (read p s) (fun x => read q r (F x))

theorem two_message (F : Tape N m w J → Tape N m w J)
    (p p' q q' : Fin N → ℕ) (s s' r r' : Word N) :
    (unionSize m w J p p' s s' : ℝ) ≤
      unionSize m w J q q' r r' + charge F p q s r + charge F p' q' s' r' := by
  rw [← H_read_pair]
  refine (pair_comparison _ _ (fun x => read q r (F x)) (fun x => read q' r' (F x))).trans ?_
  exact add_le_add_left (add_le_add_left (H_relay_pair_le F q q' r r') _) _

/-- (8) works even if *both* label lists change with the message. -/
theorem two_message_coarse (hJ : 0 < J) (F : Tape N m w J → Tape N m w J)
    (p p' q q' : Fin N → ℕ) (s s' r r' : Word N) :
    (m : ℝ) * hammingDist s s' ≤ (m : ℝ) * hammingDist r r' + (w : ℝ) * N +
      (charge F p q s r + charge F p' q' s' r') / J := by
  have hlo : ((N * (J * (m + w)) + J * m * hammingDist s s' : ℕ) : ℝ) ≤
      unionSize m w J p p' s s' := by exact_mod_cast (union_coarse m w J p p' s s').1
  have hhi : (unionSize m w J q q' r r' : ℝ) ≤
      ((N * (J * (m + w)) + J * m * hammingDist r r' + N * (J * w) : ℕ) : ℝ) := by
    exact_mod_cast (union_coarse m w J q q' r r').2
  push_cast at hlo hhi
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : (0 : ℝ) < J)]
  linarith only [hlo, hhi, two_message F p p' q q' s s' r r']

/-- (9) has no `w*N` loss when both label lists agree across messages. -/
theorem two_message_fine (hJ : 0 < J) (F : Tape N m w J → Tape N m w J)
    (p q : Fin N → ℕ) (hp : ∀ i, p i ≤ w) (hq : ∀ i, q i ≤ w) (s s' r r' : Word N) :
    (∑ i, (d m w (p i) (s i) (s' i) : ℝ)) ≤
      (∑ i, (d m w (q i) (r i) (r' i) : ℝ)) +
        (charge F p q s r + charge F p q s' r') / J := by
  have h := two_message F p p q q s s' r r'
  rw [union_fine m J p hp, union_fine m J q hq] at h
  push_cast at h
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : (0 : ℝ) < J)]
  linarith only [h]

/-- In (8) and (9) the relay map and the per-message charges are fixed
before the two trials are coupled. Only the second comparison needs equal labels. -/
theorem message_comparisons {M L : Type} (hJ : 0 < J) (F : Tape N m w J → Tape N m w J)
    (S R : M → Word N) (Λ : M → L) (p q : L → Fin N → ℕ)
    (hp : ∀ l i, p l i ≤ w) (hq : ∀ l i, q l i ≤ w) :
    let b := fun u => charge F (p (Λ u)) (q (Λ u)) (S u) (R u)
    (∀ u v, (m : ℝ) * hammingDist (S u) (S v) ≤
      (m : ℝ) * hammingDist (R u) (R v) + (w : ℝ) * N + (b u + b v) / J) ∧
    (∀ u v, Λ u = Λ v →
      (∑ i, (d m w (p (Λ u) i) (S u i) (S v i) : ℝ)) ≤
        (∑ j, (d m w (q (Λ u) j) (R u j) (R v j) : ℝ)) + (b u + b v) / J) := by
  dsimp only
  refine ⟨fun _ _ => two_message_coarse hJ F _ _ _ _ _ _ _ _, ?_⟩
  intro u v he
  rw [← he]
  exact two_message_fine hJ F _ _ (hp (Λ u)) (hq (Λ u)) _ _ _ _

end CommonTape

/-! ## Information budget, including the hidden source controls -/

section RelayBudget

variable {M T Zt X L : Type} {N z h k : ℕ}

def destination (Z : M → Zt) (S : M → Word N) (A D : M → T → X)
    (pad : M → Equiv.Perm X) (p : M × T) : Zt × Word N × X × X :=
  (Z p.1, S p.1, D p.1 p.2, pad p.1 (A p.1 p.2))

def xorPad {m w J : ℕ} (u : Readout N m w J) : Equiv.Perm (Readout N m w J) where
  toFun a i j := Bool.xor (u i j) (a i j)
  invFun a i j := Bool.xor (u i j) (a i j)
  left_inv a := by funext i j; simp
  right_inv a := by funext i j; simp

variable [Fintype M] [Fintype T]

noncomputable def relayEntropy (Z : M → Zt) (S : M → Word N) (D : M → T → X) : ℝ :=
  condH (fun p : M × T => D p.1 p.2) (fun p => (Z p.1, S p.1))

noncomputable def extra (A D : M → T → X) : ℝ := 𝔼 u, condH (D u) (A u)

noncomputable def beta (A D : M → T → X) : ℝ := 𝔼 u, condH (A u) (D u)

/-- The three nonnegative terms of (6), with bit counts `z = nb`, `h = Nh`. -/
structure Deficits (z h : ℕ) (Z : M → Zt) (S : M → Word N) (A D : M → T → X)
    (I : ℝ) : Prop where
  public_le : H (fun u => (Z u, S u)) ≤ (z : ℝ) + 2 * N
  relay_le : relayEntropy Z S D ≤ h
  extra_nonneg : 0 ≤ extra A D
  sum_le :
    ((z : ℝ) + 2 * N - H (fun u => (Z u, S u))) +
      ((h : ℝ) - relayEntropy Z S D) + extra A D ≤ (z : ℝ) + 2 * N + h - I

variable [Nonempty M] [Nonempty T]

omit [Nonempty M] in
theorem extra_eq (A D : M → T → X) :
    extra A D = condH (fun p : M × T => D p.1 p.2) (fun p => (A p.1 p.2, p.1)) := by
  have he : extra A D = (𝔼 u, H (fun x => (D u x, A u x))) - 𝔼 u, H (A u) := by
    simp only [extra, condH, expect_sub_distrib]
  rw [he, ← condH_message (fun u x => (D u x, A u x)), ← condH_message A, condH_chain,
    add_sub_cancel_right]

omit [Nonempty M] in
theorem beta_condH (A D : M → T → X) :
    beta A D = condH (fun p : M × T => A p.1 p.2) (fun p => (D p.1 p.2, p.1)) :=
  extra_eq D A

theorem destination_condH (Z : M → Zt) (S : M → Word N) (A D : M → T → X)
    (pad : M → Equiv.Perm X) (hA : ∀ u, H (A u) = h) :
    condH (destination Z S A D pad) Prod.fst = (h : ℝ) + extra A D := by
  rw [show destination Z S A D pad = (fun p : M × T =>
    (Z p.1, S p.1, D p.1 p.2, pad p.1 (A p.1 p.2))) from rfl,
    condH_message (fun u x => (Z u, S u, D u x, pad u (A u x)))]
  unfold extra
  rw [← Fintype.expect_const (ι := M) (h : ℝ), ← expect_add_distrib]
  refine expect_congr rfl fun u _ => ?_
  rw [H_congr _ (fun x => (D u x, A u x)) (by intro x y; simp), condH, hA]
  ring

omit [Nonempty T] in
theorem beta_eq (A D : M → T → X) (hA : ∀ u, H (A u) = h) :
    beta A D = (h : ℝ) + extra A D - 𝔼 u, H (D u) := by
  unfold beta extra
  rw [← Fintype.expect_const (ι := M) (h : ℝ), ← expect_add_distrib, ← expect_sub_distrib]
  refine expect_congr rfl fun u _ => ?_
  rw [condH, condH, H_comm, hA]
  ring

/-- The masked payload is not assumed uniform after observing the relay read. -/
theorem destination_entropy_eq (Z : M → Zt) (S : M → Word N) (A D : M → T → X)
    (pad : M → Equiv.Perm X) :
    H (destination Z S A D pad) = H (fun u => (Z u, S u)) + relayEntropy Z S D +
      condH (fun p : M × T => pad p.1 (A p.1 p.2)) (fun p => (D p.1 p.2, Z p.1, S p.1)) := by
  let B := fun p : M × T => pad p.1 (A p.1 p.2)
  let C := fun p : M × T => (D p.1 p.2, Z p.1, S p.1)
  have hh : H (destination Z S A D pad) = H (fun p => (B p, C p)) := by
    refine H_congr _ _ fun p q => ?_
    simp only [destination, B, C, Prod.mk.injEq]
    tauto
  have hc : relayEntropy Z S D = H C - H (fun u => (Z u, S u)) := by
    unfold relayEntropy condH
    rw [H_fst (T := T) (fun u => (Z u, S u))]
  rw [hh, hc, condH]
  ring

theorem destination_entropy_le [Fintype X] (Z : M → Zt) (S : M → Word N) (A D : M → T → X)
    (pad : M → Equiv.Perm X) (hX : Fintype.card X ≤ 2 ^ h) :
    H (destination Z S A D pad) ≤
      H (fun u => (Z u, S u)) + relayEntropy Z S D + h := by
  rw [destination_entropy_eq]
  exact add_le_add le_rfl ((condH_le_H _ _).trans (H_le_bits _ hX))

theorem word_entropy_le (S : M → Word N) : H S ≤ 2 * (N : ℝ) := by
  simpa using H_le_bits S (card_word N).le

theorem information_budget [Fintype X] [Fintype Zt] (Z : M → Zt) (S : M → Word N)
    (A D : M → T → X) (pad : M → Equiv.Perm X)
    (hZ : Fintype.card Zt ≤ 2 ^ z) (hX : Fintype.card X ≤ 2 ^ h) (hA : ∀ u, H (A u) = h) :
    Deficits z h Z S A D (info Prod.fst (destination Z S A D pad)) := by
  constructor
  · exact (H_pair_le Z S).trans (add_le_add (H_le_bits Z hZ) (word_entropy_le S))
  · exact (condH_le_H _ _).trans (H_le_bits _ hX)
  · exact expect_nonneg fun _ _ => condH_nonneg _ _
  · rw [info, destination_condH Z S A D pad hA]
    linarith only [destination_entropy_le Z S A D pad hX]

theorem hidden_charge_cond (Z : M → Zt) (S R : M → Word N) (neg : M → L)
    (D : M → T → X)
    (hD : ∀ u v, neg u = neg v → R u = R v → D u = D v) :
    relayEntropy Z S D - condH (fun u => (R u, neg u)) (fun u => (Z u, S u)) ≤
      𝔼 u, H (D u) := by
  let C := fun u => (R u, neg u)
  have hf : D.FactorsThrough C := fun _ _ h => hD _ _ (congrArg Prod.snd h) (congrArg Prod.fst h)
  let : Nonempty (T → X) := Nonempty.map D inferInstance
  obtain ⟨d', hd⟩ := (Function.factorsThrough_iff D).mp hf
  rw [hd]
  exact control_charge_cond C d' (fun u => (Z u, S u))

/-- `L` is the unreplicated negative-label vector. In particular it is
unnecessary to charge one label for every copy of the same port. -/
theorem hidden_charge [Fintype L] (Z : M → Zt) (S R : M → Word N) (neg : M → L)
    (D : M → T → X) (hL : Fintype.card L ≤ 2 ^ k)
    (hD : ∀ u v, neg u = neg v → R u = R v → D u = D v) :
    relayEntropy Z S D - 2 * N - k ≤ 𝔼 u, H (D u) := by
  rw [sub_sub]
  refine le_trans (sub_le_sub_left ?_ _) (hidden_charge_cond Z S R neg D hD)
  exact (condH_le_H _ _).trans
    ((H_pair_le R neg).trans (add_le_add (word_entropy_le R) (H_le_bits neg hL)))

namespace Deficits

variable {Z : M → Zt} {S : M → Word N} {A D : M → T → X} {I δ : ℝ}

omit [Nonempty M] [Nonempty T] in
theorem upper (b : Deficits z h Z S A D I) : I ≤ (z : ℝ) + 2 * N + h := by
  linarith only [b.sum_le, b.public_le, b.relay_le, b.extra_nonneg]

omit [Nonempty M] [Nonempty T] in
theorem near (b : Deficits z h Z S A D I) (hi : (z : ℝ) + 2 * N + h - δ ≤ I) :
    (z : ℝ) + 2 * N - δ ≤ H (fun u => (Z u, S u)) ∧
    (h : ℝ) - δ ≤ relayEntropy Z S D ∧ extra A D ≤ δ := by
  constructor
  · linarith only [hi, b.sum_le, b.relay_le, b.extra_nonneg]
  constructor
  · linarith only [hi, b.sum_le, b.public_le, b.extra_nonneg]
  · linarith only [hi, b.sum_le, b.public_le, b.relay_le]

omit [Nonempty T] in
theorem public_high [Fintype Zt] (b : Deficits z h Z S A D I)
    (hZ : Fintype.card Zt ≤ 2 ^ z) (hi : (z : ℝ) + 2 * N + h - δ ≤ I) :
    (z : ℝ) - δ ≤ H Z ∧ 2 * (N : ℝ) - δ ≤ H S := by
  have hsum := (b.near hi).1.trans (H_pair_le Z S)
  constructor
  · linarith only [hsum, word_entropy_le S]
  · linarith only [hsum, H_le_bits Z hZ]

theorem beta_le_cond (b : Deficits z h Z S A D I)
    (R : M → Word N) (neg : M → L)
    (hA : ∀ u, H (A u) = h) (hD : ∀ u v, neg u = neg v → R u = R v → D u = D v)
    (hi : (z : ℝ) + 2 * N + h - δ ≤ I) :
    beta A D + ((z : ℝ) + 2 * N - H (fun u => (Z u, S u))) ≤
      δ + condH (fun u => (R u, neg u)) (fun u => (Z u, S u)) := by
  rw [beta_eq A D hA]
  linarith only [hi, b.sum_le, hidden_charge_cond Z S R neg D hD]

/-- Equation (7) on the message-tape product. The hidden control needs only
`k` bits of labels before replication. The two deficits share one shortfall. -/
theorem hidden_budget [Fintype L] (b : Deficits z h Z S A D I)
    (R : M → Word N) (neg : M → L) (hL : Fintype.card L ≤ 2 ^ k)
    (hA : ∀ u, H (A u) = h) (hD : ∀ u v, neg u = neg v → R u = R v → D u = D v)
    (hi : (z : ℝ) + 2 * N + h - δ ≤ I) :
    let Y := fun p : M × T => D p.1 p.2
    relayEntropy Z S D - 2 * N - k ≤ condH Y Prod.fst ∧
      beta A D = (h : ℝ) + condH Y (fun p => (A p.1 p.2, p.1)) - condH Y Prod.fst ∧
      beta A D ≤ δ + 2 * N + k := by
  dsimp only
  rw [condH_message D, ← extra_eq A D]
  have hc := hidden_charge Z S R neg D hL hD
  refine ⟨hc, beta_eq A D hA, ?_⟩
  rw [beta_eq A D hA]
  linarith only [hi, b.sum_le, b.public_le, hc]

theorem beta_le_sharp [Fintype L] (b : Deficits z h Z S A D I)
    (R : M → Word N) (neg : M → L) (hL : Fintype.card L ≤ 2 ^ k)
    (hA : ∀ u, H (A u) = h) (hD : ∀ u v, neg u = neg v → R u = R v → D u = D v)
    (hi : (z : ℝ) + 2 * N + h - δ ≤ I) :
    beta A D ≤ δ + 2 * N + k :=
  (b.hidden_budget R neg hL hA hD hi).2.2

theorem beta_le [Fintype L] (b : Deficits z h Z S A D I)
    (R : M → Word N) (neg : M → L) (hL : Fintype.card L ≤ 2 ^ k)
    (hA : ∀ u, H (A u) = h) (hD : ∀ u v, neg u = neg v → R u = R v → D u = D v)
    (hi : (z : ℝ) + 2 * N + h - δ ≤ I) :
    beta A D ≤ 2 * δ + 2 * N + k := by
  linarith only [b.beta_le_sharp R neg hL hA hD hi, hi, b.upper]

end Deficits
end RelayBudget

section RelayReads

variable {N m w J z G l : ℕ} {M Zt L : Type} [Fintype M] [Nonempty M] [Fintype Zt]

def relayY (Z : M → Zt) (S R : M → Word N) (U : M → Readout N m w J)
    (p q : M → Fin N → ℕ) (F : Tape N m w J → Tape N m w J) :=
  destination Z S (fun u => read (p u) (S u)) (fun u x => read (q u) (R u) (F x))
    (fun u => xorPad (U u))

/-- Equation (6) for the actual masked readouts. The relay function need not
be causal here; it is only required to be the same function for all messages. -/
theorem relay_budget (Z : M → Zt) (S R : M → Word N) (U : M → Readout N m w J)
    (p q : M → Fin N → ℕ) (F : Tape N m w J → Tape N m w J)
    (hZ : Fintype.card Zt ≤ 2 ^ z) :
    Deficits z (N * (J * (m + w))) Z S
      (fun u => read (p u) (S u)) (fun u x => read (q u) (R u) (F x))
      (info Prod.fst (relayY Z S R U p q F)) :=
  information_budget Z S _ _ _ hZ (card_readout N m w J).le (fun _ => H_read _ _ _ _ _)

/-- (7), with `G = gn`, `δ = nε`, and only the *negative* labels charged. -/
theorem relay_beta_le [Fintype L] (Z : M → Zt) (S R : M → Word N) (U : M → Readout N m w J)
    (p : M → Fin N → ℕ) (neg : M → L) (expand : L → Fin N → ℕ)
    (F : Tape N m w J → Tape N m w J) (hZ : Fintype.card Zt ≤ 2 ^ z)
    (hL : Fintype.card L ≤ 2 ^ (G * l)) (hG : G ≤ N)
    {δ : ℝ} (hδ : δ ≤ N)
    (hi : (z : ℝ) + 2 * N + ↑(N * (J * (m + w))) - δ ≤
      info Prod.fst (relayY Z S R U p (expand ∘ neg) F)) :
    (𝔼 u, charge F (p u) (expand (neg u)) (S u) (R u)) ≤ (4 + (l : ℝ)) * N := by
  have b := relay_budget Z S R U p (expand ∘ neg) F hZ
  have hb := b.beta_le_sharp R neg hL (fun u => H_read _ _ _ _ _)
    (fun u v hn hr => by simp only [Function.comp_apply, hn, hr]) hi
  change (𝔼 u, charge F (p u) (expand (neg u)) (S u) (R u)) ≤ _ at hb
  have hl : ((G * l : ℕ) : ℝ) ≤ (N : ℝ) * l := by exact_mod_cast Nat.mul_le_mul_right l hG
  linarith only [hb, hδ, hl, Nat.cast_nonneg (α := ℝ) N]

end RelayReads

/-! ## Conditional transport to a uniform product word -/

section Transport

open CommutingRepetition.Pinsker

variable {A : Type} [Fintype A]

/-- Disintegrate a coupling, using the target law on zero-mass rows. -/
private theorem kernel_of_joint {p q : A → ℝ} {J : A → A → ℝ}
    (hj : IC.Registry.Joint p q J) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (sq : ∑ y, q y = 1) :
    ∃ K : A → A → ℝ, (∀ x y, 0 ≤ K x y) ∧ (∀ x, ∑ y, K x y = 1) ∧
      (∀ y, ∑ x, p x * K x y = q y) ∧ ∀ x y, p x * K x y = J x y := by
  let K (x y : A) := if p x = 0 then q y else J x y / p x
  have hK (x : A) : ∑ y, K x y = 1 := by
    by_cases hx : p x = 0
    · simp [K, hx, sq]
    · simp only [K, hx, ↓reduceIte, ← sum_div, hj.left, div_self hx]
  have hk (x y : A) : p x * K x y = J x y := by
    by_cases hx : p x = 0
    · have he := (sum_eq_zero_iff_of_nonneg (s := univ) (fun i _ => hj.nonneg x i)).mp
        ((hj.left x).trans hx) y (mem_univ _)
      simp [hx, he]
    · simp [K, hx, mul_div_cancel₀]
  exact ⟨K, fun x y => ite_nonneg (hq y) (div_nonneg (hj.nonneg x y) (hp x)), hK,
    fun y => by simp_rw [hk, hj.right], hk⟩

omit [Fintype A] in
private theorem err_eq [DecidableEq A] (x y : A) :
    IC.Registry.err x y = if x = y then (0 : ℝ) else 1 := by
  by_cases h : x = y <;> simp [IC.Registry.err, h]

theorem maximal_kernel [DecidableEq A] (p q : A → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (sp : ∑ x, p x = 1) (sq : ∑ x, q x = 1) :
    ∃ K : A → A → ℝ, (∀ x y, 0 ≤ K x y) ∧ (∀ x, ∑ y, K x y = 1) ∧
      (∀ y, ∑ x, p x * K x y = q y) ∧
      (∑ x, p x * ∑ y, K x y * (if x = y then 0 else 1)) = finiteTotalVariation p q := by
  obtain ⟨J, hj, hc⟩ := IC.Registry.maximal_coupling p q hp hq sp sq
  obtain ⟨K, h0, h1, h2, hk⟩ := kernel_of_joint hj hp hq sq
  refine ⟨K, h0, h1, h2, ?_⟩
  rw [← hc]
  simp only [IC.Registry.cost, err_eq, mul_sum, ← mul_assoc, hk]

variable [DecidableEq A] [Nonempty A]

omit [DecidableEq A] in
theorem pinsker_uniform (p : A → ℝ) (hp : ∀ i, 0 ≤ p i) (sp : ∑ x, p x = 1) :
    (finiteTotalVariation p (fun _ => (Fintype.card A : ℝ)⁻¹)) ^ 2 ≤
      Real.log (Fintype.card A) / Real.log 2 - (∑ x, Real.negMulLog (p x)) / Real.log 2 := by
  rw [← sub_div, le_div_iff₀ logTwo_pos, mul_comm]
  exact (mul_le_mul_of_nonneg_right (by linarith [Real.log_two_lt_d9] : Real.log 2 ≤ 2)
    (sq_nonneg _)).trans (IC.Registry.pinsker_uniform p hp sp)

variable {M L : Type} [Fintype M] [Nonempty M]

private theorem sq_expect_le (f : M → ℝ) : (𝔼 i, f i) ^ 2 ≤ 𝔼 i, (f i) ^ 2 := by
  simpa using expect_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) f

omit [Nonempty A] [DecidableEq A] [Nonempty M] in
private theorem cost_on_fiber (X : M → A) (Λ : M → L) (K : L → A → A → ℝ) (u : M)
    (c : A → A → ℝ) :
    (𝔼 i ∈ fiber Λ (Λ u), ∑ y, K (Λ i) (X i) y * c (X i) y) =
      IC.Registry.cost (fun x y => law X Λ (Λ u) x * K (Λ u) x y) c := by
  rw [expect_fiber_law X Λ (Λ u) (fun l x => ∑ y, K l x y * c x y)]
  simp only [IC.Registry.cost, mul_sum, mul_assoc]

omit [DecidableEq A] in
/-- Disintegration preserves the entire joint law on each occupied fiber,
including any certificate for its construction, not just its expected cost. -/
private theorem couple_on_fibers (X : M → A) (Λ : M → L)
    (spec : (A → ℝ) → (A → A → ℝ) → Prop)
    (h : ∀ p : A → ℝ, (∀ x, 0 ≤ p x) → ∑ x, p x = 1 →
      ∃ J, IC.Registry.Joint p (IC.Registry.uniform A) J ∧ spec p J) :
    ∃ K : L → A → A → ℝ, (∀ l x y, 0 ≤ K l x y) ∧ (∀ l x, ∑ y, K l x y = 1) ∧
      (∀ (f : L → ℝ) y, (𝔼 u, f (Λ u) * K (Λ u) (X u) y) =
        (𝔼 u, f (Λ u)) / Fintype.card A) ∧
      ∀ u, spec (law X Λ (Λ u)) (fun x y => law X Λ (Λ u) x * K (Λ u) x y) := by
  choose J hj hc using fun u => h _ (law_nonneg X Λ (Λ u)) (law_sum X Λ u)
  choose R h0 h1 h2 hk using fun u => kernel_of_joint (hj u) (law_nonneg X Λ (Λ u))
    (fun y => (IC.Registry.uniform_pos y).le) (IC.Registry.uniform_sum A)
  let K (l : L) := R (Function.invFun Λ l)
  have hrep (u : M) : Λ (Function.invFun Λ (Λ u)) = Λ u := Function.invFun_eq ⟨u, rfl⟩
  refine ⟨K, fun _ => h0 _, fun _ => h1 _, ?_, ?_⟩
  · intro f y
    rw [expect_law X Λ (fun l x => f l * K l x y), expect_div]
    refine expect_congr rfl fun u _ => ?_
    have he := h2 (Function.invFun Λ (Λ u)) y
    rw [hrep] at he
    simp only [mul_left_comm (law X Λ (Λ u) _) (f (Λ u)), ← mul_sum, K, he,
      IC.Registry.uniform, div_eq_mul_inv]
  · intro u
    have he := hc (Function.invFun Λ (Λ u))
    have hr := hk (Function.invFun Λ (Λ u))
    rw [hrep] at he hr
    simp only [K, hr]
    exact he

/-- One step of the conditional coupling. `K` only depends on the history
and the next original symbol, not on any other part of the message. -/
theorem couple_symbol (X : M → A) (Λ : M → L) :
    ∃ K : L → A → A → ℝ, (∀ u y, 0 ≤ K (Λ u) (X u) y) ∧
      (∀ u, ∑ y, K (Λ u) (X u) y = 1) ∧
      (∀ (f : L → ℝ) y, (𝔼 u, f (Λ u) * K (Λ u) (X u) y) =
        (𝔼 u, f (Λ u)) / Fintype.card A) ∧
      (𝔼 u, ∑ y, K (Λ u) (X u) y * (if X u = y then 0 else 1)) ^ 2 ≤
        Real.log (Fintype.card A) / Real.log 2 - condH X Λ := by
  obtain ⟨K, h0, h1, hi, hc⟩ := couple_on_fibers X Λ
    (fun p J => IC.Registry.cost J IC.Registry.err ^ 2 ≤
      Real.log (Fintype.card A) / Real.log 2 - IC.Registry.entropy p) (by
      intro p hp sp
      obtain ⟨J, hj, he⟩ := IC.Registry.maximal_coupling p _ hp
        (fun x => (IC.Registry.uniform_pos x).le) sp (IC.Registry.uniform_sum A)
      exact ⟨J, hj, (congrArg (· ^ 2) he).trans_le (pinsker_uniform p hp sp)⟩)
  refine ⟨K, fun _ => h0 _ _, fun _ => h1 _ _, hi, ?_⟩
  rw [← expect_condition Λ, condH_law,
    ← Fintype.expect_const (ι := M) (Real.log (Fintype.card A) / Real.log 2),
    ← expect_sub_distrib]
  refine (sq_expect_le _).trans (expect_le_expect fun u _ => ?_)
  simpa only [← cost_on_fiber X Λ K u, err_eq, IC.Registry.entropy] using hc u

end Transport

section ConditionalWords

variable {A M L : Type} {N : ℕ} [Fintype A] [Fintype M]

/-- A kernel from the original message to a uniform product word. Testing
against every function of the label states independence without division by
the probability of a possibly empty label fiber. -/
structure ProductKernel (Λ : M → L) (K : M → (Fin N → A) → ℝ) : Prop where
  nonneg : ∀ u v, 0 ≤ K u v
  row : ∀ u, ∑ v, K u v = 1
  indep : ∀ (f : L → ℝ) v, (𝔼 u, f (Λ u) * K u v) =
    (𝔼 u, f (Λ u)) / (Fintype.card A : ℝ) ^ N

theorem ProductKernel.comp {E : Type} {Λ : M → L} {K : M → (Fin N → A) → ℝ}
    (h : ProductKernel Λ K) (g : L → E) : ProductKernel (fun u => g (Λ u)) K :=
  ⟨h.nonneg, h.row, fun f => h.indep (f ∘ g)⟩

variable [Nonempty M]

theorem ProductKernel.uniform {Λ : M → L} {K : M → (Fin N → A) → ℝ}
    (h : ProductKernel Λ K) (v : Fin N → A) :
    (𝔼 u, K u v) = ((Fintype.card A : ℝ) ^ N)⁻¹ := by
  simpa [one_div] using h.indep (fun _ => 1) v

theorem ProductKernel.independent [DecidableEq L] {Λ : M → L} {K : M → (Fin N → A) → ℝ}
    (h : ProductKernel Λ K) (l : L) (v : Fin N → A) :
    (𝔼 u, if Λ u = l then K u v else 0) =
      (𝔼 u, if Λ u = l then (1 : ℝ) else 0) * 𝔼 u, K u v := by
  rw [h.uniform]
  simpa only [ite_mul, one_mul, zero_mul, div_eq_mul_inv] using
    h.indep (fun l' => if l' = l then 1 else 0) v

/-- The unnormalized identity also holds for labels of probability zero. -/
theorem ProductKernel.fiber_sum {Λ : M → L} {K : M → (Fin N → A) → ℝ}
    (h : ProductKernel Λ K) (l : L) (v : Fin N → A) :
    (∑ u ∈ fiber Λ l, K u v) = ((fiber Λ l).card : ℝ) / (Fintype.card A : ℝ) ^ N := by
  classical
  have he := h.indep (fun x => if x = l then 1 else 0) v
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, div_right_comm,
    div_left_inj' (by positivity : (Fintype.card M : ℝ) ≠ 0)] at he
  simpa only [fiber, ite_mul, one_mul, zero_mul, ← sum_filter, sum_const, nsmul_eq_mul,
    mul_one] using he

theorem ProductKernel.fiber_uniform {Λ : M → L} {K : M → (Fin N → A) → ℝ}
    (h : ProductKernel Λ K) (u : M) (v : Fin N → A) :
    (𝔼 i ∈ fiber Λ (Λ u), K i v) = ((Fintype.card A : ℝ) ^ N)⁻¹ := by
  rw [expect_eq_sum_div_card, h.fiber_sum, div_right_comm, div_self (fiber_pos Λ u).ne', one_div]

/-- The actual joint mass of `(M,V)` from (10). Its pushforward to `(Λ,V)`
is a product law, with the same Hamming bound as the original kernel. -/
theorem ProductKernel.joint [DecidableEq A] {Λ : M → L} {K : M → (Fin N → A) → ℝ}
    (h : ProductKernel Λ K) (S : M → Fin N → A) {r : ℝ}
    (hc : (𝔼 u, ∑ v, K u v * hammingDist (S u) v) ≤ r) :
    let Q := fun u v => IC.Registry.uniform M u * K u v
    IC.Registry.Joint (IC.Registry.uniform M) (IC.Registry.uniform (Fin N → A)) Q ∧
      (∀ l v, IC.Registry.law (Function.uncurry Q) (fun p => (Λ p.1, p.2)) (l, v) =
        IC.Registry.law (IC.Registry.uniform M) Λ l * IC.Registry.uniform (Fin N → A) v) ∧
      IC.Registry.cost Q (fun u v => IC.Registry.dH (S u) v) ≤ r := by
  classical
  intro Q
  refine ⟨⟨fun u v => mul_nonneg (IC.Registry.uniform_pos u).le (h.nonneg u v), ?_, ?_⟩, ?_, ?_⟩
  · intro u
    simp only [Q, ← mul_sum, h.row, mul_one]
  · intro v
    simpa only [Q, IC.Registry.uniform, ← mul_sum, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow, Fintype.expect_eq_sum_div_card, div_eq_inv_mul] using h.uniform v
  · intro l v
    have he (u : M) :
        (∑ y, if (Λ u, y) = (l, v) then Q u y else 0) = if Λ u = l then Q u v else 0 := by
      by_cases e : Λ u = l <;> simp [e]
    simp only [IC.Registry.law, Fintype.sum_prod_type, Function.uncurry, he]
    rw [← sum_filter, ← sum_filter]
    change (∑ u ∈ fiber Λ l, Q u v) =
      (∑ u ∈ fiber Λ l, IC.Registry.uniform M u) * IC.Registry.uniform (Fin N → A) v
    simp only [Q, IC.Registry.uniform, ← mul_sum, h.fiber_sum, sum_const, nsmul_eq_mul,
      Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    ring
  · simpa only [IC.Registry.cost, Q, IC.Registry.uniform, IC.Registry.dH_eq_hammingDist,
      mul_assoc, ← mul_sum, Fintype.expect_eq_sum_div_card, div_eq_inv_mul] using hc

theorem condH_word_le (S : M → Fin N → A) (Λ : M → L) :
    condH S Λ ≤ (N : ℝ) * (Real.log (Fintype.card A) / Real.log 2) := by
  refine (condH_le_H _ _).trans ((H_le_log_card S).trans ?_)
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, mul_div_assoc]

variable [DecidableEq A] [Nonempty A]

/-- The conditional coupling retains maximality at each history and freshness
given both pasts (`SequentialMaximal.fresh`). The kernel reads only `(Λ,S)`. -/
theorem conditional_pinsker_sequential (S : M → Fin N → A) (Λ : M → L) :
    ∃ K : L → (Fin N → A) → (Fin N → A) → ℝ, ProductKernel Λ (fun u => K (Λ u) (S u)) ∧
      ∀ u, IC.Registry.SequentialMaximal (law S Λ (Λ u))
          (fun x v => law S Λ (Λ u) x * K (Λ u) x v) ∧
        (𝔼 i ∈ fiber Λ (Λ u), ∑ v, K (Λ i) (S i) v * hammingDist (S i) v) ^ 2 ≤
          N * (N * (Real.log (Fintype.card A) / Real.log 2) -
            IC.Registry.entropy (law S Λ (Λ u))) * (Real.log 2 / 2) := by
  obtain ⟨K, h0, h1, hi, hc⟩ := couple_on_fibers S Λ
    (fun p J => IC.Registry.SequentialMaximal p J ∧
      2 * IC.Registry.cost J IC.Registry.dH ^ 2 ≤ N * IC.Registry.deficit p) (by
        intro p hp sp
        obtain ⟨J, hj, ht⟩ := IC.Registry.sequential_maximal_pinsker p hp sp
        exact ⟨J, hj.joint, hj, ht⟩)
  refine ⟨K, ⟨fun _ => h0 _ _, fun _ => h1 _ _, fun f v => ?_⟩, fun u => ⟨(hc u).1, ?_⟩⟩
  · simpa only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using hi f v
  · let p := law S Λ (Λ u)
    have hd : IC.Registry.deficit p =
        (N * (Real.log (Fintype.card A) / Real.log 2) - IC.Registry.entropy p) * Real.log 2 := by
      simp only [IC.Registry.deficit, IC.Registry.entropy, Fintype.card_fun, Fintype.card_fin,
        Nat.cast_pow, Real.log_pow, sub_mul, mul_assoc, div_mul_cancel₀ _ logTwo_pos.ne']
    have ht := (hc u).2
    rw [← cost_on_fiber S Λ K u, hd] at ht
    simp only [IC.Registry.dH_eq_hammingDist] at ht
    linarith only [ht]

theorem conditional_pinsker_fiber (S : M → Fin N → A) (Λ : M → L) :
    ∃ K : L → (Fin N → A) → (Fin N → A) → ℝ, ProductKernel Λ (fun u => K (Λ u) (S u)) ∧
      ∀ u, (𝔼 i ∈ fiber Λ (Λ u), ∑ v, K (Λ i) (S i) v * hammingDist (S i) v) ^ 2 ≤
        N * (N * (Real.log (Fintype.card A) / Real.log 2) -
          IC.Registry.entropy (law S Λ (Λ u))) * (Real.log 2 / 2) := by
  obtain ⟨K, hk, hc⟩ := conditional_pinsker_sequential S Λ
  exact ⟨K, hk, fun u => (hc u).2⟩

/-- Jensen averages the squared conditional costs without requiring the
source choices to be independent of their labels. -/
theorem conditional_pinsker_sharp (S : M → Fin N → A) (Λ : M → L) :
    ∃ K : L → (Fin N → A) → (Fin N → A) → ℝ, ProductKernel Λ (fun u => K (Λ u) (S u)) ∧
      (𝔼 u, ∑ v, K (Λ u) (S u) v * hammingDist (S u) v) ^ 2 ≤
        N * (N * (Real.log (Fintype.card A) / Real.log 2) - condH S Λ) * (Real.log 2 / 2) := by
  obtain ⟨K, hk, hc⟩ := conditional_pinsker_fiber S Λ
  refine ⟨K, hk, ?_⟩
  rw [← expect_condition Λ, condH_law,
    ← Fintype.expect_const (ι := M) (N * (Real.log (Fintype.card A) / Real.log 2)),
    ← expect_sub_distrib, mul_expect, expect_mul]
  exact (sq_expect_le _).trans (expect_le_expect fun u _ => hc u)

theorem conditional_pinsker (S : M → Fin N → A) (Λ : M → L) :
    ∃ K : M → (Fin N → A) → ℝ, ProductKernel Λ K ∧
      (𝔼 u, ∑ v, K u v * hammingDist (S u) v) ^ 2 ≤
        (N : ℝ) * ((N : ℝ) * (Real.log (Fintype.card A) / Real.log 2) - condH S Λ) := by
  obtain ⟨K, hk, hc⟩ := conditional_pinsker_sharp S Λ
  refine ⟨fun u => K (Λ u) (S u), hk, hc.trans (mul_le_of_le_one_right ?_ ?_)⟩
  · exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (condH_word_le S Λ))
  · linarith [Real.log_two_lt_d9]

theorem four_coupling (S : M → Word N) (Λ : M → L) :
    ∃ K : M → Word N → ℝ, ProductKernel Λ K ∧
      (𝔼 u, ∑ v, K u v * hammingDist (S u) v) ≤
        Real.sqrt (N * (2 * (N : ℝ) - condH S Λ)) := by
  obtain ⟨K, hk, hc⟩ := conditional_pinsker S Λ
  refine ⟨K, hk, Real.le_sqrt_of_sq_le ?_⟩
  rw [log_card_pow (A := Fin 4) (n := 2) (by decide)] at hc
  simpa only [Nat.cast_ofNat, mul_comm (N : ℝ) 2] using hc

omit [Nonempty M] in
theorem conditional_deficit (S : M → Word N) (Λ : M → L) {δ k : ℝ}
    (hS : 2 * (N : ℝ) - δ ≤ H S) (hΛ : H Λ ≤ k) :
    2 * (N : ℝ) - condH S Λ ≤ δ + k := by
  have hle := H_le_of_factors S (fun u => (S u, Λ u)) (fun _ _ e => congrArg Prod.fst e)
  unfold condH
  linarith only [hle, hS, hΛ]

private theorem coupling_of_deficit (S : M → Word N) (Λ : M → L) {ζ : ℝ}
    (hζ : 0 ≤ ζ) (hd : 2 * (N : ℝ) - condH S Λ ≤ ζ ^ 2 * N) :
    ∃ K : M → Word N → ℝ, ProductKernel Λ K ∧
      (𝔼 u, ∑ v, K u v * hammingDist (S u) v) ≤ ζ * N := by
  obtain ⟨K, hk, hc⟩ := four_coupling S Λ
  refine ⟨K, hk, hc.trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)⟩
  exact (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg N)).trans_eq (by ring)

theorem conditional_coupling (S : M → Word N) (Λ : M → L) {δ k ζ : ℝ}
    (hS : 2 * (N : ℝ) - δ ≤ H S) (hΛ : H Λ ≤ k) (hζ : 0 ≤ ζ)
    (hsize : δ + k ≤ ζ ^ 2 * N) :
    ∃ K : M → Word N → ℝ, ProductKernel Λ K ∧
      (𝔼 u, ∑ v, K u v * hammingDist (S u) v) ≤ ζ * N :=
  coupling_of_deficit S Λ hζ ((conditional_deficit S Λ hS hΛ).trans hsize)

/-- Using the joint public deficit in (6) rather than the marginal bound on
`S`, we can make `V` independent of the challenge as well as both label lists.
Only the label entropy remaining after the challenge is charged. -/
theorem Deficits.public_coupling {T X Zt : Type} [Fintype T] [Fintype Zt]
    {z h : ℕ} {Z : M → Zt} {S : M → Word N} {A D : M → T → X} {I δ ζ : ℝ}
    (b : Deficits z h Z S A D I) (Λ : M → L) (hZ : Fintype.card Zt ≤ 2 ^ z)
    (hi : (z : ℝ) + 2 * N + h - δ ≤ I) (hζ : 0 ≤ ζ)
    (hsize : δ + condH Λ Z ≤ ζ ^ 2 * N) :
    ∃ K : M → Word N → ℝ, ProductKernel (fun u => (Λ u, Z u)) K ∧
      (𝔼 u, ∑ v, K u v * hammingDist (S u) v) ≤ ζ * N := by
  refine coupling_of_deficit S _ hζ (le_trans ?_ hsize)
  have hp := (b.near hi).1.trans (H_le_of_factors _ (fun u => (S u, Λ u, Z u))
    fun _ _ e => congrArg (fun p : Word N × L × Zt => (p.2.2, p.1)) e)
  unfold condH
  linarith only [hp, H_le_bits Z hZ]

theorem label_entropy_le [Fintype L] {G l : ℕ} (Λ : M → L × L)
    (hL : Fintype.card L ≤ 2 ^ (G * l)) : H Λ ≤ 2 * (G : ℝ) * l := by
  have hc : Fintype.card (L × L) ≤ 2 ^ (G * l + G * l) := by
    rw [Fintype.card_prod, pow_add]
    exact Nat.mul_le_mul hL hL
  have hh := H_le_bits Λ hc
  push_cast at hh
  linarith only [hh]

private theorem replication_bound {G P l : ℕ} {δ ζ : ℝ} (hN : N = G * P)
    (hδ : δ ≤ G) (hP : 1 + 2 * (l : ℝ) ≤ ζ ^ 2 * P) :
    δ + 2 * (G : ℝ) * l ≤ ζ ^ 2 * N := by
  rw [hN, Nat.cast_mul]
  linarith only [hδ, mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg G)]

/-- Equation (10): `G = gn`, and the two label vectors have `G` entries
each, not `G*P`. No independence between the labels and `S` is used. -/
theorem relay_coupling [Fintype L] {G P l : ℕ} {δ ζ : ℝ} (S : M → Word N)
    (Λ : M → L × L) (hN : N = G * P) (hL : Fintype.card L ≤ 2 ^ (G * l))
    (hS : 2 * (N : ℝ) - δ ≤ H S) (hδ : δ ≤ G) (hζ : 0 ≤ ζ)
    (hP : 1 + 2 * (l : ℝ) ≤ ζ ^ 2 * P) :
    ∃ K : M → Word N → ℝ, ProductKernel Λ K ∧
      (𝔼 u, ∑ v, K u v * hammingDist (S u) v) ≤ ζ * N :=
  conditional_coupling S Λ hS (label_entropy_le Λ hL) hζ (replication_bound hN hδ hP)

/-- The joint law in (10), including the step of drawing the rest of the
message. Each mass at `(Λ,S,V)` is split uniformly over the original `(Λ,S)`
fiber, even when that triple has mass zero. -/
theorem relay_coupling_joint [Fintype L] {G P l : ℕ} {δ ζ : ℝ} (S : M → Word N)
    (Λ : M → L × L) (hN : N = G * P) (hL : Fintype.card L ≤ 2 ^ (G * l))
    (hS : 2 * (N : ℝ) - δ ≤ H S) (hδ : δ ≤ G) (hζ : 0 ≤ ζ)
    (hP : 1 + 2 * (l : ℝ) ≤ ζ ^ 2 * P) :
    ∃ Q : M → Word N → ℝ,
      IC.Registry.Joint (IC.Registry.uniform M) (IC.Registry.uniform (Word N)) Q ∧
      (∀ a v, IC.Registry.law (Function.uncurry Q) (fun p => (Λ p.1, p.2)) (a, v) =
        IC.Registry.law (IC.Registry.uniform M) Λ a * IC.Registry.uniform (Word N) v) ∧
      (∀ u v, Q u v = IC.Registry.law (Function.uncurry Q)
        (fun p => ((Λ p.1, S p.1), p.2)) ((Λ u, S u), v) /
          (fiber (fun i => (Λ i, S i)) (Λ u, S u)).card) ∧
      IC.Registry.cost Q (fun u v => IC.Registry.dH (S u) v) ≤ ζ * N := by
  classical
  obtain ⟨K, hk, hc⟩ := conditional_pinsker_sharp S Λ
  rw [log_card_pow (A := Fin 4) (n := 2) (by decide), Nat.cast_ofNat, mul_comm (N : ℝ) 2] at hc
  have hd := (conditional_deficit S Λ hS (label_entropy_le Λ hL)).trans (replication_bound hN hδ hP)
  have hsq := (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg N)).trans_eq
    (show (N : ℝ) * (ζ ^ 2 * N) = (ζ * N) ^ 2 by ring)
  have hb := hc.trans ((mul_le_mul_of_nonneg_right hsq (half_pos logTwo_pos).le).trans
    (mul_le_of_le_one_right (sq_nonneg _) (by linarith [Real.log_two_lt_d9])))
  obtain ⟨hj, hi, hcost⟩ := hk.joint S (le_of_sq_le_sq hb (by positivity))
  let Q u v := IC.Registry.uniform M u * K (Λ u) (S u) v
  refine ⟨Q, hj, hi, ?_, hcost⟩
  intro u v
  let T i := (Λ i, S i)
  change Q u v = IC.Registry.law (Function.uncurry Q) (fun p => (T p.1, p.2))
    (T u, v) / (fiber T (T u)).card
  rw [eq_div_iff (fiber_pos T u).ne', IC.Registry.law, Fintype.sum_prod_type, mul_comm,
    ← nsmul_eq_mul, ← sum_const, fiber, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases e : T i = T u
  · have he : Λ i = Λ u ∧ S i = S u := Prod.mk.inj e
    simp [e, Q, IC.Registry.uniform, he.1, he.2]
  · simp [e]

/-- All three bounds in (10) for the same kernel. Factoring out `N` without
dividing by the block length also covers the empty word. -/
theorem relay_coupling_full [Fintype L] {g n P l : ℕ} {ε ζ : ℝ} (S : M → Word N)
    (Λ : M → L × L) (hg : 0 < g) (hp : 0 < P) (hN : N = g * n * P)
    (hL : Fintype.card L ≤ 2 ^ (g * n * l)) (hS : 2 * (N : ℝ) - n * ε ≤ H S)
    (hε : ε ≤ 1) (hζ : 0 ≤ ζ) (hP : 1 + 2 * (l : ℝ) ≤ ζ ^ 2 * P) :
    ∃ K : M → Word N → ℝ, ProductKernel Λ K ∧
      (𝔼 u, ∑ v, K u v * hammingDist (S u) v) ≤
        Real.sqrt (N * (2 * (N : ℝ) - condH S Λ)) ∧
      Real.sqrt (N * (2 * (N : ℝ) - condH S Λ)) ≤
        N * Real.sqrt ((ε / g + 2 * l) / P) ∧
      N * Real.sqrt ((ε / g + 2 * l) / P) ≤ ζ * N := by
  obtain ⟨K, hk, hc⟩ := four_coupling S Λ
  refine ⟨K, hk, hc, ?_, ?_⟩
  · have hd := conditional_deficit S Λ hS (label_entropy_le Λ hL)
    have he : (n : ℝ) * ε + 2 * ↑(g * n) * l = N * ((ε / g + 2 * l) / P) := by
      rw [hN]
      push_cast
      field_simp
    rw [he] at hd
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg N))).trans_eq ?_
    rw [← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg N)]
  · have he : ε / (g : ℝ) ≤ 1 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < g), one_mul]
      exact hε.trans (by exact_mod_cast hg)
    rw [mul_comm ζ]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hζ, ?_⟩) (Nat.cast_nonneg N)
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < P)).mpr ((add_le_add_left he _).trans hP)

end ConditionalWords

section BlockBudget

variable {M I Label : Type} [Fintype M] [Nonempty M] [Fintype I] [DecidableEq I]
  [Fintype Label] {g n P N b m w J l : ℕ} {ε ζ α : ℝ}

/-- The outputs of (6), (7), and (10) together, from a single near-capacity
hypothesis at block length `n`. `I` indexes the unreplicated ports. -/
theorem relay_near_capacity (Z : M → Fin n → Fin (2 ^ b)) (S R : M → Word N)
    (U : M → Readout N m w J) (Λ : M → (I → Label) × (I → Label))
    (expand : (I → Label) → Fin N → ℕ) (F : Tape N m w J → Tape N m w J)
    (hg : 0 < g) (hI : Fintype.card I = g * n) (hN : N = g * n * P)
    (hL : Fintype.card Label ≤ 2 ^ l) (hε : ε ≤ 1) (hζ : 0 < ζ)
    (hP : ⌈(1 + 2 * (l : ℝ)) / ζ ^ 2⌉₊ ≤ P)
    (hi : (n : ℝ) * (↑(b + g * P * (2 + J * (m + w))) - ε) ≤
      info Prod.fst (relayY Z S R U (fun u => expand (Λ u).1) (fun u => expand (Λ u).2) F)) :
    (n : ℝ) * b - n * ε ≤ H Z ∧ 2 * (N : ℝ) - n * ε ≤ H S ∧
      (𝔼 u, charge F (expand (Λ u).1) (expand (Λ u).2) (S u) (R u)) ≤ (4 + (l : ℝ)) * N ∧
      ∃ K : M → Word N → ℝ, ProductKernel Λ K ∧
        (𝔼 u, ∑ v, K u v * hammingDist (S u) v) ≤ ζ * N := by
  have hz : Fintype.card (Fin n → Fin (2 ^ b)) ≤ 2 ^ (n * b) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm b n]
  have hl : Fintype.card (I → Label) ≤ 2 ^ (g * n * l) := by
    rw [Fintype.card_fun, hI, mul_comm (g * n) l, pow_mul 2 l]
    exact Nat.pow_le_pow_left hL _
  have hp : 0 < P := (Nat.ceil_pos.mpr (by positivity : 0 < (1 + 2 * (l : ℝ)) / ζ ^ 2)).trans_le hP
  have hG : g * n ≤ N := hN ▸ Nat.le_mul_of_pos_right _ hp
  have he : (n : ℝ) * ε ≤ ↑(g * n) := by
    have hn : (n : ℝ) ≤ ↑(g * n) := by exact_mod_cast Nat.le_mul_of_pos_left n hg
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hε).trans hn
  have hsize : 1 + 2 * (l : ℝ) ≤ ζ ^ 2 * P := by
    rw [mul_comm (ζ ^ 2)]
    exact (div_le_iff₀ (by positivity : 0 < ζ ^ 2)).mp (Nat.ceil_le.mp hP)
  let p := fun u => expand (Λ u).1
  let neg := fun u => (Λ u).2
  have hi' : ↑(n * b) + 2 * (N : ℝ) + ↑(N * (J * (m + w))) - n * ε ≤
      info Prod.fst (relayY Z S R U p (expand ∘ neg) F) := by
    refine le_trans (le_of_eq ?_) hi
    rw [hN]
    push_cast
    ring
  have budget := relay_budget Z S R U p (expand ∘ neg) F hz
  obtain ⟨hZ, hS⟩ := budget.public_high hz hi'
  rw [Nat.cast_mul] at hZ
  have hΛ := (condH_le_H Λ Z).trans (label_entropy_le Λ hl)
  obtain ⟨K, hk, hc⟩ := budget.public_coupling Λ hz hi' hζ.le
    ((add_le_add le_rfl hΛ).trans (replication_bound hN he hsize))
  exact ⟨hZ, hS, relay_beta_le Z S R U p neg expand F hz hl hG
    (he.trans (Nat.cast_le.mpr hG)) hi', K, hk.comp Prod.fst, hc⟩

/-- The two one-message charges and the two changes from `S` to `V` fit in
the common slack used by the coarse and fine comparisons. -/
theorem comparison_budget {β : ℝ} (hα : 0 < α) (hJ : ⌈8 * (4 + (l : ℝ)) / α⌉₊ ≤ J)
    (hζ : 8 * ((m : ℝ) + w) * ζ ≤ α) (hb : β ≤ (4 + (l : ℝ)) * N) :
    2 * ((m : ℝ) + w) * ζ * N + 2 * β / J ≤ α * N := by
  have hj := (div_le_iff₀ hα).mp (Nat.ceil_le.mp hJ)
  have hj' : 0 < J :=
    (Nat.ceil_pos.mpr (by positivity : 0 < 8 * (4 + (l : ℝ)) / α)).trans_le hJ
  have hc : 2 * β / J ≤ α * N / 4 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < J)]
    linarith only [hb, mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg N)]
  linarith only [hc, mul_le_mul_of_nonneg_right hζ (Nat.cast_nonneg N),
    mul_nonneg hα.le (Nat.cast_nonneg N)]

end BlockBudget

/-! ## Changing the pairing without changing the one-message law -/

namespace ProductKernel

open scoped Classical

variable {M L : Type} [Fintype M] {N : ℕ} {Λ : M → L} {K : M → Word N → ℝ}

noncomputable def trial (K : M → Word N → ℝ) (x : M × Word N) : ℝ :=
  IC.Registry.uniform M x.1 * K x.1 x.2

/-- Keep the first trial, move its ideal word by `P`, then sample the second
message given the same label and the new word. Only occupied fibers occur. -/
noncomputable def resample (Λ : M → L) (K : M → Word N → ℝ) (P : L → Word N → Word N → ℝ)
    (x y : M × Word N) : ℝ :=
  if Λ y.1 = Λ x.1 then
    trial K x * P (Λ x.1) x.2 y.2 *
      (((4 : ℝ) ^ N / (fiber Λ (Λ x.1)).card) * K y.1 y.2)
  else 0

theorem trial_expect (K : M → Word N → ℝ) (f : M × Word N → ℝ) :
    (∑ x, trial K x * f x) = 𝔼 u, ∑ v, K u v * f (u, v) := by
  simp only [trial, IC.Registry.uniform, Fintype.sum_prod_type, mul_assoc, ← mul_sum,
    Fintype.expect_eq_sum_div_card, div_eq_inv_mul]

variable [Nonempty M]

theorem resample_word (hk : ProductKernel Λ K) (P : L → Word N → Word N → ℝ)
    (x : M × Word N) (v : Word N) :
    ∑ u, resample Λ K P x (u, v) = trial K x * P (Λ x.1) x.2 v := by
  have he : ((4 : ℝ) ^ N / (fiber Λ (Λ x.1)).card) *
      (∑ u ∈ fiber Λ (Λ x.1), K u v) = 1 := by
    rw [hk.fiber_sum, Fintype.card_fin, Nat.cast_ofNat]
    field_simp [(fiber_pos Λ x.1).ne']
  simp only [resample, ← sum_filter, ← mul_sum]
  exact (congrArg (_ * ·) he).trans (mul_one _)

theorem resample_ideal (hk : ProductKernel Λ K) (P f : L → Word N → Word N → ℝ) :
    IC.Registry.cost (resample Λ K P) (fun x y => f (Λ x.1) x.2 y.2) =
      𝔼 u, 𝔼 v, ∑ v', P (Λ u) v v' * f (Λ u) v v' := by
  let g (l : L) (v : Word N) := ∑ v', P l v v' * f l v v'
  have he (x : M × Word N) :
      ∑ y, resample Λ K P x y * f (Λ x.1) x.2 y.2 = trial K x * g (Λ x.1) x.2 := by
    rw [Fintype.sum_prod_type, sum_comm]
    simp only [g, ← sum_mul, hk.resample_word, mul_assoc, ← mul_sum]
  change _ = 𝔼 u, 𝔼 v, g (Λ u) v
  rw [IC.Registry.cost]
  simp_rw [he]
  rw [trial_expect, expect_sum_comm, expect_comm (f := fun u v => g (Λ u) v),
    Fintype.expect_eq_sum_div_card (fun v => 𝔼 u, g (Λ u) v), sum_div]
  refine sum_congr rfl fun v _ => ?_
  simpa only [mul_comm, Word, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] using
    hk.indep (fun l => g l v) v

/-- Both marginals retain the entire joint law from (10). For the first
comparison use `hk.comp (fun _ => ())` to forget labels without changing `K`. -/
theorem resample_joint (hk : ProductKernel Λ K) (P : L → Word N → Word N → ℝ)
    (h0 : ∀ l v v', 0 ≤ P l v v') (hr : ∀ l v, ∑ v', P l v v' = 1)
    (hc : ∀ l v', ∑ v, P l v v' = 1) :
    IC.Registry.Joint (trial K) (trial K) (resample Λ K P) := by
  have hs (T : L → Word N → Word N → ℝ) (ht : ∀ l v, ∑ v', T l v v' = 1) (x : M × Word N) :
      ∑ y, resample Λ K T x y = trial K x := by
    rw [Fintype.sum_prod_type, sum_comm]
    simp only [hk.resample_word, ← mul_sum, ht, mul_one]
  refine ⟨fun x y => ?_, hs _ hr, fun y => ?_⟩
  · unfold resample trial
    exact ite_nonneg (mul_nonneg
      (mul_nonneg (mul_nonneg (IC.Registry.uniform_pos x.1).le (hk.nonneg _ _)) (h0 _ _ _))
      (mul_nonneg (by positivity) (hk.nonneg _ _))) le_rfl
  · refine (sum_congr rfl fun x _ => ?_).trans (hs (fun l v v' => P l v' v) hc y)
    by_cases e : Λ x.1 = Λ y.1
    · simp only [resample, trial, e, ↓reduceIte, IC.Registry.uniform]
      ring
    · simp [resample, e, Ne.symm e]

/-- Lift any coupling of uniform words, sampling the two messages independently
given their respective words. No equality of the label vectors is imposed. -/
theorem lift_words (hk : ProductKernel Λ K) {W : Word N → Word N → ℝ}
    (hW : IC.Registry.Joint (IC.Registry.uniform (Word N)) (IC.Registry.uniform (Word N)) W) :
    let Q := fun x y : M × Word N =>
      W x.2 y.2 * ((4 : ℝ) ^ N * trial K x) * ((4 : ℝ) ^ N * trial K y)
    IC.Registry.Joint (trial K) (trial K) Q ∧
      ∀ f : Word N → Word N → ℝ,
        IC.Registry.cost Q (fun x y => f x.2 y.2) = IC.Registry.cost W f := by
  intro Q
  let P (_ : Unit) (v v' : Word N) := (4 : ℝ) ^ N * W v v'
  have hw (v : Word N) : (4 : ℝ) ^ N * IC.Registry.uniform (Word N) v = 1 := by
    simp only [IC.Registry.uniform, Word, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)
  have he : Q = resample (fun _ => ()) K P := by
    have hf : fiber (fun _ : M => ()) () = univ := by ext; simp
    funext x y
    simp only [Q, resample, P, trial, hf, card_univ, ↓reduceIte, IC.Registry.uniform, div_eq_mul_inv]
    ring
  have h := hk.comp (fun _ => ())
  rw [he]
  refine ⟨h.resample_joint P (fun _ v v' => mul_nonneg (by positivity) (hW.nonneg v v'))
    (fun _ v => by simp only [P, ← mul_sum, hW.left, hw])
    (fun _ v => by simp only [P, ← mul_sum, hW.right, hw]), fun f => ?_⟩
  rw [h.resample_ideal P (fun _ => f), Fintype.expect_const, Fintype.expect_eq_sum_div_card]
  simp only [IC.Registry.cost, P, mul_assoc, ← mul_sum, Word, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat]
  exact mul_div_cancel_left₀ _ (by positivity)

theorem common_labels (hk : ProductKernel Λ K) (π : L → Equiv.Perm (Word N)) :
    ∃ Q, IC.Registry.Joint (trial K) (trial K) Q ∧
      ∀ x y, 0 < Q x y → Λ x.1 = Λ y.1 ∧ y.2 = π (Λ x.1) x.2 := by
  let P (l : L) (v v' : Word N) : ℝ := if π l v = v' then 1 else 0
  refine ⟨resample Λ K P, hk.resample_joint P (fun _ _ _ => ite_nonneg zero_le_one le_rfl)
    (by intro l v; simp [P]) ?_, ?_⟩
  · intro l v'
    simp [P, ← Equiv.eq_symm_apply]
  · intro x y hp
    by_cases hl : Λ y.1 = Λ x.1
    · refine ⟨hl.symm, ?_⟩
      by_contra he
      simp [resample, P, Ne.symm he] at hp
    · simp [resample, hl] at hp

omit [Nonempty M] in
/-- The Hamming and entropy charges are unchanged under either pairing. -/
theorem paired_cost (hk : ProductKernel Λ K) {Q : (M × Word N) → (M × Word N) → ℝ}
    (hq : IC.Registry.Joint (trial K) (trial K) Q) (S : M → Word N) (b : M → ℝ) (c : ℝ) (J : ℕ) :
    IC.Registry.cost Q (fun x y => c * ((hammingDist (S x.1) x.2 : ℝ) + hammingDist (S y.1) y.2) +
      (b x.1 + b y.1) / J) =
      2 * c * (𝔼 u, ∑ v, K u v * hammingDist (S u) v) + 2 * (𝔼 u, b u) / J := by
  let f := fun x : M × Word N => c * hammingDist (S x.1) x.2 + b x.1 / J
  have he : (∑ x, trial K x * f x) = c * (𝔼 u, ∑ v, K u v * hammingDist (S u) v) +
      (𝔼 u, b u) / J := by
    rw [trial_expect]
    simp only [f, mul_add, sum_add_distrib, ← sum_mul, hk.row, one_mul,
      mul_left_comm (K _ _) c, ← mul_sum, expect_add_distrib, ← mul_expect, ← expect_div]
  have hadd : IC.Registry.cost Q (fun x y => f x + f y) =
      IC.Registry.cost Q (fun x _ => f x) + IC.Registry.cost Q (fun _ y => f y) := by
    simp only [IC.Registry.cost, mul_add, sum_add_distrib]
  rw [hq.expect_left, hq.expect_right, he] at hadd
  have hf (x y : M × Word N) : c * ((hammingDist (S x.1) x.2 : ℝ) + hammingDist (S y.1) y.2) +
      (b x.1 + b y.1) / J = f x + f y := by unfold f; ring
  simp_rw [hf, hadd]
  ring

omit [Nonempty M] in
theorem paired_budget {m w J l : ℕ} {α ζ : ℝ} (hk : ProductKernel Λ K)
    {Q : (M × Word N) → (M × Word N) → ℝ} (hq : IC.Registry.Joint (trial K) (trial K) Q)
    (S : M → Word N) (b : M → ℝ) (hα : 0 < α) (hJ : ⌈8 * (4 + (l : ℝ)) / α⌉₊ ≤ J)
    (hζ : 8 * ((m : ℝ) + w) * ζ ≤ α) (hb : (𝔼 u, b u) ≤ (4 + (l : ℝ)) * N)
    (hc : (𝔼 u, ∑ v, K u v * hammingDist (S u) v) ≤ ζ * N) :
    IC.Registry.cost Q (fun x y => ((m : ℝ) + w) *
      ((hammingDist (S x.1) x.2 : ℝ) + hammingDist (S y.1) y.2) + (b x.1 + b y.1) / J) ≤ α * N := by
  rw [hk.paired_cost hq]
  have he := mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ 2 * ((m : ℝ) + w))
  linarith only [he, comparison_budget hα hJ hζ hb]

/-- (11) and the equal-label comparison (14) hold for *every* pairing with the
same two trial marginals. Equality of labels is needed only on the support. -/
theorem paired_comparisons {m w J l : ℕ} {α ζ : ℝ} (hk : ProductKernel Λ K)
    (F : Tape N m w J → Tape N m w J) (S R : M → Word N) (p q : L → Fin N → ℕ)
    (hp : ∀ a i, p a i ≤ w) (hq : ∀ a i, q a i ≤ w)
    (hα : 0 < α) (hJ : ⌈8 * (4 + (l : ℝ)) / α⌉₊ ≤ J)
    (hζ : 8 * ((m : ℝ) + w) * ζ ≤ α)
    (hb : (𝔼 u, charge F (p (Λ u)) (q (Λ u)) (S u) (R u)) ≤ (4 + (l : ℝ)) * N)
    (hc : (𝔼 u, ∑ v, K u v * hammingDist (S u) v) ≤ ζ * N)
    {Q : M × Word N → M × Word N → ℝ} (hQ : IC.Registry.Joint (trial K) (trial K) Q) :
    (m : ℝ) * IC.Registry.cost Q (fun x y => hammingDist x.2 y.2) ≤
      (m : ℝ) * IC.Registry.cost Q (fun x y => hammingDist (R x.1) (R y.1)) + (w + α) * N ∧
    ((∀ x y, 0 < Q x y → Λ x.1 = Λ y.1) →
      IC.Registry.cost Q (fun x y => ∑ i, (d m w (p (Λ x.1) i) (x.2 i) (y.2 i) : ℝ)) ≤
        IC.Registry.cost Q (fun x y => ∑ i, (d m w (q (Λ x.1) i) (R x.1 i) (R y.1 i) : ℝ)) +
          α * N) := by
  let b u := charge F (p (Λ u)) (q (Λ u)) (S u) (R u)
  let c (x y : M × Word N) := ((m : ℝ) + w) *
    ((hammingDist (S x.1) x.2 : ℝ) + hammingDist (S y.1) y.2) + (b x.1 + b y.1) / J
  have hcost : IC.Registry.cost Q c ≤ α * N := hk.paired_budget hQ S b hα hJ hζ hb hc
  have transfer (f g : M × Word N → M × Word N → ℝ)
      (h : ∀ x y, 0 < Q x y → f x y ≤ g x y + c x y) :
      IC.Registry.cost Q f ≤ IC.Registry.cost Q g + α * N := by
    refine le_trans ?_ (add_le_add le_rfl hcost)
    simp only [IC.Registry.cost, ← sum_add_distrib, ← mul_add]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    rcases (hQ.nonneg x y).eq_or_lt with e | e
    · simp [← e]
    exact mul_le_mul_of_nonneg_left (h x y e) e.le
  have hj : 0 < J :=
    (Nat.ceil_pos.mpr (by positivity : 0 < 8 * (4 + (l : ℝ)) / α)).trans_le hJ
  obtain ⟨h8, h9⟩ := message_comparisons hj F S R Λ p q hp hq
  constructor
  · have hm : ∑ x, ∑ y, Q x y = 1 := by
      simp only [hQ.left, trial, Fintype.sum_prod_type, ← mul_sum, hk.row, mul_one,
        IC.Registry.uniform_sum]
    have ht := transfer (fun x y => (m : ℝ) * hammingDist x.2 y.2)
      (fun x y => (m : ℝ) * hammingDist (R x.1) (R y.1) + (w : ℝ) * N) (by
        intro x y _
        have hd := (hammingDist_triangle x.2 (S x.1) y.2).trans
          (Nat.add_le_add_left (hammingDist_triangle (S x.1) (S y.1) y.2) _)
        rw [hammingDist_comm x.2 (S x.1)] at hd
        have hr := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hd)
          (Nat.cast_nonneg m)
        push_cast at hr
        dsimp only [c, b]
        linarith only [hr, h8 x.1 y.1, show 0 ≤ (w : ℝ) *
          ((hammingDist (S x.1) x.2 : ℝ) + hammingDist (S y.1) y.2) by positivity])
    simp only [IC.Registry.cost, mul_add, sum_add_distrib, ← sum_mul,
      mul_left_comm (Q _ _) (m : ℝ), ← mul_sum, hm, one_mul] at ht
    rw [add_mul, ← add_assoc]
    exact ht
  · intro hl
    refine transfer _ _ fun x y hxy => ?_
    have hd := d_sum_change_le m _ (hp (Λ x.1)) (S x.1) (S y.1) x.2 y.2
    dsimp only [c, b]
    linarith only [hd, h9 x.1 y.1 (hl x y hxy)]

end ProductKernel

end Relay.Budget

/-- info: 'Relay.Budget.label_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Relay.Budget.label_separation

/-- info: 'Relay.Budget.message_comparisons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Relay.Budget.message_comparisons

/-- info: 'Relay.Budget.Deficits.hidden_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Relay.Budget.Deficits.hidden_budget

/-- info: 'Relay.Budget.ProductKernel.joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Relay.Budget.ProductKernel.joint

/-- info: 'Relay.Budget.relay_coupling_joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Relay.Budget.relay_coupling_joint

/-- info: 'Relay.Budget.relay_near_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Relay.Budget.relay_near_capacity

/-- info: 'Relay.Budget.ProductKernel.common_labels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Relay.Budget.ProductKernel.common_labels

/-- info: 'Relay.Budget.ProductKernel.paired_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Relay.Budget.ProductKernel.paired_budget

/-- info: 'Relay.Budget.ProductKernel.lift_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Relay.Budget.ProductKernel.lift_words

/-- info: 'Relay.Budget.ProductKernel.paired_comparisons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Relay.Budget.ProductKernel.paired_comparisons
