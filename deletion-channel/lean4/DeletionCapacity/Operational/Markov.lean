import DeletionCapacity.Operational.RandomCode

/-! A two-state exponential estimate for greedy subsequence matching.
The input chain starts at a fixed previous bit. The receiver is not told
the current state, the deletion mask, or any run boundaries. -/

namespace DeletionCapacity.RandomCode
open BDCFormal BdcUpper
open scoped List
noncomputable section

structure Tilt where
  p : ℝ
  p0 : 0 ≤ p
  p1 : p ≤ 1
  t : ℝ
  t0 : 0 ≤ t
  t1 : t < 1

namespace Tilt
variable (T : Tilt)

def base := 1 + T.p * T.t / (1 - T.t)

theorem one_le_base : 1 ≤ T.base :=
  le_add_of_nonneg_right (div_nonneg (mul_nonneg T.p0 T.t0) (sub_nonneg.mpr T.t1.le))

private theorem base_pos : 0 < T.base := zero_lt_one.trans_le T.one_le_base

def law : (n : ℕ) → Bool → Law (BitWord n)
  | 0, _ => Law.point (fun _ => false)
  | n+1, a =>
    ((law n (!a)).map (Fin.cons (!a))).blend ((law n a).map (Fin.cons a)) T.p T.p0 T.p1

private theorem law_cons (n : ℕ) (a : Bool) (f : BitWord (n+1) → ℝ) :
    expect (T.law (n+1) a) f =
      T.p * expect (T.law n (!a)) (fun x => f (Fin.cons (!a) x)) +
      (1 - T.p) * expect (T.law n a) (fun x => f (Fin.cons a x)) := by
  unfold expect
  rw [law, Law.blend_expectation, Law.map_expectation, Law.map_expectation]

private def discount (a b : Bool) :=
  if a = b then (1 - T.p * T.t) / T.base else 1 - T.t

private theorem discount_nonneg (a b : Bool) : 0 ≤ T.discount a b := by
  unfold discount
  split
  · have h := (mul_le_mul_of_nonneg_right T.p1 T.t0).trans_eq (one_mul T.t)
    exact div_nonneg (sub_nonneg.mpr (h.trans T.t1.le)) T.base_pos.le
  · exact sub_nonneg.mpr T.t1.le

private theorem discount_same (a : Bool) :
    T.base * T.discount a a = T.p * (1 - T.t) + (1 - T.p) := by
  simp only [discount, ↓reduceIte, mul_div_cancel₀ _ T.base_pos.ne']
  ring

private theorem discount_ne {a b : Bool} (ne : a ≠ b) :
    T.base * T.discount a b = T.p + (1 - T.p) * (1 - T.t) := by
  rw [discount, ite_eq_right ne, base, add_mul, div_mul_cancel₀ _ (sub_pos.mpr T.t1).ne']
  ring

private def price (a : Bool) : List Bool → ℝ
  | [] => 1
  | b :: y => T.discount a b * price b y

private theorem price_nonneg (a : Bool) (y : List Bool) : 0 ≤ T.price a y := by
  induction y generalizing a with
  | nil => exact zero_le_one
  | cons b y ih => exact mul_nonneg (T.discount_nonneg a b) (ih b)

private theorem hit_cons {n : ℕ} (a b : Bool) (x : BitWord n) (y : List Bool) :
    hit (Fin.cons a x) (b :: y) = if a = b then hit x y else hit x (b :: y) := by
  by_cases h : a = b
  · subst b; simp [hit, List.cons_sublist_cons]
  · simp [hit, h, Ne.symm h, List.cons_sublist_cons']

/-- A fresh competitor consumes the first requested bit at the first match. -/
private theorem competitor (n : ℕ) (a : Bool) (y : List Bool) :
    expect (T.law n a) (fun x => hit x y) ≤ T.base^n * T.price a y := by
  induction n generalizing a y with
  | zero =>
    cases y with
    | nil => simp [hit, expect_const, price]
    | cons b y =>
      simp only [hit, List.ofFn_zero, List.sublist_nil, List.cons_ne_nil, ↓reduceIte,
        expect_const, pow_zero, one_mul]
      exact T.price_nonneg _ _
  | succ n ih =>
    cases y with
    | nil =>
      simp only [hit, List.nil_sublist, ↓reduceIte, expect_const, price, mul_one]
      exact one_le_pow₀ T.one_le_base
    | cons b y =>
      rw [T.law_cons, price, pow_succ, mul_assoc, ← mul_assoc T.base]
      by_cases h : a = b
      · subst b
        have ne : (!a) ≠ a := by cases a <;> decide
        simp only [hit_cons, ite_eq_right ne, ↓reduceIte, discount_same]
        refine (add_le_add (mul_le_mul_of_nonneg_left (ih (!a) (a :: y)) T.p0)
          (mul_le_mul_of_nonneg_left (ih a y) (sub_nonneg.mpr T.p1))).trans_eq ?_
        rw [price, discount, ite_eq_right ne]
        ring
      · have e : (!a) = b := by cases a <;> cases b <;> simp at h ⊢
        simp only [hit_cons, ite_eq_left e, ite_eq_right h, T.discount_ne h]
        refine (add_le_add (mul_le_mul_of_nonneg_left (ih (!a) y) T.p0)
          (mul_le_mul_of_nonneg_left (ih a (b :: y)) (sub_nonneg.mpr T.p1))).trans_eq ?_
        rw [price, discount, ite_eq_right h, e]
        ring

variable (d : ℝ) (hd : 0 ≤ d) (hd1 : d ≤ 1)

private def sent {n : ℕ} (a : Bool) (x : BitWord n) : ℝ :=
  expect (deletionChannel n d hd hd1 x) (fun y => T.price a y.val)

private theorem sent_cons {n : ℕ} (a b : Bool) (x : BitWord n) :
    T.sent d hd hd1 a (Fin.cons b x) =
      d * T.sent d hd hd1 a x + (1-d) * (T.discount a b * T.sent d hd hd1 b x) := by
  unfold sent expect
  rw [deletionChannel_cons, Law.blend_expectation, Law.map_expectation, Law.map_expectation]
  simp only [Output.embed, Output.prepend, price]
  exact congrArg (fun z => _ + (1-d) * z) (expect_mul _ _ (fun y : Output n => T.price b y.val))

private def state (r : ℝ) (n : ℕ) (a c : Bool) : ℝ :=
  r * T.base^n * expect (T.law n c) (T.sent d hd hd1 a)

private def step (a b : Bool) (x y : ℝ) :=
  d * T.base * x + (1-d) * (T.base * T.discount a b) * y

include hd hd1 in
private theorem step_mono (a b : Bool) {x y u v : ℝ} (hx : x ≤ u) (hy : y ≤ v) :
    T.step d a b x y ≤ T.step d a b u v :=
  add_le_add (mul_le_mul_of_nonneg_left hx (mul_nonneg hd T.base_pos.le))
    (mul_le_mul_of_nonneg_left hy
      (mul_nonneg (sub_nonneg.mpr hd1) (mul_nonneg T.base_pos.le (T.discount_nonneg a b))))

private theorem state_succ (r : ℝ) (n : ℕ) (a c : Bool) :
    let f := T.state d hd hd1 r n
    T.state d hd hd1 r (n+1) a c =
      T.p * T.step d a (!c) (f a (!c)) (f (!c) (!c)) +
      (1 - T.p) * T.step d a c (f a c) (f c c) := by
  simp only [state, law_cons, sent_cons, expect_add, expect_mul, step, pow_succ]
  ring

private def weight (r : ℝ) (a c : Bool) := if a = c then 1 else r

private theorem state_bound {r μ : ℝ} (hr : r ≤ 1) (hμ : 0 < μ)
    (rows : ∀ a c, T.p * T.step d a (!c) (weight r a (!c)) 1 +
      (1-T.p) * T.step d a c (weight r a c) 1 ≤ μ * weight r a c)
    (n : ℕ) (a c : Bool) :
    T.state d hd hd1 r n a c ≤ μ^n * weight r a c := by
  induction n generalizing a c with
  | zero =>
    have h (x : BitWord 0) : T.sent d hd hd1 a x = 1 := by
      have e (y : Output 0) : y.val = [] :=
        List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero y.property)
      simp only [sent, e, price, expect_const]
    simp only [state, funext h, expect_const, pow_zero, mul_one, one_mul, weight]
    split <;> [exact hr; exact le_rfl]
  | succ n ih =>
    have aux (b : Bool) :
        T.step d a b (T.state d hd hd1 r n a b) (T.state d hd hd1 r n b b) ≤
          μ^n * T.step d a b (weight r a b) 1 := by
      refine (T.step_mono d hd hd1 a b (ih a b) (ih b b)).trans_eq ?_
      simp only [step, show weight r b b = 1 by simp [weight]]
      ring
    rw [state_succ, pow_succ]
    refine (add_le_add (mul_le_mul_of_nonneg_left (aux (!c)) T.p0)
      (mul_le_mul_of_nonneg_left (aux c) (sub_nonneg.mpr T.p1))).trans ?_
    have h := mul_le_mul_of_nonneg_left (rows a c) (pow_pos hμ n).le
    linarith only [h]

private theorem rows_of_inequalities {r μ : ℝ}
    (agree : d*T.base*(1-T.p*(1-r)) + (1-d)*(1-2*T.p*(1-T.p)*T.t) ≤ μ)
    (differ : d*T.base*(1-(1-T.p)*(1-r)) +
      (1-d)*(1-(1-2*T.p*(1-T.p))*T.t) ≤ μ*r) (a c : Bool) :
    T.p * T.step d a (!c) (weight r a (!c)) 1 +
      (1-T.p) * T.step d a c (weight r a c) 1 ≤ μ * weight r a c := by
  by_cases h : a = c
  · subst c
    have ne : a ≠ (!a) := by cases a <;> decide
    simp only [step, weight, ite_eq_right ne, ↓reduceIte, T.discount_ne ne,
      T.discount_same, mul_one]
    refine Eq.trans_le ?_ agree
    ring
  · have e : a = (!c) := by cases a <;> cases c <;> simp at h ⊢
    subst a
    simp only [step, weight, ite_eq_right h, ↓reduceIte, T.discount_ne h,
      T.discount_same, mul_one]
    refine Eq.trans_le ?_ differ
    ring

private theorem risk_le_state (r : ℝ) (hr : 0 < r) (n : ℕ) :
    r * risk d hd hd1 (T.law n false) ≤ T.state d hd hd1 r n false false := by
  let Q := (T.law n false).mix (deletionChannel n d hd hd1)
  have h := expect_mono Q (fun y => T.competitor n false y.val)
  have hm : expect ((T.law n false).mix (deletionChannel n d hd hd1))
      (fun y => T.price false y.val) = expect (T.law n false) (T.sent d hd hd1 false) :=
    Law.mix_expectation (T.law n false) (deletionChannel n d hd hd1) (fun y => T.price false y.val)
  rw [expect_mul] at h
  unfold Q at h
  rw [hm] at h
  rw [state, mul_assoc]
  exact mul_le_mul_of_nonneg_left h hr.le

/-- A positive two-state vector certifies the collision exponent. Its two
entries distinguish whether the previous raw bit and the last survivor agree. -/
theorem lower {r μ : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hμ : 0 < μ)
    (agree : d*T.base*(1-T.p*(1-r)) + (1-d)*(1-2*T.p*(1-T.p)*T.t) ≤ μ)
    (differ : d*T.base*(1-(1-T.p)*(1-r)) +
      (1-d)*(1-(1-2*T.p*(1-T.p))*T.t) ≤ μ*r) :
    -Real.log μ / Real.log 2 ≤ operationalCapacity d hd hd1 := by
  have rows := T.rows_of_inequalities d agree differ
  refine capacity_of_risk d hd hd1 (fun n => T.law n false) (K := 1 / r) (by positivity) hμ ?_
  intro n
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hr, mul_comm _ r]
  have h := T.state_bound d hd hd1 hr1 hμ rows n false false
  rw [weight, ite_eq_left rfl, mul_one] at h
  exact (T.risk_le_state d hd hd1 r hr n).trans h

end Tilt
end
end DeletionCapacity.RandomCode
