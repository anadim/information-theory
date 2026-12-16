module

public import MIPRE.Background.Repetition.CommutingRepetition.Prelim.Entropy

/-! Finite sequential coupling to the uniform product law. Entropy is in bits;
the stronger squared estimate is first proved with natural logarithms. -/

@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section
namespace IC.Registry

variable {A B : Type} [Fintype A] [Fintype B]

def entropy (p : A → ℝ) : ℝ := (∑ x, Real.negMulLog (p x)) / Real.log 2

def law (p : A → ℝ) (Z : A → B) (x : B) : ℝ := ∑ i, if Z i = x then p i else 0

omit [Fintype B] in
theorem law_nonneg {p : A → ℝ} (hp : ∀ i, 0 ≤ p i) (Z : A → B) (x : B) :
    0 ≤ law p Z x :=
  sum_nonneg fun i _ => ite_nonneg (hp i) le_rfl

theorem law_sum {p : A → ℝ} (hp : ∑ i, p i = 1) (Z : A → B) : ∑ x, law p Z x = 1 := by
  unfold law
  rw [sum_comm]
  simpa using hp

theorem law_expect (p : A → ℝ) (Z : A → B) (f : B → ℝ) :
    ∑ x, law p Z x * f x = ∑ i, p i * f (Z i) := by
  simp only [law, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

def err {X : Type} (x y : X) : ℝ := if x = y then 0 else 1

theorem err_nonneg {X : Type} (x y : X) : 0 ≤ err x y := by
  unfold err
  split <;> norm_num

def dH {I X : Type} [Fintype I] (x y : I → X) : ℝ := ∑ i, err (x i) (y i)

theorem dH_eq_hammingDist {I X : Type} [Fintype I] [DecidableEq X] (x y : I → X) :
    dH x y = (hammingDist x y : ℝ) := by
  rw [dH, hammingDist, card_filter]
  push_cast
  exact sum_congr rfl fun i _ => by by_cases h : x i = y i <;> simp [err, h]

def uniform (X : Type) [Fintype X] (_ : X) : ℝ := (Fintype.card X : ℝ)⁻¹

theorem uniform_pos [Nonempty A] (x : A) : 0 < uniform A x := by
  unfold uniform
  positivity

theorem uniform_sum (A : Type) [Fintype A] [Nonempty A] : ∑ x, uniform A x = 1 := by
  have h : (Fintype.card A : ℝ) ≠ 0 := by positivity
  simp [uniform, h]

structure Joint (p : A → ℝ) (q : B → ℝ) (J : A → B → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ J x y
  left : ∀ x, ∑ y, J x y = p x
  right : ∀ y, ∑ x, J x y = q y

def cost (J c : A → B → ℝ) : ℝ := ∑ x, ∑ y, J x y * c x y

theorem Joint.expect_left {p : A → ℝ} {q : B → ℝ} {J : A → B → ℝ}
    (h : Joint p q J) (f : A → ℝ) :
    cost J (fun x _ => f x) = ∑ x, p x * f x := by
  simp only [cost, ← sum_mul, h.left]

theorem Joint.expect_right {p : A → ℝ} {q : B → ℝ} {J : A → B → ℝ}
    (h : Joint p q J) (f : B → ℝ) :
    cost J (fun _ y => f y) = ∑ y, q y * f y := by
  unfold cost
  rw [sum_comm]
  simp only [← sum_mul, h.right]

/-- Attach the rest of the original sample conditionally on `Z`. This preserves
the joint law of the observation and the second variable, even off full support. -/
theorem Joint.lift_left {Ω : Type} [Fintype Ω] {p : Ω → ℝ} {Z : Ω → A}
    {q : B → ℝ} {J : A → B → ℝ} (h : Joint (law p Z) q J) (hp : ∀ ω, 0 ≤ p ω) :
    ∃ L, Joint p q L ∧ ∀ c : A → B → ℝ,
      cost L (fun ω y => c (Z ω) y) = cost J c := by
  let k x y := J x y / law p Z x
  have hk (x y) : law p Z x * k x y = J x y := by
    by_cases hx : law p Z x = 0
    · have hle : J x y ≤ law p Z x :=
        (single_le_sum (fun t _ => h.nonneg x t) (mem_univ y)).trans_eq (h.left x)
      rw [hx, zero_mul]
      exact le_antisymm (h.nonneg x y) (hle.trans_eq hx)
    · exact mul_div_cancel₀ _ hx
  let L ω y := p ω * k (Z ω) y
  have push (y : B) (f : A → ℝ) :
      ∑ ω, L ω y * f (Z ω) = ∑ x, J x y * f x := by
    simp only [L, mul_assoc]
    rw [← law_expect p Z (fun x => k x y * f x)]
    simp only [← mul_assoc, hk]
  refine ⟨L, ⟨fun ω y => mul_nonneg (hp ω)
    (div_nonneg (h.nonneg _ _) (law_nonneg hp Z _)), ?_, ?_⟩, ?_⟩
  · intro ω
    by_cases hx : law p Z (Z ω) = 0
    · have hle : p ω ≤ law p Z (Z ω) := by
        simpa only [law, ite_true] using single_le_sum
          (f := fun i => if Z i = Z ω then p i else 0)
          (fun i _ => ite_nonneg (hp i) le_rfl) (mem_univ ω)
      simp [L, le_antisymm (hle.trans_eq hx) (hp ω)]
    · simp only [L, k, ← mul_sum, ← sum_div, h.left, div_self hx, mul_one]
  · intro y
    simpa only [mul_one, h.right] using push y (fun _ => 1)
  · intro c
    unfold cost
    rw [sum_comm, sum_comm (f := fun x y => J x y * c x y)]
    exact sum_congr rfl fun y _ => push y (fun x => c x y)

open CommutingRepetition.Pinsker

/-- The variation cost attained below is minimal among all couplings. -/
theorem Joint.tv_le_cost {p q : A → ℝ} {J : A → A → ℝ} (h : Joint p q J) :
    finiteTotalVariation p q ≤ cost J err := by
  have off (x y) : J x y * err x y = J x y - (if x = y then J x y else 0) := by
    by_cases e : x = y <;> simp [err, e]
  have bound (x) : |p x - q x| ≤ p x - J x x + (q x - J x x) := by
    have hp : J x x ≤ p x :=
      (single_le_sum (fun y _ => h.nonneg x y) (mem_univ x)).trans_eq (h.left x)
    have hq : J x x ≤ q x :=
      (single_le_sum (fun y _ => h.nonneg y x) (mem_univ x)).trans_eq (h.right x)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hr : cost J err = ∑ x, (p x - J x x) := by
    simp only [cost, off, sum_sub_distrib, h.left, sum_ite_eq, mem_univ, ite_true]
  have hc : cost J err = ∑ x, (q x - J x x) := by
    unfold cost
    rw [sum_comm]
    simp only [off, sum_sub_distrib, h.right, sum_ite_eq', mem_univ, ite_true]
  have hs := sum_le_sum (s := univ) fun x _ => bound x
  rw [sum_add_distrib, ← hr, ← hc] at hs
  unfold finiteTotalVariation
  linarith

/-- Put the common mass on the diagonal, then couple the disjoint residuals.
The formula also handles identical laws (zero residual mass). -/
theorem maximal_coupling (p q : A → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hp1 : ∑ x, p x = 1) (hq1 : ∑ x, q x = 1) :
    ∃ J, Joint p q J ∧ cost J err = finiteTotalVariation p q := by
  let d := fun x => min (p x) (q x)
  let u := fun x => p x - d x
  let v := fun x => q x - d x
  let t := 1 - ∑ x, d x
  have hu (x) : 0 ≤ u x := sub_nonneg.mpr (min_le_left _ _)
  have hv (x) : 0 ≤ v x := sub_nonneg.mpr (min_le_right _ _)
  have su : ∑ x, u x = t := by simp only [u, sum_sub_distrib, hp1, t]
  have sv : ∑ x, v x = t := by simp only [v, sum_sub_distrib, hq1, t]
  have ht : 0 ≤ t := su ▸ sum_nonneg (fun x _ => hu x)
  have cancel (f : A → ℝ) (hf : ∀ x, 0 ≤ f x) (hs : ∑ x, f x = t) (x) :
      f x * t / t = f x := by
    by_cases h : t = 0
    · have hle : f x ≤ t := hs ▸ single_le_sum (fun y _ => hf y) (mem_univ x)
      have he : f x = 0 := le_antisymm (hle.trans_eq h) (hf x)
      simp [he]
    · exact mul_div_cancel_right₀ _ h
  let J := fun x y => (if x = y then d x else 0) + u x * v y / t
  have hj : Joint p q J := by
    refine ⟨fun x y => add_nonneg (ite_nonneg (le_min (hp x) (hq x)) le_rfl)
      (div_nonneg (mul_nonneg (hu x) (hv y)) ht), ?_, ?_⟩
    · intro x
      simp only [J, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← sum_div, ← mul_sum, sv]
      rw [cancel u hu su]
      exact add_sub_cancel _ _
    · intro y
      simp only [J, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, ← sum_div, ← sum_mul, su]
      rw [mul_comm t, cancel v hv sv]
      exact add_sub_cancel _ _
  have diag (x) : J x x = d x := by
    rcases le_total (p x) (q x) with h | h
    · simp [J, u, d, min_eq_left h]
    · simp [J, v, d, min_eq_right h]
  have off (x y) : J x y * err x y = J x y - (if x = y then d x else 0) := by
    by_cases h : x = y
    · subst y; simp [err, diag]
    · simp [err, h]
  have habs (x) : |p x - q x| = p x + q x - 2 * d x := by
    unfold d
    rcases le_total (p x) (q x) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
  refine ⟨J, hj, ?_⟩
  simp only [cost, off, sum_sub_distrib, hj.left, sum_ite_eq, mem_univ, ite_true,
    finiteTotalVariation, habs, sum_add_distrib, ← mul_sum, hp1, hq1]
  ring

def deficit (p : A → ℝ) : ℝ := Real.log (Fintype.card A) - ∑ x, Real.negMulLog (p x)

theorem pinsker_uniform [Nonempty A] (p : A → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hp1 : ∑ x, p x = 1) :
    2 * finiteTotalVariation p (uniform A) ^ 2 ≤ deficit p := by
  have h := finite_pinsker p (uniform A) hp uniform_pos hp1 (uniform_sum A)
  have he (x) : uniform A x * InformationTheory.klFun (p x / uniform A x) =
      p x * Real.log (Fintype.card A) - Real.negMulLog (p x) + uniform A x - p x := by
    have hq := (uniform_pos x).ne'
    have hu : Real.log (uniform A x) = -Real.log (Fintype.card A) := Real.log_inv _
    by_cases hx : p x = 0
    · simp [hx, InformationTheory.klFun]
    rw [InformationTheory.klFun, Real.log_div hx hq, hu, Real.negMulLog]
    field_simp
    ring
  unfold finiteRelativeEntropy at h
  simp only [he, sum_sub_distrib, sum_add_distrib, ← sum_mul, hp1, uniform_sum] at h
  unfold deficit
  linarith

theorem deficit_nonneg [Nonempty A] (p : A → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hp1 : ∑ x, p x = 1) : 0 ≤ deficit p :=
  (by positivity : (0 : ℝ) ≤ 2 * finiteTotalVariation p (uniform A) ^ 2).trans
    (pinsker_uniform p hp hp1)

section Sequential

variable {l : ℕ}

/-- A certificate at every history, including a normalized continuation on
zero-mass branches. The tail coupling depends on the original letter `a`,
not on its uniform partner `b`. Thus the next uniform letter is fresh even
given both pasts, while every one-letter cost achieves the variation bound. -/
inductive SequentialMaximal : {m : ℕ} → ((Fin m → A) → ℝ) →
    ((Fin m → A) → (Fin m → A) → ℝ) → Prop where
  | nil {p : (Fin 0 → A) → ℝ} {L : (Fin 0 → A) → (Fin 0 → A) → ℝ}
      (joint : Joint p (uniform _) L) : SequentialMaximal p L
  | cons {m : ℕ} {p : (Fin (m+1) → A) → ℝ} {L : (Fin (m+1) → A) → (Fin (m+1) → A) → ℝ}
      {q : A → ℝ} {r : A → (Fin m → A) → ℝ} {J : A → A → ℝ}
      {K : A → (Fin m → A) → (Fin m → A) → ℝ}
      (joint : Joint p (uniform _) L)
      (split : ∀ a x, p (Fin.cons a x) = q a * r a x)
      (head : Joint q (uniform A) J)
      (optimal : cost J err = finiteTotalVariation q (uniform A))
      (tails : ∀ a, SequentialMaximal (r a) (K a))
      (factor : ∀ a b x y, L (Fin.cons a x) (Fin.cons b y) = J a b * K a x y) :
      SequentialMaximal p L

theorem SequentialMaximal.joint {p : (Fin l → A) → ℝ} {J : (Fin l → A) → (Fin l → A) → ℝ}
    (h : SequentialMaximal p J) : Joint p (uniform _) J := by
  cases h <;> assumption

private def prepend (a : A) (x : Fin l → A) : Fin (l+1) → A := Fin.cons a x

private theorem sum_prepend (f : (Fin (l+1) → A) → ℝ) :
    ∑ x, f x = ∑ a, ∑ x, f (prepend a x) := by
  rw [← (Fin.consEquiv (fun _ : Fin (l+1) => A)).sum_comp f, Fintype.sum_prod_type]
  rfl

private theorem cost_prepend {L : (Fin (l+1) → A) → (Fin (l+1) → A) → ℝ}
    {J : A → A → ℝ} {K : A → (Fin l → A) → (Fin l → A) → ℝ}
    (factor : ∀ a b x y, L (prepend a x) (prepend b y) = J a b * K a x y)
    (f : (Fin (l+1) → A) → (Fin (l+1) → A) → ℝ) :
    cost L f = cost J (fun a b => cost (K a) (fun x y => f (prepend a x) (prepend b y))) := by
  unfold cost
  rw [sum_prepend]
  refine sum_congr rfl fun a _ => ?_
  simp_rw [sum_prepend (l := l) (A := A)]
  rw [sum_comm]
  simp only [factor, mul_assoc, mul_sum]

private theorem Joint.cost_const [Nonempty B] {p : A → ℝ} {J : A → B → ℝ}
    (h : Joint p (uniform B) J) (c : ℝ) : cost J (fun _ _ => c) = c := by
  rw [h.expect_right (fun _ => c), ← sum_mul, uniform_sum, one_mul]

/-- Given both strict pasts, the next pair has a maximal coupling `K x`
depending only on the original past. The integral identity also applies to
indicators of histories of mass zero. -/
theorem SequentialMaximal.conditional_letters [Nonempty A] {p : (Fin l → A) → ℝ}
    {L : (Fin l → A) → (Fin l → A) → ℝ} (h : SequentialMaximal p L) (i : Fin l) :
    ∃ (q : (Fin l → A) → A → ℝ) (K : (Fin l → A) → A → A → ℝ),
      (∀ x u, (∀ j < i, x j = u j) → q x = q u ∧ K x = K u) ∧
      (∀ x, Joint (q x) (uniform A) (K x)) ∧
      (∀ x, cost (K x) err = finiteTotalVariation (q x) (uniform A)) ∧
      ∀ f : (Fin l → A) → (Fin l → A) → ℝ,
        (∀ x y u v, (∀ j < i, x j = u j ∧ y j = v j) → f x y = f u v) →
        ∀ g : A → A → ℝ, cost L (fun x y => f x y * g (x i) (y i)) =
          cost L (fun x y => f x y * cost (K x) g) := by
  induction h with
  | nil => exact Fin.elim0 i
  | @cons m p L q r J K joint _ head optimal tails factor ih =>
    cases i using Fin.cases with
    | zero =>
      refine ⟨fun _ => q, fun _ => J, fun _ _ _ => ⟨rfl,rfl⟩, fun _ => head,
        fun _ => optimal, fun f past g => ?_⟩
      let z : Fin (m+1) → A := fun _ => Classical.arbitrary A
      have hc : f = fun _ _ => f z z :=
        funext fun x => funext fun y => past x y z z (by simp)
      rw [hc, cost_prepend factor, joint.cost_const]
      simp only [prepend, Fin.cons_zero, fun a => (tails a).joint.cost_const]
      simp only [cost, mul_sum, mul_left_comm _ (f z z)]
    | succ i =>
      choose q' K' hdep hJ hopt hstep using fun a => ih a i
      refine ⟨fun x => q' (x 0) (Fin.tail x), fun x => K' (x 0) (Fin.tail x), ?_,
        fun x => hJ _ _, fun x => hopt _ _, fun f past g => ?_⟩
      · intro x u hu
        simp only [hu 0 i.succ_pos]
        exact hdep _ _ _ fun j hj => hu j.succ (Fin.succ_lt_succ_iff.mpr hj)
      have htail (a b : A) :
          cost (K a) (fun x y => f (prepend a x) (prepend b y) * g (x i) (y i)) =
            cost (K a) (fun x y => f (prepend a x) (prepend b y) * cost (K' a x) g) := by
        refine hstep a (fun x y => f (prepend a x) (prepend b y)) ?_ g
        intro x y u v hxy
        apply past
        intro j hj
        cases j using Fin.cases with
        | zero => simp [prepend]
        | succ j => simpa only [prepend, Fin.cons_succ] using hxy j (Fin.succ_lt_succ_iff.mp hj)
      rw [cost_prepend factor, cost_prepend factor]
      simp only [prepend, Fin.cons_succ, Fin.cons_zero, Fin.tail_cons] at htail ⊢
      simp only [htail]

/-- Test the fresh letter against any function of both strict pasts. Taking
indicators gives conditional uniformity without dividing by a history mass. -/
theorem SequentialMaximal.fresh [Nonempty A] {p : (Fin l → A) → ℝ}
    {L : (Fin l → A) → (Fin l → A) → ℝ} (h : SequentialMaximal p L)
    (i : Fin l) (f : (Fin l → A) → (Fin l → A) → ℝ)
    (past : ∀ x y u v, (∀ j < i, x j = u j ∧ y j = v j) → f x y = f u v) (g : A → ℝ) :
    cost L (fun x y => f x y * g (y i)) = cost L f * ∑ a, uniform A a * g a := by
  obtain ⟨q,K,_,hJ,_,hstep⟩ := h.conditional_letters i
  have he := hstep f past (fun _ b => g b)
  simp only [fun x => (hJ x).expect_right g] at he
  rw [he]
  simp only [cost, sum_mul, mul_assoc]

private theorem split_mass [Nonempty A] (p : (Fin (l+1) → A) → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) :
    ∃ (q : A → ℝ) (r : A → (Fin l → A) → ℝ),
      (∀ a, 0 ≤ q a) ∧ (∑ a, q a = 1) ∧ (∀ a x, 0 ≤ r a x) ∧
      (∀ a, ∑ x, r a x = 1) ∧ ∀ a x, p (prepend a x) = q a * r a x := by
  let q := fun a => ∑ x : Fin l → A, p (prepend a x)
  have hq (a) : 0 ≤ q a := sum_nonneg fun _ _ => hp _
  let r := fun a x => if q a = 0 then uniform (Fin l → A) x else p (prepend a x) / q a
  refine ⟨q, r, hq, (sum_prepend p).symm.trans hp1, fun a x =>
    ite_nonneg (uniform_pos x).le (div_nonneg (hp _) (hq _)), ?_, ?_⟩
  · intro a
    by_cases ha : q a = 0
    · simp only [r, ha, ite_true, uniform_sum]
    · simp only [r, ha, ite_false, ← sum_div]
      exact div_self ha
  · intro a x
    by_cases ha : q a = 0
    · rw [ha, zero_mul]
      exact le_antisymm ((single_le_sum (f := fun y => p (prepend a y))
        (fun _ _ => hp _) (mem_univ x)).trans_eq ha) (hp _)
    · simp only [r, ha, ite_false, mul_div_cancel₀ _ ha]

private theorem deficit_chain [Nonempty A] {p : (Fin (l+1) → A) → ℝ}
    {q : A → ℝ} {r : A → (Fin l → A) → ℝ}
    (hq : ∑ a, q a = 1) (hr : ∀ a, ∑ x, r a x = 1)
    (split : ∀ a x, p (prepend a x) = q a * r a x) :
    deficit p = deficit q + ∑ a, q a * deficit (r a) := by
  unfold deficit
  rw [sum_prepend]
  simp only [split, Real.negMulLog_mul, sum_add_distrib, ← sum_mul, ← mul_sum, hr, one_mul,
    mul_sub, sum_sub_distrib, hq, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    Real.log_pow, Nat.cast_add, Nat.cast_one]
  ring

/-- Sample the coupled first letters, then sample the coupled tails using only
the original first letter. The uniform tail is fresh given both first letters. -/
private theorem join_step {p : (Fin (l+1) → A) → ℝ} {q : A → ℝ}
    {r : A → (Fin l → A) → ℝ} {J : A → A → ℝ}
    {K : A → (Fin l → A) → (Fin l → A) → ℝ}
    (hJ : Joint q (uniform A) J) (hK : ∀ a, Joint (r a) (uniform (Fin l → A)) (K a))
    (split : ∀ a x, p (prepend a x) = q a * r a x) :
    ∃ L, Joint p (uniform (Fin (l+1) → A)) L ∧
      ∀ a b x y, L (prepend a x) (prepend b y) = J a b * K a x y := by
  let L := fun x y : Fin (l+1) → A =>
    J (x 0) (y 0) * K (x 0) (Fin.tail x) (Fin.tail y)
  have step (a b : A) (x y : Fin l → A) :
      L (prepend a x) (prepend b y) = J a b * K a x y := by simp [L, prepend]
  refine ⟨L, ⟨fun x y => mul_nonneg (hJ.nonneg _ _) ((hK _).nonneg _ _), ?_, ?_⟩, step⟩
  · intro x
    obtain ⟨⟨a,u⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (l+1) => A)).surjective x
    change ∑ y, L (prepend a u) y = p (prepend a u)
    rw [sum_prepend]
    simp only [step, ← mul_sum, (hK a).left, ← sum_mul, hJ.left, split]
  · intro y
    obtain ⟨⟨b,v⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (l+1) => A)).surjective y
    change ∑ x, L x (prepend b v) = uniform _ (prepend b v)
    rw [sum_prepend]
    simp only [step, ← mul_sum, fun a => (hK a).right, ← sum_mul, hJ.right]
    simp only [uniform, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, pow_succ, Nat.cast_mul,
      mul_inv_rev]

theorem sequential_maximal [Nonempty A] (p : (Fin l → A) → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hp1 : ∑ x, p x = 1) : ∃ J, SequentialMaximal p J := by
  induction l with
  | zero =>
    refine ⟨fun x y => p x * uniform _ y,
      .nil ⟨fun x y => mul_nonneg (hp x) (uniform_pos y).le, ?_, ?_⟩⟩
    · intro x; rw [← mul_sum, uniform_sum, mul_one]
    · intro y; rw [← sum_mul, hp1, one_mul]
  | succ l ih =>
    obtain ⟨q, r, hq, hq1, hr, hr1, hs⟩ := split_mass p hp hp1
    obtain ⟨J, hJ, hc⟩ := maximal_coupling q (uniform A) hq (fun x => (uniform_pos x).le)
      hq1 (uniform_sum _)
    choose K hK using fun a => ih (r a) (hr a) (hr1 a)
    obtain ⟨L,hL,hfactor⟩ := join_step hJ (fun a => (hK a).joint) hs
    exact ⟨L,.cons hL hs hJ hc hK hfactor⟩

private theorem Joint.left_nonneg {p : A → ℝ} {q : B → ℝ} {J : A → B → ℝ}
    (h : Joint p q J) (a : A) : 0 ≤ p a := by
  rw [← h.left]
  exact sum_nonneg fun b _ => h.nonneg a b

private theorem Joint.left_sum [Nonempty B] {p : A → ℝ} {J : A → B → ℝ}
    (h : Joint p (uniform B) J) : ∑ a, p a = 1 := by
  simp only [← h.left]
  rw [sum_comm]
  simp only [h.right, uniform_sum]

/-- Charge each coordinate's squared mismatch probability to the entropy
chain rule before choosing which coordinates to inspect. -/
theorem SequentialMaximal.coordinate_pinsker [Nonempty A] {p : (Fin l → A) → ℝ}
    {L : (Fin l → A) → (Fin l → A) → ℝ} (h : SequentialMaximal p L) :
    2 * (∑ i, cost L (fun x y => err (x i) (y i)) ^ 2) ≤ deficit p := by
  induction h with
  | nil h =>
    simpa using deficit_nonneg _ h.left_nonneg h.left_sum
  | @cons m p L q r J K _ split head optimal tails factor ih =>
    have h0 : cost L (fun x y => err (x 0) (y 0)) = finiteTotalVariation q (uniform A) := by
      rw [cost_prepend factor]
      simpa only [prepend, Fin.cons_zero, fun a => (tails a).joint.cost_const] using optimal
    let t (i : Fin m) (a : A) := cost (K a) (fun x y => err (x i) (y i))
    have hi (i : Fin m) : cost L (fun x y => err (x i.succ) (y i.succ)) ^ 2 ≤
        ∑ a, q a * t i a ^ 2 := by
      rw [cost_prepend factor]
      simp only [prepend, Fin.cons_succ]
      rw [head.expect_left (t i)]
      simpa only [head.left_sum, one_mul] using sum_sq_le_sum_mul_sum_of_sq_le_mul univ
        (r := fun a => q a * t i a) (f := q) (g := fun a => q a * t i a ^ 2)
        (fun a _ => head.left_nonneg a) (fun a _ => mul_nonneg (head.left_nonneg a) (sq_nonneg _))
        (fun a _ => by ring_nf; exact le_rfl)
    rw [Fin.sum_univ_succ, h0, mul_add,
      deficit_chain head.left_sum (fun a => (tails a).joint.left_sum) split]
    refine add_le_add (pinsker_uniform q head.left_nonneg head.left_sum) ?_
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hi i) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [← mul_sum, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ih a) (head.left_nonneg a)

/-- One coupling controls every fixed subset, including the roots failing
the repaired action and their images under the tested words. -/
theorem SequentialMaximal.pinsker_on [Nonempty A] {p : (Fin l → A) → ℝ}
    {J : (Fin l → A) → (Fin l → A) → ℝ} (h : SequentialMaximal p J) (S : Finset (Fin l)) :
    2 * cost J (fun x y => ∑ i ∈ S, err (x i) (y i)) ^ 2 ≤ S.card * deficit p := by
  let t (i : Fin l) := cost J (fun x y => err (x i) (y i))
  have hc : cost J (fun x y => ∑ i ∈ S, err (x i) (y i)) = ∑ i ∈ S, t i := by
    simp only [t, cost, mul_sum]
    rw [sum_comm (s := S)]
    exact sum_congr rfl fun _ _ => sum_comm
  have cs : (∑ i ∈ S, t i) ^ 2 ≤ (S.card : ℝ) * ∑ i ∈ S, t i ^ 2 := by
    simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) t
  have hsub : ∑ i ∈ S, t i ^ 2 ≤ ∑ i, t i ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => sq_nonneg _
  rw [hc]
  refine (mul_le_mul_of_nonneg_left cs (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hsub (by norm_num)).trans h.coordinate_pinsker) (Nat.cast_nonneg _)

theorem sequential_maximal_pinsker [Nonempty A] (p : (Fin l → A) → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hp1 : ∑ x, p x = 1) :
    ∃ J, SequentialMaximal p J ∧ 2 * cost J dH ^ 2 ≤ l * deficit p := by
  obtain ⟨J,hJ⟩ := sequential_maximal p hp hp1
  exact ⟨J,hJ,by simpa only [card_univ, Fintype.card_fin] using! hJ.pinsker_on univ⟩

theorem sequential_pinsker [Nonempty A] (p : (Fin l → A) → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hp1 : ∑ x, p x = 1) :
    ∃ J, Joint p (uniform (Fin l → A)) J ∧ 2 * cost J dH ^ 2 ≤ l * deficit p := by
  obtain ⟨J,hJ,hc⟩ := sequential_maximal_pinsker p hp hp1
  exact ⟨J,hJ.joint,hc⟩

theorem SequentialMaximal.cost_on [Nonempty A] {p : (Fin l → A) → ℝ}
    {J : (Fin l → A) → (Fin l → A) → ℝ} (hJ : SequentialMaximal p J) {a : ℝ}
    (h : l * Real.logb 2 (Fintype.card A) - a ≤ entropy p) (S : Finset (Fin l)) :
    cost J (fun x y => ∑ i ∈ S, err (x i) (y i)) ≤
      Real.sqrt (S.card * a * (Real.log 2 / 2)) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdef : deficit p ≤ a * Real.log 2 := by
    rw [Real.logb, entropy, ← mul_div_assoc, div_sub' h2.ne',
      div_le_div_iff_of_pos_right h2] at h
    simp only [deficit, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
    linarith
  apply Real.le_sqrt_of_sq_le
  linarith only [hJ.pinsker_on S, mul_le_mul_of_nonneg_left hdef (Nat.cast_nonneg S.card)]

/-- Section 2 with the exact Pinsker factor for entropy measured in bits. -/
theorem sequential_maximal_coupling [Nonempty A] (p : (Fin l → A) → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) {a : ℝ}
    (h : l * Real.logb 2 (Fintype.card A) - a ≤ entropy p) :
    ∃ J, SequentialMaximal p J ∧ cost J dH ≤ Real.sqrt (l * a * (Real.log 2 / 2)) := by
  obtain ⟨J,hJ⟩ := sequential_maximal p hp hp1
  exact ⟨J,hJ,by simpa only [card_univ, Fintype.card_fin] using! hJ.cost_on h univ⟩

private theorem sqrt_pinsker_le (x : ℝ) :
    Real.sqrt (x * (Real.log 2 / 2)) ≤ Real.sqrt x := by
  rw [Real.sqrt_mul' _ (by positivity : 0 ≤ Real.log 2 / 2)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr
    (by linarith [Real.log_two_lt_d9]))

/-- The first marginal can have arbitrary dependence across coordinates. -/
theorem sequential_coupling [Nonempty A] (p : (Fin l → A) → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) {a : ℝ}
    (h : l * Real.logb 2 (Fintype.card A) - a ≤ entropy p) :
    ∃ J, Joint p (uniform (Fin l → A)) J ∧ cost J dH ≤ Real.sqrt (l * a) := by
  obtain ⟨J,hJ,hc⟩ := sequential_maximal_coupling p hp hp1 h
  exact ⟨J,hJ.joint,hc.trans (sqrt_pinsker_le _)⟩

/-- Reverse the coupling to a kernel from the fresh uniform word to the full
original sample. In particular a selector pair can be drawn without changing
its joint distribution or choosing a new kernel for each label vector. -/
theorem sequential_kernel [Nonempty A] {Ω : Type} [Fintype Ω]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (Z : Ω → Fin l → A) {a : ℝ}
    (h : l * Real.logb 2 (Fintype.card A) - a ≤ entropy (law p Z)) :
    ∃ K : (Fin l → A) → Ω → ℝ, (∀ v ω, 0 ≤ K v ω) ∧ (∀ v, ∑ ω, K v ω = 1) ∧
      (∀ ω, (𝔼 v, K v ω) = p ω) ∧
      (𝔼 v, ∑ ω, K v ω * dH (Z ω) v) ≤ Real.sqrt (l * a) := by
  obtain ⟨J,hJ,hcost⟩ := sequential_coupling (law p Z) (law_nonneg hp Z) (law_sum hp1 Z) h
  obtain ⟨L,hL,hlift⟩ := hJ.lift_left hp
  let K v ω := L ω v * (Fintype.card (Fin l → A) : ℝ)
  have hn : (Fintype.card (Fin l → A) : ℝ) ≠ 0 := by positivity
  refine ⟨K, fun v ω => mul_nonneg (hL.nonneg ω v) (Nat.cast_nonneg _), ?_, ?_, ?_⟩
  · intro v
    simp only [K, ← sum_mul, hL.right, uniform, inv_mul_cancel₀ hn]
  · intro ω
    rw [Fintype.expect_eq_sum_div_card]
    simp only [K, ← sum_mul, hL.left, mul_div_cancel_right₀ _ hn]
  · have he (v ω) : K v ω * dH (Z ω) v =
        L ω v * dH (Z ω) v * (Fintype.card (Fin l → A) : ℝ) := mul_right_comm _ _ _
    rw [← hlift dH] at hcost
    rw [Fintype.expect_eq_sum_div_card, sum_comm]
    simpa only [he, ← sum_mul, mul_div_cancel_right₀ _ hn, cost] using hcost

end Sequential

section Collisions

variable {l : ℕ}

def collision {X : Type} (P : Equiv.Perm (Fin l)) (z : Fin l → X) (i : Fin l) : ℝ :=
  if P i = i then 0 else if z (P i) = z i then 1 else 0

theorem collision_nonneg {X : Type} (P : Equiv.Perm (Fin l)) (z : Fin l → X) (i : Fin l) :
    0 ≤ collision P z i := by
  unfold collision
  split_ifs <;> norm_num

def movedCount {X : Type} (P : Equiv.Perm (Fin l)) (z : Fin l → X) : ℝ :=
  ∑ i, collision P z i

def movedCountOn {X : Type} (P : Equiv.Perm (Fin l)) (S : Finset (Fin l)) (z : Fin l → X) : ℝ :=
  ∑ i ∈ S, collision P z i

theorem movedCountOn_le_movedCount {X : Type} (P : Equiv.Perm (Fin l)) (S : Finset (Fin l))
    (z : Fin l → X) : movedCountOn P S z ≤ movedCount P z :=
  sum_le_sum_of_subset_of_nonneg (subset_univ S) fun i _ _ => collision_nonneg P z i

private theorem movedCountOn_le {X : Type} (P : Equiv.Perm (Fin l)) (S : Finset (Fin l))
    (x y : Fin l → X) :
    movedCountOn P S x ≤ movedCountOn P S y + (∑ i ∈ S, err (x i) (y i)) +
      ∑ i ∈ S.map P.toEmbedding, err (x i) (y i) := by
  have hc (i : Fin l) : collision P x i ≤ collision P y i + err (x i) (y i) +
      err (x (P i)) (y (P i)) := by
    have h1 : collision P x i ≤ 1 := by unfold collision; split_ifs <;> norm_num
    have h0 := collision_nonneg P y i
    by_cases hi : x i = y i
    · by_cases hj : x (P i) = y (P i)
      · simp [collision, err, hi, hj]
      · rw [show err (x (P i)) (y (P i)) = 1 from ite_eq_right hj]
        linarith [err_nonneg (x i) (y i)]
    · rw [show err (x i) (y i) = 1 from ite_eq_right hi]
      linarith [err_nonneg (x (P i)) (y (P i))]
  simpa only [movedCountOn, sum_add_distrib, sum_map, Equiv.toEmbedding_apply] using
    sum_le_sum (s := S) fun i _ => hc i

theorem movedCount_le {X : Type} (P : Equiv.Perm (Fin l)) (x y : Fin l → X) :
    movedCount P x ≤ movedCount P y + 2 * dH x y := by
  have h := movedCountOn_le P univ x y
  simp only [movedCountOn, sum_map, Equiv.toEmbedding_apply] at h
  rw [Equiv.sum_comp P (fun i => err (x i) (y i))] at h
  simpa only [movedCount, dH, two_mul, add_assoc] using h

theorem uniform_pair [Nonempty A] {i j : Fin l} (h : j ≠ i) :
    ∑ z : Fin l → A, uniform _ z * (if z j = z i then 1 else 0) =
      (Fintype.card A : ℝ)⁻¹ := by
  let e := Equiv.piSplitAt i (fun _ => A)
  let Rest := {k : Fin l // k ≠ i} → A
  have count : (∑ z : Fin l → A, if z j = z i then (1 : ℝ) else 0) = Fintype.card Rest := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
    simp [e, Equiv.piSplitAt_symm_apply, h, Rest]
  have card : Fintype.card (Fin l → A) = Fintype.card A * Fintype.card Rest :=
    (Fintype.card_congr e).trans (Fintype.card_prod _ _)
  have hr : (Fintype.card Rest : ℝ) ≠ 0 := by unfold Rest; positivity
  unfold uniform
  rw [← mul_sum, count, card, Nat.cast_mul, mul_inv, mul_assoc, inv_mul_cancel₀ hr, mul_one]

theorem uniform_movedCount_on [Nonempty A] (P : Equiv.Perm (Fin l)) (S : Finset (Fin l)) :
    ∑ z : Fin l → A, uniform _ z * movedCountOn P S z ≤ S.card * (Fintype.card A : ℝ)⁻¹ := by
  simp only [movedCountOn, mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _i ∈ S, (Fintype.card A : ℝ)⁻¹ := by
      refine sum_le_sum fun i _ => ?_
      by_cases h : P i = i
      · simp [collision, h]
      · simp only [collision, h, ite_false]
        exact (uniform_pair h).le
    _ = _ := by simp

theorem uniform_movedCount [Nonempty A] (P : Equiv.Perm (Fin l)) :
    ∑ z : Fin l → A, uniform _ z * movedCount P z ≤ l * (Fintype.card A : ℝ)⁻¹ := by
  simpa only [movedCount, movedCountOn, card_univ, Fintype.card_fin] using
    uniform_movedCount_on (A := A) P univ

/-- Only changed letters in `S` or its permutation image can create a collision
at a root in `S`. Both costs use the same sequential coupling. -/
theorem expected_movedCount_on [Nonempty A] (P : Equiv.Perm (Fin l)) (S : Finset (Fin l))
    (p : (Fin l → A) → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) {a : ℝ}
    (h : l * Real.logb 2 (Fintype.card A) - a ≤ entropy p) :
    ∑ x, p x * movedCountOn P S x ≤
      S.card * (Fintype.card A : ℝ)⁻¹ + 2 * Real.sqrt (S.card * a) := by
  obtain ⟨J,hJ⟩ := sequential_maximal p hp hp1
  let d (U : Finset (Fin l)) (x y : Fin l → A) := ∑ i ∈ U, err (x i) (y i)
  have hc (U : Finset (Fin l)) : cost J (d U) ≤ Real.sqrt (U.card * a) :=
    (hJ.cost_on h U).trans (sqrt_pinsker_le _)
  have him := hc (S.map P.toEmbedding)
  rw [card_map] at him
  calc
    _ = cost J (fun x _ => movedCountOn P S x) := (hJ.joint.expect_left _).symm
    _ ≤ cost J (fun x y => movedCountOn P S y + d S x y + d (S.map P.toEmbedding) x y) :=
      sum_le_sum fun x _ => sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (movedCountOn_le P S x y) (hJ.joint.nonneg x y)
    _ = cost J (fun _ y => movedCountOn P S y) + cost J (d S) + cost J (d (S.map P.toEmbedding)) :=
      by simp only [cost, mul_add, sum_add_distrib]
    _ ≤ _ := by
      rw [hJ.joint.expect_right, two_mul, ← add_assoc]
      exact add_le_add (add_le_add (uniform_movedCount_on P S) (hc S)) him

/-- In particular, `P` cannot inspect the observed word. -/
theorem expected_movedCount [Nonempty A] (P : Equiv.Perm (Fin l))
    (p : (Fin l → A) → ℝ) (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) {ε : ℝ}
    (h : l * Real.logb 2 (Fintype.card A) - l * ε ≤ entropy p) :
    ∑ x, p x * movedCount P x ≤ l * ((Fintype.card A : ℝ)⁻¹ + 2 * Real.sqrt ε) := by
  have hs : Real.sqrt ((l : ℝ) * (l * ε)) = l * Real.sqrt ε := by
    rw [← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  rw [mul_add, mul_left_comm (l : ℝ) 2]
  simpa only [movedCount, movedCountOn, card_univ, Fintype.card_fin, hs] using
    expected_movedCount_on P univ p hp hp1 h

end Collisions

#print axioms Joint.tv_le_cost
#print axioms maximal_coupling
#print axioms pinsker_uniform
#print axioms SequentialMaximal.joint
#print axioms SequentialMaximal.conditional_letters

/-- info: 'IC.Registry.SequentialMaximal.fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SequentialMaximal.fresh

#print axioms sequential_maximal
#print axioms SequentialMaximal.coordinate_pinsker
#print axioms SequentialMaximal.pinsker_on
#print axioms SequentialMaximal.cost_on
#print axioms sequential_maximal_pinsker
#print axioms sequential_pinsker
#print axioms sequential_maximal_coupling

/-- info: 'IC.Registry.sequential_coupling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sequential_coupling

#print axioms Joint.lift_left
#print axioms sequential_kernel
#print axioms expected_movedCount_on
#print axioms expected_movedCount

end IC.Registry
