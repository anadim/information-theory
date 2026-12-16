module

public import IC.Defs
public import IC.FourColor
public import IC.Registry
public import K2.ZPCtoFA
public import IC.Channel
public import IC.MainTheorem
public import Relay.BudgetAndCoupling
public import Relay.ClockAndReplication

/-!
# Pure one-sided deterministic interference

The first receiver sees only the positive tables. The second transmitter
chooses the challenge, registry, two selector lists and a payload. In
particular, neither a negative selector nor a mode gate reaches receiver 1.
The two capacities below use `ICCode` with independent messages and separate
decoders, not a single-letter description.
-/

@[expose] public section

open IC Finset Relay.Budget
open SubgroupTestValue (SubgroupTestData FiniteAction)
open IC.Registry (Port Challenge labels label)
open scoped Classical BigOperators
noncomputable section
set_option synthInstance.maxSize 4096

namespace ExtraChannels

def PureZIC (W : DetIC2) : Prop :=
  ∀ x y y', W.f1 x y = W.f1 x y'

/-- Up to relabelling, input 1 is `(X,D)` and output 1 is exactly `X`.
Inside a single `X` fiber, a change of `D` is invisible at receiver 2
for one input of sender 2 and visible for another. -/
structure ProjectedZIC (W : DetIC2) : Prop where
  projection : ∃ e : Fin W.a1 ≃ Fin W.b1 × Fin W.b1, ∀ x y, W.f1 x y = (e x).1
  collision : ∃ x x' y y', (∀ j, W.f1 x j = W.f1 x' j) ∧
    W.f2 x y = W.f2 x' y ∧ W.f2 x y' ≠ W.f2 x' y'

namespace ProjectedZIC

variable {W : DetIC2}

theorem pure (h : ProjectedZIC W) : PureZIC W := by
  obtain ⟨_, he⟩ := h.projection
  exact fun x y y' => (he x y).trans (he x y').symm

/-- The full rational table still has a point mass at the visible coordinate,
independently of the second transmitter. -/
theorem first_marginal (h : ProjectedZIC W) :
    ∃ e : Fin W.a1 ≃ Fin W.b1 × Fin W.b1, ∀ (x : Fin W.a1) (y : Fin W.a2) (u : Fin W.b1),
      (∑ v : Fin W.b2, probVal (W.toRatDMIC2.trans x y u v)) = if u = (e x).1 then 1 else 0 := by
  obtain ⟨e, he⟩ := h.projection
  refine ⟨e, fun x y u => ?_⟩
  simp only [DetIC2.toRatDMIC2, he x y, apply_ite probVal, probVal_one, probVal_zero]
  by_cases hu : u = (e x).1 <;> simp [hu]

theorem not_injective (h : ProjectedZIC W) : ¬ HasInjectiveInterference2 W := by
  obtain ⟨x, x', y, y', _, he, hn⟩ := h.collision
  exact fun hi => hn ((hasInjectiveInterference2_iff W).mp hi x x' y y' he)

theorem not_elGamalCosta (h : ProjectedZIC W) : ¬ IsElGamalCostaInjective W :=
  fun hi => h.not_injective hi.2

/-- Regroup the visible and hidden coordinates separately. Constant words
lift the collision; one actual coordinate witnesses the separation. -/
theorem group (h : ProjectedZIC W) {t : ℕ} (ht : 0 < t) : ProjectedZIC (W.group t) := by
  obtain ⟨e, he⟩ := h.projection
  obtain ⟨x, x', y, y', hx, hy, hn⟩ := h.collision
  let split := (groupA1Equiv W t).trans (Equiv.piCongrRight fun _ => e)
  let collect := Equiv.arrowProdEquivProdArrow (Fin t) (fun _ => Fin W.b1) (fun _ => Fin W.b1)
  let pack := (groupB1Equiv W t).symm
  let a (i : Fin W.a1) := (groupA1Equiv W t).symm fun _ => i
  let b (j : Fin W.a2) := (groupA2Equiv W t).symm fun _ => j
  refine ⟨⟨(split.trans collect).trans (pack.prodCongr pack), ?_⟩,
    a x, a x', b y, b y', ?_, ?_, ?_⟩
  · intro i j
    apply (groupB1Equiv W t).eq_symm_apply.mpr
    funext k
    exact (groupB1Equiv_f1 W t i j k).trans (he _ _)
  · intro j
    apply (groupB1Equiv W t).injective
    funext k
    simp only [groupB1Equiv_f1, a, Equiv.apply_symm_apply, hx]
  · apply (groupB2Equiv W t).injective
    funext k
    simp only [groupB2Equiv_f2, a, b, Equiv.apply_symm_apply, hy]
  · intro hf
    apply hn
    simpa only [groupB2Equiv_f2, a, b, Equiv.apply_symm_apply] using
      congrFun (congrArg (groupB2Equiv W t) hf) ⟨0, ht⟩

end ProjectedZIC

namespace ZIC

theorem pure_group {W : DetIC2} (h : PureZIC W) (t : ℕ) : PureZIC (W.group t) := by
  induction t with
  | zero => exact fun _ _ _ => rfl
  | succ t ih =>
    intro x y y'
    simp only [DetIC2.group, DetIC2.tensor]
    rw [ih _ _ (finProdFinEquiv.symm y').1, h _ _ (finProdFinEquiv.symm y').2]

/-- The hidden bit can be inspected by user 2 for just one of its inputs. -/
def toy : DetIC2 where
  a1 := 4
  a2 := 2
  b1 := 2
  b2 := 3
  a1_pos := by decide
  a2_pos := by decide
  b1_pos := by decide
  b2_pos := by decide
  f1 x _ := (finProdFinEquiv (m := 2) (n := 2)).symm x |>.1
  f2 x y := if y = 0 then 0 else if x = 0 then 1 else 2

theorem toy_projected : ProjectedZIC toy :=
  ⟨⟨(finProdFinEquiv (m := 2) (n := 2)).symm, fun _ _ => rfl⟩,
    ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩,
    by decide, by decide, by decide⟩

theorem toy_sanity : PureZIC toy ∧ ¬ IsElGamalCostaInjective toy ∧
    2 ≤ ICZeroErrorSumCapacity toy ∧ 2 ≤ ICSumCapacity toy := by
  let C : ICCode toy 1 2 2 := {
    enc1 := fun i _ => finProdFinEquiv (i, (0 : Fin 2))
    enc2 := fun j _ => j
    dec1 := fun y => y 0
    dec2 := fun y => if (y 0).val = 0 then 0 else 1 }
  have hc : C.ZeroError := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  have hlo : 2 ≤ ICZeroErrorSumCapacity toy := by
    have h := le_icZeroErrorSumCapacity Nat.one_pos hc
    norm_num [Real.logb_self_eq_one] at h
    exact h
  exact ⟨toy_projected.pure, toy_projected.not_elGamalCosta, hlo,
    hlo.trans (icZeroErrorSumCapacity_le_icSumCapacity _)⟩

section Transport

variable {M L : Type} [Fintype M] [Nonempty M] {N : ℕ}
  {Λ : M → L} {K : M → Word N → ℝ}

def avg (K : M → Word N → ℝ) (f : M → Word N → ℝ) : ℝ :=
  𝔼 u, ∑ v, K u v * f u v

omit [Nonempty M] in
lemma avg_add (K : M → Word N → ℝ) (f g : M → Word N → ℝ) :
    avg K (fun u v => f u v + g u v) = avg K f + avg K g := by
  simp only [avg, mul_add, sum_add_distrib, expect_add_distrib]

omit [Nonempty M] in
lemma avg_mul (K : M → Word N → ℝ) (a : ℝ) (f : M → Word N → ℝ) :
    avg K (fun u v => a * f u v) = a * avg K f := by
  simp only [avg, mul_left_comm _ a, ← mul_sum, ← mul_expect]

omit [Nonempty M] in
lemma avg_mono (hk : ProductKernel Λ K) {f g : M → Word N → ℝ} (h : ∀ u v, f u v ≤ g u v) :
    avg K f ≤ avg K g :=
  expect_le_expect fun u _ => sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
    (h u v) (hk.nonneg u v)

omit [Nonempty M] in
lemma avg_first (hK : ProductKernel Λ K) (f : M → ℝ) :
    avg K (fun u _ => f u) = 𝔼 u, f u := by
  simp only [avg, ← sum_mul, hK.row, one_mul]

omit [Nonempty M] in
lemma avg_labels (hK : ProductKernel Λ K) (f : L → Word N → ℝ) :
    avg K (fun u v => f (Λ u) v) = 𝔼 u, 𝔼 v, f (Λ u) v := by
  unfold avg
  rw [expect_sum_comm, expect_comm]
  have he (v : Word N) : (𝔼 u, K u v * f (Λ u) v) =
      (𝔼 u, f (Λ u) v) / (Fintype.card (Word N) : ℝ) := by
    simpa only [mul_comm, Word, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      using hK.indep (fun l => f l v) v
  simp only [he, ← sum_div, Fintype.expect_eq_sum_div_card]

/-- Pair equal-label messages over an arbitrary label-dependent permutation
of the ideal word. Minimize on each nonempty fiber before averaging; this
avoids any assumption that the actual selectors are independent of labels. -/
lemma pair_cost (hK : ProductKernel Λ K) (φ : L → Equiv.Perm (Word N))
    (g : L → ℝ) (c : M → Word N → ℝ)
    (h : ∀ u u', Λ u = Λ u' → ∀ v, g (Λ u) ≤ c u v + c u' (φ (Λ u) v)) :
    (𝔼 u, g (Λ u)) ≤ 2 * avg K c := by
  have hex (l : L) (v : Word N) :
      ∃ i, (∀ u, Λ u = l → c i v ≤ c u v) ∧ (∀ u, Λ u = l → Λ i = l) := by
    by_cases hl : (fiber Λ l).Nonempty
    · obtain ⟨i, hi, hm⟩ := exists_min_image _ (fun u => c u v) hl
      exact ⟨i, fun u hu => hm u (mem_fiber.mpr hu), fun _ _ => mem_fiber.mp hi⟩
    · exact ⟨Classical.arbitrary M, fun u hu => (hl ⟨u, mem_fiber.mpr hu⟩).elim,
        fun u hu => (hl ⟨u, mem_fiber.mpr hu⟩).elim⟩
  choose pick hmin hpick using hex
  let f (l : L) (v : Word N) := c (pick l v) v
  have lower (u : M) : g (Λ u) ≤ 2 * 𝔼 v, f (Λ u) v := by
    have hb (v : Word N) : g (Λ u) ≤ f (Λ u) v + f (Λ u) (φ (Λ u) v) := by
      have hi := hpick (Λ u) v u rfl
      have hj := hpick (Λ u) (φ (Λ u) v) u rfl
      simpa only [hi] using h _ _ (hi.trans hj.symm) v
    have he := expect_le_expect (s := univ) fun v _ => hb v
    have hi : (𝔼 v, f (Λ u) (φ (Λ u) v)) = 𝔼 v, f (Λ u) v :=
      Fintype.expect_equiv (φ (Λ u)) _ _ fun _ => rfl
    rwa [Fintype.expect_const, expect_add_distrib, hi, ← two_mul] at he
  refine (expect_le_expect (s := univ) fun u _ => lower u).trans ?_
  rw [← mul_expect, ← avg_labels hK f]
  exact mul_le_mul_of_nonneg_left (expect_le_expect fun u _ =>
    sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hmin _ _ u rfl) (hK.nonneg u v))
    (by norm_num)

end Transport

section Reads

variable {M Ω L : Type} [Fintype Ω] [Nonempty Ω] [Fintype M] [Nonempty M]
  {N m w J : ℕ}

def deficit (X : Ω → Tape N m w J) :=
  ((N * (J * (4*m + 2*w)) : ℕ) : ℝ) - H X

lemma deficit_nonneg (X : Ω → Tape N m w J) : 0 ≤ deficit X := by
  apply sub_nonneg.mpr
  apply H_le_bits
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_prod,
    Fintype.card_fin, card_pos_type]

/-- All bits outside the union, together with the two reads, recover `X`. -/
lemma pair_read_lower (X : Ω → Tape N m w J) (p q : Fin N → ℕ) (s r : Word N) :
    (unionSize m w J p q s r : ℝ) - deficit X ≤
      H (fun x => (read p s (X x), read q r (X x))) := by
  let U := positions m w J p s ∪ positions m w J q r
  let Y (x : Ω) := (read p s (X x), read q r (X x))
  let D (x : Ω) (i : {i // i ∉ U}) := X x i
  have hxy : H X ≤ H Y + H D := by
    refine (H_le_of_factors X (fun x => (Y x, D x)) ?_).trans (H_pair_le Y D)
    intro x y he
    simp only [Y, Prod.mk.injEq, read_eq_iff] at he
    funext i
    by_cases hi : i ∈ U
    · exact (forall_mem_union.mpr he.1) i hi
    · exact congrFun he.2 ⟨i, hi⟩
  have hd := H_le_bits D (n := Fintype.card {i // i ∉ U}) (by simp)
  rw [Fintype.card_subtype_compl, Fintype.card_coe, Nat.cast_sub (card_le_univ U),
    Fintype.card_prod, Fintype.card_fin, card_pos_type] at hd
  change (U.card : ℝ) - deficit X ≤ H Y
  unfold deficit
  linarith only [hxy, hd]

/-- Stage one: no read loses more than the entire table deficit. -/
theorem read_deficit (X : Ω → Tape N m w J) (p : Fin N → ℕ) (s : Word N) :
    ((N * (J * (m+w)) : ℕ) : ℝ) - deficit X ≤ H (fun x => read p s (X x)) := by
  have h := pair_read_lower X p p s s
  rw [unionSize, union_idempotent, card_positions] at h
  exact h.trans (H_le_of_factors _ _ fun _ _ e => Prod.ext e e)

lemma distance_shift (m : ℕ) (p : Fin N → ℕ) (hp : ∀ i, p i ≤ w)
    (v v' s s' : Word N) :
    ∑ i, (d m w (p i) (v i) (v' i) : ℝ) ≤
      (∑ i, (d m w (p i) (s i) (s' i) : ℝ)) +
        (m + (w : ℝ)) * (hammingDist s v + (hammingDist s' v' : ℝ)) :=
  d_sum_change_le m p hp s s' v v'

def sharedBits (X : Ω → Tape N m w J) (x : Ω) (k : Fin N × Fin (J*w) × Bool) :=
  X x (k.1, .inr k.2)

omit [Nonempty Ω] in
private lemma common_entropy {A B C D : Type} [Fintype A]
    (X : Ω → D) (T : Ω → C) (U : Ω → A) (V : Ω → B)
    (hu : ∀ x y, U x = U y → T x = T y) (hv : ∀ x y, V x = V y → T x = T y)
    (hx : ∀ x y, U x = U y → V x = V y → X x = X y) :
    H X + H T ≤ H U + H V := by
  have h := condH_comp_le U (fun x => (V x, T x)) Prod.snd
  have hi := H_le_of_factors X (fun x => (U x, V x, T x)) fun x y e =>
    hx x y (congrArg Prod.fst e) (congrArg Prod.fst (congrArg Prod.snd e))
  have hU := H_le_of_factors (fun x => (U x, T x)) U fun x y e => Prod.ext e (hu x y e)
  have hV := H_le_of_factors (fun x => (V x, T x)) V fun x y e => Prod.ext e (hv x y e)
  dsimp only [condH] at h
  linarith only [h, hi, hU, hV]

omit [Nonempty Ω] in
/-- At a fixed label, each complementary pair recovers the shared bits
and the two pairs together recover the tape. Thus shared entropy has
weight 1/2 and the remaining private entropy has weight 1/4. -/
theorem weighted_shearer (X : Ω → Tape N m w J) (p : Fin N → ℕ) :
    H (sharedBits X) / 2 + (H X - H (sharedBits X)) / 4 ≤
      𝔼 v : Word N, H (fun x => read p v (X x)) := by
  let φ : Equiv.Perm (Word N) := Equiv.piCongrRight fun _ => matching 0
  let ψ : Equiv.Perm (Word N) := Equiv.piCongrRight fun _ => matching 1
  let A (v : Word N) (x : Ω) := read p v (X x)
  let B (v : Word N) (x : Ω) := (A v x, A (φ v) x)
  have hs (v : Word N) (x y : Ω) (e : B v x = B v y) : sharedBits X x = sharedBits X y := by
    funext ⟨i,k,b⟩
    have he : b = shared J (p i) (v i) k ∨ b = shared J (p i) (φ v i) k := by
      unfold shared
      split
      · exact (show ∀ a : Fin 4, ∀ t : Bool, t = side02 a ∨ t = side02 (mate 0 a)
          from by decide) (v i) b
      · exact (show ∀ a : Fin 4, ∀ t : Bool, t = side03 a ∨ t = side03 (mate 0 a)
          from by decide) (v i) b
    rcases he with rfl | rfl
    · exact congrFun (congrFun (congrArg Prod.fst e) i) (.inr k)
    · exact congrFun (congrFun (congrArg Prod.snd e) i) (.inr k)
  have h (v : Word N) : H X + H (sharedBits X) ≤ H (B v) + H (B (ψ v)) := by
    refine common_entropy X _ _ _ (hs v) (hs (ψ v)) ?_
    intro x y e f
    funext ⟨i,k⟩
    cases k with
    | inr k => exact congrFun (hs v x y e) (i,k)
    | inl k =>
      obtain ⟨a,k⟩ := k
      have hc : ∀ c b : Fin 4, b = c ∨ b = mate 0 c ∨ b = mate 1 c ∨
          b = mate 0 (mate 1 c) := by decide
      rcases hc (v i) a with rfl | rfl | rfl | rfl
      · exact congrFun (congrFun (congrArg Prod.fst e) i) (.inl k)
      · exact congrFun (congrFun (congrArg Prod.snd e) i) (.inl k)
      · exact congrFun (congrFun (congrArg Prod.fst f) i) (.inl k)
      · exact congrFun (congrFun (congrArg Prod.snd f) i) (.inl k)
  have ha := expect_le_expect (s := univ) fun v _ => H_pair_le (A v) (A (φ v))
  have hb := expect_le_expect (s := univ) fun v _ => h v
  have hφ : (𝔼 v, H (A (φ v))) = 𝔼 v, H (A v) := Fintype.expect_equiv φ _ _ fun _ => rfl
  have hψ : (𝔼 v, H (B (ψ v))) = 𝔼 v, H (B v) := Fintype.expect_equiv ψ _ _ fun _ => rfl
  rw [expect_add_distrib, hφ] at ha
  rw [Fintype.expect_const, expect_add_distrib, hψ] at hb
  change (𝔼 v, H (B v)) ≤ _ at ha
  change _ ≤ 𝔼 v, H (A v)
  linarith only [ha, hb]

/-- Changing selectors requires only the new positions outside the old read. -/
lemma read_entropy_change (X : Ω → Tape N m w J) (p : Fin N → ℕ) (hp : ∀ i, p i ≤ w)
    (s v : Word N) :
    H (fun x => read p v (X x)) ≤ H (fun x => read p s (X x)) +
      ((J * (m+w) : ℕ) : ℝ) * hammingDist s v := by
  let I := positions m w J p v \ positions m w J p s
  let D (x : Ω) (i : I) := X x i
  have hcard : I.card = J * ∑ i, d m w (p i) (v i) (s i) := by
    have h := card_sdiff_add_card (positions m w J p v) (positions m w J p s)
    rw [card_positions] at h
    change I.card + _ = unionSize m w J p p v s at h
    rw [union_fine m J p hp, add_comm I.card] at h
    exact Nat.add_left_cancel h
  have hd := H_le_bits D (n := I.card) (by simp)
  rw [hcard] at hd
  have hs := d_sum_change_le m p hp s s v s
  simp only [d_self, Nat.cast_zero, sum_const_zero, hammingDist_self, add_zero, zero_add] at hs
  refine (H_le_of_factors _ (fun x => (read p s (X x), D x)) ?_).trans
    ((H_pair_le _ D).trans (add_le_add le_rfl (hd.trans ?_)))
  · intro x y e
    rw [read_eq_iff]
    intro i hi
    by_cases h : i ∈ positions m w J p s
    · exact (read_eq_iff p s _ _).mp (congrArg Prod.fst e) i h
    · exact congrFun (congrArg Prod.snd e) ⟨i, mem_sdiff.mpr ⟨hi, h⟩⟩
  · push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)

/-- Transport the ideal bound within each label fiber. No independence
between the actual selector and the labels is assumed. -/
theorem two_stage_shearer (X : Ω → Tape N m w J) (S : M → Word N)
    (Λ : M → L) (p : L → Fin N → ℕ) (hp : ∀ l i, p l i ≤ w)
    {K : M → Word N → ℝ} (hK : ProductKernel Λ K) :
    ((N * (J * (m+w)) : ℕ) : ℝ) - deficit X / 2 ≤
      (𝔼 u, H (fun x => read (p (Λ u)) (S u) (X x))) +
        ((J * (m+w) : ℕ) : ℝ) * avg K (fun u v => hammingDist (S u) v) := by
  let P (x : Ω) (k : Fin N × Fin 4 × Fin (J*m)) := X x (k.1, .inl k.2)
  have hP := H_le_bits P (n := N * (4 * (J*m))) (by simp)
  have hx : H X ≤ H (sharedBits X) + H P := by
    refine (H_le_of_factors X (fun x => (sharedBits X x, P x)) ?_).trans (H_pair_le _ _)
    intro x y e
    funext ⟨i,k⟩
    cases k with
    | inl k => exact congrFun (congrArg Prod.snd e) (i,k)
    | inr k => exact congrFun (congrArg Prod.fst e) (i,k)
  let f (l : L) (v : Word N) := H (fun x => read (p l) v (X x))
  have hs := expect_le_expect (s := univ) fun u _ => weighted_shearer X (p (Λ u))
  rw [Fintype.expect_const, ← avg_labels hK f] at hs
  have ht := hs.trans (avg_mono hK fun u v => read_entropy_change X _ (hp (Λ u)) (S u) v)
  rw [avg_add, avg_first hK, avg_mul] at ht
  unfold deficit
  push_cast at hP ht ⊢
  linarith only [hx, hP, ht]

theorem shearer_deficit (X : Ω → Tape N m w J) (S : M → Word N)
    (Λ : M → L) (p : L → Fin N → ℕ) (hp : ∀ l i, p l i ≤ w)
    {K : M → Word N → ℝ} (hK : ProductKernel Λ K) {δ ζ : ℝ}
    (hc : avg K (fun u v => hammingDist (S u) v) ≤ ζ * N)
    (ha : (𝔼 u, H (fun x => read (p (Λ u)) (S u) (X x))) + deficit X ≤
      ↑(N * (J * (m+w))) + δ) :
    deficit X ≤ 2 * δ + 2 * ((J * (m+w) : ℕ) : ℝ) * ζ * N := by
  have ht := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) (J * (m+w)))
  linarith only [two_stage_shearer X S Λ p hp hK, ht, ha]

end Reads

section Budget

variable {M Ω L Zt : Type} [Fintype Ω] [Nonempty Ω] [Fintype M] [Nonempty M]
  [Fintype L] [Fintype Zt] {N m w J z G P l : ℕ}

def readings (X : Ω → Tape N m w J) (p : M → Fin N → ℕ) (S : M → Word N)
    (u : M) (x : Ω) := read (p u) (S u) (X x)

def output (X D : Ω → Tape N m w J) (Z : M → Zt) (S R : M → Word N)
    (U : M → Readout N m w J) (p q : M → Fin N → ℕ) :=
  destination Z S (readings X p S) (readings D q R) (fun u => xorPad (U u))

def cost (X D : Ω → Tape N m w J) (S R : M → Word N) (p q : M → Fin N → ℕ)
    (u : M) : ℝ :=
  condH (readings X p S u) (readings D q R u) + deficit X / 2

omit [Fintype M] [Nonempty M] in
/-- The hidden table `D` may be arbitrarily correlated with `X`. No
freshness, uniformity, or functional dependence of either table is required. -/
theorem comparisons (hJ : 0 < J) (X D : Ω → Tape N m w J) (S R : M → Word N)
    (p q : M → Fin N → ℕ) (hp : ∀ u i, p u i ≤ w) (hq : ∀ u i, q u i ≤ w) :
    let c := cost X D S R p q
    (∀ u v, (m : ℝ) * hammingDist (S u) (S v) ≤
      (m : ℝ) * hammingDist (R u) (R v) + (w : ℝ) * N + (c u + c v) / J) ∧
    (∀ u v, p u = p v → q u = q v →
      (∑ i, (d m w (p u i) (S u i) (S v i) : ℝ)) ≤
        (∑ i, (d m w (q u i) (R u i) (R v i) : ℝ)) + (c u + c v) / J) := by
  intro c
  have hb (u v : M) :
      (unionSize m w J (p u) (p v) (S u) (S v) : ℝ) ≤
        unionSize m w J (q u) (q v) (R u) (R v) + c u + c v := by
    have hl := (pair_read_lower X (p u) (p v) (S u) (S v)).trans
      (pair_comparison (readings X p S u) (readings X p S v)
        (readings D q R u) (readings D q R v))
    have hr : H (fun x => (readings D q R u x, readings D q R v x)) ≤
        unionSize m w J (q u) (q v) (R u) (R v) := H_relay_pair_le D _ _ _ _
    dsimp only [c, cost]
    linarith only [hl, hr]
  constructor
  · intro u v
    have hl : ((N * (J * (m+w)) + J * m * hammingDist (S u) (S v) : ℕ) : ℝ) ≤
        unionSize m w J (p u) (p v) (S u) (S v) := by
      exact_mod_cast (union_coarse m w J (p u) (p v) (S u) (S v)).1
    have hr : (unionSize m w J (q u) (q v) (R u) (R v) : ℝ) ≤
        ((N * (J * (m+w)) + J * m * hammingDist (R u) (R v) + N * (J*w) : ℕ) : ℝ) := by
      exact_mod_cast (union_coarse m w J (q u) (q v) (R u) (R v)).2
    push_cast at hl hr
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : (0 : ℝ) < J)]
    linarith only [hl, hr, hb u v]
  · intro u v he hf
    have h := hb u v
    rw [← he, ← hf, union_fine m J _ (hp u), union_fine m J _ (hq u)] at h
    push_cast at h
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity : (0 : ℝ) < J)]
    linarith only [h]

omit [Nonempty M] [Fintype Zt] in
lemma masked_entropy {A : Type} (Z : M → Zt) (S : M → Word N) (B D : M → Ω → A)
    (pad : M → Equiv.Perm A) :
    condH (destination Z S B D pad) Prod.fst = (𝔼 u, H (B u)) + extra B D := by
  change condH (fun p : M × Ω => (Z p.1, S p.1, D p.1 p.2, pad p.1 (B p.1 p.2))) _ = _
  rw [condH_message (fun u x => (Z u, S u, D u x, pad u (B u x))), extra, ← expect_add_distrib]
  refine expect_congr rfl fun u _ => ?_
  rw [H_congr _ (fun x => (D u x, B u x)) (by intro x y; simp), condH]
  ring

/-- The receiver-1 shortfall cancels exactly once. Keeping the last
inequality separate permits the sharper second-stage estimate. -/
theorem cancellation (X D : Ω → Tape N m w J) (Z : M → Zt) (S R : M → Word N)
    (U : M → Readout N m w J) (p q : M → Fin N → ℕ) (hz : Fintype.card Zt ≤ 2 ^ z)
    {δ : ℝ} (hi : (z : ℝ) + 2 * N + ↑(N * (J * (m+w))) - δ ≤
      info Prod.fst (output X D Z S R U p q) - deficit X) :
    let A := readings X p S
    let B := readings D q R
    (z : ℝ) - δ ≤ H Z ∧ 2 * (N : ℝ) - δ ≤ H S ∧
      extra A B ≤ δ ∧ ↑(N * (J * (m+w))) - δ ≤ relayEntropy Z S B ∧
      (𝔼 u, H (A u)) + deficit X ≤ ↑(N * (J * (m+w))) + δ := by
  intro A B
  let h := N * (J * (m+w))
  have hr := (card_readout N m w J).le
  have blo : (h : ℝ) - deficit X ≤ 𝔼 u, H (A u) := by
    have hle := expect_le_expect (s := univ) (fun u _ => read_deficit X (p u) (S u))
    rw [Fintype.expect_const] at hle
    exact hle
  have bh := (H_pair_le Z S).trans (add_le_add (H_le_bits Z hz) (word_entropy_le S))
  have hd : relayEntropy Z S B ≤ (h : ℝ) := (condH_le_H _ _).trans (H_le_bits _ hr)
  have he : 0 ≤ extra A B := expect_nonneg fun _ _ => condH_nonneg _ _
  have hu := destination_entropy_le Z S A B (fun u => xorPad (U u)) hr
  change _ ≤ H (destination Z S A B (fun u => xorPad (U u))) -
    condH (destination Z S A B (fun u => xorPad (U u))) Prod.fst - deficit X at hi
  rw [masked_entropy] at hi
  have pub : (z : ℝ) + 2 * N - δ ≤ H (fun u => (Z u, S u)) := by
    linarith only [hi, hu, blo, hd, he]
  exact ⟨by linarith only [pub.trans (H_pair_le Z S), word_entropy_le S],
    by linarith only [pub.trans (H_pair_le Z S), H_le_bits Z hz],
    by linarith only [hi, hu, blo, bh, hd],
    by linarith only [hi, hu, blo, bh, he],
    by linarith only [hi, hu, bh, hd, he]⟩

omit [Fintype Zt] in
lemma charge_bound (Z : M → Zt) (S R : M → Word N) (neg : M → L)
    (A B : M → Ω → Readout N m w J)
    (hB : ∀ u v, neg u = neg v → R u = R v → B u = B v)
    (hL : Fintype.card L ≤ 2 ^ (G * l)) (hG : G ≤ N) {δ : ℝ} (hδ : δ ≤ N)
    (he : extra A B ≤ δ) (hd : ↑(N * (J * (m+w))) - δ ≤ relayEntropy Z S B) :
    beta A B ≤ (4 + (l : ℝ)) * N := by
  have hb : beta A B = (𝔼 u, H (A u)) + extra A B - 𝔼 u, H (B u) := by
    rw [beta, extra, ← expect_add_distrib, ← expect_sub_distrib]
    refine expect_congr rfl fun u _ => ?_
    rw [condH, condH, H_comm]
    ring
  have ha : (𝔼 u, H (A u)) ≤ ↑(N * (J * (m+w))) := by
    simpa only [Fintype.expect_const] using expect_le_expect (s := univ)
      (fun u _ => H_le_bits (A u) (card_readout N m w J).le)
  have hl : ((G * l : ℕ) : ℝ) ≤ (N : ℝ) * l := by exact_mod_cast Nat.mul_le_mul_right l hG
  linarith only [hb, ha, he, hd, hδ, hl, hidden_charge Z S R neg B hL hB]

/-- Near optimality forces a single product coupling for both comparisons.
Replication pays for the unreplicated labels. The `J` in the Shearer
transport penalty cancels the `J` in each pair comparison. -/
theorem near_capacity (X D : Ω → Tape N m w J) (Z : M → Zt) (S R : M → Word N)
    (U : M → Readout N m w J) (Λ : M → L × L) (expand : L → Fin N → ℕ)
    (hp : ∀ l i, expand l i ≤ w) (hz : Fintype.card Zt ≤ 2 ^ z)
    (hL : Fintype.card L ≤ 2 ^ (G * l)) (hN : N = G * P) (hP : 0 < P)
    {δ α ζ : ℝ} (hδ : δ ≤ G) (hζ : 0 ≤ ζ) (hrep : 1 + 2 * (l : ℝ) ≤ ζ ^ 2 * P)
    (hzeta : 8 * ((m : ℝ) + w) * ζ ≤ α) (hJ : 0 < J)
    (hj : 8 * (4 + (l : ℝ)) ≤ (J : ℝ) * α)
    (hi : (z : ℝ) + 2 * N + ↑(N * (J * (m+w))) - δ ≤
      info Prod.fst (output X D Z S R U (fun u => expand (Λ u).1)
        (fun u => expand (Λ u).2)) - deficit X) :
    let c := cost X D S R (fun u => expand (Λ u).1) (fun u => expand (Λ u).2)
    (z : ℝ) - δ ≤ H Z ∧ ∃ K : M → Word N → ℝ, ProductKernel Λ K ∧
      avg K (fun u v => hammingDist (S u) v) ≤ ζ * N ∧
      2 * ((m : ℝ) + w) * ζ * N + 2 * (𝔼 u, c u) / J ≤ α * N := by
  intro c
  let p := fun u => expand (Λ u).1
  let q := fun u => expand (Λ u).2
  let A := readings X p S
  let B := readings D q R
  obtain ⟨hZ, hS, he, hd, hlast⟩ := cancellation X D Z S R U p q hz hi
  obtain ⟨K, hk, hc⟩ := relay_coupling S Λ hN hL hS hδ hζ hrep
  refine ⟨hZ, K, hk, hc, ?_⟩
  have hG : G ≤ N := hN ▸ Nat.le_mul_of_pos_right _ hP
  have hδ' := hδ.trans (Nat.cast_le.mpr hG)
  have hb := charge_bound Z S R (fun u => (Λ u).2) A B
    (fun u v hl hr => by funext x; simp only [B, readings, q, hl, hr]) hL hG hδ' he hd
  have hΔ := shearer_deficit X S Λ (fun l => expand l.1) (fun l => hp l.1) hk hc hlast
  have hc' : (𝔼 u, c u) = beta A B + deficit X / 2 := by
    simp only [c, cost, expect_add_distrib, Fintype.expect_const, beta, A, B, p, q]
  rw [hc', ← le_sub_iff_add_le', div_le_iff₀ (by positivity : (0 : ℝ) < J)]
  push_cast at hΔ
  have hscale := mul_le_mul_of_nonneg_right hzeta
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) J) (Nat.cast_nonneg (α := ℝ) N))
  linarith only [hscale, mul_le_mul_of_nonneg_right hj (Nat.cast_nonneg N), hb, hδ',
    hΔ, Nat.cast_nonneg (α := ℝ) N, mul_nonneg (Nat.cast_nonneg (α := ℝ) l)
      (Nat.cast_nonneg (α := ℝ) N)]

end Budget

section Alignment

open IC.FourColor (transition transition_nonneg transition_pos_iff transition_sum
  transition_col_sum four_color_ports)

variable {M L : Type} [Fintype M] [Nonempty M] {N m w J : ℕ}
  {Λ : M → L} {K : M → Word N → ℝ} {ρ τ α ζ : ℝ}

lemma reverse_kernel (hk : ProductKernel Λ K) :
    ∃ P : Word N → M → ℝ, (∀ v u, 0 ≤ P v u) ∧ (∀ v, ∑ u, P v u = 1) ∧
      ∀ f : M → Word N → ℝ, (𝔼 v, ∑ u, P v u * f u v) = avg K f := by
  let d : ℝ := Fintype.card (Word N)
  have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos
  have hM : 0 < (Fintype.card M : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨fun v u => d * K u v / Fintype.card M, fun v u => by
    exact div_nonneg (mul_nonneg hd.le (hk.nonneg u v)) hM.le, ?_, ?_⟩
  · intro v
    have he : (𝔼 u, K u v) = d⁻¹ := by
      rw [hk.uniform]
      simp only [d, Word, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    rw [← sum_div, ← mul_sum, mul_div_assoc, ← Fintype.expect_eq_sum_div_card, he,
      mul_inv_cancel₀ hd.ne']
  · intro f
    rw [Fintype.expect_eq_sum_div_card, avg, Fintype.expect_eq_sum_div_card, sum_comm]
    simp only [div_mul_eq_mul_div, mul_assoc, ← sum_div, ← mul_sum]
    change d * _ / _ / d = _
    field_simp

def predict (i : Fin N → Fin N) (σ : Fin N → Equiv.Perm (Fin 4)) (v : Word N) :
    Word N := fun j => σ j (v (i j))

omit [Nonempty M] in
lemma edge_charge (P : Word N → M → ℝ) (hP : ∀ v u, 0 ≤ P v u)
    (h1 : ∀ v, ∑ u, P v u = 1) (R : M → Word N) (e : M → Word N → ℝ)
    (hc : ∀ u u' v v', (hammingDist v v' : ℝ) ≤
      hammingDist (R u) (R u') + e u v + e u' v') :
    (∑ j, 𝔼 v, ∑ v', transition v v' *
      ∑ u, ∑ u', P v u * P v' u' * (if R u j = R u' j then 1 else 0)) ≤
      2 * 𝔼 v, ∑ u, P v u * e u v := by
  let g (v : Word N) := ∑ u, P v u * e u v
  have hedge (v v' : Word N) (h : 0 < transition v v') :
      (∑ j, ∑ u, ∑ u', P v u * P v' u' * (if R u j = R u' j then (1 : ℝ) else 0)) ≤
        g v + g v' := by
    have hd : hammingDist v v' = N := by simp [hammingDist, (transition_pos_iff v v').mp h]
    have he (u u' : M) :
        (∑ j, if R u j = R u' j then (1 : ℝ) else 0) ≤ e u v + e u' v' := by
      have heq : (∑ j, if R u j = R u' j then (1 : ℝ) else 0) +
          (hammingDist (R u) (R u') : ℝ) = N := by
        rw [hamming_sum, Nat.cast_sum, ← sum_add_distrib]
        exact (sum_congr rfl (g := fun _ => (1 : ℝ)) fun j _ => by split <;> simp).trans
          (by simp)
      have hu := hc u u' v v'
      rw [hd] at hu
      linarith only [hu, heq]
    rw [sum_comm]
    calc
      _ ≤ ∑ u, ∑ u', P v u * P v' u' * (e u v + e u' v') := by
        refine sum_le_sum fun u _ => ?_
        rw [sum_comm]
        refine sum_le_sum fun u' _ => ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (he u u') (mul_nonneg (hP v u) (hP v' u'))
      _ = g v + g v' := by
        simp only [mul_add, sum_add_distrib]
        congr 1
        · simp only [← sum_mul, ← mul_sum, h1, mul_one, g]
        · simp only [mul_assoc, ← mul_sum, ← sum_mul, h1, one_mul, g]
  have hav (v : Word N) :
      (∑ j, ∑ v', transition v v' *
        ∑ u, ∑ u', P v u * P v' u' * (if R u j = R u' j then 1 else 0)) ≤
      g v + ∑ v', transition v v' * g v' := by
    rw [sum_comm]
    calc
      _ ≤ ∑ v', transition v v' * (g v + g v') := by
        refine sum_le_sum fun v' _ => ?_
        rw [← mul_sum]
        rcases (transition_nonneg v v').eq_or_lt with h | h
        · simp only [← h, zero_mul, le_refl]
        · exact mul_le_mul_of_nonneg_left (hedge v v' h) h.le
      _ = _ := by simp only [mul_add, sum_add_distrib, ← sum_mul, transition_sum, one_mul]
  have he := expect_le_expect (s := univ) fun v _ => hav v
  have hstat : (𝔼 v, ∑ v', transition v v' * g v') = 𝔼 v, g v := by
    rw [Fintype.expect_eq_sum_div_card, sum_comm, Fintype.expect_eq_sum_div_card]
    simp only [← sum_mul, transition_col_sum, one_mul]
  rw [expect_sum_comm, expect_add_distrib, hstat, ← two_mul] at he
  exact he

lemma prediction (hN : 0 < N) (hk : ProductKernel Λ K) (R : M → Word N)
    (e : M → Word N → ℝ) (he : 2 * avg K e ≤ ρ * N)
    (hc : ∀ u u' v v', (hammingDist v v' : ℝ) ≤
      hammingDist (R u) (R u') + e u v + e u' v')
    (ht : (2 : ℝ)^32 * Real.sqrt ρ ≤ τ) :
    ∃ (i : Fin N → Fin N) (σ : Fin N → Equiv.Perm (Fin 4)),
      avg K (fun u v => hammingDist (R u) (predict i σ v)) ≤ τ * N := by
  obtain ⟨P, hP, h1, hav⟩ := reverse_kernel hk
  have hed := edge_charge P hP h1 R e hc
  rw [hav e] at hed
  obtain ⟨i, σ, hi⟩ := four_color_ports hN P hP h1 R (hed.trans he)
  refine ⟨i, σ, le_trans (le_of_eq ?_) (hi.trans
    (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg N)))⟩
  rw [← hav, ← expect_sum_comm]
  refine expect_congr rfl fun v _ => ?_
  rw [sum_comm (s := univ) (t := univ) (f := fun j u =>
    P v u * (if R u j = σ j (v (i j)) then (0 : ℝ) else 1))]
  simp only [hamming_sum, Nat.cast_sum, predict, mul_sum]
  exact sum_congr rfl fun u _ => sum_congr rfl fun j _ => by
    by_cases he : R u j = σ j (v (i j)) <;> simp [he]

lemma complete_map (i : Fin N → Fin N) :
    ∃ π : Equiv.Perm (Fin N), ∀ j, π j ∈ univ.image i → i j = π j := by
  let I := univ.image i
  have hx (a : I) : ∃ j, i j = a.val := by
    obtain ⟨j, _, hj⟩ := mem_image.mp a.property
    exact ⟨j, hj⟩
  choose f hf using hx
  have hfi : Function.Injective f := fun a b h =>
    Subtype.ext ((hf a).symm.trans ((congrArg i h).trans (hf b)))
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair f Subtype.val hfi Subtype.val_injective
  refine ⟨π, fun j hj => ?_⟩
  have he : f ⟨π j, hj⟩ = j := π.injective (hπ ⟨π j, hj⟩)
  exact (congrArg i he).symm.trans (hf ⟨π j, hj⟩)

/-- Flip just the unpredicted ideal coordinates. The predicted word
does not change, so missing coordinates cost at most twice the prediction
error plus the coarse comparison charge. -/
lemma bijective_prediction (hN : 0 < N) (hk : ProductKernel Λ K) (R : M → Word N)
    (e : M → Word N → ℝ) (he : 2 * avg K e ≤ ρ * N)
    (hc : ∀ u u' v v', (hammingDist v v' : ℝ) ≤
      hammingDist (R u) (R u') + e u v + e u' v')
    (ht : (2 : ℝ)^32 * Real.sqrt ρ ≤ τ) (hr : ρ ≤ τ) :
    ∃ (π : Equiv.Perm (Fin N)) (σ : Fin N → Equiv.Perm (Fin 4)),
      avg K (fun u v => hammingDist (R u) (predict π σ v)) ≤ 4 * τ * N := by
  obtain ⟨i, σ, hi⟩ := prediction hN hk R e he hc ht
  obtain ⟨π, hπ⟩ := complete_map i
  let I := univ.image i
  let miss := univ \ I
  let φ : Equiv.Perm (Word N) := Equiv.piCongrRight fun j =>
    if j ∈ I then Equiv.refl _ else matching 0
  have hφ (v : Word N) : hammingDist v (φ v) = miss.card := by
    unfold hammingDist
    congr 1
    ext j
    change j ∈ univ.filter (fun j =>
      v j ≠ (if j ∈ I then Equiv.refl _ else matching 0) (v j)) ↔ _
    by_cases hj : j ∈ I
    · simp [hj, miss]
    · have hn : v j ≠ matching 0 (v j) := (mate_ne 0 (v j)).symm
      simp [hj, miss, hn]
  have hpred (v : Word N) : predict i σ (φ v) = predict i σ v := by
    funext j
    have hj : i j ∈ I := mem_image_of_mem i (mem_univ j)
    simp [predict, φ, hj]
  let f (u : M) (v : Word N) := (hammingDist (R u) (predict i σ v) : ℝ)
  have hmiss := pair_cost (hk.comp (fun _ => ())) (fun _ => φ)
    (fun _ => (miss.card : ℝ)) (fun u v => f u v + e u v) (by
      intro u u' _ v
      have h := hc u u' v (φ v)
      rw [hφ] at h
      have ht' : (hammingDist (R u) (R u') : ℝ) ≤ f u v + f u' (φ v) := by
        dsimp only [f]
        rw [hpred, hammingDist_comm (R u')]
        exact_mod_cast hammingDist_triangle _ _ _
      linarith only [h, ht'])
  rw [Fintype.expect_const, avg_add] at hmiss
  have hd (v : Word N) : hammingDist (predict i σ v) (predict π σ v) ≤ miss.card := by
    unfold hammingDist
    refine card_le_card_of_injOn π (fun j hj => mem_sdiff.mpr ⟨mem_univ _, fun hm => ?_⟩)
      π.injective.injOn
    exact (mem_filter.mp hj).2 (by simp [predict, hπ j hm])
  refine ⟨π, σ, (avg_mono hk (g := fun u v => f u v + (miss.card : ℝ)) ?_).trans ?_⟩
  · intro u v
    dsimp only [f]
    exact_mod_cast (hammingDist_triangle (R u) (predict i σ v) (predict π σ v)).trans
      (Nat.add_le_add_left (hd v) _)
  · rw [avg_add, avg_first hk, Fintype.expect_const]
    change avg K f ≤ τ * N at hi
    linarith only [hmiss, hi, he, mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg N)]

omit [Nonempty M] in
lemma avg_div (K : M → Word N → ℝ) (f : M → Word N → ℝ) (a : ℝ) :
    avg K (fun u v => f u v / a) = avg K f / a := by
  simp only [avg, ← mul_div_assoc, ← sum_div, ← expect_div]

lemma coarse_prediction (hN : 0 < N) (hm : 0 < m) (hk : ProductKernel Λ K)
    (S R : M → Word N) (b : M → ℝ)
    (hcoarse : ∀ u v, (m : ℝ) * hammingDist (S u) (S v) ≤
      (m : ℝ) * hammingDist (R u) (R v) + (w : ℝ) * N + (b u + b v) / J)
    (hb : 2 * avg K (fun u v => b u / J +
      ((m : ℝ) + w) * hammingDist (S u) v) ≤ α * N)
    (hρ : ((w : ℝ) + α) / m ≤ ρ)
    (ht : (2 : ℝ)^32 * Real.sqrt ρ ≤ τ) (hr : ρ ≤ τ) :
    ∃ (π : Equiv.Perm (Fin N)) (σ : Fin N → Equiv.Perm (Fin 4)),
      avg K (fun u v => hammingDist (R u) (predict π σ v)) ≤ 4 * τ * N := by
  let c (u : M) (v : Word N) := b u / J + ((m : ℝ) + w) * hammingDist (S u) v
  let e (u : M) (v : Word N) := ((w : ℝ) * N / 2 + c u v) / m
  have hm' : (0 : ℝ) < m := by positivity
  refine bijective_prediction hN hk R e ?_ ?_ ht hr
  · dsimp only [e]
    rw [avg_div, avg_add, avg_first hk, Fintype.expect_const, ← mul_div_assoc, div_le_iff₀ hm']
    rw [div_le_iff₀ hm'] at hρ
    change 2 * avg K c ≤ _ at hb
    linarith only [hb, mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg N)]
  · intro u u' v v'
    have hl : (hammingDist v v' : ℝ) ≤ hammingDist (S u) v +
        ((hammingDist (S u) (S u') : ℝ) + hammingDist (S u') v') := by
      rw [hammingDist_comm (S u) v]
      exact_mod_cast (hammingDist_triangle v (S u) v').trans
        (Nat.add_le_add_left (hammingDist_triangle (S u) (S u') v') _)
    dsimp only [e, c]
    rw [add_assoc, ← add_div, ← sub_le_iff_le_add', le_div_iff₀ hm']
    have h := hcoarse u u'
    rw [add_div] at h
    linarith only [h, mul_le_mul_of_nonneg_left hl hm'.le,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) w) (Nat.cast_nonneg (α := ℝ) (hammingDist (S u) v)),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) w) (Nat.cast_nonneg (α := ℝ) (hammingDist (S u') v'))]

lemma letter_loss {a a' : Fin 4} (ha : a' ≠ a) (σ : Equiv.Perm (Fin 4))
    {l l' : ℕ} (hl : l' ≤ w)
    (hsep : t w l' (σ a) (σ a') + (if l = l' then 0 else 1) ≤ t w l a a')
    (r r' : Fin 4) :
    (if l = l' then 0 else 1) + d m w l' r r' ≤
      d m w l a a' + w * ((if r = σ a then 0 else 1) + (if r' = σ a' then 0 else 1)) := by
  have hw := t_le hl r r'
  have hpr : (if r = r' then 0 else m) ≤ m := by split <;> omega
  unfold d
  rw [ite_eq_right ha.symm]
  by_cases h : r = σ a
  · subst r
    by_cases h' : r' = σ a'
    · subst r'
      simp only [↓reduceIte, add_zero, mul_zero]
      omega
    · simp only [h', ↓reduceIte, zero_add, mul_one]
      omega
  · simp only [h, ↓reduceIte, mul_add, mul_one]
    omega

/-- Pick the separating perfect matching independently at each positive
coordinate, after fixing the prediction. An incorrect negative prediction
costs `w`, not `m+w`: the positive pair already pays the full private cost. -/
lemma separating_words (π : Equiv.Perm (Fin N)) (σ : Fin N → Equiv.Perm (Fin 4))
    (p q : Fin N → ℕ) (hp : ∀ i, 0 < p i ∧ 2 * p i < w)
    (hq : ∀ i, 0 < q i ∧ 2 * q i < w) :
    ∃ φ : Equiv.Perm (Word N), ∀ v r r' : Word N,
      (∑ j, if p (π j) = q j then (0 : ℝ) else 1) +
        (∑ j, (d m w (q j) (r j) (r' j) : ℝ)) ≤
      (∑ i, (d m w (p i) (v i) (φ v i) : ℝ)) + (w : ℝ) *
        (hammingDist r (predict π σ v) + (hammingDist r' (predict π σ (φ v)) : ℝ)) := by
  have hsum (j : Fin N) : p (π j) + q j < w := by
    have := (hp (π j)).2
    have := (hq j).2
    omega
  choose f _ hne hsep using fun j => label_separation (hp (π j)).1 (hq j).1 (hsum j) (σ j)
  let φ : Equiv.Perm (Word N) := Equiv.piCongrRight fun i => f (π.symm i)
  have he (v : Word N) (j : Fin N) : φ v (π j) = f j (v (π j)) := by simp [φ]
  refine ⟨φ, fun v r r' => ?_⟩
  rw [← Equiv.sum_comp π (fun i => (d m w (p i) (v i) (φ v i) : ℝ)),
    hamming_sum, hamming_sum]
  push_cast
  rw [← sum_add_distrib, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have hj : q j ≤ w := by have := (hq j).2; omega
  simp only [predict, he]
  exact_mod_cast letter_loss (m := m) (hne j (v (π j))) (σ j) hj (hsep j _) (r j) (r' j)

theorem alignment (hN : 0 < N) (hm : 0 < m) (S R : M → Word N) (b : M → ℝ)
    (p q : L → Fin N → ℕ) (hp : ∀ l i, 0 < p l i ∧ 2 * p l i < w)
    (hq : ∀ l i, 0 < q l i ∧ 2 * q l i < w)
    (hk : ProductKernel Λ K)
    (hc : avg K (fun u v => hammingDist (S u) v) ≤ ζ * N)
    (hb : 2 * ((m : ℝ) + w) * ζ * N + 2 * (𝔼 u, b u) / J ≤ α * N)
    (hρ : ((w : ℝ) + α) / m ≤ ρ)
    (ht : (2 : ℝ)^32 * Real.sqrt ρ ≤ τ) (hr : ρ ≤ τ)
    (hcoarse : ∀ u v, (m : ℝ) * hammingDist (S u) (S v) ≤
      (m : ℝ) * hammingDist (R u) (R v) + (w : ℝ) * N + (b u + b v) / J)
    (hfine : ∀ u v, Λ u = Λ v →
      (∑ i, (d m w (p (Λ u) i) (S u i) (S v i) : ℝ)) ≤
        (∑ i, (d m w (q (Λ u) i) (R u i) (R v i) : ℝ)) + (b u + b v) / J) :
    ∃ π : Equiv.Perm (Fin N),
      (𝔼 u, ∑ j, if p (Λ u) (π j) = q (Λ u) j then (0 : ℝ) else 1) ≤
        (α + 8 * (w : ℝ) * τ) * N := by
  let c (u : M) (v : Word N) := b u / J + ((m : ℝ) + w) * hammingDist (S u) v
  have hc' : 2 * avg K c ≤ α * N := by
    dsimp only [c]
    rw [avg_add, avg_first hk, ← expect_div, avg_mul]
    rw [mul_div_assoc] at hb
    linarith only [hb, mul_le_mul_of_nonneg_left hc
      (show 0 ≤ (m : ℝ) + w by positivity)]
  obtain ⟨π, σ, herr⟩ := coarse_prediction hN hm hk S R b hcoarse hc' hρ ht hr
  choose φ he using fun l => separating_words (m := m) π σ (p l) (q l) (hp l) (hq l)
  let g (l : L) := ∑ j, if p l (π j) = q l j then (0 : ℝ) else 1
  let f (u : M) (v : Word N) := (hammingDist (R u) (predict π σ v) : ℝ)
  have h := pair_cost hk φ g (fun u v => c u v + w * f u v) (by
    intro u u' hΛ v
    have hpu (i : Fin N) : p (Λ u) i ≤ w := by have := (hp (Λ u) i).2; omega
    have hshift := distance_shift m (p (Λ u)) hpu v (φ (Λ u) v) (S u) (S u')
    have hfi := hfine u u' hΛ
    rw [add_div] at hfi
    dsimp only [c, f, g]
    linarith only [hshift, hfi, he (Λ u) v (R u) (R u')])
  rw [avg_add, avg_mul] at h
  change avg K f ≤ _ at herr
  refine ⟨π, ?_⟩
  change (𝔼 u, g (Λ u)) ≤ _
  linarith only [h, hc', mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg w)]

end Alignment

section Operational

variable {Ω A : Type} [Fintype Ω] [Nonempty Ω] {M : ℕ}

/-- Use a half point mass at the decoder's guess and half a uniform law
as the scoring distribution, on the same joint error event for both users. -/
lemma fano (hM : 0 < M) (X : Ω → Fin M) (Y : Ω → A) (dec : A → Fin M)
    (ok : Ω → Prop) [DecidablePred ok] (good : ∀ i, ok i → dec (Y i) = X i) :
    H X - (𝔼 i, if ok i then (0 : ℝ) else 1) * Real.logb 2 M - 1 ≤ info X Y := by
  let q (y : A) (x : Fin M) := (if x = dec y then (1 : ℝ) / 2 else 0) + (2 * (M : ℝ))⁻¹
  have hpos (y : A) (x : Fin M) : 0 < q y x := by
    unfold q
    split <;> positivity
  have hsum (i : Ω) : ∑ x, q (Y i) x = 1 := by
    simp only [q, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have h := condH_le_score X Y q (fun _ _ => (hpos ..).le) hsum (fun _ => hpos ..)
  have he (i : Ω) : -Real.log (q (Y i) (X i)) / Real.log 2 ≤
      1 + (if ok i then (0 : ℝ) else 1) * Real.logb 2 M := by
    rw [div_le_iff₀ logTwo_pos]
    split
    next hi =>
      have hl : (2 : ℝ)⁻¹ ≤ q (Y i) (X i) := by
        simp only [q, good i hi, ↓reduceIte, one_div]
        exact le_add_of_nonneg_right (by positivity)
      have hs := Real.log_le_log (by norm_num) hl
      rw [Real.log_inv] at hs
      linarith
    next =>
      have hl : (2 * (M : ℝ))⁻¹ ≤ q (Y i) (X i) :=
        le_add_of_nonneg_left (by split <;> norm_num)
      have hs := Real.log_le_log (by positivity) hl
      rw [Real.log_inv, Real.log_mul (by norm_num) (by positivity)] at hs
      rw [Real.logb, one_mul, add_mul, div_mul_cancel₀ _ logTwo_pos.ne']
      linarith
  have hf := h.trans (expect_le_expect fun i _ => he i)
  rw [expect_add_distrib, ← expect_mul, Fintype.expect_const] at hf
  rw [info_comm, info]
  linarith only [hf]

variable {W : DetIC2} {n M1 M2 : ℕ}

def blockInfo (C : ICCode W n M1 M2) : ℝ :=
  H (fun p : Fin M2 × Fin M1 => C.out1 p.2 p.1) +
    info Prod.fst (fun p : Fin M2 × Fin M1 => C.out2 p.2 p.1)

theorem code_bound (C : ICCode W n M1 M2) :
    (1 - C.avgJointError) * (Real.logb 2 M1 + Real.logb 2 M2) - 2 ≤ blockInfo C := by
  have : Nonempty (Fin M1) := Fin.pos_iff_nonempty.mp C.M1_pos
  have : Nonempty (Fin M2) := Fin.pos_iff_nonempty.mp C.M2_pos
  let ok (p : Fin M2 × Fin M1) := C.Correct p.2 p.1
  let Y₁ := fun p : Fin M2 × Fin M1 => C.out1 p.2 p.1
  let Y₂ := fun p : Fin M2 × Fin M1 => C.out2 p.2 p.1
  have herror : (𝔼 p, if ok p then (0 : ℝ) else 1) = C.avgJointError := by
    calc
      _ = 𝔼 p : Fin M1 × Fin M2, if ¬C.Correct p.1 p.2 then (1 : ℝ) else 0 :=
        Fintype.expect_equiv (Equiv.prodComm _ _) _ _ (by
          intro p
          by_cases hp : C.Correct p.2 p.1 <;> simp [ok, hp])
      _ = C.avgJointError := by
        rw [Fintype.expect_eq_sum_div_card, ICCode.avgJointError, ICCode.errors, card_filter,
          Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        push_cast
        rfl
  have h1 := fano C.M1_pos Prod.snd Y₁ C.dec1 ok (fun _ h => h.1)
  have h2 := fano C.M2_pos Prod.fst Y₂ C.dec2 ok (fun _ h => h.2)
  have hfst : H (@Prod.fst (Fin M2) (Fin M1)) = Real.logb 2 M2 := by
    exact (H_fst (T := Fin M1) (@id (Fin M2))).trans (by rw [H_id, Fintype.card_fin, Real.logb])
  have hsnd : H (@Prod.snd (Fin M2) (Fin M1)) = Real.logb 2 M1 := by
    rw [← H_equiv (Equiv.prodComm (Fin M1) (Fin M2))]
    exact (H_fst (T := Fin M2) (@id (Fin M1))).trans (by rw [H_id, Fintype.card_fin, Real.logb])
  rw [hsnd, herror, info] at h1
  rw [hfst, herror] at h2
  change _ ≤ H Y₁ + info Prod.fst Y₂
  linarith only [h1, h2, condH_nonneg Y₁ Prod.snd]

def FiniteConverse (W : DetIC2) (B : ℝ) : Prop :=
  ∀ ⦃n M1 M2 : ℕ⦄, 0 < n → ∀ C : ICCode W n M1 M2,
    (1 - C.avgJointError) * (Real.logb 2 M1 + Real.logb 2 M2) - 2 ≤ n * B

/-- A grouped code can mix all streams. Flatten it before applying the
converse so that the two-bit Fano term is paid only once. -/
theorem FiniteConverse.group {B : ℝ} (hb : FiniteConverse W B) {t : ℕ} (ht : 0 < t) :
    FiniteConverse (W.group t) (t * B) := by
  intro n M1 M2 hn C
  have h := hb (Nat.mul_pos hn ht) C.flatten
  rwa [ICCode.avgJointError_flatten, Nat.cast_mul, mul_assoc] at h

theorem FiniteConverse.capacity_le {B : ℝ} (hb : FiniteConverse W B) :
    ICSumCapacity W ≤ B := by
  refine csSup_le (icSumCapacity_nonempty _) ?_
  rintro _ ⟨r, hr, rfl⟩
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have hr0 := add_nonneg hr.1 hr.2.1
  let η := δ / (r.1 + r.2 + 3)
  have hd : 0 < r.1 + r.2 + 3 := by linarith
  have he : 0 < η := div_pos hδ hd
  obtain ⟨N, hN⟩ := hr.2.2 η he
  obtain ⟨n, hn⟩ := exists_nat_gt (max (N : ℝ) (2 / η))
  have h2 := (le_max_right _ _).trans_lt hn
  have hn' : 0 < (n : ℝ) := lt_trans (by positivity) h2
  have hn0 := Nat.cast_pos.mp hn'
  obtain ⟨M1, M2, C, _, _, h1, h2', hε⟩ :=
    hN n (Nat.cast_le.mp ((le_max_left _ _).trans hn.le)) hn0
  have hi := div_le_div_of_nonneg_right (hb hn0 C) hn'.le
  rw [mul_div_cancel_left₀ _ hn'.ne', sub_div, mul_div_assoc, add_div] at hi
  have hsmall : 2 / (n : ℝ) ≤ η := (div_le_iff₀ hn').mpr
    (by linarith only [(div_lt_iff₀ he).mp h2])
  have hrate := mul_le_mul_of_nonneg_left (add_le_add h1 h2')
    (sub_nonneg.mpr C.avgJointError_le_one)
  have hδ' : η * (r.1 + r.2 + 3) = δ := div_mul_cancel₀ _ hd.ne'
  linarith only [hi, hrate, hsmall, mul_le_mul_of_nonneg_right hε hr0, hδ',
    mul_nonneg C.avgJointError_nonneg he.le]

/-- A zero-error block can be repeated without any Fano loss. -/
theorem FiniteConverse.zero_error {B : ℝ} (hb : FiniteConverse W B) (hn : 0 < n)
    {C : ICCode W n M1 M2} (hz : C.ZeroError) :
    Real.logb 2 M1 + Real.logb 2 M2 ≤ n * B := by
  have h := (le_icZeroErrorSumCapacity hn hz).trans
    ((icZeroErrorSumCapacity_le_icSumCapacity W).trans hb.capacity_le)
  rwa [← add_div, div_le_iff₀ (by positivity : (0 : ℝ) < n), mul_comm B] at h

theorem capacity_bound (W : DetIC2) (B : ℝ)
    (hb : ∀ {n M1 M2 : ℕ}, 0 < n → ∀ C : ICCode W n M1 M2, blockInfo C ≤ n * B) :
    ICSumCapacity W ≤ B :=
  FiniteConverse.capacity_le fun _ _ _ hn C => (code_bound C).trans (hb hn C)

/-- The ternary second output cannot communicate more than the binary
second input: the first message is independent of the second encoder. -/
theorem toy_capacities : ICZeroErrorSumCapacity toy = 2 ∧ ICSumCapacity toy = 2 := by
  have hu : ICSumCapacity toy ≤ 2 := by
    apply capacity_bound
    intro n M1 M2 _ C
    have : Nonempty (Fin M1) := Fin.pos_iff_nonempty.mp C.M1_pos
    have : Nonempty (Fin M2) := Fin.pos_iff_nonempty.mp C.M2_pos
    let D (x : Fin n → Fin toy.a2) (i : Fin M1) (k : Fin n) := toy.f2 (C.enc1 i k) (x k)
    have hd := control_charge C.enc2 D (fun _ => ())
    rw [condH_const, ← condH_message (fun j => D (C.enc2 j)), sub_le_comm] at hd
    have hcard : Fintype.card (Fin n → Fin 2) ≤ 2 ^ n := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have h₁ := H_le_bits (fun p : Fin M2 × Fin M1 => C.out1 p.2 p.1) hcard
    have h₂ := H_le_bits C.enc2 hcard
    exact (add_le_add h₁ (hd.trans h₂)).trans_eq (by ring)
  exact ⟨le_antisymm ((icZeroErrorSumCapacity_le_icSumCapacity _).trans hu) toy_sanity.2.2.1,
    le_antisymm hu toy_sanity.2.2.2⟩

theorem toy_rational : ProjectedZIC toy ∧ DMICZeroErrorSumCapacity toy.toRatDMIC2 = 2 ∧
    DMICSumCapacity toy.toRatDMIC2 = 2 := by
  rw [dmicZeroErrorSumCapacity_toRatDMIC2, dmicSumCapacity_toRatDMIC2]
  exact ⟨toy_projected, toy_capacities⟩

end Operational

section Parameters

open IC.Registry (alpha)

/-- One pair of labels per generator, shared by all the copies. -/
def copies (T : SubgroupTestData) := (1 + 2 * LParam T) * epsDen T
def repeats (T : SubgroupTestData) := 8 * (4 + LParam T) * alphaInv T
def ports (T : SubgroupTestData) := T.nGen * copies T
def tableLen (T : SubgroupTestData) := repeats T * (4 * mParam T + 2 * wParam T)
def readLen (T : SubgroupTestData) := repeats T * (mParam T + wParam T)
def target (T : SubgroupTestData) :=
  ports T * tableLen T + (bParam T + ports T * (2 + readLen T))

lemma copies_pos (T : SubgroupTestData) : 0 < copies T :=
  Nat.mul_pos (by omega) (epsDen_pos T)

lemma repeats_pos (T : SubgroupTestData) : 0 < repeats T :=
  Nat.mul_pos (by positivity) (alphaInv_pos T)

lemma copies_bound (T : SubgroupTestData) :
    1 + 2 * (LParam T : ℝ) ≤ Real.sqrt (epsReal T) ^ 2 * copies T := by
  rw [Real.sq_sqrt (epsReal_pos T).le, epsReal, epsNum, copies]
  have hd : (epsDen T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (epsDen_pos T).ne'
  push_cast
  exact le_of_eq (by field_simp)

lemma repeats_bound {T : SubgroupTestData} (hg : 0 < T.nGen) :
    8 * (4 + (LParam T : ℝ)) ≤ (repeats T : ℝ) * (2 * alpha T (1/2)) := by
  rw [alpha_eq_inv hg, repeats]
  push_cast
  have ha : (alphaInv T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (alphaInv_pos T).ne'
  field_simp
  linarith [Nat.cast_nonneg (α := ℝ) (LParam T)]

lemma rho_le_tau (T : SubgroupTestData) : (rhoInv T : ℝ)⁻¹ ≤ (tauInv T : ℝ)⁻¹ := by
  have h : tauInv T ≤ rhoInv T := (Nat.le_self_pow (by decide : 2 ≠ 0) (tauInv T)).trans
    (Nat.le_mul_of_pos_left _ (by norm_num : (0 : ℕ) < 2^68))
  rw [← one_div, ← one_div]
  exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (tauInv_pos T)) (Nat.cast_le.mpr h)

abbrev Tables (T : SubgroupTestData) (N : ℕ) := Tape N (mParam T) (wParam T) (repeats T)
abbrev Bits (T : SubgroupTestData) (N : ℕ) := Readout N (mParam T) (wParam T) (repeats T)
abbrev RegistryWord (T : SubgroupTestData) (n : ℕ) := Fin n → IC.Registry.R T (bParam T)
abbrev Challenges (T : SubgroupTestData) (n : ℕ) := Fin n → Challenge (bParam T)
abbrev Lab (T : SubgroupTestData) (n : ℕ) := Port T n → IC.Registry.Label T (bParam T)

variable {T : SubgroupTestData} {n N : ℕ}

def expand (π : Fin N ≃ Port T n × Fin (copies T)) (l : Lab T n) (i : Fin N) :=
  (l (π i).1).val + 1

lemma label_range (π : Fin N ≃ Port T n × Fin (copies T)) (l : Lab T n) (i : Fin N) :
    0 < expand π l i ∧ 2 * expand π l i < wParam T := by
  have h : (l (π i).1).val < LParam T := (l (π i).1).isLt
  unfold expand wParam
  omega

lemma card_labs (T : SubgroupTestData) (n : ℕ) :
    Fintype.card (Lab T n) ≤ 2 ^ (n * T.nGen * LParam T) := by
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin, mul_comm (n * T.nGen), pow_mul 2 (LParam T)]
  exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := LParam T)).le _

variable {M Ω : Type} [Fintype M] [Nonempty M] [Fintype Ω] [Nonempty Ω]

/-- The fixed bijection is allowed to mix copies, times and generators.
Its Hall factors are still actions at the original block length. -/
lemma registry_obstruction (hw : K2.FA.WellFormed T) (hn : 0 < n)
    (hno : ∀ σ, (1 : ℝ) / 2 ≤ 1 - T.value σ)
    (π : Fin N ≃ Port T n × Fin (copies T)) (Z : M → Challenges T n)
    (r : M → RegistryWord T n)
    (hZ : (n : ℝ) * bParam T - n * epsReal T ≤ H Z) (i : Equiv.Perm (Fin N)) :
    16 * alpha T (1/2) * N ≤ 𝔼 u, ∑ j,
      if expand π (labels (Z u) (r u) false) (i j) =
        expand π (labels (Z u) (r u) true) j then (0 : ℝ) else 1 := by
  have hN : T.nGen * n * copies T = N := by
    simpa only [Port, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm n T.nGen]
      using Fintype.card_congr π.symm
  rw [H_law] at hZ
  have h := Relay.Replication.registry_no hw.nGen_pos hw.weight_pos hn hno
    (IC.Registry.challengeWidth_bound T) (eps_registry_bound hw.nGen_pos)
    (IC.Registry.uniform M) (fun u => (IC.Registry.uniform_pos u).le)
    (IC.Registry.uniform_sum M) Z r hZ (π.permCongr i.symm)
  unfold IC.Registry.uniform at h
  rw [hN, ← mul_sum] at h
  rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul _ (Fintype.card M : ℝ)]
  let num : IC.Registry.Label T (bParam T) ↪ ℕ :=
    ⟨fun l => l.val + 1, fun _ _ e => Fin.ext (Nat.succ.inj e)⟩
  refine h.trans_eq (congrArg (_ * ·) (sum_congr rfl fun u _ => ?_))
  exact Relay.Replication.mismatch_indexed π num i (labels (Z u) (r u) false)
    (labels (Z u) (r u) true)

def negPos (π : Fin N ≃ Port T n × Fin (copies T)) (Z : M → Challenges T n)
    (r : M → RegistryWord T n) (neg : Bool) (u : M) :=
  expand π (labels (Z u) (r u) neg)

lemma target_eq (π : Fin N ≃ Port T n × Fin (copies T)) :
    (n : ℝ) * target T =
      ↑(N * tableLen T) + (↑(n * bParam T) + 2 * (N : ℝ) + ↑(N * readLen T)) := by
  have hN : N = n * T.nGen * copies T := by
    simpa only [Port, Fintype.card_prod, Fintype.card_fin] using Fintype.card_congr π
  rw [target, ports, hN]
  push_cast
  ring

lemma card_challenges (T : SubgroupTestData) (n : ℕ) :
    Fintype.card (Challenges T n) ≤ 2 ^ (n * bParam T) := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]

/-- The benchmark is an upper bound even on YES instances. A negative
shortfall would force more entropy in the challenge than its alphabet allows. -/
theorem information_le_target (π : Fin N ≃ Port T n × Fin (copies T)) (X D : Ω → Tables T N)
    (Z : M → Challenges T n) (r : M → RegistryWord T n)
    (S R : M → Word N) (U : M → Bits T N) :
    H X + info Prod.fst (output X D Z S R U (negPos π Z r false) (negPos π Z r true)) ≤
      n * (target T : ℝ) := by
  let p := negPos π Z r false
  let q := negPos π Z r true
  let δ := (n : ℝ) * target T - (H X + info Prod.fst (output X D Z S R U p q))
  have hi : ↑(n * bParam T) + 2 * (N : ℝ) + ↑(N * readLen T) - δ ≤
      info Prod.fst (output X D Z S R U p q) - deficit X := by
    change _ ≤ _ - (↑(N * tableLen T) - H X)
    dsimp only [δ]
    rw [target_eq π]
    linarith
  have hz := card_challenges T n
  apply sub_nonneg.mp
  change 0 ≤ δ
  linarith only [(cancellation X D Z S R U p q hz hi).1, H_le_bits Z hz]

set_option maxHeartbeats 800000 in
/-- NO bound before any decoder is chosen. The public challenge and
selectors come from the second user, the two tapes from the first. -/
theorem no_information (hw : K2.FA.WellFormed T) (hn : 0 < n)
    (hno : ∀ σ, (1 : ℝ) / 2 ≤ 1 - T.value σ)
    (π : Fin N ≃ Port T n × Fin (copies T)) (X D : Ω → Tables T N)
    (Z : M → Challenges T n) (r : M → RegistryWord T n)
    (S R : M → Word N) (U : M → Bits T N) :
    H X + info Prod.fst (output X D Z S R U (negPos π Z r false) (negPos π Z r true)) ≤
      n * ((target T : ℝ) - epsReal T) := by
  let Λ := fun u => (labels (Z u) (r u) false, labels (Z u) (r u) true)
  let p := fun l : Lab T n × Lab T n => expand π l.1
  let q := fun l : Lab T n × Lab T n => expand π l.2
  let c := cost X D S R (negPos π Z r false) (negPos π Z r true)
  have hg := hw.nGen_pos
  have hN : N = n * T.nGen * copies T := by
    simpa only [Port, Fintype.card_prod, Fintype.card_fin] using Fintype.card_congr π
  have hN0 : 0 < N := hN ▸ Nat.mul_pos (Nat.mul_pos hn hg) (copies_pos T)
  have hδ : (n : ℝ) * epsReal T ≤ ↑(n * T.nGen) :=
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (epsReal_lt_one T).le).trans
      (Nat.cast_le.mpr (Nat.le_mul_of_pos_right n hg))
  have hz := card_challenges T n
  have hζ : 8 * ((mParam T : ℝ) + wParam T) * Real.sqrt (epsReal T) ≤
      2 * alpha T (1/2) := by linarith only [two_mw_sqrt_eps hg]
  have he (l : Lab T n) (i : Fin N) : expand π l i ≤ wParam T := by
    have := (label_range π l i).2
    omega
  by_contra! hgt
  have hi : ↑(n * bParam T) + 2 * (N : ℝ) + ↑(N * readLen T) - n * epsReal T ≤
      info Prod.fst (output X D Z S R U (negPos π Z r false) (negPos π Z r true)) -
        deficit X := by
    change _ ≤ _ - (↑(N * tableLen T) - H X)
    linarith only [target_eq π, hgt]
  obtain ⟨hZ, K, hk, hc, hb⟩ := near_capacity X D Z S R U Λ (expand π) he hz
    (card_labs T n) hN (copies_pos T) hδ (Real.sqrt_nonneg _) (copies_bound T) hζ
    (repeats_pos T) (repeats_bound hg) hi
  have hcomp := comparisons (repeats_pos T) X D S R (fun u => p (Λ u)) (fun u => q (Λ u))
    (fun u => he (Λ u).1) (fun u => he (Λ u).2)
  obtain ⟨i, hi'⟩ := alignment hN0 (mParam_pos T) S R c p q
    (fun l => label_range π l.1) (fun l => label_range π l.2) hk hc hb
    (rho_bound hg) (four_color_sqrt_rho_le_tau T) (rho_le_tau T) hcomp.1
    (fun u v h => hcomp.2 u v (congrArg p h) (congrArg q h))
  rw [Nat.cast_mul] at hZ
  have hbad := (registry_obstruction hw hn hno π Z r hZ i).trans hi'
  have ht := inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (tauInv T))
  have hw' := Nat.cast_nonneg (α := ℝ) (wParam T)
  have hgap : 2 * alpha T (1/2) + 8 * (wParam T : ℝ) * (tauInv T : ℝ)⁻¹ <
      16 * alpha T (1/2) := by
    linarith only [final_gap_bound hg, ht, mul_nonneg hw' ht]
  exact (not_le.mpr (mul_lt_mul_of_pos_right hgap (Nat.cast_pos.mpr hN0))) hbad

end Parameters

section Channel

open IC.Probe (bitsEquivFin bitsToNat packBits testBitNat xorBitsNat
  pairId1Nat pairId2Nat)

def slotIndex (m w J : ℕ) : Slot m w J ≃ Fin (J * (m + w)) :=
  finSumFinEquiv.trans (finCongr (by ring))

def positionIndex (m w J : ℕ) : Pos m w J ≃ Fin (J * (4*m + 2*w)) :=
  (finProdFinEquiv.sumCongr
    (((Equiv.refl _).prodCongr finTwoEquiv.symm).trans finProdFinEquiv)).trans
    (finSumFinEquiv.trans (finCongr (by ring)))

def address (m J l a k : ℕ) : ℕ :=
  if k < J*m then a * (J*m) + k
  else 4 * (J*m) + ((k - J*m) * 2 +
    if k - J*m < J*l then pairId1Nat a else pairId2Nat a)

lemma address_eq (m w J l : ℕ) (a : Fin 4) (k : Slot m w J) :
    address m J l a.val (slotIndex m w J k).val =
      (positionIndex m w J (position l a k)).val := by
  cases k with
  | inl k =>
    change address m J l a.val k.val = (finProdFinEquiv (a, k)).val
    rw [address, ite_eq_left k.isLt, finProdFinEquiv_val]
  | inr k =>
    change address m J l a.val (J*m + k.val) =
      4 * (J*m) + (finProdFinEquiv (k, finTwoEquiv.symm (shared J l a k))).val
    rw [address, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)), Nat.add_sub_cancel_left,
      finProdFinEquiv_val, shared]
    have h1 : pairId1Nat a.val = (finTwoEquiv.symm (side02 a)).val := by fin_cases a <;> decide
    have h2 : pairId2Nat a.val = (finTwoEquiv.symm (side03 a)).val := by fin_cases a <;> decide
    split <;> simp only [h1, h2]

variable (T : SubgroupTestData)

abbrev TableIn := Tables T (ports T)
abbrev Payload := Bits T (ports T)
abbrev Selectors := Word (ports T)
abbrev Seed := Challenge (bParam T)
abbrev Reg := IC.Registry.R T (bParam T)
abbrev Control := Seed T × Reg T × Selectors T × Selectors T × Payload T
abbrev Reply := Seed T × Selectors T × Payload T × Payload T

def xSize := 2 ^ (ports T * tableLen T)
def uSize := 2 ^ (ports T * readLen T)
def sSize := 4 ^ ports T
def regSize := IC.Registry.cardR T (bParam T)
def ySize := 2 ^ bParam T * (regSize T * (sSize T * (sSize T * uSize T)))
def replySize := 2 ^ bParam T * (sSize T * (uSize T * uSize T))

def tableIndex : (Fin (ports T) × Pos (mParam T) (wParam T) (repeats T)) ≃
    Fin (ports T * tableLen T) :=
  ((Equiv.refl _).prodCongr (positionIndex _ _ _)).trans finProdFinEquiv

def bitIndex : (Fin (ports T) × Slot (mParam T) (wParam T) (repeats T)) ≃
    Fin (ports T * readLen T) :=
  ((Equiv.refl _).prodCongr (slotIndex _ _ _)).trans finProdFinEquiv

def tableEquiv : TableIn T ≃ Fin (xSize T) :=
  (Equiv.arrowCongr (tableIndex T) (Equiv.refl _)).trans (bitsEquivFin _)

def payloadBits : Payload T ≃ (Fin (ports T * readLen T) → Bool) :=
  (Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr (bitIndex T) (Equiv.refl _))

def payloadEquiv : Payload T ≃ Fin (uSize T) :=
  (payloadBits T).trans (bitsEquivFin _)

def selectorsEquiv : Selectors T ≃ Fin (sSize T) := vecEquivFin 4 (ports T) (by decide)

def controlEquiv : Control T ≃ Fin (ySize T) :=
  ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr
    ((selectorsEquiv T).prodCongr ((selectorsEquiv T).prodCongr (payloadEquiv T))))).trans
    (prod5Equiv _ _ _ _ _)

def replyEquiv : Reply T ≃ Fin (replySize T) :=
  ((Equiv.refl _).prodCongr ((selectorsEquiv T).prodCongr
    ((payloadEquiv T).prodCongr (payloadEquiv T)))).trans (prod4Equiv _ _ _ _)

def generator (k : Fin (ports T)) : Fin T.nGen :=
  (finProdFinEquiv (m := T.nGen) (n := copies T) |>.symm k).1

def unitRead (z : Seed T) (r : Reg T) (neg : Bool) (s : Selectors T) (x : TableIn T) :
    Payload T :=
  read (fun k => (label z r (generator T k) neg).val + 1) s x

def reply (X D : TableIn T) (c : Control T) : Reply T :=
  (c.1, c.2.2.1, unitRead T c.1 c.2.1 true c.2.2.2.1 D,
    xorPad c.2.2.2.2 (unitRead T c.1 c.2.1 false c.2.2.1 X))

/-- The first input is `(X,D)` and the second `(z,r,S,R,U)`. Only `X`
is observed at receiver 1. Receiver 2 sees `(z,S,D_R,U xor A_S)`. -/
def channel : DetIC2 where
  a1 := xSize T * xSize T
  a2 := ySize T
  b1 := xSize T
  b2 := replySize T
  a1_pos := by unfold xSize; positivity
  a2_pos := by
    have hr : 0 < regSize T := IC.Registry.cardR_pos T _
    unfold ySize sSize uSize
    positivity
  b1_pos := Nat.two_pow_pos _
  b2_pos := by unfold replySize sSize uSize; positivity
  f1 x _ := (finProdFinEquiv.symm x).1
  f2 x y := replyEquiv T (reply T ((tableEquiv T).symm (finProdFinEquiv.symm x).1)
    ((tableEquiv T).symm (finProdFinEquiv.symm x).2) ((controlEquiv T).symm y))

theorem pure_channel : PureZIC (channel T) := fun _ _ _ => rfl

def input (X D : TableIn T) : Fin (channel T).a1 :=
  finProdFinEquiv (tableEquiv T X, tableEquiv T D)

lemma f1_input (X D : TableIn T) (y : Fin (channel T).a2) :
    (channel T).f1 (input T X D) y = tableEquiv T X := by
  simp only [channel, input, Equiv.symm_apply_apply]

lemma f2_input (X D : TableIn T) (c : Control T) :
    (channel T).f2 (input T X D) (controlEquiv T c) = replyEquiv T (reply T X D c) := by
  simp only [channel, input, Equiv.symm_apply_apply]

/-- A private bit of the hidden tape is invisible for `R = 1` and
visible for `R = 0`, so there is no fixed interference partition. -/
theorem projected_channel (hg : 0 < T.nGen) : ProjectedZIC (channel T) := by
  let z : Seed T := ⟨0, Nat.two_pow_pos _⟩
  let r : Reg T := ⟨0, IC.Registry.cardR_pos T _⟩
  let c (a : Fin 4) : Control T := (z, r, fun _ => 0, fun _ => a, fun _ _ => false)
  let X : TableIn T := fun _ => false
  let D : TableIn T := fun p => match p.2 with
    | .inl k => decide (k.1 = 0)
    | .inr _ => false
  have h1 : unitRead T z r true (fun _ => 1) X = unitRead T z r true (fun _ => 1) D := by
    funext i j
    cases j <;> rfl
  have h0 : unitRead T z r true (fun _ => 0) X ≠ unitRead T z r true (fun _ => 0) D := by
    let i : Fin (ports T) := ⟨0, Nat.mul_pos hg (copies_pos T)⟩
    let k : Fin (repeats T * mParam T) := ⟨0, Nat.mul_pos (repeats_pos T) (mParam_pos T)⟩
    intro h
    have he : false = true := congrFun (congrFun h i) (.inl k)
    contradiction
  refine ⟨⟨finProdFinEquiv.symm, fun _ _ => rfl⟩,
    input T X X, input T X D, controlEquiv T (c 1), controlEquiv T (c 0),
    fun j => by rw [f1_input, f1_input], ?_, ?_⟩
  · rw [f2_input, f2_input]
    apply congrArg (replyEquiv T)
    simp only [reply, c, h1]
  · intro hd
    rw [f2_input, f2_input] at hd
    exact h0 (congrArg (fun y : Reply T => y.2.2.1) ((replyEquiv T).injective hd))

theorem not_injective (hg : 0 < T.nGen) : ¬ HasInjectiveInterference2 (channel T) :=
  (projected_channel T hg).not_injective

end Channel

section Effective

open IC.Probe (bitsToNat packBits testBitNat xorBitsNat packBits_eq_bitsToNat
  primrec_nat_pow primrec_testBitNat primrec_xorBitsNat primrec_packBits)

variable (T : SubgroupTestData)

def packedRead (neg : Bool) (z r s x : ℕ) :=
  packBits (ports T * readLen T) fun j =>
    let k := j / readLen T
    let l := IC.Registry.rawLabel T (bParam T) z r (k / copies T) neg + 1
    let a := digitNat 4 s k
    let i := address (mParam T) (repeats T) l a (j % readLen T)
    testBitNat x (k * tableLen T + i)

lemma tableBit (x : Fin (xSize T)) (k : Fin (ports T))
    (j : Pos (mParam T) (wParam T) (repeats T)) :
    (tableEquiv T).symm x (k,j) =
      testBitNat x.val (k.val * tableLen T + (positionIndex _ _ _ j).val) := by
  change testBitNat x.val (finProdFinEquiv (k, positionIndex _ _ _ j)).val = _
  rw [finProdFinEquiv_val]
  rfl

lemma bits_val {A : Type} {k : ℕ} (e : A ≃ (Fin k → Bool)) (x : A) :
    ((e.trans (IC.Probe.bitsEquivFin k)) x).val = bitsToNat (e x) := rfl

lemma payload_val (u : Payload T) :
    (payloadEquiv T u).val = bitsToNat (payloadBits T u) :=
  bits_val (payloadBits T) u

set_option maxHeartbeats 800000 in
lemma packedRead_eq (neg : Bool) (z : Seed T) (r : Reg T)
    (s : Fin (sSize T)) (x : Fin (xSize T)) :
    packedRead T neg z r s x =
      (payloadEquiv T (unitRead T z r neg ((selectorsEquiv T).symm s)
        ((tableEquiv T).symm x))).val := by
  unfold packedRead
  refine (packBits_eq_bitsToNat _ _).trans (Eq.trans ?_ (payload_val T _).symm)
  apply congrArg (@bitsToNat (ports T * readLen T))
  funext j
  let k := ((bitIndex T).symm j).1
  let a := ((selectorsEquiv T).symm s) k
  let l := (label z r (generator T k) neg).val + 1
  let i := ((bitIndex T).symm j).2
  have hi : (slotIndex _ _ _ i).val = j.val % readLen T := by
    let p : Fin (ports T) × Fin (readLen T) := finProdFinEquiv.symm j
    exact congrArg Fin.val ((slotIndex (mParam T) (wParam T) (repeats T)).apply_symm_apply p.2)
  change _ = (tableEquiv T).symm x (k, position l a i)
  rw [tableBit, ← address_eq, hi]
  rfl

lemma payload_xor (u a : Payload T) :
    xorBitsNat (ports T * readLen T) (payloadEquiv T u).val (payloadEquiv T a).val =
      (payloadEquiv T (xorPad u a)).val := by
  have he : IC.Probe.xorBits (payloadBits T u) (payloadBits T a) =
      payloadBits T (xorPad u a) := by funext j; rfl
  rw [payload_val, payload_val, payload_val, IC.Probe.xorBitsNat_eq, he]

def rawTable (xy : ℕ × ℕ) : ℕ × ℕ :=
  let X := xy.1 / xSize T
  let D := xy.1 % xSize T
  let k := sSize T * uSize T
  let k' := sSize T * k
  let k'' := regSize T * k'
  let z := xy.2 / k''
  let r := xy.2 % k'' / k'
  let S := xy.2 % k'' % k' / k
  let R := xy.2 % k'' % k' % k / uSize T
  let U := xy.2 % k'' % k' % k % uSize T
  let d := packedRead T true z r R D
  let a := packedRead T false z r S X
  (X, z * (sSize T * (uSize T * uSize T)) +
    (S * (uSize T * uSize T) + (d * uSize T + xorBitsNat (ports T * readLen T) U a)))

lemma reply_val (y : Reply T) :
    (replyEquiv T y).val = y.1.val * (sSize T * (uSize T * uSize T)) +
      ((selectorsEquiv T y.2.1).val * (uSize T * uSize T) +
       ((payloadEquiv T y.2.2.1).val * uSize T + (payloadEquiv T y.2.2.2).val)) := by
  change (finProdFinEquiv (y.1, finProdFinEquiv (selectorsEquiv T y.2.1,
    finProdFinEquiv (payloadEquiv T y.2.2.1, payloadEquiv T y.2.2.2)))).val = _
  simp only [finProdFinEquiv_val]

set_option maxHeartbeats 800000 in
lemma rawTable_eq (x : Fin (channel T).a1) (y : Fin (channel T).a2) :
    rawTable T (x.val,y.val) = (((channel T).f1 x y).val, ((channel T).f2 x y).val) := by
  let v := (prod5Equiv (2 ^ bParam T) (regSize T) (sSize T) (sSize T) (uSize T)).symm y
  let z := v.1
  let r := v.2.1
  let s := v.2.2.1
  let a := v.2.2.2.1
  let u := v.2.2.2.2
  let X : Fin (xSize T) := (finProdFinEquiv.symm x).1
  let D : Fin (xSize T) := (finProdFinEquiv.symm x).2
  let S := (selectorsEquiv T).symm s
  let R := (selectorsEquiv T).symm a
  let U := (payloadEquiv T).symm u
  have hd := packedRead_eq T true z r a D
  have ha := packedRead_eq T false z r s X
  have hu : payloadEquiv T U = u := (payloadEquiv T).apply_symm_apply _
  have hs : selectorsEquiv T S = s := (selectorsEquiv T).apply_symm_apply _
  refine Prod.ext rfl ?_
  change z.val * (sSize T * (uSize T * uSize T)) +
      (s.val * (uSize T * uSize T) +
       (packedRead T true z r a D * uSize T +
        xorBitsNat (ports T * readLen T) u (packedRead T false z r s X))) =
    (replyEquiv T (reply T ((tableEquiv T).symm X) ((tableEquiv T).symm D)
      (z, r, S, R, U))).val
  rw [hd, ha, reply_val]
  simp only [reply, hs, ← payload_xor, hu]
  rfl

open Primrec

lemma pr_copies : Primrec copies := nat_mul.comp
  (nat_add.comp (const 1) (nat_mul.comp (const 2) primrec_LParam)) primrec_epsDen

lemma pr_repeats : Primrec repeats :=
  nat_mul.comp (nat_mul.comp (const 8) (nat_add.comp (const 4) primrec_LParam)) primrec_alphaInv

lemma pr_ports : Primrec ports := nat_mul.comp primrec_nGen pr_copies

lemma pr_tableLen : Primrec tableLen := nat_mul.comp pr_repeats
  (nat_add.comp (nat_mul.comp (const 4) primrec_mParam) (nat_mul.comp (const 2) primrec_wParam))

lemma pr_readLen : Primrec readLen :=
  nat_mul.comp pr_repeats (nat_add.comp primrec_mParam primrec_wParam)

lemma pr_target : Primrec target := nat_add.comp (nat_mul.comp pr_ports pr_tableLen)
  (nat_add.comp primrec_bParam (nat_mul.comp pr_ports (nat_add.comp (const 2) pr_readLen)))

lemma pr_xSize : Primrec xSize := primrec_nat_pow.comp (const 2) (nat_mul.comp pr_ports pr_tableLen)
lemma pr_uSize : Primrec uSize := primrec_nat_pow.comp (const 2) (nat_mul.comp pr_ports pr_readLen)
lemma pr_sSize : Primrec sSize := primrec_nat_pow.comp (const 4) pr_ports
lemma pr_regSize : Primrec regSize := IC.Registry.primrec_cardR.comp Primrec.id primrec_bParam

lemma pr_ySize : Primrec ySize := nat_mul.comp (primrec_nat_pow.comp (const 2) primrec_bParam)
  (nat_mul.comp pr_regSize (nat_mul.comp pr_sSize (nat_mul.comp pr_sSize pr_uSize)))

lemma pr_replySize : Primrec replySize :=
  nat_mul.comp (primrec_nat_pow.comp (const 2) primrec_bParam)
    (nat_mul.comp pr_sSize (nat_mul.comp pr_uSize pr_uSize))

variable {A : Type} [Primcodable A]

lemma pr_address {m J l a k : A → ℕ} (hm : Primrec m) (hJ : Primrec J)
    (hl : Primrec l) (ha : Primrec a) (hk : Primrec k) :
    Primrec fun x => address (m x) (J x) (l x) (a x) (k x) := by
  have h := nat_mul.comp hJ hm
  have hr := nat_sub.comp hk h
  exact Primrec.ite (nat_lt.comp hk h) (nat_add.comp (nat_mul.comp ha h) hk)
    (nat_add.comp (nat_mul.comp (const 4) h) (nat_add.comp (nat_mul.comp hr (const 2))
      (Primrec.ite (nat_lt.comp hr (nat_mul.comp hJ hl))
        (IC.Probe.primrec_pairId1Nat.comp ha) (IC.Probe.primrec_pairId2Nat.comp ha))))

lemma pr_packedRead (neg : Bool) {t : A → SubgroupTestData} {z r s x : A → ℕ}
    (ht : Primrec t) (hz : Primrec z) (hr : Primrec r) (hs : Primrec s) (hx : Primrec x) :
    Primrec fun a => packedRead (t a) neg (z a) (r a) (s a) (x a) := by
  have h := ht.comp (Primrec.fst (β := ℕ))
  have hw := pr_readLen.comp h
  have hk := nat_div.comp Primrec.snd hw
  have hl := IC.Registry.primrec_rawLabel neg h (primrec_bParam.comp h)
    (hz.comp Primrec.fst) (hr.comp Primrec.fst) (nat_div.comp hk (pr_copies.comp h))
  have ha := primrec_digitNat (const 4) (hs.comp Primrec.fst) hk
  have hi := pr_address (primrec_mParam.comp h) (pr_repeats.comp h)
    (nat_add.comp hl (const 1)) ha (nat_mod.comp Primrec.snd hw)
  exact primrec_packBits ((nat_mul.comp pr_ports pr_readLen).comp ht)
    (primrec_testBitNat.comp (hx.comp Primrec.fst)
      (nat_add.comp (nat_mul.comp hk (pr_tableLen.comp h)) hi)).to₂

lemma pr_rawTable : Primrec₂ rawTable := by
  let A := SubgroupTestData × ℕ × ℕ
  have ht : Primrec (fun p : A => p.1) := Primrec.fst
  have hx : Primrec (fun p : A => p.2.1) := Primrec.fst.comp Primrec.snd
  have hy : Primrec (fun p : A => p.2.2) := Primrec.snd.comp Primrec.snd
  have hX := nat_div.comp hx (pr_xSize.comp ht)
  have hD := nat_mod.comp hx (pr_xSize.comp ht)
  have hs := pr_sSize.comp ht
  have hu := pr_uSize.comp ht
  have hk := nat_mul.comp hs hu
  have hk' := nat_mul.comp hs hk
  have hk'' := nat_mul.comp (pr_regSize.comp ht) hk'
  have hz := nat_div.comp hy hk''
  have hv := nat_mod.comp hy hk''
  have hr := nat_div.comp hv hk'
  have hv' := nat_mod.comp hv hk'
  have hS := nat_div.comp hv' hk
  have hv'' := nat_mod.comp hv' hk
  have hR := nat_div.comp hv'' hu
  have hU := nat_mod.comp hv'' hu
  have hd := pr_packedRead true ht hz hr hR hD
  have ha := pr_packedRead false ht hz hr hS hX
  have hxor := primrec_xorBitsNat ((nat_mul.comp pr_ports pr_readLen).comp ht) hU ha
  have hsq := nat_mul.comp hu hu
  exact (hX.pair (nat_add.comp (nat_mul.comp hz (nat_mul.comp hs hsq))
    (nat_add.comp (nat_mul.comp hS hsq) (nat_add.comp (nat_mul.comp hd hu) hxor)))).to₂

theorem primrec_channel : Primrec channel :=
  DetIC2.primrec_of_table channel ((nat_mul.comp pr_xSize pr_xSize).pair
    (pr_ySize.pair (pr_xSize.pair pr_replySize))) pr_rawTable rawTable_eq

theorem computable_channel : Computable channel := primrec_channel.to_comp

end Effective

section Blocks

variable (T : SubgroupTestData) (n : ℕ)

def portEquiv : Fin n × Fin (ports T) ≃ Port T n × Fin (copies T) :=
  ((Equiv.refl _).prodCongr finProdFinEquiv.symm).trans (Equiv.prodAssoc _ _ _).symm

def blockIndex : Fin (n * ports T) ≃ Port T n × Fin (copies T) :=
  finProdFinEquiv.symm.trans (portEquiv T n)

def flat {A : Type} {n k : ℕ} (f : Fin n → Fin k → A) (i : Fin (n * k)) :=
  f (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

lemma flat_injective {A : Type} {n k : ℕ} : Function.Injective (@flat A n k) := by
  intro x y h
  funext t i
  simpa only [flat, Equiv.symm_apply_apply] using congrFun h (finProdFinEquiv (t,i))

def unpack1 (y : Fin n → Fin (xSize T)) : Tables T (n * ports T) :=
  fun p => flat (fun t i j => (tableEquiv T).symm (y t) (i,j)) p.1 p.2

lemma unpack1_injective : Function.Injective (unpack1 T n) := by
  intro x y h
  funext t
  apply (tableEquiv T).symm.injective
  funext ⟨i,j⟩
  simpa only [unpack1, flat, Equiv.symm_apply_apply] using congrFun h (finProdFinEquiv (t,i),j)

def unpack2 (y : Fin n → Fin (replySize T)) :=
  let v := fun t => (replyEquiv T).symm (y t)
  (fun t => (v t).1, flat (fun t => (v t).2.1),
    flat (fun t => (v t).2.2.1), flat (fun t => (v t).2.2.2))

lemma unpack2_injective : Function.Injective (unpack2 T n) := by
  intro x y h
  simp only [unpack2, Prod.mk.injEq, flat_injective.eq_iff] at h
  funext t
  apply (replyEquiv T).symm.injective
  exact Prod.ext (congrFun h.1 t) (Prod.ext (congrFun h.2.1 t)
    (Prod.ext (congrFun h.2.2.1 t) (congrFun h.2.2.2 t)))

lemma info_injective {Ω A B C : Type} [Fintype Ω] {f : B → C}
    (hf : Function.Injective f) (X : Ω → A) (Y : Ω → B) :
    info X (fun i => f (Y i)) = info X Y := by
  unfold info condH
  rw [H_congr (fun i => f (Y i)) Y (fun _ _ => hf.eq_iff),
    H_congr (fun i => (f (Y i), X i)) (fun i => (Y i, X i))
      (fun _ _ => by simp only [Prod.mk.injEq, hf.eq_iff])]

variable {T n}

set_option maxHeartbeats 800000 in
/-- Every block code, including non-injective encoders, induces exactly
the independent-user information experiment of `no_information`. -/
theorem block_bounds {M1 M2 : ℕ} (hn : 0 < n) (C : ICCode (channel T) n M1 M2) :
    blockInfo C ≤ n * (target T : ℝ) ∧
      (K2.FA.WellFormed T → (∀ σ, (1 : ℝ) / 2 ≤ 1 - T.value σ) →
        blockInfo C ≤ n * ((target T : ℝ) - epsReal T)) := by
  have : Nonempty (Fin M1) := Fin.pos_iff_nonempty.mp C.M1_pos
  have : Nonempty (Fin M2) := Fin.pos_iff_nonempty.mp C.M2_pos
  let X := fun i => unpack1 T n (fun t => (finProdFinEquiv.symm (C.enc1 i t)).1)
  let D := fun i => unpack1 T n (fun t => (finProdFinEquiv.symm (C.enc1 i t)).2)
  let v := fun j t => (controlEquiv T).symm (C.enc2 j t)
  let Z := fun j t => (v j t).1
  let r := fun j t => (v j t).2.1
  let S := fun j => flat (fun t => (v j t).2.2.1)
  let R := fun j => flat (fun t => (v j t).2.2.2.1)
  let U := fun j => flat (fun t => (v j t).2.2.2.2)
  let π := blockIndex T n
  have h1 : H (fun p : Fin M2 × Fin M1 => C.out1 p.2 p.1) = H X := by
    rw [← H_equiv (Equiv.prodComm (Fin M1) (Fin M2))]
    refine (H_congr _ (fun p : Fin M1 × Fin M2 => X p.1) ?_).trans (H_fst X)
    intro i j
    exact (unpack1_injective T n).eq_iff.symm
  have h2 : (fun p : Fin M2 × Fin M1 => unpack2 T n (C.out2 p.2 p.1)) =
      output X D Z S R U (negPos π Z r false) (negPos π Z r true) := by
    simp only [unpack2, ICCode.out2, channel, Equiv.symm_apply_apply]
    rfl
  have hi := info_injective (unpack2_injective T n) Prod.fst
    (fun p : Fin M2 × Fin M1 => C.out2 p.2 p.1)
  rw [h2] at hi
  have hb := add_le_add h1.le hi.ge
  exact ⟨hb.trans (information_le_target π X D Z r S R U),
    fun hw hno => hb.trans (no_information hw hn hno π X D Z r S R U)⟩

theorem finite_converse (T : SubgroupTestData) : FiniteConverse (channel T) (target T) :=
  fun _ _ _ hn C => (code_bound C).trans (block_bounds hn C).1

theorem no_finite_converse (hw : K2.FA.WellFormed T) (hno : ∀ σ, (1 : ℝ) / 2 ≤ 1 - T.value σ) :
    FiniteConverse (channel T) ((target T : ℝ) - epsReal T) :=
  fun _ _ _ hn C => (code_bound C).trans ((block_bounds hn C).2 hw hno)

theorem no_capacity (hw : K2.FA.WellFormed T) (hno : ∀ σ, (1 : ℝ) / 2 ≤ 1 - T.value σ) :
    ICSumCapacity (channel T) ≤ (target T : ℝ) - epsReal T :=
  FiniteConverse.capacity_le (no_finite_converse hw hno)

end Blocks

section Completeness

variable (T : SubgroupTestData) (n : ℕ)

def msg1Equiv : Fin (2 ^ (n * (ports T * tableLen T))) ≃ (Fin n → TableIn T) :=
  (Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_congr (tableEquiv T), Fintype.card_fin, xSize, ← pow_mul, mul_comm n])).symm

abbrev Letter2 := Seed T × Selectors T × Payload T

lemma msg2_size (b p r n : ℕ) :
    (2 ^ b * (2 ^ (2 * p) * 2 ^ (p * r))) ^ n = 2 ^ (n * (b + p * (2 + r))) := by
  rw [← pow_add, ← pow_add, ← pow_mul, Nat.mul_add p, Nat.mul_comm 2 p, Nat.mul_comm _ n]

def msg2Equiv : Fin (2 ^ (n * (bParam T + ports T * (2 + readLen T)))) ≃
    (Fin n → Letter2 T) :=
  (Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_fin, card_word, card_readout]
    exact msg2_size (bParam T) (ports T) (readLen T) n)).symm

variable {T n}

lemma replicated_agreement (σ : FiniteAction T.nGen) (hy : K2.FA.Perfect T σ) :
    ∃ (P : Equiv.Perm (Fin σ.N × Fin (ports T))) (r : Challenges T σ.N → RegistryWord T σ.N),
      ∀ z t k, label (z (P (t,k)).1) (r z (P (t,k)).1) (generator T (P (t,k)).2) true =
        label (z t) (r z t) (generator T k) false := by
  obtain ⟨M, h⟩ := IC.Registry.yes_all_agree σ hy (bParam T)
  choose r hr using h
  let e := portEquiv T σ.N
  let P := (e.trans (M.prodCongr (Equiv.refl _))).trans e.symm
  refine ⟨P, r, fun z t k => ?_⟩
  have he : (e (P (t,k))).1 = M (e (t,k)).1 := by simp [P]
  change labels z (r z) true (e (P (t,k))).1 = labels z (r z) false (e (t,k)).1
  rw [he, hr]

set_option maxHeartbeats 800000 in
/-- A perfect action determines a single public permutation. User 1
permutes its own tables; user 2 independently permutes its selectors.
The receiver undoes the permutation on the negative reads before XOR. -/
theorem yes_code (σ : FiniteAction T.nGen) (hy : K2.FA.Perfect T σ) :
    HasFiniteZeroErrorPow2Code (channel T) (ports T * tableLen T)
      (bParam T + ports T * (2 + readLen T)) := by
  obtain ⟨P, r, hr⟩ := replicated_agreement σ hy
  let X := msg1Equiv T σ.N
  let V := msg2Equiv T σ.N
  let Z := fun j t => (V j t).1
  let S := fun j t => (V j t).2.1
  let U := fun j t => (V j t).2.2
  let D := fun i t (p : Fin (ports T) × Pos (mParam T) (wParam T) (repeats T)) =>
    X i (P.symm (t,p.1)).1 ((P.symm (t,p.1)).2, p.2)
  let R := fun j t k => S j (P.symm (t,k)).1 (P.symm (t,k)).2
  let C : ICCode (channel T) σ.N (2 ^ (σ.N * (ports T * tableLen T)))
      (2 ^ (σ.N * (bParam T + ports T * (2 + readLen T)))) := {
    enc1 := fun i t => input T (X i t) (D i t)
    enc2 := fun j t => controlEquiv T (Z j t, r (Z j) t, S j t, R j t, U j t)
    dec1 := fun y => X.symm (fun t => (tableEquiv T).symm (y t))
    dec2 := fun y =>
      let a := fun t => (replyEquiv T).symm (y t)
      V.symm fun t => ((a t).1, (a t).2.1, fun k b =>
        Bool.xor ((a t).2.2.2 k b) ((a (P (t,k)).1).2.2.1 (P (t,k)).2 b)) }
  refine ⟨σ.N, C, σ.N_pos, fun i j => ?_⟩
  have hread (t : Fin σ.N) (k : Fin (ports T)) :
      unitRead T (Z j (P (t,k)).1) (r (Z j) (P (t,k)).1) true
        (R j (P (t,k)).1) (D i (P (t,k)).1) (P (t,k)).2 =
      unitRead T (Z j t) (r (Z j) t) false (S j t) (X i t) k := by
    unfold unitRead Relay.Budget.read
    simp only [hr, R, D, Prod.mk.eta, Equiv.symm_apply_apply]
  dsimp only [ICCode.Correct, C, ICCode.out1, ICCode.out2]
  constructor
  · apply (Equiv.symm_apply_eq _).mpr
    funext t
    simp only [channel, input, Equiv.symm_apply_apply]
  · apply (Equiv.symm_apply_eq _).mpr
    funext t
    simp only [f2_input, Equiv.symm_apply_apply]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext k b
    simp only [reply, hread]
    change Bool.xor (Bool.xor (U j t k b) _) _ = U j t k b
    simp

theorem yes_capacity (h : ∃ σ, K2.FA.Perfect T σ) :
    (target T : ℝ) ≤ ICZeroErrorSumCapacity (channel T) := by
  obtain ⟨σ, hy⟩ := h
  exact (yes_code σ hy).sum_le_icZeroErrorSumCapacity

theorem yes_capacities (h : ∃ σ, K2.FA.Perfect T σ) :
    ICZeroErrorSumCapacity (channel T) = target T ∧ ICSumCapacity (channel T) = target T := by
  have hu := FiniteConverse.capacity_le (finite_converse T)
  have hz := icZeroErrorSumCapacity_le_icSumCapacity (channel T)
  exact ⟨le_antisymm (hz.trans hu) (yes_capacity h), le_antisymm hu ((yes_capacity h).trans hz)⟩

end Completeness

section Reduction

open Nat.Partrec (Code)

lemma grouped_zero_rate {W : DetIC2} {r s : ℕ} (hc : HasFiniteZeroErrorPow2Code W r s)
    (t : ℕ) : ((t * (r + s) : ℕ) : ℝ) ∈ ICZeroErrorSumRates (W.group t) := by
  obtain ⟨n, C, hn, hz⟩ := hc
  refine ⟨n, _, _, C.parPow t, hn, (C.parPow t).M1_pos, (C.parPow t).M2_pos,
    C.zeroError_parPow t hz, ?_⟩
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Nat.cast_mul, Nat.cast_add]
  rw [Real.logb_self_eq_one (by norm_num)]
  field_simp

/-- One compiler for both the accuracy and the machine. The benchmark
is attained by a finite zero-error code on YES; the amplified NO bound
applies to every block length, not just a capacity supremum. -/
theorem finite_halting_gap :
    ∃ f : ℕ → Code → DetIC2 × ℕ, Computable₂ f ∧ ∀ m c,
      let W := (f m c).1
      let B : ℝ := (f m c).2
      ProjectedZIC W ∧ FiniteConverse W B ∧
        (K2.HaltsOnEmptyInput c → B ∈ ICZeroErrorSumRates W) ∧
        (¬ K2.HaltsOnEmptyInput c → FiniteConverse W (B - (2 * m + 1))) := by
  obtain ⟨g, hg, h⟩ := K2.FA.of_tailored_wellFormed TailoredGameValue.tailored_halting_reduction
  let t (m : ℕ) (c : Code) := (2 * m + 1) * epsDen (g c)
  have ht : Computable (fun a : ℕ × Code => t a.1 a.2) :=
    Primrec.nat_mul.to_comp.comp
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst)).to_comp
      ((computable_epsDen.comp hg).comp Computable.snd)
  refine ⟨fun m c => ((channel (g c)).group (t m c), t m c * target (g c)), ?_, ?_⟩
  · exact (DetIC2.computable₂_group.comp ((computable_channel.comp hg).comp Computable.snd) ht).pair
      (Primrec.nat_mul.to_comp.comp ht ((pr_target.to_comp.comp hg).comp Computable.snd))
  intro m c
  obtain ⟨hw, hy, hn⟩ := h c
  have ht0 : 0 < t m c := Nat.mul_pos (by omega) (epsDen_pos _)
  refine ⟨(projected_channel _ hw.nGen_pos).group ht0, ?_, fun hh => ?_, fun hh => ?_⟩
  · rw [Nat.cast_mul]
    exact FiniteConverse.group (finite_converse _) ht0
  · obtain ⟨σ, hσ⟩ := hy hh
    exact grouped_zero_rate (yes_code σ hσ) _
  · have he : (t m c : ℝ) * epsReal (g c) = 2 * (m : ℝ) + 1 := by
      have hd : (epsDen (g c) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (epsDen_pos (g c)).ne'
      unfold t epsReal epsNum
      push_cast
      field_simp
    rw [Nat.cast_mul (t m c) (target (g c)), ← he, ← mul_sub]
    exact FiniteConverse.group (no_finite_converse hw (hn hh)) ht0

theorem projected_halting_gap (m : ℕ) :
    ∃ (W : Code → DetIC2) (B : Code → ℕ), Computable W ∧ Computable B ∧
      ∀ c, ProjectedZIC (W c) ∧
        (K2.HaltsOnEmptyInput c → (B c : ℝ) ∈ ICZeroErrorSumRates (W c)) ∧
        (¬ K2.HaltsOnEmptyInput c → ICSumCapacity (W c) ≤ (B c : ℝ) - (2 * m + 1)) := by
  obtain ⟨f, hf, h⟩ := finite_halting_gap
  have hc := hf.comp (Computable.const m) Computable.id
  refine ⟨fun c => (f m c).1, fun c => (f m c).2, Computable.fst.comp hc,
    Computable.snd.comp hc, fun c => ?_⟩
  obtain ⟨hp, _, hy, hn⟩ := h m c
  exact ⟨hp, hy, fun hh => FiniteConverse.capacity_le (hn hh)⟩

theorem halting_gap (m : ℕ) :
    ∃ (W : Code → DetIC2) (B : Code → ℕ), Computable W ∧ Computable B ∧
      ∀ c, PureZIC (W c) ∧ ¬ IsElGamalCostaInjective (W c) ∧
        (K2.HaltsOnEmptyInput c → (B c : ℝ) ≤ ICZeroErrorSumCapacity (W c)) ∧
        (¬ K2.HaltsOnEmptyInput c → ICSumCapacity (W c) ≤ (B c : ℝ) - (2 * m + 1)) := by
  obtain ⟨W, B, hW, hB, h⟩ := projected_halting_gap m
  refine ⟨W, B, hW, hB, fun c => ?_⟩
  obtain ⟨hp, hy, hn⟩ := h c
  exact ⟨hp.pure, hp.not_elGamalCosta, fun hh =>
    le_csSup (icZeroErrorSumCapacity_bddAbove _) (hy hh), hn⟩

/-- The estimator may diverge off the promise. Its values on the promise
must encode rational approximations to the operational functional. -/
def Hard (Φ : DetIC2 → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ¬ ∃ f : DetIC2 →. ℕ, Partrec f ∧
    ∀ W, PureZIC W → ¬ IsElGamalCostaInjective W →
      ∃ q : ICRat, Encodable.encode q ∈ f W ∧ |q.toReal - Φ W| ≤ ε

/-- Even on the projection subclass, no partial algorithm can return a
number anywhere between the two operational sums, up to fixed slack. -/
theorem no_projected_estimator :
    ∀ ε : ℝ, 0 < ε → ¬ ∃ f : DetIC2 →. ℕ, Partrec f ∧
      ∀ W, ProjectedZIC W → ∃ q : ICRat, Encodable.encode q ∈ f W ∧
        ICZeroErrorSumCapacity W - ε ≤ q.toReal ∧ q.toReal ≤ ICSumCapacity W + ε := by
  rintro ε _ ⟨f, hf, hap⟩
  let m := Nat.ceil ε
  have hm : ε ≤ (m : ℝ) := Nat.le_ceil ε
  obtain ⟨W, B, hW, hB, hs⟩ := projected_halting_gap m
  choose q hq he using fun c => hap (W c) (hs c).1
  have hc : Computable q := Computable.encode_iff.mp ((hf.comp hW).of_eq_tot hq)
  let r := fun c => K2.RatRep.equivTriple.symm (q c)
  have hr : Computable r :=
    (Primrec.of_equiv_symm (e := K2.RatRep.equivTriple)).to_comp.comp hc
  let d := fun c => ((r c).add (K2.RatRep.ofNat m)).geNatSubHalf (B c)
  have hd : Computable d := K2.RatRep.primrec₂_geNatSubHalf.to_comp.comp
    (K2.RatRep.primrec₂_add.to_comp.comp hr (Computable.const _)) hB
  have hd' : ComputablePred (fun c => d c = true) :=
    Computable.computablePred (hd.of_eq fun c => by cases d c <;> rfl)
  apply ComputablePred.halting_problem 0
  refine hd'.of_eq fun c => ?_
  simp only [d, K2.RatRep.geNatSubHalf_eq_true_iff,
    K2.RatRep.toReal_add, K2.RatRep.toReal_ofNat]
  have hr' : (r c).toReal = (q c).toReal := rfl
  obtain ⟨hl, hu⟩ := he c
  constructor
  · intro h
    by_contra hn
    linarith only [hr', h, hu, hm, (hs c).2.2 hn]
  · intro h
    have hb : (B c : ℝ) ≤ ICZeroErrorSumCapacity (W c) :=
      le_csSup (icZeroErrorSumCapacity_bddAbove _) ((hs c).2.1 h)
    linarith only [hr', hl, hm, hb]

theorem hard (Φ : DetIC2 → ℝ) (lo : ∀ W, ICZeroErrorSumCapacity W ≤ Φ W)
    (hi : ∀ W, Φ W ≤ ICSumCapacity W) : Hard Φ := by
  rintro ε hε ⟨f, hf, hap⟩
  refine no_projected_estimator ε hε ⟨f, hf, fun W hp => ?_⟩
  obtain ⟨q, hq, he⟩ := hap W hp.pure hp.not_elGamalCosta
  obtain ⟨hl, hu⟩ := abs_le.mp he
  exact ⟨q, hq, by linarith only [hl, lo W], by linarith only [hu, hi W]⟩

theorem Hard.no_computable {Φ : DetIC2 → ℝ} (h : Hard Φ) :
    ∀ ε : ℝ, 0 < ε → ¬ ∃ f : DetIC2 → ICRat, Computable f ∧
      ∀ W, PureZIC W → ¬ IsElGamalCostaInjective W → |(f W).toReal - Φ W| ≤ ε := by
  rintro ε hε ⟨f, hf, ha⟩
  exact h ε hε ⟨_, (Computable.encode.comp hf).partrec,
    fun W hp hn => ⟨f W, by simp, ha W hp hn⟩⟩

/-- The same promise, printed as a full table of rational transition
probabilities. All entries are zero or one, including for zero error. -/
def NoRationalProgram (Φ : RatDMIC2 → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ¬ ∃ p : Code, ∀ W, PureZIC W → ¬ IsElGamalCostaInjective W →
    ∃ q : ICRat, Encodable.encode q ∈ p.eval (Encodable.encode W.toRatDMIC2.toRaw) ∧
      |q.toReal - Φ W.toRatDMIC2| ≤ ε

theorem partrec_rational_eval (p : Code) :
    Partrec (fun W : DetIC2 => p.eval (Encodable.encode W.toRatDMIC2.toRaw)) :=
  Code.eval_part.comp (Computable.const p)
    (Computable.encode.comp (RatDMIC2.primrec_toRaw.comp DetIC2.primrec_toRatDMIC2).to_comp)

theorem Hard.no_program {Φ : DetIC2 → ℝ} (h : Hard Φ) (Ψ : RatDMIC2 → ℝ)
    (he : ∀ W : DetIC2, Ψ W.toRatDMIC2 = Φ W) : NoRationalProgram Ψ := by
  rintro ε hε ⟨p, hp⟩
  refine h ε hε ⟨_, partrec_rational_eval p, fun W hW hn => ?_⟩
  rw [← he W]
  exact hp W hW hn

theorem hard_sum : Hard ICSumCapacity :=
  hard _ icZeroErrorSumCapacity_le_icSumCapacity (fun _ => le_rfl)

theorem hard_zero : Hard ICZeroErrorSumCapacity :=
  hard _ (fun _ => le_rfl) icZeroErrorSumCapacity_le_icSumCapacity

end Reduction

#print axioms ProjectedZIC.group
#print axioms ProjectedZIC.first_marginal
#print axioms toy_projected
#print axioms toy_sanity
#print axioms toy_capacities
#print axioms toy_rational
#print axioms projected_channel
#print axioms not_injective
#print axioms weighted_shearer
#print axioms read_entropy_change
#print axioms two_stage_shearer
#print axioms shearer_deficit
#print axioms near_capacity
#print axioms alignment
#print axioms FiniteConverse.group
#print axioms FiniteConverse.zero_error
#print axioms finite_converse
#print axioms no_finite_converse
#print axioms no_capacity
#print axioms yes_capacity
#print axioms yes_capacities
#print axioms computable_channel
#print axioms finite_halting_gap
#print axioms projected_halting_gap
#print axioms halting_gap
#print axioms no_projected_estimator

end ZIC

/-- No fixed additive accuracy is computable for vanishing average joint
error, even restricted to pure non-El-Gamal-Costa deterministic tables. -/
theorem pureZIC_sum_capacity_uncomputable :
    ∀ ε : ℝ, 0 < ε → ¬ ∃ f : DetIC2 → ICRat, Computable f ∧
      ∀ W, PureZIC W → ¬ IsElGamalCostaInjective W →
        |(f W).toReal - ICSumCapacity W| ≤ ε :=
  ZIC.hard_sum.no_computable

/-- The unweighted zero-error sum has the same obstruction on deterministic tables. -/
theorem pureZIC_zero_error_uncomputable :
    ∀ ε : ℝ, 0 < ε → ¬ ∃ f : DetIC2 → ICRat, Computable f ∧
      ∀ W, PureZIC W → ¬ IsElGamalCostaInjective W →
        |(f W).toReal - ICZeroErrorSumCapacity W| ≤ ε :=
  ZIC.hard_zero.no_computable

theorem pureZIC_rational_programs :
    ZIC.NoRationalProgram DMICSumCapacity ∧ ZIC.NoRationalProgram DMICZeroErrorSumCapacity :=
  ⟨ZIC.hard_sum.no_program _ dmicSumCapacity_toRatDMIC2,
    ZIC.hard_zero.no_program _ dmicZeroErrorSumCapacity_toRatDMIC2⟩

/-- On raw zero-one transition tables the algorithm need only work on
projections, and may choose a different intermediate value on each input. -/
theorem pureZIC_projected_rational_no_program :
    ∀ ε : ℝ, 0 < ε → ¬ ∃ p : Nat.Partrec.Code, ∀ W, ProjectedZIC W →
      ∃ q : ICRat, Encodable.encode q ∈ p.eval (Encodable.encode W.toRatDMIC2.toRaw) ∧
        DMICZeroErrorSumCapacity W.toRatDMIC2 - ε ≤ q.toReal ∧
        q.toReal ≤ DMICSumCapacity W.toRatDMIC2 + ε := by
  rintro ε hε ⟨p, hp⟩
  simp only [dmicZeroErrorSumCapacity_toRatDMIC2, dmicSumCapacity_toRatDMIC2] at hp
  exact ZIC.no_projected_estimator ε hε ⟨_, ZIC.partrec_rational_eval p, hp⟩

#print axioms pureZIC_sum_capacity_uncomputable
#print axioms pureZIC_zero_error_uncomputable
#print axioms pureZIC_rational_programs
#print axioms pureZIC_projected_rational_no_program

end ExtraChannels
