module

public import K2.Catalogue.Source
public import K2.Catalogue.Game
public import K2.FourierPFR
public import K2.FourierField

@[expose] public section

/-! Broadcast core, §5. All rectangle sums use the original graph normalization.
The indices of a retained cell are never averaged before imposing its mask. -/

open Finset

noncomputable section
namespace K2.PartitionSum

section Greedy

variable {X C : Type*}

/-- The identity for every test function is the disjoint-cover invariant,
including multiplicities (test with the delta function of any row). -/
structure Greedy (A : Finset X) (ok : C → Finset X → Prop) where
  rem : Finset X
  saved : Finset (Finset X × C)
  left : rem ⊆ A
  good : ∀ p ∈ saved, p.1 ⊆ A ∧ ok p.2 p.1
  maximal : ∀ D ⊆ rem, ∀ c, ¬ok c D
  split : ∀ f : X → ℝ, ∑ x ∈ A, f x =
    (∑ x ∈ rem, f x) + ∑ p ∈ saved, ∑ x ∈ p.1, f x

theorem greedy_exists (A : Finset X) (ok : C → Finset X → Prop)
    (live : ∀ c D, ok c D → D.Nonempty) : Nonempty (Greedy A ok) := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : ∃ D ⊆ A, ∃ c, ok c D
    · obtain ⟨D, hD, c, hc⟩ := h
      obtain ⟨P⟩ := ih (A \ D) (sdiff_ssubset hD (live c D hc))
      have fresh : (D,c) ∉ P.saved := by
        intro hp
        obtain ⟨x,hx⟩ := live c D hc
        exact (mem_sdiff.mp ((P.good _ hp).1 hx)).2 hx
      refine ⟨⟨P.rem, insert (D,c) P.saved, P.left.trans sdiff_subset, ?_,
        P.maximal, ?_⟩⟩
      · intro p hp
        rcases mem_insert.mp hp with rfl | h'
        · exact ⟨hD,hc⟩
        · exact ⟨(P.good _ h').1.trans sdiff_subset, (P.good _ h').2⟩
      · intro f
        rw [← sum_sdiff hD, P.split f, sum_insert fresh]
        dsimp
        ring
    · exact ⟨⟨A, ∅, Subset.rfl, by simp, fun D hd c hc => h ⟨D,hd,c,hc⟩, by simp⟩⟩

/-- `coarse` takes only the graph, the family of *all* charts, and the
absolute cutoff. In particular this choice can be shared by every label. -/
def coarse (A : Finset X) (affine : C → Finset X → Prop) {δ : ℝ} (hδ : 0 < δ) :
    Greedy A (fun c D => affine c D ∧ δ ≤ D.card) :=
  Classical.choice (greedy_exists A _ fun _ D h =>
    card_pos.mp (by exact_mod_cast hδ.trans_le h.2))

theorem Greedy.count {A : Finset X} {ok : C → Finset X → Prop}
    (P : Greedy A ok) {δ N : ℝ} (hδ : 0 < δ)
    (hs : ∀ c D, ok c D → δ ≤ D.card) (hN : (A.card : ℝ) ≤ N) :
    (P.saved.card : ℝ) ≤ N / δ := by
  rw [le_div_iff₀ hδ]
  have h := P.split (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  calc
    _ = ∑ _p ∈ P.saved, δ := by simp
    _ ≤ ∑ p ∈ P.saved, (p.1.card : ℝ) := sum_le_sum fun p hp => hs _ _ (P.good p hp).2
    _ ≤ N := by linarith [Nat.cast_nonneg (α := ℝ) P.rem.card]

/-- The Fourier extraction implication is used contrapositively, even for a
proper subset of a remainder. It never changes the original denominator. -/
theorem Greedy.discard {A : Finset X} {ok : C → Finset X → Prop}
    (P : Greedy A ok) (F : Finset X → ℝ) {ε : ℝ}
    (extract : ∀ D ⊆ A, ε < |F D| → ∃ B ⊆ D, ∃ c, ok c B)
    {D : Finset X} (hd : D ⊆ P.rem) : |F D| ≤ ε := by
  by_contra! h
  obtain ⟨B, hb, c, hc⟩ := extract D (hd.trans P.left) h
  exact P.maximal B (hb.trans hd) c hc

end Greedy

section Masks
variable {ι : Type*} [DecidableEq ι]

/-- Signed expansion of a decision on the *exact* set of successes.
`D` is the guessed set of failures, `F` the equalities picked in its expansion. -/
def expand (U : Finset ι) (accept : Finset ι → Prop) [DecidablePred accept]
    (f : Finset ι → ℝ) : ℝ :=
  ∑ D ∈ U.powerset, if accept (U \ D) then
    ∑ F ∈ D.powerset, (-1 : ℝ) ^ F.card * f ((U \ D) ∪ F)
  else 0

private theorem cancel_bad (D G : Finset ι) :
    (∑ F ∈ D.powerset, (-1 : ℝ) ^ F.card * (if F ⊆ G then 1 else 0)) =
      if Disjoint D G then 1 else 0 := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a D ha ih =>
    rw [sum_powerset_insert ha]
    by_cases h : a ∈ G
    · rw [ite_eq_right (by simp [disjoint_insert_left, h]), add_eq_zero_iff_eq_neg,
        ← sum_neg_distrib]
      exact sum_congr rfl fun F hF => by
        simp [card_insert_of_notMem (fun hf => ha (mem_powerset.mp hF hf)),
          insert_subset_iff, h, pow_succ]
        split <;> simp
    · rw [ih]
      simp [insert_subset_iff, h, disjoint_insert_left]

theorem expand_exact (U G : Finset ι) (accept : Finset ι → Prop)
    [DecidablePred accept] :
    expand U accept (fun J => if J ⊆ G then 1 else 0) =
      if accept (U ∩ G) then 1 else 0 := by
  unfold expand
  rw [sum_eq_single (U \ G)]
  · have he : U \ (U \ G) = U ∩ G := by ext x; simp
    simp only [he, union_subset_iff, inter_subset_right, true_and]
    rw [cancel_bad, ite_eq_left sdiff_disjoint]
  · intro D hD hne
    split_ifs with h
    · by_cases hsub : U \ D ⊆ G
      · have hn : ¬Disjoint D G := by
          intro hd
          apply hne
          ext x
          rw [mem_sdiff]
          exact ⟨fun hx => ⟨mem_powerset.mp hD hx, disjoint_left.mp hd hx⟩,
            fun hx => by
              by_contra hh
              exact hx.2 (hsub (mem_sdiff.mpr ⟨hx.1, hh⟩))⟩
        simp only [union_subset_iff, hsub, true_and]
        rw [cancel_bad, ite_eq_right hn]
      · simp [union_subset_iff, hsub]
    · rfl
  · simp

private theorem mask_count (U : Finset ι) :
    (∑ D ∈ U.powerset, (2 : ℝ) ^ D.card) = 3 ^ U.card := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert x U hx ih =>
    rw [sum_powerset_insert hx, card_insert_of_notMem hx, pow_succ, ih]
    have he : (∑ D ∈ U.powerset, (2 : ℝ) ^ (insert x D).card) = 3 ^ U.card * 2 := by
      rw [← ih, sum_mul]
      exact sum_congr rfl fun D hD => by
        rw [card_insert_of_notMem (fun h => hx (mem_powerset.mp hD h)), pow_succ]
    rw [he]
    ring

theorem expand_bound (U : Finset ι) (accept : Finset ι → Prop) [DecidablePred accept]
    (mono : ∀ A B, A ⊆ B → accept A → accept B)
    (f : Finset ι → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ J ⊆ U, accept J → |f J| ≤ C) :
    |expand U accept f| ≤ 3 ^ U.card * C := by
  unfold expand
  rw [← mask_count, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun D hD => ?_)
  split_ifs with ha
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _F ∈ D.powerset, C := sum_le_sum fun F hF => by
        simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact hf _ (union_subset sdiff_subset
          ((mem_powerset.mp hF).trans (mem_powerset.mp hD))) (mono _ _ subset_union_left ha)
      _ = _ := by simp
  · rw [abs_zero]
    positivity

variable (U : Finset ι) (accept : Finset ι → Prop) [DecidablePred accept]

theorem expand_sum {X : Type*} (S : Finset X) (f : X → Finset ι → ℝ) :
    expand U accept (fun J => ∑ x ∈ S, f x J) =
      ∑ x ∈ S, expand U accept (f x) := by
  unfold expand
  symm
  rw [sum_comm]
  refine sum_congr rfl fun D _ => ?_
  split_ifs
  · rw [sum_comm]
    simp only [mul_sum]
  · simp

theorem expand_mul (f : Finset ι → ℝ) (a : ℝ) :
    expand U accept (fun J => f J * a) = expand U accept f * a := by
  simp only [expand, sum_mul, ite_mul, zero_mul, mul_assoc]

theorem expand_const_mul (a : ℝ) (f : Finset ι → ℝ) :
    expand U accept (fun J => a * f J) = a * expand U accept f := by
  simp only [mul_comm a, expand_mul]

def coeff (J : Finset ι) : ℝ := expand U accept (fun I => if I = J then 1 else 0)

theorem expand_coeff (f : Finset ι → ℝ) :
    expand U accept f = ∑ J ∈ U.powerset, coeff U accept J * f J := by
  unfold coeff
  simp_rw [← expand_mul]
  rw [← expand_sum]
  unfold expand
  refine sum_congr rfl fun D hD => ?_
  split_ifs
  · refine sum_congr rfl fun F hF => ?_
    have h : (U \ D) ∪ F ∈ U.powerset := mem_powerset.mpr
      (union_subset sdiff_subset ((mem_powerset.mp hF).trans (mem_powerset.mp hD)))
    simp [ite_mul, h]
  · rfl

theorem coeff_support (mono : ∀ A B, A ⊆ B → accept A → accept B)
    {J : Finset ι} (hJ : ¬accept J) : coeff U accept J = 0 := by
  have h := expand_bound U accept mono (fun I => if I = J then 1 else 0)
    (C := 0) le_rfl (fun I _ ha => by simp [show I ≠ J from fun e => hJ (e ▸ ha)])
  rw [mul_zero, abs_nonpos_iff] at h
  exact h

/-- The same l¹ estimate applies to the two discrepancy masks and to the
joint threshold of correct, equally labelled, coarse predictions. -/
theorem coeff_l1 (mono : ∀ A B, A ⊆ B → accept A → accept B) :
    ∑ J ∈ U.powerset, |coeff U accept J| ≤ 3 ^ U.card := by
  let f (J : Finset ι) : ℝ := if 0 ≤ coeff U accept J then 1 else -1
  have h := expand_bound U accept mono f zero_le_one (fun J _ _ => by
    unfold f
    split <;> norm_num)
  rw [mul_one, expand_coeff] at h
  apply le_trans _ ((le_abs_self _).trans h)
  refine sum_le_sum fun J _ => ?_
  unfold f
  split_ifs with hJ
  · rw [abs_of_nonneg hJ, mul_one]
  · rw [abs_of_neg (not_le.mp hJ), mul_neg_one]

end Masks

section Frozen

variable {ι T X Y : Type*} [DecidableEq ι] [DecidableEq T] [Fintype T]

/-- A string on `U` matches a row on `I`. No constraint is placed on `U \ I`. -/
def matchesOn (U I : Finset ι) (a : ι → T) (w : U → T) : Prop :=
  ∀ i : U, i.val ∈ I → a i = w i

instance (U I : Finset ι) (a : ι → T) (w : U → T) :
    Decidable (matchesOn U I a w) := by unfold matchesOn; infer_instance

def groupRows (A : Finset X) (u : X → ι → T) (U I : Finset ι) (w : U → T) :=
  A.filter fun x => matchesOn U I (u x) w

theorem compatible_count (U I : Finset ι) (a : ι → T) :
    (univ.filter (matchesOn U I a)).card ≤ Fintype.card T ^ (U \ I).card := by
  let res (w : U → T) (i : ↥(U \ I)) := w ⟨i.val, (mem_sdiff.mp i.property).1⟩
  have hr : Set.InjOn res ↑(univ.filter (matchesOn U I a)) := by
    intro w hw w' hw' he
    funext i
    by_cases hi : i.val ∈ I
    · exact ((mem_filter.mp hw).2 i hi).symm.trans ((mem_filter.mp hw').2 i hi)
    · exact congrFun he (⟨i.val, mem_sdiff.mpr ⟨i.property, hi⟩⟩ : ↥(U \ I))
  simpa [Fintype.card_fun] using
    (card_le_card_of_injOn res (fun _ _ => mem_univ _) hr)

theorem grouped_mass (A : Finset X) (u : X → ι → T) (U I : Finset ι)
    (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) :
    ∑ w : U → T, ∑ x ∈ groupRows A u U I w, μ x ≤
      (Fintype.card T : ℝ) ^ (U \ I).card * ∑ x ∈ A, μ x := by
  simp only [groupRows, sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast compatible_count U I (u x)) (hμ x)

theorem overlap_identity (I J : Finset ι) :
    ((I ∪ J) \ I).card + ((I ∪ J) \ J).card + (I ∩ J).card = (I ∪ J).card := by
  have hi := card_sdiff_add_card_eq_card (show I ⊆ I ∪ J from subset_union_left)
  have hj := card_sdiff_add_card_eq_card (show J ⊆ I ∪ J from subset_union_right)
  have h := card_union_add_card_inter I J
  omega

/-- Cauchy on union strings counts each Alice row at most `t^|J\I|` times
and each Bob row at most `t^|I\J|` times. There is no factor for shared strings. -/
theorem private_cauchy (A : Finset X) (B : Finset Y)
    (u : X → ι → T) (v : Y → ι → T) (I J : Finset ι)
    (μ : X → ℝ) (ν : Y → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y) :
    ∑ w : ↥(I ∪ J) → T,
      Real.sqrt (∑ x ∈ groupRows A u (I ∪ J) I w, μ x) *
      Real.sqrt (∑ y ∈ groupRows B v (I ∪ J) J w, ν y) ≤
      Real.sqrt ((Fintype.card T : ℝ) ^ ((I ∪ J) \ I).card * ∑ x ∈ A, μ x) *
      Real.sqrt ((Fintype.card T : ℝ) ^ ((I ∪ J) \ J).card * ∑ y ∈ B, ν y) := by
  refine (Real.sum_sqrt_mul_sqrt_le univ
    (f := fun w => ∑ x ∈ groupRows A u (I ∪ J) I w, μ x)
    (g := fun w => ∑ y ∈ groupRows B v (I ∪ J) J w, ν y)
    (fun _ => sum_nonneg fun x _ => hμ x) (fun _ => sum_nonneg fun y _ => hν y)).trans ?_
  exact mul_le_mul (Real.sqrt_le_sqrt (grouped_mass A u _ _ μ hμ))
    (Real.sqrt_le_sqrt (grouped_mass B v _ _ ν hν)) (by positivity) (by positivity)

def hits [Fintype ι] (a j : ι → T) := univ.filter fun i => a i = j i

variable [Fintype ι]

def fixSum (M : (ι → T) → X → Y → ℝ) (A : Finset X) (B : Finset Y)
    (U : Finset ι) (w : U → T) :=
  ∑ j : ι → T with (fun i : U => j i) = w, ∑ x ∈ A, ∑ y ∈ B, M j x y

/-- Individual and averaged matrix bounds are used *after* summing all
unrestricted indices. `M` includes the private uniform probability. -/
def CylinderNorm (M : (ι → T) → X → Y → ℝ) (μ : X → ℝ) (ν : Y → ℝ) (C : ℝ) : Prop :=
  ∀ (U : Finset ι) (w : U → T) (A : Finset X) (B : Finset Y),
    |fixSum M A B U w| ≤ C / Real.sqrt ((Fintype.card T : ℝ) ^ U.card) *
      (Real.sqrt (∑ x ∈ A, μ x) * Real.sqrt (∑ y ∈ B, ν y))

def eqSum (M : (ι → T) → X → Y → ℝ) (A : Finset X) (B : Finset Y)
    (u : X → ι → T) (v : Y → ι → T) (I J : Finset ι) :=
  ∑ j, ∑ x ∈ A, ∑ y ∈ B, (if I ⊆ hits (u x) j then (1 : ℝ) else 0) *
    ((if J ⊆ hits (v y) j then (1 : ℝ) else 0) * M j x y)

omit [DecidableEq ι] [Fintype T] in
private theorem matching_iff (U I : Finset ι) (hI : I ⊆ U) (a j : ι → T) :
    matchesOn U I a (fun i : U => j i) ↔ I ⊆ hits a j := by
  constructor
  · intro h i hi
    exact mem_filter.mpr ⟨mem_univ _, h ⟨i, hI hi⟩ hi⟩
  · intro h i hi
    exact (mem_filter.mp (h hi)).2

theorem eqSum_group (M : (ι → T) → X → Y → ℝ) (A : Finset X) (B : Finset Y)
    (u : X → ι → T) (v : Y → ι → T) (I J : Finset ι) :
    eqSum M A B u v I J =
      ∑ w : ↥(I ∪ J) → T, fixSum M (groupRows A u (I ∪ J) I w)
        (groupRows B v (I ∪ J) J w) (I ∪ J) w := by
  unfold eqSum fixSum
  rw [← Finset.sum_fiberwise univ (fun j : ι → T => fun i : ↥(I ∪ J) => j i)]
  refine sum_congr rfl fun w _ => sum_congr rfl fun j hj => ?_
  rw [← (mem_filter.mp hj).2]
  simp only [groupRows, sum_filter, matching_iff _ I subset_union_left,
    matching_iff _ J subset_union_right, ite_mul, one_mul, zero_mul]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

omit [Fintype ι] in
theorem net_exponent {t : ℝ} (ht : 0 < t) (I J : Finset ι)
    (C a b : ℝ) :
    C / Real.sqrt (t ^ (I ∪ J).card) *
      (Real.sqrt (t ^ ((I ∪ J) \ I).card * a) *
        Real.sqrt (t ^ ((I ∪ J) \ J).card * b)) =
    C / Real.sqrt (t ^ (I ∩ J).card) * (Real.sqrt a * Real.sqrt b) := by
  have he : Real.sqrt (t ^ (I ∪ J).card) =
      Real.sqrt (t ^ ((I ∪ J) \ I).card) * Real.sqrt (t ^ ((I ∪ J) \ J).card) *
        Real.sqrt (t ^ (I ∩ J).card) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
      ← pow_add, ← pow_add, overlap_identity]
  rw [he, Real.sqrt_mul (by positivity) a, Real.sqrt_mul (by positivity) b]
  field_simp

theorem eqSum_bound [Nonempty T] {M : (ι → T) → X → Y → ℝ}
    {μ : X → ℝ} {ν : Y → ℝ} {C : ℝ} (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    (hC : 0 ≤ C) (hM : CylinderNorm M μ ν C) (A : Finset X) (B : Finset Y)
    (u : X → ι → T) (v : Y → ι → T) (I J : Finset ι) :
    |eqSum M A B u v I J| ≤ C / Real.sqrt ((Fintype.card T : ℝ) ^ (I ∩ J).card) *
      (Real.sqrt (∑ x ∈ A, μ x) * Real.sqrt (∑ y ∈ B, ν y)) := by
  rw [eqSum_group, ← net_exponent (by positivity) I J]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun w _ => hM (I ∪ J) w
    (groupRows A u (I ∪ J) I w) (groupRows B v (I ∪ J) J w)).trans ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (private_cauchy A B u v I J μ ν hμ hν) (by positivity)

def maskedSum (M : (ι → T) → X → Y → ℝ) (A : Finset X) (B : Finset Y)
    (u : X → ι → T) (v : Y → ι → T) (R R' : Finset ι) (k : ℕ) :=
  ∑ j, ∑ x ∈ A, ∑ y ∈ B, (if (R \ hits (u x) j).card ≤ k then (1 : ℝ) else 0) *
    ((if (R' \ hits (v y) j).card ≤ k then (1 : ℝ) else 0) * M j x y)

theorem masked_expand (M : (ι → T) → X → Y → ℝ) (A : Finset X) (B : Finset Y)
    (u : X → ι → T) (v : Y → ι → T) (R R' : Finset ι) (k : ℕ) :
    maskedSum M A B u v R R' k =
      expand R (fun I => (R \ I).card ≤ k) (fun I =>
        expand R' (fun J => (R' \ J).card ≤ k) (eqSum M A B u v I)) := by
  have he (U G : Finset ι) : U \ (U ∩ G) = U \ G := by ext i; simp
  unfold maskedSum eqSum
  simp_rw [expand_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [expand_const_mul, expand_mul, expand_exact, he]

omit [Fintype ι] in
theorem overlap_after_errors (R R' I J : Finset ι) {k : ℕ}
    (hi : (R \ I).card ≤ k) (hj : (R' \ J).card ≤ k) :
    (R ∩ R').card - 2*k ≤ (I ∩ J).card := by
  have hs : R ∩ R' ⊆ I ∩ J ∪ ((R \ I) ∪ (R' \ J)) := by
    intro i hi'
    simp only [mem_inter, mem_union, mem_sdiff] at *
    tauto
  have h := (card_le_card hs).trans (card_union_le _ _)
  have h' := card_union_le (R \ I) (R' \ J)
  omega

/-- Equation (11), with an integral discrepancy budget `k = ⌊m/s^16⌋`.
`C` is `(100*d^2*c)^m`; the final divisor is `t^((|R∩R'|-2k)₊/2)`. -/
theorem frozen_sum [Nonempty T] {M : (ι → T) → X → Y → ℝ}
    {μ : X → ℝ} {ν : Y → ℝ} {C α β : ℝ} (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    (hC : 0 ≤ C) (hM : CylinderNorm M μ ν C) (A : Finset X) (B : Finset Y)
    (ha : ∑ x ∈ A, μ x ≤ α) (hb : ∑ y ∈ B, ν y ≤ β)
    (u : X → ι → T) (v : Y → ι → T) (R R' : Finset ι) (k : ℕ) :
    |maskedSum M A B u v R R' k| ≤
      9 ^ Fintype.card ι * (C / Real.sqrt ((Fintype.card T : ℝ) ^
        ((R ∩ R').card - 2*k)) * (Real.sqrt α * Real.sqrt β)) := by
  rw [masked_expand]
  let bound := C / Real.sqrt ((Fintype.card T : ℝ) ^ ((R ∩ R').card - 2*k)) *
    (Real.sqrt α * Real.sqrt β)
  have hbound : 0 ≤ bound := by unfold bound; positivity
  have hm (U I J : Finset ι) (h : I ⊆ J) (hi : (U \ I).card ≤ k) :
      (U \ J).card ≤ k := (card_le_card (sdiff_subset_sdiff_right U h)).trans hi
  have ht : (1 : ℝ) ≤ Fintype.card T := by exact_mod_cast Fintype.card_pos (α := T)
  apply le_trans (b := 3 ^ R.card * (3 ^ R'.card * bound))
  · refine expand_bound _ _ (hm R) _ (by positivity) fun I _ hi =>
      expand_bound _ _ (hm R') _ hbound fun J _ hj => ?_
    apply (eqSum_bound hμ hν hC hM A B u v I J).trans
    unfold bound
    exact mul_le_mul (div_le_div_of_nonneg_left hC (by positivity)
      (Real.sqrt_le_sqrt (pow_le_pow_right₀ ht (overlap_after_errors R R' I J hi hj))))
      (mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb) (by positivity)
        (by positivity)) (by positivity) (by positivity)
  · rw [← mul_assoc, show (9 : ℝ) = 3 * 3 by norm_num, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_right₀ (by norm_num) (card_le_univ R))
        (pow_le_pow_right₀ (by norm_num) (card_le_univ R')) (by positivity)
        (by positivity)) hbound

end Frozen

section Fine
variable {ι T X : Type} [Fintype ι] [DecidableEq ι] [DecidableEq T]

def frozen (L : List (ι → T)) : Finset ι :=
  univ.filter fun i => ∀ a ∈ L, ∀ b ∈ L, a i = b i

def novel (k : ℕ) (L : List (ι → T)) (j : ι → T) :=
  L = [] ∨ k < (frozen L \ frozen (j :: L)).card

omit [DecidableEq ι] in
theorem frozen_sub (L : List (ι → T)) (j : ι → T) : frozen (j :: L) ⊆ frozen L := by
  intro i hi
  have h := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _, fun a ha b hb => h a (by simp [ha]) b (by simp [hb])⟩

theorem retain_iff {k : ℕ} {L : List (ι → T)} {a : ι → T} (ha : a ∈ L) (j : ι → T) :
    ¬novel k L j ↔ (frozen L \ hits a j).card ≤ k := by
  have he : frozen L \ frozen (j :: L) = frozen L \ hits a j := by
    ext i
    simp only [mem_sdiff]
    by_cases hi : i ∈ frozen L
    · have h := (mem_filter.mp hi).2
      have iff : i ∈ frozen (j :: L) ↔ i ∈ hits a j := by
        simp only [frozen, hits, mem_filter, mem_univ, true_and]
        constructor
        · intro ht
          exact ht a (by simp [ha]) j (by simp)
        · intro hij b hb c hc
          have eq (d : ι → T) (hd : d ∈ j :: L) : a i = d i := by
            rcases List.mem_cons.mp hd with rfl | h'
            · exact hij
            · exact h a ha d h'
          exact (eq b hb).symm.trans (eq c hc)
      rw [iff]
    · simp [hi]
  simp [novel, he, List.ne_nil_of_mem ha]

def depthInv (k : ℕ) (L : List (ι → T)) :=
  (L.length - 1) * (k+1) + (frozen L).card ≤ Fintype.card ι

theorem depth_step {k : ℕ} {L : List (ι → T)} {j : ι → T}
    (h : depthInv k L) (hn : novel k L j) : depthInv k (j :: L) := by
  unfold depthInv at *
  rcases hn with rfl | hn
  · simpa using card_le_univ (frozen [j])
  · cases L with
    | nil => simpa using card_le_univ (frozen [j])
    | cons a L =>
      have he := card_sdiff_add_card_eq_card (frozen_sub (a :: L) j)
      simp only [List.length_cons, Nat.add_sub_cancel, Nat.add_mul, one_mul] at h ⊢
      omega

omit [DecidableEq ι] in
theorem depth_bound {k h : ℕ} {L : List (ι → T)}
    (hh : Fintype.card ι < h * (k+1)) (hl : depthInv k L) : L.length ≤ h := by
  unfold depthInv at hl
  by_contra! hn
  have := Nat.mul_le_mul_right (k+1) (show h ≤ L.length - 1 by omega)
  omega

theorem fuel_bound (m s : ℕ) (hs : 0 < s) :
    m < (s^16 + 3) * (m / s^16 + 1) := by
  have h := Nat.mod_lt m (show 0 < s^16 by positivity)
  have he := Nat.mod_add_div m (s^16)
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_one]
  omega

/-- A refinement contains a terminal remainder at each node. The last
field controls arbitrary depth weights, so the same tree pays both the
cell count and the much smaller discarded-phase budget. -/
structure Fine (A : Finset X) (patch : (ι → T) → Finset X → Prop)
    (k h start : ℕ) (N : ℝ) (δ : ℕ → ℝ) where
  Idx : Type
  [finite : Fintype Idx]
  cell : Idx → Finset X
  charts : Idx → List (ι → T)
  sub : ∀ i, cell i ⊆ A
  valid : ∀ i j, j ∈ charts i → patch j (cell i)
  terminal : ∀ i j, novel k (charts i) j → ∀ D ⊆ cell i, patch j D →
    (D.card : ℝ) < δ ((charts i).length+1)
  depth : ∀ i, (charts i).length ≤ h
  split : ∀ f : X → ℝ, ∑ x ∈ A, f x = ∑ i, ∑ x ∈ cell i, f x
  budget : ∀ fee cap : ℕ → ℝ, (∀ d, 0 ≤ cap d) →
    (∀ d ≤ h, fee d + N / δ (d+1) * cap (d+1) ≤ cap d) →
    ∑ i, fee (charts i).length ≤ cap start

attribute [instance] Fine.finite

variable {k h : ℕ} {N : ℝ} {δ : ℕ → ℝ}
    {patch : (ι → T) → Finset X → Prop}

theorem fine_aux (hh : Fintype.card ι < h * (k+1))
    (hδ : ∀ i, 0 < δ i) (down : ∀ j D E, D ⊆ E → patch j E → patch j D)
    (fuel : ℕ) (A : Finset X) (hA : (A.card : ℝ) ≤ N)
    (L : List (ι → T)) (hl : depthInv k L) (hw : ∀ j ∈ L, patch j A)
    (hf : h ≤ fuel + L.length) : Nonempty (Fine A patch k h L.length N δ) := by
  classical
  induction fuel generalizing A L with
  | zero =>
    have hd := depth_bound hh hl
    refine ⟨⟨Unit, fun _ => A, fun _ => L, fun _ => Subset.rfl, fun _ => hw,
      ?_, fun _ => hd, by simp, ?_⟩⟩
    · intro _ j hn
      have := depth_bound hh (depth_step hl hn)
      simp only [List.length_cons] at this
      omega
    · intro fee cap hc step
      simp only [Fintype.sum_unique]
      have hN := (Nat.cast_nonneg _).trans hA
      exact (le_add_of_nonneg_right (mul_nonneg
        (div_nonneg hN (hδ _).le) (hc _))).trans (step _ hd)
  | succ fuel ih =>
    let P := coarse A (fun j D => novel k L j ∧ patch j D) (hδ (L.length+1))
    have hg (p : P.saved) := P.good p.val p.property
    have child (p : P.saved) : Nonempty (Fine p.val.1 patch k h (L.length+1) N δ) := by
      have hs := (hg p).1
      have hn := (hg p).2.1.1
      have hp := (hg p).2.1.2
      apply ih _ ((Nat.cast_le.mpr (card_le_card hs)).trans hA)
        (p.val.2 :: L) (depth_step hl hn)
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | ht
        · exact hp
        · exact down _ _ _ hs (hw _ ht)
      · simp only [List.length_cons]; omega
    let Q (p : P.saved) := Classical.choice (child p)
    let I := Unit ⊕ (Σ p : P.saved, (Q p).Idx)
    let cells : I → Finset X := Sum.elim (fun _ => P.rem) fun i => (Q i.1).cell i.2
    let charts : I → List (ι → T) := Sum.elim (fun _ => L) fun i => (Q i.1).charts i.2
    refine ⟨⟨I, cells, charts, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rintro (_ | ⟨p,i⟩)
      · exact P.left
      · exact ((Q p).sub i).trans (hg p).1
    · rintro (_ | ⟨p,i⟩) j hj
      · exact down _ _ _ P.left (hw j hj)
      · exact (Q p).valid i j hj
    · rintro (_ | ⟨p,i⟩) j hn D hs hp
      · exact lt_of_not_ge (fun hge => P.maximal D hs j ⟨⟨hn,hp⟩,hge⟩)
      · exact (Q p).terminal i j hn D hs hp
    · rintro (_ | ⟨p,i⟩)
      · exact depth_bound hh hl
      · exact (Q p).depth i
    · intro f
      rw [P.split, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sigma]
      congr 1
      rw [← Finset.sum_coe_sort P.saved]
      exact sum_congr rfl fun p _ => (Q p).split f
    · intro fee cap hc step
      rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sigma]
      apply le_trans _ (step L.length (depth_bound hh hl))
      refine add_le_add le_rfl ?_
      calc
        _ ≤ ∑ _p : P.saved, cap (L.length+1) :=
          sum_le_sum fun p _ => (Q p).budget fee cap hc step
        _ ≤ _ := by
          simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (P.count (hδ _) (fun _ _ h' => h'.2) hA) (hc _)

def fine (A : Finset X) (hA : (A.card : ℝ) ≤ N)
    (hh : Fintype.card ι < h * (k+1)) (hδ : ∀ i, 0 < δ i)
    (down : ∀ j D E, D ⊆ E → patch j E → patch j D) : Fine A patch k h 0 N δ :=
  Classical.choice (fine_aux hh hδ down h A hA []
    (by simpa [depthInv] using card_le_univ (frozen ([] : List (ι → T))))
    (by simp) (by simp))

theorem Fine.discard {A : Finset X} {start : ℕ} (P : Fine A patch k h start N δ)
    (i : P.Idx) (j : ι → T) (hn : novel k (P.charts i) j)
    (F : Finset X → ℝ) {ε : ℝ}
    (extract : ∀ D ⊆ A, ε < |F D| → ∃ B ⊆ D, patch j B ∧
      δ ((P.charts i).length+1) ≤ B.card) : |F (P.cell i)| ≤ ε := by
  by_contra! he
  obtain ⟨B,hb,hp,hs⟩ := extract _ (P.sub i) he
  exact (P.terminal i j hn B hb hp).not_ge hs

section Mass

variable {C R : Type} [DecidableEq R] {A : Finset X} {ok : C → Finset X → Prop}
    (P : Greedy A ok) (route : P.saved → R)

/-- `route` may be a restriction to `J`. Nothing in `preMass` references
the label-specific refinement, its retained indices, or Alice's colors. -/
def preMass (N : ℝ) (p : R) : ℝ :=
  ∑ c : P.saved with route c = p, (c.val.1.card : ℝ) / N

theorem preMass_total [Fintype R] (hN : 0 < N) (hA : (A.card : ℝ) ≤ N) :
    ∑ p, preMass P route N p ≤ 1 := by
  unfold preMass
  rw [Finset.sum_fiberwise, ← sum_div, div_le_iff₀ hN, one_mul]
  have hs := P.split fun _ => 1
  simp only [sum_const, nsmul_eq_mul, mul_one] at hs
  rw [← Finset.sum_coe_sort P.saved] at hs
  linarith [Nat.cast_nonneg (α := ℝ) P.rem.card]

theorem fine_dominated (hN : 0 < N) (p : R)
    (rows : P.saved → Finset X) (hrows : ∀ c, rows c ⊆ c.val.1)
    (Q : ∀ c, Fine (rows c) patch k h 0 N δ)
    (S : Finset (Σ c, (Q c).Idx)) (hs : ∀ t ∈ S, route t.1 = p) :
    ∑ t ∈ S, (((Q t.1).cell t.2).card : ℝ) / N ≤ preMass P route N p := by
  let V : Finset (Σ c, (Q c).Idx) := univ.filter fun t => route t.1 = p
  have hv : S ⊆ V := fun t ht => mem_filter.mpr ⟨mem_univ _, hs t ht⟩
  refine (sum_le_sum_of_subset_of_nonneg hv (fun _ _ _ => by positivity)).trans ?_
  unfold V preMass
  rw [sum_filter, Fintype.sum_sigma, sum_filter]
  refine sum_le_sum fun c _ => ?_
  by_cases he : route c = p
  · simp only [he, ite_true, ← sum_div]
    have hsum := (Q c).split fun _ => 1
    simp only [sum_const, nsmul_eq_mul, mul_one] at hsum
    rw [← hsum]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card (hrows c))) hN.le
  · simp [he]

end Mass
end Fine

section Discard
variable {X Y Z : Type*}

def rectangle (A : Finset X) (B : Finset Y) (M : X → Y → ℝ) :=
  ∑ x ∈ A, ∑ y ∈ B, M x y

/-- The first discarded sum sees *all* of Bob. Only the second discard
sees the surviving Alice set. This also accounts for doubly bad pairs. -/
theorem one_shore (A : Finset X) (B : Finset Y) (M : X → Y → ℝ)
    (a : X → Prop) (b : Y → Prop) [DecidablePred a] [DecidablePred b]
    (f : X → ℝ) (g : Y → ℝ)
    (ha : ∀ x ∈ A, ¬a x → |∑ y ∈ B, M x y| ≤ f x)
    (hb : ∀ y ∈ B, ¬b y → |∑ x ∈ A with a x, M x y| ≤ g y) :
    |rectangle A B M - rectangle (A.filter a) (B.filter b) M| ≤
      (∑ x ∈ A with ¬a x, f x) + ∑ y ∈ B with ¬b y, g y := by
  have e : rectangle A B M - rectangle (A.filter a) (B.filter b) M =
      (∑ x ∈ A with ¬a x, ∑ y ∈ B, M x y) +
        ∑ y ∈ B with ¬b y, ∑ x ∈ A with a x, M x y := by
    unfold rectangle
    rw [← sum_filter_add_sum_filter_not A a, sum_comm (s := A.filter a) (t := B),
      ← sum_filter_add_sum_filter_not B b, sum_comm (s := A.filter a) (t := B.filter b)]
    ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx =>
      ha x (mem_filter.mp hx).1 (mem_filter.mp hx).2))
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y hy =>
      hb y (mem_filter.mp hy).1 (mem_filter.mp hy).2)))

theorem phase_mixture (S : Finset Z) (w f : Z → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hw : ∑ z ∈ S, |w z| ≤ 1) (hf : ∀ z ∈ S, |f z| ≤ C) :
    |∑ z ∈ S, w z * f z| ≤ C := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ z ∈ S, |w z| * C := sum_le_sum fun z hz => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hf z hz) (abs_nonneg _)
    _ ≤ C := by rw [← sum_mul]; exact mul_le_of_le_one_left hC hw

/-- Small-intersection loss (13), by contraposition of the *joint*
agreement implication of §4.3. Both retention masks are allowed to vanish. -/
theorem mismatched_pairs (A : Finset X) (B : Finset Y) (S : Finset Z)
    (w : Z → ℝ) (F : X → Y → Z → ℝ) (good : X → Y → Prop)
    [∀ x, DecidablePred (good x)] {ε : ℝ} (hε : 0 ≤ ε)
    (hw : ∑ z ∈ S, |w z| ≤ 1)
    (rigid : ∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ S, ε < |F x y z| → good x y) :
    |rectangle A B (fun x y =>
      if good x y then 0 else ∑ z ∈ S, w z * F x y z)| ≤
      A.card * (B.card * ε) := by
  unfold rectangle
  calc
    _ ≤ ∑ _x ∈ A, ∑ _y ∈ B, ε := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x hx =>
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y hy => ?_))
      dsimp only
      split_ifs with h
      · simpa using hε
      · exact phase_mixture S w _ hε hw fun z hz =>
          le_of_not_gt fun ht => h (rigid x hx y hy z hz ht)
    _ = _ := by simp

end Discard

section Agreement
variable {I X Y P : Type*} [DecidableEq I]

/-- A single signed expansion works for every set of good links, not a
choice of a witnessing subset depending on the rectangle. -/
theorem agreement_indicator [Fintype I] (τ : ℝ) :
    ∃ c : Finset I → ℝ, (∑ J, |c J|) ≤ 3 ^ Fintype.card I ∧
      (∀ J, (J.card : ℝ) < τ → c J = 0) ∧
      ∀ G : Finset I, (if τ ≤ G.card then (1 : ℝ) else 0) =
        ∑ J, c J * (if J ⊆ G then 1 else 0) := by
  let accept := fun J : Finset I => τ ≤ J.card
  have mono (A B : Finset I) (h : A ⊆ B) (ha : accept A) : accept B :=
    ha.trans (Nat.cast_le.mpr (card_le_card h))
  refine ⟨coeff univ accept, ?_, fun _ h => coeff_support _ _ mono (not_le.mpr h), ?_⟩
  · simpa only [powerset_univ, card_univ] using coeff_l1 univ accept mono
  · intro G
    simpa only [expand_coeff, powerset_univ, univ_inter, accept] using
      (expand_exact univ G accept).symm

/-- Inclusion-exclusion acts inside the signed sum. `G` counts only
agreements for which the two endpoint labels also coincide. -/
theorem agreement_sum (U : Finset I) (threshold : ℝ) (A : Finset X)
    (G : X → Finset I) (M : X → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ J ⊆ U, threshold ≤ J.card →
      |∑ x ∈ A, (if J ⊆ G x then (1 : ℝ) else 0) * M x| ≤ C) :
    |∑ x ∈ A, (if threshold ≤ (↑(U ∩ G x).card : ℝ) then (1 : ℝ) else 0) * M x| ≤
      3 ^ U.card * C := by
  have hm (K J : Finset I) (hk : K ⊆ J) (ht : threshold ≤ K.card) :
      threshold ≤ J.card := ht.trans (Nat.cast_le.mpr (card_le_card hk))
  have he := expand_bound U (fun J => threshold ≤ J.card) hm
    (fun J => ∑ x ∈ A, (if J ⊆ G x then (1 : ℝ) else 0) * M x) hC h
  simpa only [expand_sum, expand_mul, expand_exact] using he

theorem group_predictions [Fintype P] [DecidableEq P]
    (A : Finset X) (B : Finset Y) (a : X → P) (b : Y → P)
    (legal : P → Prop) [DecidablePred legal] (M : X → Y → ℝ) :
    rectangle A B (fun x y => if a x = b y ∧ legal (a x) then M x y else 0) =
      ∑ p, if legal p then rectangle (A.filter fun x => a x = p)
        (B.filter fun y => b y = p) M else 0 := by
  unfold rectangle
  rw [← Finset.sum_fiberwise A a]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : legal p
  · rw [ite_eq_left hp]
    refine sum_congr rfl fun x hx => ?_
    simp only [(mem_filter.mp hx).2, hp, and_true, sum_filter, eq_comm (a := p)]
  · rw [ite_eq_right hp]
    exact sum_eq_zero fun x hx => by simp [(mem_filter.mp hx).2, hp]

end Agreement

section Color

variable {Z P L : Type*} [Fintype Z] [Fintype P]

/-- The two partial-routing estimates from §1 bound the first moment, not
the probability of a particular Alice table choosing this restriction. -/
theorem eligible_count (S : Z → Finset L) {H δ : ℝ} (hH : 0 ≤ H)
    (hs : ∀ z, ((S z).card : ℝ) ≤ H)
    (hpr : ((univ.filter fun z => (S z).Nonempty).card : ℝ) ≤ Fintype.card Z * δ) :
    ∑ z, ((S z).card : ℝ) ≤ Fintype.card Z * (δ * H) := by
  calc
    _ ≤ ∑ z, if (S z).Nonempty then H else 0 := by
      refine sum_le_sum fun z _ => ?_
      split_ifs with hz
      · exact hs z
      · simp [not_nonempty_iff_eq_empty.mp hz]
    _ = ((univ.filter fun z => (S z).Nonempty).card : ℝ) * H := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hpr hH

/-- The first inequality of (14) keeps the actual mean multiplicity at
each restriction. `β` has no color or label argument. -/
theorem color_blind_weighted [Nonempty Z] (S : Z → P → Finset L)
    (α : Z → P → L → ℝ) (β : P → ℝ)
    (ha : ∀ z p l, 0 ≤ α z p l) (hb : ∀ p, 0 ≤ β p)
    (ha' : ∀ z, ∑ p, ∑ l ∈ S z p, α z p l ≤ 1) :
    (∑ z, ∑ p, ∑ l ∈ S z p, Real.sqrt (α z p l) * Real.sqrt (β p)) /
      (Fintype.card Z : ℝ) ≤
      Real.sqrt (∑ p, β p * ((∑ z, ((S z p).card : ℝ)) / Fintype.card Z)) := by
  let b (z : Z) (p : P) := ∑ _l ∈ S z p, β p
  have hb0 (z : Z) (p : P) : 0 ≤ b z p := sum_nonneg fun _ _ => hb p
  have bound (z : Z) :
      (∑ p, ∑ l ∈ S z p, Real.sqrt (α z p l) * Real.sqrt (β p)) ≤
        Real.sqrt 1 * Real.sqrt (∑ p, b z p) := by
    calc
      _ ≤ ∑ p, Real.sqrt (∑ l ∈ S z p, α z p l) * Real.sqrt (b z p) :=
        sum_le_sum fun p _ =>
          Real.sum_sqrt_mul_sqrt_le (S z p) (ha z p) (fun _ => hb p)
      _ ≤ _ := (Real.sum_sqrt_mul_sqrt_le univ
          (f := fun p => ∑ l ∈ S z p, α z p l) (g := b z)
          (fun p => sum_nonneg fun l _ => ha z p l) (hb0 z)).trans
            (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (ha' z)) (by positivity))
  let B := ∑ p, β p * ((∑ z, ((S z p).card : ℝ)) / Fintype.card Z)
  have hZ : 0 < (Fintype.card Z : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have total : (∑ z, ∑ p, b z p) = Fintype.card Z * B := by
    unfold B
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    simp only [b, sum_const, nsmul_eq_mul, ← sum_mul]
    rw [mul_left_comm (Fintype.card Z : ℝ), mul_div_cancel₀ _ hZ.ne', mul_comm]
  rw [div_le_iff₀ hZ]
  calc
    _ ≤ ∑ z, Real.sqrt 1 * Real.sqrt (∑ p, b z p) := sum_le_sum fun z _ => bound z
    _ ≤ Real.sqrt (∑ _z : Z, (1 : ℝ)) * Real.sqrt (∑ z, ∑ p, b z p) :=
      Real.sum_sqrt_mul_sqrt_le univ (f := fun _ : Z => 1)
        (g := fun z => ∑ p, b z p) (fun _ => zero_le_one)
        (fun z => sum_nonneg fun p _ => hb0 z p)
    _ = Real.sqrt (Fintype.card Z) * Real.sqrt (Fintype.card Z * B) := by
      rw [sum_const, card_univ, nsmul_eq_mul, mul_one, total]
    _ = _ := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), ← mul_assoc,
        Real.mul_self_sqrt (Nat.cast_nonneg _), mul_comm]

theorem color_blind [Nonempty Z] (S : Z → P → Finset L)
    (α : Z → P → L → ℝ) (β : P → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ z p l, 0 ≤ α z p l) (hb : ∀ p, 0 ≤ β p)
    (ha' : ∀ z, ∑ p, ∑ l ∈ S z p, α z p l ≤ 1)
    (hb' : ∑ p, β p ≤ 1)
    (hN : ∀ p, ∑ z, ((S z p).card : ℝ) ≤ Fintype.card Z * B) :
    (∑ z, ∑ p, ∑ l ∈ S z p, Real.sqrt (α z p l) * Real.sqrt (β p)) /
      (Fintype.card Z : ℝ) ≤ Real.sqrt B := by
  refine (color_blind_weighted S α β ha hb ha').trans (Real.sqrt_le_sqrt ?_)
  have hZ : 0 < (Fintype.card Z : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  calc
    _ ≤ ∑ p, β p * B := sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
      ((div_le_iff₀ hZ).mpr ((hN p).trans_eq (mul_comm _ _))) (hb p)
    _ ≤ B := by rw [← sum_mul]; exact mul_le_of_le_one_left hB hb'

theorem color_rectangles [Nonempty Z] (S : Z → P → Finset L)
    (α : Z → P → L → ℝ) (β : P → ℝ) {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (ha : ∀ z p l, 0 ≤ α z p l) (hb : ∀ p, 0 ≤ β p)
    (ha' : ∀ z, ∑ p, ∑ l ∈ S z p, α z p l ≤ 1)
    (hb' : ∑ p, β p ≤ 1)
    (hN : ∀ p, ∑ z, ((S z p).card : ℝ) ≤ Fintype.card Z * B)
    (M : Z → P → L → ℝ)
    (hM : ∀ z p, ∀ l ∈ S z p, |M z p l| ≤ D * (Real.sqrt (α z p l) * Real.sqrt (β p))) :
    |(∑ z, ∑ p, ∑ l ∈ S z p, M z p l) / (Fintype.card Z : ℝ)| ≤ D * Real.sqrt B := by
  have hz : |(Fintype.card Z : ℝ)| = (Fintype.card Z : ℝ) := abs_of_nonneg (by positivity)
  rw [abs_div, hz]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (color_blind S α β hB ha hb ha' hb' hN) hD)
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simp only [mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum (hM z p))))

end Color

section Ledger

def dy (x : ℝ) := (2 : ℝ) ^ x

theorem dy_pos (x : ℝ) : 0 < dy x := by unfold dy; positivity
theorem dy_mono {x y : ℝ} (h : x ≤ y) : dy x ≤ dy y :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h
theorem dy_add (x y : ℝ) : dy (x+y) = dy x * dy y := Real.rpow_add (by norm_num) _ _
theorem dy_sub (x y : ℝ) : dy (x-y) = dy x / dy y := Real.rpow_sub (by norm_num) _ _
theorem dy_nat (n : ℕ) : dy n = 2 ^ n := Real.rpow_natCast _ _
theorem dy_pow (x : ℝ) (n : ℕ) : dy (x*n) = dy x ^ n :=
  Real.rpow_mul_natCast (by norm_num) _ _
theorem dy_half (x : ℝ) : Real.sqrt (dy x) = dy (x/2) := by
  unfold dy
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

section TreeCost

variable {ι X T : Type} [Fintype ι] [DecidableEq ι] [DecidableEq T]
    {patch : (ι → T) → Finset X → Prop} {k h : ℕ} {N : ℝ}

/-- Instead of counting paths individually, charge a node at depth `i` the
square of its own branching bound. The next scale pays for both factors. -/
theorem tree_cost {Y : Type} [Fintype Y] (A : Y → Finset X)
    (r : ℕ → ℝ) (hr : ∀ i, 1 ≤ r i) (step : ∀ i, r i ^ 2 ≤ r (i+1))
    (hN : 0 < N) (hy : (Fintype.card Y : ℝ) ≤ r 0)
    (P : ∀ y, Fine (A y) patch k h 0 N (fun i => N / r i))
    (fee : ℕ → ℝ) {W : ℝ} (hw : 0 ≤ W) (hf : ∀ i ≤ h, r i^2 * fee i ≤ W) :
    ∑ y, ∑ j, fee ((P y).charts j).length ≤ (h+1 : ℝ) * W := by
  have hr0 (i) : 0 < r i := zero_lt_one.trans_le (hr i)
  let cap (i : ℕ) := (↑(h + 1 - i) : ℝ) * (W / r i^2)
  have hc (i) : 0 ≤ cap i := by unfold cap; positivity
  have recBound (i : ℕ) (hi : i ≤ h) :
      fee i + N / (N / r (i+1)) * cap (i+1) ≤ cap i := by
    have hdiv : N / (N / r (i+1)) = r (i+1) := by
      rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hN.ne']
    have hp := hr0 i
    have hq := hr0 (i+1)
    have e : (↑(h+1-i) : ℝ) = ↑(h+1-(i+1)) + (1 : ℝ) := by
      exact_mod_cast (show h+1-i = h+1-(i+1)+1 by omega)
    unfold cap
    rw [hdiv, e, add_mul, one_mul, add_comm _ (W / r i^2)]
    refine add_le_add ((le_div_iff₀ (by positivity)).mpr
      ((mul_comm _ _).le.trans (hf i hi))) ?_
    calc
      _ = (↑(h+1-(i+1)) : ℝ) * (W / r (i+1)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hw (by positivity) (step i)) (by positivity)
  calc
    _ ≤ ∑ _y : Y, cap 0 := sum_le_sum fun y _ => (P y).budget fee cap hc recBound
    _ ≤ r 0 * cap 0 := by
      rw [sum_const, nsmul_eq_mul, card_univ]
      exact mul_le_mul_of_nonneg_right hy (hc _)
    _ ≤ r 0^2 * cap 0 :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ (hr 0) (by decide)) (hc _)
    _ = _ := by
      have hp := hr0 0
      simp only [cap, Nat.sub_zero, Nat.cast_add, Nat.cast_one]
      field_simp

def scale (s b m : ℝ) (i : ℕ) := b^2 * s^(10*(i+1)) * m

theorem scale_step {s b m : ℝ} (hs : 65536 ≤ s) (hm : 0 ≤ m) (i : ℕ) :
    4096 * scale s b m i ≤ scale s b m (i+1) := by
  have hs1 : 1 ≤ s := by linarith
  have ht : 4096 ≤ s^10 := by linarith [le_self_pow₀ hs1 (by decide : 10 ≠ 0)]
  unfold scale
  rw [show 10*(i+1+1) = 10*(i+1)+10 by omega, pow_add]
  have hp : 0 ≤ b^2 * s^(10*(i+1)) * m := by positivity
  linarith [mul_le_mul_of_nonneg_left ht hp]

theorem scale_mono {s b m : ℝ} (hs : 65536 ≤ s) (hm : 0 ≤ m) :
    Monotone (scale s b m) := by
  have hs1 : 1 ≤ s := by linarith
  intro i j hij
  unfold scale
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hs1 (by omega)) (sq_nonneg _)) hm

theorem tree_estimates {Y : Type} [Fintype Y] (A : Y → Finset X)
    {s b m : ℝ} (hs : 65536 ≤ s) (hm : 0 ≤ m) (hN : 0 < N)
    (hy : (Fintype.card Y : ℝ) ≤ dy (scale s b m 0))
    (P : ∀ y, Fine (A y) patch k h 0 N (fun i => N / dy (scale s b m i))) :
    ((∑ y, (Fintype.card (P y).Idx : ℝ)) ≤ (h+1 : ℝ) * dy (2 * scale s b m h)) ∧
    ((∑ y, ∑ j, dy (-(scale s b m (((P y).charts j).length+1))/1024)) ≤
      (h+1 : ℝ) * dy (-(scale s b m 0)/2048)) := by
  have hs1 : 1 ≤ s := by linarith
  have h0 (i) : 0 ≤ scale s b m i := by unfold scale; positivity
  have hr (i) : 1 ≤ dy (scale s b m i) := by
    simpa [dy] using dy_mono (h0 i)
  have step (i) : dy (scale s b m i) ^ 2 ≤ dy (scale s b m (i+1)) := by
    rw [sq, ← dy_add]
    exact dy_mono (by linarith [scale_step (b := b) hs hm i, h0 i])
  have mono := scale_mono (b := b) hs hm
  constructor
  · have hcost := tree_cost A _ hr step hN hy P (fun _ => 1)
      (dy_pos (2 * scale s b m h)).le (fun i hi => by
        rw [mul_one, sq, ← dy_add, two_mul]
        exact dy_mono (add_le_add (mono hi) (mono hi)))
    simpa using hcost
  · apply tree_cost A _ hr step hN hy P (fun i => dy (-(scale s b m (i+1))/1024))
      (dy_pos _).le
    intro i _
    rw [sq, ← dy_add, ← dy_add]
    exact dy_mono (by linarith [scale_step (b := b) hs hm i, mono (Nat.zero_le i), h0 i])

end TreeCost

/-- Section 1's padding, including the full depth `h = s^16 + 3`. -/
theorem padding (s : ℕ) (hs : 65536 ≤ s) :
    s ^ (100 * (s^16 + 9)) ≤ (2 : ℕ) ^ (s^100) := by
  have hs' : 1 ≤ s := by omega
  have e : s * (100 * (s^16 + 9)) ≤ s^100 := by
    calc
      _ ≤ 1000 * s^17 := by
        have ht := Nat.pow_le_pow_right hs' (show 1 ≤ 17 by decide)
        rw [pow_one] at ht
        nlinarith
      _ ≤ s^18 := by
        rw [pow_succ]
        exact (mul_comm _ _).le.trans (Nat.mul_le_mul_left _ (by omega))
      _ ≤ _ := Nat.pow_le_pow_right hs' (by decide)
  calc
    _ ≤ (2^s) ^ (100 * (s^16 + 9)) := Nat.pow_le_pow_left s.lt_two_pow_self.le _
    _ = 2 ^ (s * (100 * (s^16+9))) := by rw [← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) e

set_option exponentiation.threshold 1024 in
theorem padding_real {s : ℕ} (hs : 65536 ≤ s) :
    (s : ℝ) ^ 1000 ≤ dy ((s : ℝ)^100) := by
  have h1 : 1 ≤ s := by omega
  have h : s^1000 ≤ 2^(s^100) := by
    have h16 : 1 ≤ s^16 := Nat.one_le_pow _ _ h1
    have he : 1000 ≤ 100 * (s^16+9) := by omega
    exact (Nat.pow_le_pow_right h1 he).trans (padding s hs)
  rw [← Nat.cast_pow s 100, dy_nat]
  exact_mod_cast h

theorem size_reserve {s b : ℝ} (hs : 65536 ≤ s) (hb : s^1000 ≤ b) :
    40 * s^16 ≤ b ∧ 1000 ≤ b ∧ 20*s^100+5 ≤ b ∧
    3*s*b+6 ≤ b^2 ∧ 3*b ≥ 80*s^3*(20*s^100+5) := by
  have h1 : 1 ≤ s := by linarith
  have h2 : s ≤ s^16 := le_self_pow₀ h1 (by decide)
  have h3 : s^16 ≤ s^103 := pow_le_pow_right₀ h1 (by decide)
  have h4 : 65536*s^103 ≤ b := by
    calc
      _ ≤ s*s^103 := mul_le_mul_of_nonneg_right hs (by positivity)
      _ = s^104 := by ring
      _ ≤ s^1000 := pow_le_pow_right₀ h1 (by decide)
      _ ≤ _ := hb
  have h5 := pow_le_pow_right₀ h1 (show 100 ≤ 103 by decide)
  have h6 := pow_le_pow_right₀ h1 (show 3 ≤ 103 by decide)
  have h7 : 40*s^16 ≤ b := by linarith
  have h8 : 1000 ≤ b := by linarith
  refine ⟨h7,h8,by linarith,?_,?_⟩
  · have h : 3*s + 1 ≤ b := by linarith
    nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ b by linarith)]
  · linarith

theorem phase_reserve {b : ℝ} (hb : 1000 ≤ b) :
    10 * (b^2 : ℝ) ^ (4/3 : ℝ) ≤ b^2*b := by
  have hb0 : 0 ≤ b := by linarith
  have h : (10 : ℝ) ≤ (b^2 : ℝ) ^ (1/6 : ℝ) := by
    have h' : (10 : ℝ)^6 ≤ b^2 := by nlinarith
    have hl := Real.rpow_le_rpow (by norm_num) h' (by norm_num : (0 : ℝ) ≤ 1/6)
    rw [← Real.rpow_natCast_mul (by norm_num)] at hl
    norm_num at hl
    exact hl
  calc
    _ ≤ (b^2 : ℝ) ^ (1/6 : ℝ) * (b^2 : ℝ) ^ (4/3 : ℝ) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by
      rw [← Real.rpow_add (by positivity), show (1/6 + 4/3 : ℝ) = 1 + 1/2 by norm_num,
        Real.rpow_add (by positivity), Real.rpow_one, ← Real.sqrt_eq_rpow, Real.sqrt_sq hb0]

/-- Per-port logarithmic costs in §5.4. The first one is used twice;
`b² = L`, `b³ = L^(3/2)`, `D = 20 s^100`. -/
def blindRate (s b : ℝ) := 3*s*b + 20*s^100 - b^2/(8*s^15)
def discardRate (s b : ℝ) := 2*b^2 + 1 + 3*s*b - b^2*s^10/8192
def phaseRate (s b : ℝ) := 2*b^2 + 1 + 3*s*b + 2*(b^2 : ℝ)^(4/3 : ℝ) - b^2*b/2
def colorRate (s b : ℝ) := 20*s^100 - 3*b/(80*s^3)

theorem ledger {s b : ℝ} (hs : 65536 ≤ s) (hb : s^1000 ≤ b) :
    blindRate s b ≤ -5 ∧ discardRate s b ≤ -5 ∧ phaseRate s b ≤ -5 ∧ colorRate s b ≤ -5 := by
  obtain ⟨hbig,hb1,hD,hl,hc⟩ := size_reserve hs hb
  have hs1 : 1 ≤ s := by linarith
  have hb0 : 0 ≤ b := by linarith
  refine ⟨?_,?_,?_,?_⟩
  · unfold blindRate
    have h : 4*s*b ≤ b^2/(8*s^15) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hbig hb0, mul_nonneg (pow_nonneg
        (show 0 ≤ s by linarith) 16) hb0]
    linarith [mul_le_mul_of_nonneg_right hs1 hb0]
  · unfold discardRate
    have h : 24576 ≤ s^10 := by linarith [le_self_pow₀ hs1 (by decide : 10 ≠ 0)]
    linarith [mul_le_mul_of_nonneg_left h (sq_nonneg b)]
  · unfold phaseRate
    linarith [phase_reserve hb1, mul_le_mul_of_nonneg_left hb1 (sq_nonneg b), sq_nonneg b]
  · unfold colorRate
    have h : 20*s^100+5 ≤ 3*b/(80*s^3) := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact hc
    linarith

/-- The per-port reserve absorbs the five errors even at `g = n = 1`. -/
theorem no_of_small_errors {g n : ℕ} (hg : 1 ≤ g) (hn : 1 ≤ n)
    {c v : ℝ} (hc : 0 ≤ c)
    (hv : v ≤ 5 * (c ^ (2*g*n) / 2 ^ (5*(2*g*n)))) :
    v ≤ (c ^ (2*g) / 2 ^ (g+1) / 4) ^ n := by
  have he : 3 + (g+1)*n + 2*n ≤ 5*(2*g*n) := by
    have h := Nat.mul_le_mul_right n hg
    nlinarith
  have hp : (5 : ℝ) * (2 ^ ((g+1)*n) * 2 ^ (2*n)) ≤ 2 ^ (5*(2*g*n)) := by
    calc
      (5 : ℝ) * (2 ^ ((g+1)*n) * 2 ^ (2*n)) ≤ 2 ^ 3 * (2 ^ ((g+1)*n) * 2 ^ (2*n)) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 2 ^ (3 + (g+1)*n + 2*n) := by rw [pow_add, pow_add, mul_assoc]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) he
  apply hv.trans
  rw [div_div, div_pow, ← pow_mul, mul_pow, ← pow_mul,
    show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ = c ^ (2*g*n) * (5 * (2 ^ ((g+1)*n) * 2 ^ (2*n))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

def debit (c : ℝ) (M : ℕ) (r : ℝ) := c ^ M * dy (r*M)

theorem debit_small {c r : ℝ} (hc : 0 ≤ c) (hr : r ≤ -5) (M : ℕ) :
    debit c M r ≤ c ^ M / 2 ^ (5*M) := by
  unfold debit
  have he : r*M ≤ 0 - ↑(5*M : ℕ) := by
    push_cast
    linarith [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) M)]
  apply (mul_le_mul_of_nonneg_left (dy_mono he) (pow_nonneg hc M)).trans
  rw [dy_sub, dy_nat, show dy 0 = 1 by simp [dy], ← mul_div_assoc, mul_one]

theorem no_of_ledger {s g n : ℕ} (hs : 65536 ≤ s) (hg : 1 ≤ g) (hn : 1 ≤ n)
    {c v : ℝ} (hc : 0 ≤ c)
    (hv : let b := dy ((s : ℝ)^100)
          let D := debit c (2*g*n)
          v ≤ D (blindRate s b) + D (discardRate s b) + D (blindRate s b) +
            D (phaseRate s b) + D (colorRate s b)) :
    v ≤ (c ^ (2*g) / 2 ^ (g+1) / 4) ^ n := by
  obtain ⟨h1,h2,h3,h4⟩ := ledger (by exact_mod_cast hs) (padding_real hs)
  apply no_of_small_errors hg hn hc
  dsimp only at hv
  linarith [debit_small hc h1 (2*g*n), debit_small hc h2 (2*g*n),
    debit_small hc h3 (2*g*n), debit_small hc h4 (2*g*n)]

end Ledger

section Tensor

open scoped Matrix.Norms.L2Operator
variable {V W : Type*} [Fintype V] [Fintype W]

/-- Squared Euclidean operator estimate, convenient for iterating along
coordinates without assuming a product structure on the vectors tested. -/
def L2Bound (K : V → V → ℝ) (c : ℝ) : Prop :=
  ∀ f : V → ℝ, ∑ x, (∑ y, K x y * f y)^2 ≤ c^2 * ∑ y, (f y)^2

theorem L2Bound.of_matrix [DecidableEq V] (K : Matrix V V ℝ) {c : ℝ}
    (hk : ‖K‖ ≤ c) : L2Bound K c := by
  intro f
  have h := K.l2_opNorm_mulVec ((EuclideanSpace.equiv V ℝ).symm f)
  have h' := h.trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h' 2
  rw [mul_pow] at h2
  simpa [EuclideanSpace.norm_eq, Matrix.mulVec, dotProduct, Real.sq_sqrt,
    show ∀ g : V → ℝ, 0 ≤ ∑ i, (g i)^2 from fun g => sum_nonneg fun i _ => sq_nonneg _]
    using h2

theorem L2Bound.reindex {K : V → V → ℝ} {c : ℝ} (h : L2Bound K c) (e : W ≃ V) :
    L2Bound (fun x y => K (e x) (e y)) c := by
  intro f
  have hf := h (fun x => f (e.symm x))
  simpa only [← e.sum_comp, e.symm_apply_apply] using hf

theorem L2Bound.prod {K : V → V → ℝ} {L : W → W → ℝ} {c d : ℝ}
    (hk : L2Bound K c) (hl : L2Bound L d) :
    L2Bound (fun x y : V × W => K x.1 y.1 * L x.2 y.2) (c*d) := by
  intro f
  let z (x : V) (y : W) := ∑ b, L y b * f (x,b)
  have he (x : V) (y : W) :
      (∑ p : V × W, K x p.1 * L y p.2 * f p) = ∑ a, K x a * z a y := by
    rw [Fintype.sum_prod_type]
    simp only [z, mul_sum, mul_assoc]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type (fun p => f p ^ 2)]
  simp only [he]
  rw [sum_comm, mul_pow, mul_assoc]
  calc
    _ ≤ ∑ y, c^2 * ∑ a, z a y ^ 2 := sum_le_sum fun y _ => hk (fun a => z a y)
    _ ≤ _ := by
      rw [← mul_sum, sum_comm]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [mul_sum]
      exact sum_le_sum fun a _ => hl (fun b => f (a,b))

private theorem tensor_fin {n : ℕ} (K : Fin n → V → V → ℝ) (c : Fin n → ℝ)
    (hk : ∀ i, L2Bound (K i) (c i)) :
    L2Bound (fun x y : Fin n → V => ∏ i, K i (x i) (y i)) (∏ i, c i) := by
  induction n with
  | zero =>
    intro f
    simp
  | succ n ih =>
    have ht := ih (fun i => K i.succ) (fun i => c i.succ) (fun i => hk i.succ)
    have hp := ((hk 0).prod ht).reindex (Fin.consEquiv (fun _ : Fin (n+1) => V)).symm
    simp only [Fin.prod_univ_succ]
    exact hp

theorem tensor_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ι → V → V → ℝ) (c : ι → ℝ) (hk : ∀ i, L2Bound (K i) (c i)) :
    L2Bound (fun x y : ι → V => ∏ i, K i (x i) (y i)) (∏ i, c i) := by
  let e := Fintype.equivFin ι
  have H := tensor_fin (fun a => K (e.symm a)) (fun a => c (e.symm a))
    (fun a => hk (e.symm a))
  have ht := H.reindex (e.arrowCongr (Equiv.refl V))
  simp only [← e.symm.prod_comp]
  exact ht

theorem L2Bound.rect {K : V → V → ℝ} {c : ℝ} (hk : L2Bound K c) (hc : 0 ≤ c)
    (A B : Finset V) :
    |rectangle A B K| ≤ c * (Real.sqrt A.card * Real.sqrt B.card) := by
  classical
  let f (y : V) : ℝ := if y ∈ B then 1 else 0
  have hf : (∑ y, (f y)^2) = (B.card : ℝ) := by simp [f, ite_pow]
  have h := hk f
  rw [hf] at h
  simp only [f, mul_ite, mul_one, mul_zero, Fintype.sum_ite_mem] at h
  have hg : (∑ x ∈ A, (∑ y ∈ B, K x y)^2) ≤ c^2 * B.card :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _).trans h
  have hs := sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ)) (fun x => ∑ y ∈ B, K x y)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hs
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _)]
  apply (hs.trans (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _))).trans
  exact (mul_left_comm _ _ _).le

variable {ι T : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] [DecidableEq T]

/-- `K i j` is the individual centered matrix divided by `q*t`. Thus
`∑ j, K i j` is the averaged matrix divided by `q`. -/
def wordKernel (K : ι → T → V → V → ℝ) (N : ℝ) (j : ι → T) (x y : ι → V) :=
  (∏ i, K i (j i) (x i) (y i)) / N

def localKernel (K : ι → T → V → V → ℝ) (U : Finset ι) (w : U → T) (i : ι) :=
  if hi : i ∈ U then K i (w ⟨i,hi⟩) else fun x y => ∑ a, K i a x y

omit [Fintype V] in
theorem word_factor (K : ι → T → V → V → ℝ) (N : ℝ) (U : Finset ι) (w : U → T)
    (x y : ι → V) :
    (∑ j : ι → T with (fun i : U => j i) = w, wordKernel K N j x y) =
      (∏ i, localKernel K U w i (x i) (y i)) / N := by
  let matchAt (i : ι) (a : T) := if hi : i ∈ U then a = w ⟨i,hi⟩ else True
  classical
  have ht (i : ι) : localKernel K U w i (x i) (y i) =
      ∑ a, if matchAt i a then K i a (x i) (y i) else 0 := by
    by_cases hi : i ∈ U <;> simp [matchAt, localKernel, hi]
  have iff (j : ι → T) : (∀ i, matchAt i (j i)) ↔ (fun i : U => j i) = w := by
    constructor
    · intro H
      funext i
      simpa [matchAt, i.property] using H i.val
    · intro H i
      by_cases hi : i ∈ U
      · simpa [matchAt, hi] using congrFun H ⟨i,hi⟩
      · simp [matchAt, hi]
  simp_rw [ht]
  rw [Fintype.prod_sum]
  simp only [wordKernel, ← sum_div, sum_filter]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.prod_ite_zero (p := fun i => matchAt i (j i))
    (f := fun i => K i (j i) (x i) (y i))]
  simp only [iff]

theorem cylinder_of_norms [Nonempty T] (K : ι → T → V → V → ℝ)
    {c N : ℝ} (hc : 0 ≤ c) (hN : 0 < N)
    (indiv : ∀ i a, L2Bound (K i a) (c / Real.sqrt (Fintype.card T)))
    (avg : ∀ i, L2Bound (fun x y => ∑ a, K i a x y) c) :
    CylinderNorm (wordKernel K N) (fun _ => 1 / N) (fun _ => 1 / N)
      (c ^ Fintype.card ι) := by
  intro U w A B
  let b (i : ι) := c / (if i ∈ U then Real.sqrt (Fintype.card T) else 1)
  have hl (i) : L2Bound (localKernel K U w i) (b i) := by
    by_cases hi : i ∈ U
    · simpa [localKernel, b, hi] using indiv i (w ⟨i,hi⟩)
    · simpa [localKernel, b, hi] using avg i
  have hprod : ∏ i, b i = c ^ Fintype.card ι /
      Real.sqrt ((Fintype.card T : ℝ) ^ U.card) := by
    unfold b
    rw [prod_div_distrib, Fintype.prod_ite_mem, prod_const, card_univ, prod_const]
    rw [← Real.sqrt_sq (show 0 ≤ Real.sqrt (Fintype.card T) ^ U.card by positivity),
      ← pow_mul, Nat.mul_comm U.card, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
  have h := tensor_bound _ b hl
  rw [hprod] at h
  have hrect := h.rect (by positivity) A B
  have he : fixSum (wordKernel K N) A B U w =
      rectangle A B (fun x y => ∏ i, localKernel K U w i (x i) (y i)) / N := by
    unfold fixSum rectangle
    rw [sum_comm]
    simp_rw [sum_div]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun y _ => word_factor K N U w x y
  rw [he, abs_div, show |N| = N from abs_of_pos hN]
  apply (div_le_div_of_nonneg_right hrect hN.le).trans
  simp only [sum_const, nsmul_eq_mul, mul_one_div,
    Real.sqrt_div (Nat.cast_nonneg _)]
  rw [div_mul_div_comm, Real.mul_self_sqrt hN.le, ← mul_div_assoc]

end Tensor

section Compression

variable {ι T X Y U V : Type*} [DecidableEq ι] [DecidableEq T] [Fintype ι] [Fintype T]

theorem CylinderNorm.unfixed {M : (ι → T) → X → Y → ℝ}
    {μ : X → ℝ} {ν : Y → ℝ} {C : ℝ} (hM : CylinderNorm M μ ν C)
    (A : Finset X) (B : Finset Y) :
    |∑ j, rectangle A B (M j)| ≤
      C * (Real.sqrt (∑ x ∈ A, μ x) * Real.sqrt (∑ y ∈ B, ν y)) := by
  let w : ↥(∅ : Finset ι) → T := fun i => False.elim (notMem_empty _ i.property)
  have h := hM ∅ w A B
  have e (j : ι → T) : (fun i : ↥(∅ : Finset ι) => j i) = w := by
    funext i
    exact False.elim (notMem_empty _ i.property)
  simpa [fixSum, e, rectangle] using h

/-- Passing to cells sums the actual subsets, not their affine hulls. -/
theorem compress_rect [DecidableEq U] [DecidableEq V]
    (a : X → Finset U) (b : Y → Finset V)
    (ha : Pairwise fun x x' => Disjoint (a x) (a x'))
    (hb : Pairwise fun y y' => Disjoint (b y) (b y'))
    (K : U → V → ℝ) (A : Finset X) (B : Finset Y) :
    rectangle A B (fun x y => rectangle (a x) (b y) K) =
      rectangle (A.biUnion a) (B.biUnion b) K := by
  unfold rectangle
  rw [sum_biUnion (show (A : Set X).PairwiseDisjoint a from fun _ _ _ _ h => ha h)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => (sum_biUnion
    (show (B : Set Y).PairwiseDisjoint b from fun _ _ _ _ h => hb h)).symm

theorem CylinderNorm.compress [DecidableEq U] [DecidableEq V]
    {K : (ι → T) → U → V → ℝ} {μ : U → ℝ} {ν : V → ℝ} {C : ℝ}
    (hK : CylinderNorm K μ ν C) (a : X → Finset U) (b : Y → Finset V)
    (ha : Pairwise fun x x' => Disjoint (a x) (a x'))
    (hb : Pairwise fun y y' => Disjoint (b y) (b y')) :
    CylinderNorm (fun j x y => rectangle (a x) (b y) (K j))
      (fun x => ∑ u ∈ a x, μ u) (fun y => ∑ v ∈ b y, ν v) C := by
  intro I w A B
  have h := hK I w (A.biUnion a) (B.biUnion b)
  rw [sum_biUnion (show (A : Set X).PairwiseDisjoint a from fun _ _ _ _ h => ha h),
    sum_biUnion (show (B : Set Y).PairwiseDisjoint b from fun _ _ _ _ h => hb h)] at h
  apply le_trans _ h
  apply le_of_eq
  exact congrArg abs (sum_congr rfl fun j _ => compress_rect a b ha hb (K j) A B)

def maskedEntry (M : (ι → T) → X → Y → ℝ)
    (u : X → ι → T) (v : Y → ι → T) (R R' : Finset ι) (k : ℕ) (x : X) (y : Y) :=
  ∑ j, (if (R \ hits (u x) j).card ≤ k then (1 : ℝ) else 0) *
    ((if (R' \ hits (v y) j).card ≤ k then (1 : ℝ) else 0) * M j x y)

theorem masked_rectangle (M : (ι → T) → X → Y → ℝ) (A : Finset X) (B : Finset Y)
    (u : X → ι → T) (v : Y → ι → T) (R R' : Finset ι) (k : ℕ) :
    rectangle A B (maskedEntry M u v R R' k) = maskedSum M A B u v R R' k := by
  unfold rectangle maskedEntry maskedSum
  rw [sum_comm (s := univ) (t := A)]
  exact sum_congr rfl fun _ _ => sum_comm

theorem masked_entry_small {M : (ι → T) → X → Y → ℝ}
    (u : X → ι → T) (v : Y → ι → T) (R R' : Finset ι) (k : ℕ)
    {ε : ℝ} (x : X) (y : Y) (h : ∑ j, |M j x y| ≤ ε) :
    |maskedEntry M u v R R' k x y| ≤ ε := by
  unfold maskedEntry
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => ?_).trans h)
  split_ifs <;> simp

end Compression

section Summation

variable {X Y P Q Z L : Type*}

theorem split_rows [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
    (A : Finset X) (B : Finset Y) (a : X → P) (b : Y → Q)
    (M : P → Q → X → Y → ℝ) :
    rectangle A B (fun x y => M (a x) (b y) x y) =
      ∑ p, ∑ q, rectangle (A.filter fun x => a x = p) (B.filter fun y => b y = q) (M p q) := by
  unfold rectangle
  rw [← Finset.sum_fiberwise A a]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm (s := univ)]
  refine sum_congr rfl fun x hx => ?_
  dsimp only
  rw [(mem_filter.mp hx).2, ← Finset.sum_fiberwise B b]
  exact sum_congr rfl fun q _ => sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2]

theorem abs_sum_bound (S : Finset X) (f : X → ℝ) {D : ℝ} (h : ∀ x ∈ S, |f x| ≤ D) :
    |∑ x ∈ S, f x| ≤ (S.card : ℝ) * D := by
  simpa only [sum_const, nsmul_eq_mul] using
    (abs_sum_le_sum_abs f S).trans (sum_le_sum h)

theorem average_labels [Fintype Z] [Nonempty Z] [Fintype L] (f : Z → L → ℝ)
    {D : ℝ} (h : ∀ z l, |f z l| ≤ D) :
    |(∑ z, ∑ l, f z l) / (Fintype.card Z : ℝ)| ≤ (Fintype.card L : ℝ) * D := by
  have hz : |(Fintype.card Z : ℝ)| = (Fintype.card Z : ℝ) := abs_of_nonneg (by positivity)
  rw [abs_div, hz, div_le_iff₀ (by positivity), mul_comm _ (Fintype.card Z : ℝ)]
  simpa only [card_univ] using abs_sum_bound univ _ (fun z _ =>
    abs_sum_bound univ (f z) (fun l _ => h z l))

theorem filtered_le (A : Finset X) (p : X → Prop) [DecidablePred p]
    (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ A with p x, f x ≤ ∑ x ∈ A, f x :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => hf x

end Summation

/-- A single active set with fixed inactive questions. Cell types may vary
with the label. Alice's types may also depend on color; Bob's may not. -/
structure Book (ι T I Z L : Type) where
  X : Z → L → Type
  Y : L → Type
  A : ∀ z l, Finset (X z l)
  B : ∀ l, Finset (Y l)
  μ : ∀ z l, X z l → ℝ
  ν : ∀ l, Y l → ℝ
  u : ∀ z l, X z l → ι → T
  v : ∀ l, Y l → ι → T
  ra : ∀ z l, X z l → Finset ι
  rb : ∀ l, Y l → Finset ι
  M : ∀ z l, (ι → T) → X z l → Y l → ℝ
  good : ∀ z l, X z l → Y l → Finset I

namespace Book

variable {ι T I Z L : Type}
  [Fintype ι] [DecidableEq ι] [Fintype T] [DecidableEq T] [Nonempty T]
  [Fintype I] [DecidableEq I] [Fintype Z] [Nonempty Z] [Fintype L] [DecidableEq L]
  (D : Book ι T I Z L)

structure Bounds (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  alice : ∀ z l x, 0 ≤ D.μ z l x
  bob : ∀ l y, 0 ≤ D.ν l y
  totalA : ∀ z, ∑ l, ∑ x ∈ D.A z l, D.μ z l x ≤ 1
  totalB : ∀ l, ∑ y ∈ D.B l, D.ν l y ≤ 1
  norm : ∀ z l, CylinderNorm (D.M z l) (D.μ z l) (D.ν l) C

/-- A restriction `P` of a coarse routing to `J` has a single pre-fine
Bob mass `β P`. There is deliberately no bound on the number of routings. -/
structure Charge (J : Finset I) (H : ℝ) where
  P : Type
  [finite : Fintype P]
  [dec : DecidableEq P]
  left : ∀ z l, D.X z l → P
  right : ∀ l, D.Y l → P
  allowed : Z → P → Finset L
  match_iff : ∀ z l, ∀ x ∈ D.A z l, ∀ y ∈ D.B l,
    J ⊆ D.good z l x y ↔ left z l x = right l y ∧ l ∈ allowed z (left z l x)
  β : P → ℝ
  nonneg : ∀ p, 0 ≤ β p
  total : ∑ p, β p ≤ 1
  dominated : ∀ l p, ∑ y ∈ D.B l with right l y = p, D.ν l y ≤ β p
  counts : ∀ p, ∑ z, ((allowed z p).card : ℝ) ≤ Fintype.card Z * H

attribute [instance] Charge.finite Charge.dec

def leftRows (R : Finset ι) (z : Z) (l : L) := (D.A z l).filter fun x => D.ra z l x = R
def rightRows (R' : Finset ι) (l : L) := (D.B l).filter fun y => D.rb l y = R'
def entry (k : ℕ) (R R' : Finset ι) (z : Z) (l : L) :=
  maskedEntry (D.M z l) (D.u z l) (D.v l) R R' k
def block (R R' : Finset ι) (F : ∀ z l, D.X z l → D.Y l → ℝ) :=
  (∑ z, ∑ l, rectangle (D.leftRows R z l) (D.rightRows R' l) (F z l)) / Fintype.card Z

variable {D} {C H : ℝ} {J : Finset I}

def Charge.α (Q : D.Charge J H) (z : Z) (p : Q.P) (l : L) :=
  ∑ x ∈ D.A z l with Q.left z l x = p, D.μ z l x

omit [Nonempty T] [Fintype I] [DecidableEq I] [Nonempty Z] [DecidableEq L] in
theorem Charge.totalA (Q : D.Charge J H) (h : D.Bounds C) (z : Z) :
    ∑ p, ∑ l ∈ Q.allowed z p, Q.α z p l ≤ 1 := by
  apply le_trans _ (h.totalA z)
  calc
    _ ≤ ∑ p, ∑ l, Q.α z p l :=
      sum_le_sum fun p _ => sum_le_sum_of_subset_of_nonneg (subset_univ _) fun l _ _ =>
        sum_nonneg fun x _ => h.alice z l x
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun l _ => Finset.sum_fiberwise (D.A z l) (Q.left z l) (D.μ z l)

omit [Fintype I] in
theorem fixed_prediction (h : D.Bounds C) (Q : D.Charge J H) (hH : 0 ≤ H)
    (k : ℕ) (R R' : Finset ι) :
    |D.block R R' (fun z l x y =>
      (if J ⊆ D.good z l x y then (1 : ℝ) else 0) * D.entry k R R' z l x y)| ≤
      9 ^ Fintype.card ι * C * Real.sqrt H := by
  let W (z : Z) (p : Q.P) (l : L) := rectangle
    ((D.leftRows R z l).filter fun x => Q.left z l x = p)
    ((D.rightRows R' l).filter fun y => Q.right l y = p) (D.entry k R R' z l)
  have he (z : Z) (l : L) :
      rectangle (D.leftRows R z l) (D.rightRows R' l) (fun x y =>
        (if J ⊆ D.good z l x y then (1 : ℝ) else 0) * D.entry k R R' z l x y) =
      ∑ p, if l ∈ Q.allowed z p then W z p l else 0 := by
    refine Eq.trans ?_ (group_predictions (D.leftRows R z l) (D.rightRows R' l)
      (Q.left z l) (Q.right l) (fun p => l ∈ Q.allowed z p) (D.entry k R R' z l))
    unfold rectangle
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    simp only [Q.match_iff z l x (mem_filter.mp hx).1 y (mem_filter.mp hy).1,
      ite_mul, one_mul, zero_mul]
  have hs (z : Z) :
      (∑ l, rectangle (D.leftRows R z l) (D.rightRows R' l) (fun x y =>
        (if J ⊆ D.good z l x y then (1 : ℝ) else 0) * D.entry k R R' z l x y)) =
      ∑ p, ∑ l ∈ Q.allowed z p, W z p l := by
    simp_rw [he]
    rw [sum_comm]
    exact sum_congr rfl fun p _ => Fintype.sum_ite_mem _ _
  unfold block
  simp_rw [hs]
  have hc := h.nonneg
  refine color_rectangles Q.allowed Q.α Q.β hH (by positivity)
    (fun z p l => sum_nonneg fun x _ => h.alice z l x)
    Q.nonneg (Q.totalA h) Q.total Q.counts W ?_
  intro z p l _
  unfold W entry
  rw [masked_rectangle]
  have ha : ∑ x ∈ D.leftRows R z l with Q.left z l x = p, D.μ z l x ≤ Q.α z p l :=
    sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset _ _))
      (fun x _ _ => h.alice z l x)
  have hb : ∑ y ∈ D.rightRows R' l with Q.right l y = p, D.ν l y ≤ Q.β p :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset _ _))
      (fun y _ _ => h.bob l y)).trans (Q.dominated l p)
  refine (frozen_sum (h.alice z l) (h.bob l) hc (h.norm z l) _ _ ha hb
    (D.u z l) (D.v l) R R' k).trans ?_
  rw [mul_assoc]
  have ht : (1 : ℝ) ≤ Fintype.card T := by exact_mod_cast Fintype.card_pos (α := T)
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (div_le_self hc ?_) (by positivity)) (by positivity)
  exact Real.one_le_sqrt.mpr (one_le_pow₀ ht)

theorem selected_bound (h : D.Bounds C) (hH : 0 ≤ H)
    (τ : ℝ) (charge : ∀ J : Finset I, τ ≤ J.card → Nonempty (D.Charge J H))
    (k : ℕ) (R R' : Finset ι) :
    |D.block R R' (fun z l x y =>
      if τ ≤ (D.good z l x y).card then D.entry k R R' z l x y else 0)| ≤
      3 ^ Fintype.card I * (9 ^ Fintype.card ι * C * Real.sqrt H) := by
  have hc := h.nonneg
  have he := expand_bound univ (fun J : Finset I => τ ≤ J.card)
    (fun _ _ hsub hτ => hτ.trans (Nat.cast_le.mpr (card_le_card hsub)))
    (fun J => D.block R R' (fun z l x y =>
      (if J ⊆ D.good z l x y then (1 : ℝ) else 0) * D.entry k R R' z l x y))
    (C := 9 ^ Fintype.card ι * C * Real.sqrt H) (by positivity)
    (fun J _ hJ => fixed_prediction h (Classical.choice (charge J hJ)) hH k R R')
  simp only [block, rectangle, div_eq_mul_inv, expand_mul, expand_sum,
    expand_exact, univ_inter, card_univ] at he
  simpa only [block, rectangle, div_eq_mul_inv, ite_mul, one_mul, zero_mul] using he

omit [DecidableEq I] [Fintype I] [DecidableEq L] in
theorem large_overlap (h : D.Bounds C) (k d : ℕ) (R R' : Finset ι)
    (hd : d ≤ (R ∩ R').card) :
    |D.block R R' (D.entry k R R')| ≤ Fintype.card L *
      (9 ^ Fintype.card ι * (C / Real.sqrt ((Fintype.card T : ℝ) ^ (d-2*k)))) := by
  apply average_labels
  intro z l
  unfold entry
  rw [masked_rectangle]
  have ha : ∑ x ∈ D.leftRows R z l, D.μ z l x ≤ 1 :=
    (filtered_le _ _ _ (h.alice z l)).trans
      ((single_le_sum (f := fun a => ∑ x ∈ D.A z a, D.μ z a x)
        (fun a _ => sum_nonneg fun x _ => h.alice z a x) (mem_univ l)).trans (h.totalA z))
  have hb : ∑ y ∈ D.rightRows R' l, D.ν l y ≤ 1 :=
    (filtered_le _ _ _ (h.bob l)).trans (h.totalB l)
  refine (frozen_sum (h.alice z l) (h.bob l) h.nonneg (h.norm z l) _ _ ha hb
    (D.u z l) (D.v l) R R' k).trans ?_
  rw [Real.sqrt_one, mul_one, mul_one]
  have ht : (1 : ℝ) ≤ Fintype.card T := by exact_mod_cast Fintype.card_pos (α := T)
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left h.nonneg (by positivity)
    (Real.sqrt_le_sqrt (pow_le_pow_right₀ ht (Nat.sub_le_sub_right hd _)))) (by positivity)

variable (D)

def full (F : ∀ z l, D.X z l → D.Y l → ℝ) :=
  (∑ z, ∑ l, rectangle (D.A z l) (D.B l) (F z l)) / Fintype.card Z

def kept (k : ℕ) := D.full (fun z l x y =>
  D.entry k (D.ra z l x) (D.rb l y) z l x y)

omit [Nonempty T] [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I]
    [DecidableEq L] [Nonempty Z] in
theorem full_group (F : ∀ (_ _ : Finset ι) z l, D.X z l → D.Y l → ℝ) :
    D.full (fun z l x y => F (D.ra z l x) (D.rb l y) z l x y) =
      ∑ R, ∑ R', D.block R R' (F R R') := by
  have he (z : Z) (l : L) := split_rows (D.A z l) (D.B l) (D.ra z l) (D.rb l)
    (fun R R' => F R R' z l)
  unfold full block leftRows rightRows
  simp_rw [he]
  simp only [← sum_div]
  congr 1
  conv_lhs =>
    arg 2
    ext z
    rw [sum_comm]
    arg 2
    ext R
    rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

variable {D}

omit [Nonempty T] [Fintype I] [DecidableEq I] [DecidableEq L] in
theorem pair_error (k d : ℕ) (τ : ℝ) {E ε : ℝ} (hε : 0 ≤ ε)
    (hcells : ∀ z l, ((D.A z l).card : ℝ) * (D.B l).card ≤ E)
    (bad : ∀ z l, ∀ x ∈ D.A z l, ∀ y ∈ D.B l,
      (D.ra z l x ∩ D.rb l y).card < d → (D.good z l x y).card < τ →
        ∑ j, |D.M z l j x y| ≤ ε) :
    |D.kept k - D.full (fun z l x y =>
      if d ≤ (D.ra z l x ∩ D.rb l y).card ∨ τ ≤ (D.good z l x y).card
      then D.entry k (D.ra z l x) (D.rb l y) z l x y else 0)| ≤
      Fintype.card L * (E * ε) := by
  unfold kept full rectangle
  rw [← sub_div, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  apply average_labels
  intro z l
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hcells z l) hε)
  rw [mul_assoc]
  refine abs_sum_bound _ _ fun x hx => abs_sum_bound _ _ fun y hy => ?_
  split_ifs with h
  · simpa using hε
  · rw [sub_zero]
    exact masked_entry_small _ _ _ _ _ x y (bad z l x hx y hy
      (lt_of_not_ge (fun he => h (.inl he))) (lt_of_not_ge (fun he => h (.inr he))))

/-- Equations (12), (13), (15) before the final sum over active sets.
Only (12) and (13) have a blind label count. The small-pair error is
removed before the frozen sets are summed, so it pays no `4^m` either. -/
theorem retained_bound (h : D.Bounds C) (k d : ℕ) (τ : ℝ) {E ε : ℝ}
    (hH : 0 ≤ H) (hε : 0 ≤ ε)
    (hcells : ∀ z l, ((D.A z l).card : ℝ) * (D.B l).card ≤ E)
    (bad : ∀ z l, ∀ x ∈ D.A z l, ∀ y ∈ D.B l,
      (D.ra z l x ∩ D.rb l y).card < d → (D.good z l x y).card < τ →
        ∑ j, |D.M z l j x y| ≤ ε)
    (charge : ∀ J : Finset I, τ ≤ J.card → Nonempty (D.Charge J H)) :
    |D.kept k| ≤ Fintype.card L * (E * ε) +
      4 ^ Fintype.card ι * (Fintype.card L *
        (9 ^ Fintype.card ι * (C / Real.sqrt ((Fintype.card T : ℝ) ^ (d-2*k)))) +
        3 ^ Fintype.card I * (9 ^ Fintype.card ι * C * Real.sqrt H)) := by
  let F (R R' : Finset ι) (z : Z) (l : L) (x : D.X z l) (y : D.Y l) :=
    if d ≤ (R ∩ R').card ∨ τ ≤ (D.good z l x y).card
    then D.entry k R R' z l x y else 0
  have hdiff := pair_error k d τ hε hcells bad
  change |D.kept k - D.full (fun z l x y => F (D.ra z l x) (D.rb l y) z l x y)| ≤ _ at hdiff
  rw [full_group] at hdiff
  have ht := abs_add_le (D.kept k - (∑ R, ∑ R', D.block R R' (F R R')))
    (∑ R, ∑ R', D.block R R' (F R R'))
  rw [sub_add_cancel] at ht
  apply ht.trans
  have hc := h.nonneg
  have budget (R R' : Finset ι) : |D.block R R' (F R R')| ≤
      Fintype.card L *
        (9 ^ Fintype.card ι * (C / Real.sqrt ((Fintype.card T : ℝ) ^ (d-2*k)))) +
        3 ^ Fintype.card I * (9 ^ Fintype.card ι * C * Real.sqrt H) := by
    by_cases hd : d ≤ (R ∩ R').card
    · have e : F R R' = D.entry k R R' := by funext z l x y; simp [F, hd]
      rw [e]
      exact le_add_of_le_of_nonneg (large_overlap h k d R R' hd) (by positivity)
    · simp only [F, hd, false_or]
      exact le_add_of_nonneg_of_le (by positivity) (selected_bound h hH τ charge k R R')
  have hsum := abs_sum_bound univ _ (fun R _ => abs_sum_bound univ _ (fun R' _ => budget R R'))
  simp only [card_univ, Fintype.card_finset, Nat.cast_pow, Nat.cast_ofNat] at hsum
  rw [← mul_assoc, ← mul_pow, show (2 : ℝ) * 2 = 4 by norm_num] at hsum
  exact add_le_add hdiff hsum

end Book

section Accounts

def matrixCost (b : ℝ) := 100 * ((3*b^2)^4)^2
def centre (b : ℝ) := dy (-(2*b^2))
def restore (b : ℝ) (M m : ℕ) := dy (-(3*b^2)) ^ (M-m)
def tensorCost (b : ℝ) (m : ℕ) := (matrixCost b * centre b)^m
def labelsCost (s b : ℝ) (M : ℕ) := dy (3*s*b*M)
def cellPairs (b : ℝ) (m : ℕ) := dy (2 * (b^2 : ℝ)^(4/3 : ℝ) * m)
def lowPhase (b : ℝ) (m : ℕ) := dy (-(b^2*b)*m)
def discardCost (s b : ℝ) (m : ℕ) := dy (-(b^2*s^10)*m/4096)
def colorCost (s b : ℝ) (M : ℕ) := dy (-(3*b)/(40*s^3)*M)
def allowance (b : ℝ) (M : ℕ) (r : ℝ) := dy ((-2*b^2 + (r-1))*M)

theorem dy_one : dy 1 = 2 := by simp [dy]
theorem dy_zero : dy 0 = 1 := by simp [dy]

theorem restore_pos (b : ℝ) (M m : ℕ) : 0 < restore b M m :=
  pow_pos (dy_pos _) _

theorem restore_le (b : ℝ) (M m : ℕ) : restore b M m ≤ 1 := by
  unfold restore
  exact pow_le_one₀ (dy_pos _).le
    ((dy_mono (neg_nonpos.mpr (show 0 ≤ 3*b^2 by positivity))).trans dy_zero.le)

theorem tensorCost_nn (b : ℝ) (m : ℕ) : 0 ≤ tensorCost b m := by
  unfold tensorCost matrixCost centre
  exact pow_nonneg (mul_nonneg (by positivity) (dy_pos _).le) _

/-- `4·9·3` pays for both frozen sets, both signed masks and the signed
agreement subsets. One bit of `D*` is kept for the choice of active set. -/
theorem matrix_overhead {s b : ℝ} (h : b = dy (s^100)) (hb : 1000 ≤ b) :
    108 * matrixCost b ≤ dy (20*s^100 - 1) := by
  have h0 : 0 ≤ b := by linarith
  have ht : dy (20*s^100) = b^20 := by
    rw [h, ← dy_pow, mul_comm (20 : ℝ)]
    norm_num
  rw [dy_sub, dy_one, ht, le_div_iff₀ (by norm_num)]
  unfold matrixCost
  have h4 : (1000:ℝ)^4 ≤ b^4 := pow_le_pow_left₀ (by norm_num) hb 4
  linarith [mul_le_mul_of_nonneg_right h4 (pow_nonneg h0 16), pow_nonneg h0 16]

theorem factor_budget {s b : ℝ} (hs : 65536 ≤ s) (h : b = dy (s^100))
    (hb : s^1000 ≤ b) {M m i : ℕ} (hm : m ≤ M) (hi : i ≤ M) :
    restore b M m * (4^m * (3^i * (9^m * tensorCost b m))) ≤
      dy ((-2*b^2 + (20*s^100-1))*M - b^2*(M-(m:ℝ))) := by
  have hb1 := (size_reserve hs hb).2.1
  have hm1 : 1 ≤ matrixCost b := by
    have ht : 1 ≤ 3*b^2 := by nlinarith
    have ht' := one_le_pow₀ (one_le_pow₀ ht (n := 4)) (n := 2)
    unfold matrixCost
    linarith
  have hfac : (4:ℝ)^m * (3^i * (9^m * matrixCost b ^ m)) ≤ dy ((20*s^100-1)*M) := by
    rw [dy_pow]
    calc
      _ ≤ 4^M * (3^M * (9^M * matrixCost b ^ M)) := by
        have := zero_le_one.trans hm1
        gcongr <;> norm_num
      _ = (108 * matrixCost b)^M := by
        rw [← mul_pow, ← mul_pow, ← mul_pow]
        congr 1
        ring
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg (by norm_num) (zero_le_one.trans hm1))
        (matrix_overhead h hb1) _
  have hc : 0 ≤ centre b := (dy_pos _).le
  calc
    _ = restore b M m * ((4:ℝ)^m * (3^i * (9^m * matrixCost b ^ m))) *
        centre b ^ m := by unfold tensorCost; rw [mul_pow]; ring
    _ ≤ restore b M m * dy ((20*s^100-1)*M) * centre b ^ m :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hfac (restore_pos _ _ _).le) (pow_nonneg hc _)
    _ = _ := by
      unfold restore centre
      rw [← dy_pow, ← dy_pow, Nat.cast_sub hm, ← dy_add, ← dy_add]
      congr 1
      ring

theorem factor_budget_simple {s b : ℝ} (hs : 65536 ≤ s) (h : b = dy (s^100))
    (hb : s^1000 ≤ b) {M m : ℕ} (hm : m ≤ M) :
    restore b M m * (4^m * (9^m * tensorCost b m)) ≤
      dy ((-2*b^2 + (20*s^100-1))*M) := by
  have hf := factor_budget hs h hb hm (Nat.zero_le M)
  rw [pow_zero, one_mul] at hf
  exact hf.trans (dy_mono (sub_le_self _ (mul_nonneg (sq_nonneg b)
    (sub_nonneg.mpr (Nat.cast_le.mpr hm)))))

/-- Equation (10), including `m = 0`. The full `Lξ` saving is available
before taking a common rate for (10) and (12). -/
theorem inactive_bound_sharp {s b : ℝ} (hs : 65536 ≤ s) (h : b = dy (s^100))
    (hb : s^1000 ≤ b) {M m : ℕ} (hm : m ≤ M)
    (few : (M : ℝ)/s^15 ≤ (M : ℝ) - m) :
    restore b M m * (labelsCost s b M * tensorCost b m) ≤
      allowance b M (3*s*b + 20*s^100 - b^2/s^15) := by
  have hf := factor_budget hs h hb hm (Nat.zero_le M)
  rw [pow_zero, one_mul] at hf
  have ht : tensorCost b m ≤ 4^m * (9^m * tensorCost b m) := by
    have hc := tensorCost_nn b m
    exact (le_mul_of_one_le_left hc (one_le_pow₀ (by norm_num))).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left ht
    (restore_pos _ _ _).le).trans hf) (dy_pos _).le).trans ?_
  unfold allowance
  rw [← dy_add]
  apply dy_mono
  have hs0 : 0 < s := by linarith
  have hp := (div_le_iff₀ (by positivity : 0 < s^15)).mp few
  field_simp
  linarith [mul_le_mul_of_nonneg_left hp (sq_nonneg b)]

theorem inactive_bound {s b : ℝ} (hs : 65536 ≤ s) (h : b = dy (s^100))
    (hb : s^1000 ≤ b) {M m : ℕ} (hm : m ≤ M)
    (few : (M : ℝ)/s^15 ≤ (M : ℝ) - m) :
    restore b M m * (labelsCost s b M * tensorCost b m) ≤
      allowance b M (blindRate s b) := by
  refine (inactive_bound_sharp hs h hb hm few).trans (dy_mono ?_)
  have hs0 : 0 < s := by linarith
  unfold blindRate
  gcongr
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

theorem overlap_budget {s : ℝ} (hs : 65536 ≤ s) {M m k d : ℕ}
    (many : M ≤ 2*m) (hk : (k:ℝ)*s^16 ≤ m) (hd : (m:ℝ) ≤ d*s^15) :
    (M : ℝ) ≤ 4 * ↑(d - 2*k) * s^15 := by
  have hs0 : 0 < s := by linarith
  have he : (d:ℝ) ≤ ↑(d-2*k) + 2*(k:ℝ) := by
    exact_mod_cast (show d ≤ d-2*k+2*k by omega)
  have hm : (M : ℝ) ≤ 2*m := by exact_mod_cast many
  have h4 : 4 * ((k:ℝ)*s^15) ≤ (k:ℝ)*s^16 := by
    linarith [mul_le_mul_of_nonneg_right (show 4 ≤ s by linarith)
      (show 0 ≤ (k:ℝ)*s^15 by positivity)]
  linarith [mul_le_mul_of_nonneg_right he (pow_nonneg hs0.le 15)]

/-- Equation (12) retains `m` in the exponent `-Lξm/4`. -/
theorem overlap_loss_sharp {s b : ℝ} (hs : 65536 ≤ s) (h : b = dy (s^100))
    (hb : s^1000 ≤ b) {M m k d : ℕ} (hm : m ≤ M)
    (hk : (k:ℝ)*s^16 ≤ m) (hd : (m:ℝ) ≤ d*s^15) :
    restore b M m * (4^m * (labelsCost s b M *
      (9^m * (tensorCost b m / Real.sqrt (dy (b^2) ^ (d-2*k)))))) ≤
      dy ((-2*b^2 + (3*s*b + 20*s^100-1))*M - b^2*m/(4*s^15)) := by
  let t := Real.sqrt (dy (b^2) ^ (d-2*k))
  have ht : 0 ≤ labelsCost s b M / t := div_nonneg (dy_pos _).le (Real.sqrt_nonneg _)
  apply le_trans _ (le_trans
    (mul_le_mul_of_nonneg_right (factor_budget_simple hs h hb hm) ht) ?_)
  · exact le_of_eq (by unfold t; ring)
  unfold labelsCost t
  rw [← dy_pow, dy_half, ← dy_sub, ← dy_add]
  apply dy_mono
  have hs0 : 0 < s := by linarith
  have hgap := overlap_budget hs (le_refl (2*m)) hk hd
  push_cast at hgap
  field_simp
  linarith [mul_le_mul_of_nonneg_left hgap (sq_nonneg b)]

theorem overlap_loss {s b : ℝ} (hs : 65536 ≤ s) (h : b = dy (s^100))
    (hb : s^1000 ≤ b) {M m k d : ℕ} (hm : m ≤ M) (many : M ≤ 2*m)
    (hk : (k:ℝ)*s^16 ≤ m) (hd : (m:ℝ) ≤ d*s^15) :
    restore b M m * (4^m * (labelsCost s b M *
      (9^m * (tensorCost b m / Real.sqrt (dy (b^2) ^ (d-2*k)))))) ≤
      allowance b M (blindRate s b) := by
  refine (overlap_loss_sharp hs h hb hm hk hd).trans (dy_mono ?_)
  have hs0 : 0 < s := by linarith
  have he : (M:ℝ) ≤ 2*m := by exact_mod_cast many
  unfold blindRate
  field_simp
  linarith [mul_le_mul_of_nonneg_left he (sq_nonneg b)]

theorem discard_loss {s b : ℝ} {M m : ℕ} (many : M ≤ 2*m) :
    restore b M m * (labelsCost s b M * discardCost s b m) ≤
      allowance b M (discardRate s b) := by
  have hp : 0 ≤ labelsCost s b M * discardCost s b m :=
    mul_nonneg (dy_pos _).le (dy_pos _).le
  apply (mul_le_of_le_one_left hp (restore_le _ _ _)).trans
  unfold labelsCost discardCost allowance discardRate
  rw [← dy_add]
  apply dy_mono
  have he : (M:ℝ) ≤ 2*m := by exact_mod_cast many
  linarith [mul_le_mul_of_nonneg_left he (mul_nonneg (sq_nonneg b)
    (Even.pow_nonneg (by decide : Even 10) s))]

/-- Equation (13), with the active fraction `r = 1 - ξ` or any lower bound. -/
theorem phase_loss_at {s b r : ℝ} (hb : 0 ≤ b) {M m : ℕ} (hm : m ≤ M)
    (many : r * M ≤ (m : ℝ)) :
    restore b M m * (labelsCost s b M * (cellPairs b m * lowPhase b m)) ≤
      allowance b M (2*b^2 + 1 + 3*s*b + 2*(b^2 : ℝ)^(4/3 : ℝ) - b^2*b*r) := by
  have hp : 0 ≤ labelsCost s b M * (cellPairs b m * lowPhase b m) :=
    mul_nonneg (dy_pos _).le (mul_nonneg (dy_pos _).le (dy_pos _).le)
  apply (mul_le_of_le_one_left hp (restore_le _ _ _)).trans
  unfold labelsCost cellPairs lowPhase allowance
  rw [← dy_add, ← dy_add]
  apply dy_mono
  linarith [mul_le_mul_of_nonneg_left many (show 0 ≤ b^2*b by positivity),
    mul_le_mul_of_nonneg_left (show (m:ℝ) ≤ M by exact_mod_cast hm)
      (show 0 ≤ (b^2 : ℝ)^(4/3 : ℝ) by positivity)]

theorem phase_loss {s b : ℝ} (hb : 0 ≤ b) {M m : ℕ} (hm : m ≤ M) (many : M ≤ 2*m) :
    restore b M m * (labelsCost s b M * (cellPairs b m * lowPhase b m)) ≤
      allowance b M (phaseRate s b) := by
  have he : (M:ℝ) ≤ 2*m := by exact_mod_cast many
  simpa only [phaseRate, mul_one_div] using
    phase_loss_at (s := s) (r := 1/2) hb hm (by linarith)

/-- Equation (15). A bound `2^e` on mean label multiplicity costs exactly
`e/2` bits. There is no additional count of labels or predictions. -/
theorem color_loss_sharp {s b : ℝ} (hs : 65536 ≤ s) (h : b = dy (s^100))
    (hb : s^1000 ≤ b) {M m i : ℕ} (hm : m ≤ M) (hi : i ≤ M) (e : ℝ) :
    restore b M m * (4^m * (3^i * (9^m * tensorCost b m * Real.sqrt (dy e)))) ≤
      dy ((-2*b^2 + (20*s^100-1))*M + e/2) := by
  rw [← mul_assoc (3^i), ← mul_assoc (4^m), ← mul_assoc, dy_half, dy_add]
  refine mul_le_mul_of_nonneg_right ((factor_budget hs h hb hm hi).trans (dy_mono ?_))
    (dy_pos _).le
  exact sub_le_self _ (mul_nonneg (sq_nonneg b) (sub_nonneg.mpr (Nat.cast_le.mpr hm)))

theorem color_loss {s b : ℝ} (hs : 65536 ≤ s) (h : b = dy (s^100))
    (hb : s^1000 ≤ b) {M m i : ℕ} (hm : m ≤ M) (hi : i ≤ M) :
    restore b M m * (4^m * (3^i * (9^m * tensorCost b m * Real.sqrt (colorCost s b M)))) ≤
      allowance b M (colorRate s b) := by
  refine (color_loss_sharp hs h hb hm hi (-(3*b)/(40*s^3)*M)).trans_eq ?_
  unfold allowance colorRate
  congr 1
  ring

end Accounts

section Length

def sliceCap (s b : ℝ) (M : ℕ) :=
  allowance b M (blindRate s b) + allowance b M (discardRate s b) +
  allowance b M (blindRate s b) + allowance b M (phaseRate s b) +
  allowance b M (colorRate s b)

theorem allowance_pos (b : ℝ) (M : ℕ) (r : ℝ) : 0 < allowance b M r := dy_pos _

theorem few_ports {s b : ℝ} (hs : 65536 ≤ s) (h : b = dy (s^100)) (hb : s^1000 ≤ b)
    {M m : ℕ} (hm : m ≤ M) (few : (M:ℝ)/s^15 ≤ (M:ℝ)-m)
    {w : ℝ} (hw : |w| ≤ labelsCost s b M * tensorCost b m) :
    restore b M m * |w| ≤ sliceCap s b M := by
  refine (mul_le_mul_of_nonneg_left hw (restore_pos _ _ _).le).trans
    ((inactive_bound hs h hb hm few).trans ?_)
  unfold sliceCap
  linarith [allowance_pos b M (blindRate s b), allowance_pos b M (discardRate s b),
    allowance_pos b M (phaseRate s b), allowance_pos b M (colorRate s b)]

theorem many_ports {ι T I Z L : Type} [Fintype ι] [DecidableEq ι] [Fintype T]
    [DecidableEq T] [Nonempty T] [Fintype I] [DecidableEq I] [Fintype Z] [Nonempty Z]
    [Fintype L] [DecidableEq L] (D : Book ι T I Z L) {s b : ℝ} (hs : 65536 ≤ s)
    (h : b = dy (s^100)) (hb : s^1000 ≤ b)
    {M m k d : ℕ} (hm : m ≤ M) (many : M ≤ 2*m)
    (ha : Fintype.card ι = m) (hi : Fintype.card I ≤ M)
    (ht : (Fintype.card T : ℝ) = dy (b^2)) (hl : (Fintype.card L : ℝ) ≤ labelsCost s b M)
    (hk : (k:ℝ)*s^16 ≤ m) (hd : (m:ℝ) ≤ d*s^15) (τ : ℝ)
    (norm : D.Bounds (tensorCost b m))
    (hcells : ∀ z l, ((D.A z l).card : ℝ) * (D.B l).card ≤ cellPairs b m)
    (bad : ∀ z l, ∀ x ∈ D.A z l, ∀ y ∈ D.B l,
      (D.ra z l x ∩ D.rb l y).card < d → (D.good z l x y).card < τ →
        ∑ j, |D.M z l j x y| ≤ lowPhase b m)
    (charge : ∀ J : Finset I, τ ≤ J.card → Nonempty (D.Charge J (colorCost s b M)))
    {w : ℝ} (disc : |w - D.kept k| ≤ Fintype.card L * discardCost s b m) :
    restore b M m * |w| ≤ sliceCap s b M := by
  have hc := tensorCost_nn b m
  have hv := Book.retained_bound norm k d τ
    (show 0 ≤ colorCost s b M from (dy_pos _).le)
    (show 0 ≤ lowPhase b m from (dy_pos _).le) hcells bad charge
  rw [ha, ht, mul_add] at hv
  have hr := (restore_pos b M m).le
  have he : 0 ≤ cellPairs b m * lowPhase b m := mul_nonneg (dy_pos _).le (dy_pos _).le
  have hx : 0 ≤ (9:ℝ)^m * (tensorCost b m / Real.sqrt (dy (b^2) ^ (d-2*k))) :=
    mul_nonneg (by positivity) (div_nonneg hc (Real.sqrt_nonneg _))
  have h12 := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl hx)
      (by positivity : 0 ≤ (4:ℝ)^m)) hr).trans (overlap_loss hs h hb hm many hk hd)
  have h13 := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl he) hr).trans
    (phase_loss (s := s) (h ▸ (dy_pos _).le) hm many)
  have h15 := color_loss hs h hb hm hi
  have hd' := (mul_le_mul_of_nonneg_left (disc.trans
    (mul_le_mul_of_nonneg_right hl (show 0 ≤ discardCost s b m from (dy_pos _).le))) hr).trans
      (discard_loss many)
  have ht' := abs_add_le (w-D.kept k) (D.kept k)
  rw [sub_add_cancel] at ht'
  unfold sliceCap
  linarith only [mul_le_mul_of_nonneg_left ht' hr, mul_le_mul_of_nonneg_left hv hr,
    hd', h12, h13, h15, allowance_pos b M (blindRate s b)]

theorem sum_allowance (b : ℝ) (M : ℕ) (r : ℝ) :
    2 ^ M * allowance b M r = debit (centre b) M r := by
  unfold allowance debit centre
  rw [← dy_nat, ← dy_pow, ← dy_add, ← dy_add]
  congr 1
  ring

theorem full_cap {s g n : ℕ} (hs : 65536 ≤ s) (hg : 1 ≤ g) (hn : 1 ≤ n)
    {b : ℝ} (h : b = dy ((s:ℝ)^100)) :
    2 ^ (2*g*n) * sliceCap s b (2*g*n) ≤
      (centre b ^ (2*g) / 2 ^ (g+1) / 4) ^ n := by
  apply no_of_ledger hs hg hn (show 0 ≤ centre b from (dy_pos _).le)
  subst b
  simp only [sliceCap, mul_add, sum_allowance, le_refl]

/-- Exact active/inactive expansion; inactive questions are not conditioned
on the success of any test. -/
theorem active_expansion {P : Type*} [Fintype P] [DecidableEq P]
    (pay : P → ℝ) (b : ℝ) :
    (∏ i, pay i) = ∑ S : Finset P, restore b (Fintype.card P) S.card *
      ∏ i ∈ S, (pay i - dy (-(3*b^2))) := by
  let a := dy (-(3*b^2))
  have he (i : P) : pay i = (pay i - a) + a := by ring
  conv_lhs => arg 2; ext i; rw [he]
  rw [Fintype.prod_add]
  exact sum_congr rfl fun S _ => by rw [prod_const, card_compl, mul_comm]; rfl

theorem no_of_active {P : Type*} [Fintype P] [DecidableEq P]
    {s g n : ℕ} (hs : 65536 ≤ s) (hg : 1 ≤ g) (hn : 1 ≤ n)
    (hM : Fintype.card P = 2*g*n) {b : ℝ} (h : b = dy ((s:ℝ)^100))
    (F : Finset P → ℝ) {v : ℝ}
    (he : v = ∑ S, restore b (2*g*n) S.card * F S)
    (bound : ∀ S, restore b (2*g*n) S.card * |F S| ≤ sliceCap s b (2*g*n)) :
    v ≤ (centre b ^ (2*g) / 2 ^ (g+1) / 4) ^ n := by
  rw [he]
  apply le_trans _ (full_cap hs hg hn h)
  have hu : (∑ _S : Finset P, sliceCap s b (2*g*n)) =
      2 ^ (2*g*n) * sliceCap s b (2*g*n) := by simp [hM]
  rw [← hu]
  exact sum_le_sum fun S _ =>
    (mul_le_mul_of_nonneg_left (le_abs_self _) (restore_pos _ _ _).le).trans (bound S)

end Length

structure Levels where
  s : ℕ
  m : ℕ
  large : 65536 ≤ s
  live : 0 < m

namespace Levels
variable (p : Levels)

def b := dy ((p.s:ℝ)^100)
def h := p.s^16 + 3
def k := p.m / p.s^16
def d := ⌈(p.m:ℝ) / (p.s:ℝ)^15⌉₊
def K (i : ℕ) := scale p.s p.b p.m i
def cutoff (N : ℝ) (i : ℕ) := N / dy (p.K i)
def fee (i : ℕ) := dy (-(p.K i)/1024)
def reserve := dy (-(p.K 0)/2048)
def sideCost := ((p.h:ℝ)+2) * p.reserve
def countCost := dy ((p.b^2 : ℝ)^(4/3 : ℝ) * p.m)

theorem hs : (65536:ℝ) ≤ p.s := by exact_mod_cast p.large
theorem s1 : (1:ℝ) ≤ p.s := by linarith [p.hs]
theorem hm : (1:ℝ) ≤ p.m := by exact_mod_cast p.live
theorem hb : (p.s:ℝ)^1000 ≤ p.b := padding_real p.large
theorem hb1 : 1000 ≤ p.b := (size_reserve p.hs p.hb).2.1
theorem bpos : 0 < p.b := dy_pos _
theorem k_le : (p.k:ℝ) * (p.s:ℝ)^16 ≤ p.m := by
  exact_mod_cast Nat.div_mul_le_self p.m (p.s^16)
theorem d_ge : (p.m:ℝ) ≤ (p.d:ℝ)*(p.s:ℝ)^15 := by
  have := p.s1
  exact (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
theorem depth : p.m < p.h * (p.k+1) :=
  fuel_bound p.m p.s (by linarith [p.large])
theorem cutpos {N : ℝ} (hN : 0 < N) (i : ℕ) : 0 < p.cutoff N i :=
  div_pos hN (dy_pos _)
theorem increasing : Monotone p.K := scale_mono p.hs (Nat.cast_nonneg _)

theorem room : (2:ℝ) * (p.h + 2) ≤ p.K 0 / 4096 := by
  have h0 : p.b^2 ≤ p.K 0 := by
    unfold K scale
    exact (le_mul_of_one_le_right (sq_nonneg p.b) (one_le_pow₀ p.s1)).trans
      (le_mul_of_one_le_right (by positivity) p.hm)
  have h16 := le_self_pow₀ p.s1 (by decide : 16 ≠ 0)
  have he := mul_le_mul (show 1000 ≤ p.b from p.hb1) (size_reserve p.hs p.hb).1
    (by positivity) p.bpos.le
  rw [← sq] at he
  unfold h
  push_cast
  linarith [p.hs]

theorem pay_depth : (2:ℝ) * (p.h + 2) ≤ dy (p.K 0 / 4096) := by
  let n := 2*(p.h+2)
  have hn : (n:ℝ) = 2 * ((p.h:ℝ) + 2) := by unfold n; push_cast; rfl
  calc
    _ = (n:ℝ) := hn.symm
    _ ≤ dy n := by rw [dy_nat]; exact_mod_cast n.lt_two_pow_self.le
    _ ≤ _ := dy_mono (hn.le.trans p.room)

theorem discard : 2*p.sideCost ≤ discardCost p.s p.b p.m := by
  unfold sideCost reserve
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right p.pay_depth (dy_pos _).le).trans ?_
  unfold discardCost K scale
  rw [← dy_add]
  apply dy_mono
  norm_num
  linarith

theorem last_scale : 3 * p.K p.h ≤ (p.b^2:ℝ)^(4/3:ℝ) * p.m := by
  have hs3 : (3:ℝ) ≤ p.s := by linarith [p.hs]
  have hb : (p.s:ℝ) ^ (100 * (p.h+6)) ≤ p.b := by
    unfold b
    rw [← Nat.cast_pow p.s 100, dy_nat, show p.h+6 = p.s^16+9 by unfold h; omega]
    exact_mod_cast padding p.s p.large
  let a := 10*(p.h+1)
  have hx : 3 * (p.s:ℝ)^a ≤ (p.b^2 : ℝ)^(1/3 : ℝ) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (3:ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (by positivity), show (1/3:ℝ) * ↑(3:ℕ) = 1 by norm_num,
      Real.rpow_one]
    calc
      _ ≤ ((p.s:ℝ) * (p.s:ℝ)^a)^3 := by gcongr
      _ = (p.s:ℝ)^((a+1)*3) := by rw [pow_mul _ (a+1) 3, pow_succ _ a, mul_comm]
      _ ≤ (p.s:ℝ)^(100*(p.h+6)) := pow_le_pow_right₀ p.s1 (by unfold a; omega)
      _ ≤ _ := hb.trans (le_self_pow₀ (by linarith [p.hb1]) (by decide))
  rw [show (4/3 : ℝ) = 1 + 1/3 by norm_num,
    Real.rpow_add (by have := p.bpos; positivity), Real.rpow_one]
  have hy := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hx (sq_nonneg p.b)) (Nat.cast_nonneg (α := ℝ) p.m)
  unfold K scale
  unfold a at hy
  linarith

theorem count : ((p.h:ℝ)+1) * dy (2*p.K p.h) ≤ p.countCost := by
  have h0 := p.room
  have he : (p.h:ℝ)+1 ≤ dy (p.K p.h) := by
    apply le_trans (by linarith : (p.h:ℝ)+1 ≤ 2*(p.h+2))
    exact p.pay_depth.trans (dy_mono (by linarith [p.increasing (Nat.zero_le p.h)]))
  apply (mul_le_mul_of_nonneg_right he (dy_pos _).le).trans
  rw [← dy_add]
  exact dy_mono (by linarith [p.last_scale])

theorem cellPairs_eq : p.countCost * p.countCost = cellPairs p.b p.m := by
  unfold countCost cellPairs
  rw [← dy_add]
  congr 1
  ring

end Levels

/-- `rows` is the graph before the label split. `part` is a label
class on Alice's shore and the entire graph on Bob's shore. -/
structure Forest (p : Levels) (N : ℝ) (ι T L X : Type) [Fintype ι] where
  ports : Fintype.card ι = p.m
  pos : 0 < N
  rows : Finset X
  size : (rows.card : ℝ) ≤ N
  part : L → Finset X
  sub : ∀ l, part l ⊆ rows
  patch : L → (ι → T) → Finset X → Prop
  down : ∀ l j D E, D ⊆ E → patch l j E → patch l j D

namespace Forest

open scoped Classical

variable {p : Levels} {N : ℝ} {ι T L X : Type} [Fintype ι] [DecidableEq ι]
    [DecidableEq T] (A : Forest p N ι T L X)

def trunk := coarse A.rows (fun c : L × (ι → T) => A.patch c.1 c.2) (p.cutpos A.pos 0)
abbrev Root := ↥A.trunk.saved

def start (l : L) (r : A.Root) := r.val.1 ∩ A.part l

omit [DecidableEq ι] [DecidableEq T] in
theorem start_bound (l : L) (r : A.Root) : ((A.start l r).card : ℝ) ≤ N :=
  (Nat.cast_le.mpr (card_le_card (inter_subset_right.trans (A.sub l)))).trans A.size

def branch (l : L) (r : A.Root) : Fine (A.start l r) (A.patch l) p.k p.h 0 N (p.cutoff N) :=
  fine _ (A.start_bound l r) (by rw [A.ports]; exact p.depth)
    (p.cutpos A.pos) (A.down l)

abbrev Leaf (l : L) := Σ r : A.Root, (A.branch l r).Idx
def cell (l : L) (x : A.Leaf l) := (A.branch l x.1).cell x.2
def charts (l : L) (x : A.Leaf l) := (A.branch l x.1).charts x.2
def active (l : L) : Finset (A.Leaf l) :=
  univ.filter fun x => A.charts l x ≠ [] ∧ (A.part l).Nonempty
def kept (l : L) (j : ι → T) : Finset (A.Leaf l) :=
  univ.filter fun x => ¬novel p.k (A.charts l x) j ∧ (A.part l).Nonempty
def surviving (l : L) (j : ι → T) := (A.kept l j).biUnion (A.cell l)
def rest (l : L) := A.trunk.rem ∩ A.part l
def mass (l : L) (x : A.Leaf l) := ((A.cell l x).card : ℝ) / N

theorem active_spec (l : L) (x : A.Leaf l) (hx : x ∈ A.active l) :
    A.charts l x ≠ [] ∧ (A.part l).Nonempty := by
  simpa only [active, mem_filter, mem_univ, true_and] using hx

theorem cell_sub (l : L) (x : A.Leaf l) : A.cell l x ⊆ A.part l :=
  ((A.branch l x.1).sub x.2).trans inter_subset_right

theorem cell_root (l : L) (x : A.Leaf l) : A.cell l x ⊆ x.1.val.1 :=
  ((A.branch l x.1).sub x.2).trans inter_subset_left

theorem surviving_sub (l : L) (j : ι → T) : A.surviving l j ⊆ A.part l := by
  intro x hx
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  exact A.cell_sub l i hi

theorem valid (l : L) (x : A.Leaf l) :
    ∀ j ∈ A.charts l x, A.patch l j (A.cell l x) :=
  (A.branch l x.1).valid x.2

theorem split (l : L) (f : X → ℝ) :
    ∑ x ∈ A.part l, f x = (∑ x ∈ A.rest l, f x) +
      ∑ t : A.Leaf l, ∑ x ∈ A.cell l t, f x := by
  have h := A.trunk.split (fun x => if x ∈ A.part l then f x else 0)
  have inter (D : Finset X) : (D.filter fun x => x ∈ A.part l) = D ∩ A.part l := by
    ext x; simp
  simp only [← sum_filter, inter, inter_eq_right.mpr (A.sub l)] at h
  rw [← Finset.sum_coe_sort A.trunk.saved] at h
  rw [h, Fintype.sum_sigma]
  exact congrArg (_ + ·) (sum_congr rfl fun r _ => (A.branch l r).split f)

theorem disjoint (l : L) : Pairwise fun i j => Disjoint (A.cell l i) (A.cell l j) := by
  intro i j hij
  refine Finset.disjoint_left.mpr fun x hi hj => ?_
  let f (y : X) : ℝ := if x = y then 1 else 0
  have hf (y) : 0 ≤ f y := by unfold f; split <;> norm_num
  have h := A.split l f
  have h2 : (∑ t ∈ ({i,j} : Finset (A.Leaf l)), ∑ y ∈ A.cell l t, f y) ≤
      ∑ t : A.Leaf l, ∑ y ∈ A.cell l t, f y :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun t _ _ => sum_nonneg fun y _ => hf y
  have hn := sum_nonneg (s := A.rest l) (f := f) (fun y _ => hf y)
  rw [sum_pair hij] at h2
  have hx := A.cell_sub l i hi
  simp only [f, sum_ite_eq, hi, hj, hx, ite_true] at h h2 hn
  linarith

theorem mass_nn (l : L) (x : A.Leaf l) : 0 ≤ A.mass l x :=
  div_nonneg (Nat.cast_nonneg _) A.pos.le

theorem mass_bound (l : L) : ∑ x ∈ A.active l, A.mass l x ≤ ((A.part l).card : ℝ) / N := by
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => A.mass_nn l x)).trans
  unfold mass
  rw [← sum_div]
  have he := A.split l (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at he
  apply div_le_div_of_nonneg_right _ A.pos.le
  linarith [Nat.cast_nonneg (α := ℝ) (A.rest l).card]

omit [DecidableEq ι] [DecidableEq T] in
theorem roots : (Fintype.card A.Root : ℝ) ≤ dy (p.K 0) := by
  rw [Fintype.card_coe]
  refine (A.trunk.count (p.cutpos A.pos 0) (fun _ _ h => h.2) A.size).trans ?_
  rw [Levels.cutoff, div_div_eq_mul_div, mul_div_cancel_left₀ _ A.pos.ne']

theorem estimates (l : L) :
    ((A.active l).card : ℝ) ≤ p.countCost ∧
    p.fee 0 + (∑ t : A.Leaf l, p.fee ((A.charts l t).length+1)) ≤ p.sideCost := by
  have h := tree_estimates (A.start l) (b := p.b) p.hs
    (Nat.cast_nonneg (α := ℝ) p.m) A.pos A.roots (A.branch l)
  constructor
  · refine (Nat.cast_le.mpr (card_le_univ _)).trans ?_
    rw [Fintype.card_sigma, Nat.cast_sum]
    exact h.1.trans p.count
  · rw [Fintype.sum_sigma]
    have h0 : p.fee 0 ≤ p.reserve := dy_mono (by linarith [p.room, Nat.cast_nonneg (α := ℝ) p.h])
    apply (add_le_add h0 h.2).trans
    unfold Levels.sideCost Levels.reserve Levels.K
    linarith

def Extract (l : L) (j : ι → T) (f : X → ℝ) (w : ℝ) :=
  ∀ i, ∀ D ⊆ A.part l, w * p.fee i < |∑ x ∈ D, f x| →
    ∃ U ⊆ D, A.patch l j U ∧ p.cutoff N i ≤ U.card

/-- The function `f` is the sum against a *single* opposite subset.
No cell count on that opposite shore occurs in the bound. -/
theorem discard (l : L) (j : ι → T) (f : X → ℝ) {w : ℝ} (hw : 0 ≤ w)
    (he : A.Extract l j f w) :
    |(∑ x ∈ A.part l, f x) - ∑ x ∈ A.surviving l j, f x| ≤ w * p.sideCost := by
  by_cases hl : (A.part l).Nonempty
  case neg =>
    have heq := not_nonempty_iff_eq_empty.mp hl
    have hkept := subset_empty.mp ((A.surviving_sub l j).trans heq.subset)
    rw [heq, hkept, sum_empty, sub_zero, abs_zero]
    exact mul_nonneg hw (mul_nonneg (by positivity) (dy_pos _).le)
  have h0 : |∑ x ∈ A.rest l, f x| ≤ w*p.fee 0 := by
    by_contra! h
    obtain ⟨U,hu,ha,hc⟩ := he 0 (A.rest l) inter_subset_right h
    exact A.trunk.maximal U (hu.trans inter_subset_left) (l,j) ⟨ha,hc⟩
  have h1 (x : A.Leaf l) (hx : novel p.k (A.charts l x) j) :
      |∑ y ∈ A.cell l x, f y| ≤ w * p.fee ((A.charts l x).length+1) := by
    by_contra! h
    obtain ⟨U,hu,ha,hc⟩ := he _ _ (A.cell_sub l x) h
    exact ((A.branch l x.1).terminal x.2 j hx U hu ha).not_ge hc
  have eq : (∑ x ∈ A.part l, f x) - (∑ x ∈ A.surviving l j, f x) =
      (∑ x ∈ A.rest l, f x) +
        ∑ t : A.Leaf l with novel p.k (A.charts l t) j, ∑ y ∈ A.cell l t, f y := by
    simp only [surviving, kept, hl, and_true]
    rw [sum_biUnion (fun _ _ _ _ h => A.disjoint l h), A.split,
      ← sum_filter_add_sum_filter_not univ (fun t => novel p.k (A.charts l t) j)]
    ring
  rw [eq]
  apply (abs_add_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (A.estimates l).2 hw)
  rw [mul_add, mul_sum]
  refine add_le_add h0 ((abs_sum_le_sum_abs _ _).trans ?_)
  exact (sum_le_sum (fun x hx => h1 x (mem_filter.mp hx).2)).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
      mul_nonneg hw (dy_pos _).le)

variable [Nonempty T]

def first (l : L) (x : A.Leaf l) :=
  (A.charts l x).headD (fun _ => Classical.arbitrary T)
def locks (l : L) (x : A.Leaf l) := frozen (A.charts l x)
def mask (l : L) (j : ι → T) (x : A.Leaf l) : Prop :=
  (A.locks l x \ hits (A.first l x) j).card ≤ p.k

theorem kept_eq (l : L) (j : ι → T) :
    A.kept l j = (A.active l).filter (A.mask l j) := by
  ext x
  simp only [kept, active, mem_filter, mem_univ, true_and]
  by_cases h : A.charts l x = []
  · simp [h, novel]
  · rw [and_iff_right h]
    have ha : A.first l x ∈ A.charts l x := by
      unfold first
      cases hx : A.charts l x with
      | nil => contradiction
      | cons _ _ => simp
    rw [retain_iff ha j, and_comm]
    rfl

end Forest

namespace Forest

open scoped Classical
variable {p : Levels} {N : ℝ} {ι T L X Y : Type} [Fintype ι] [DecidableEq ι]
    [Fintype T] [DecidableEq T] [Nonempty T]
    (A : Forest p N ι T L X) (B : Forest p N ι T L Y)

def compressed (l : L) (K : (ι → T) → X → Y → ℝ) (j : ι → T)
    (x : A.Leaf l) (y : B.Leaf l) := rectangle (A.cell l x) (B.cell l y) (K j)

def signed (l : L) (K : (ι → T) → X → Y → ℝ) (x : A.Leaf l) (y : B.Leaf l) :=
  maskedEntry (A.compressed B l K) (A.first l) (B.first l) (A.locks l x) (B.locks l y) p.k x y

omit [Nonempty T] in
theorem compressed_norm (l : L) (K : (ι → T) → X → Y → ℝ) {c : ℝ}
    (hK : CylinderNorm K (fun _ => 1/N) (fun _ => 1/N) c) :
    CylinderNorm (A.compressed B l K) (A.mass l) (B.mass l) c := by
  have h := hK.compress (A.cell l) (B.cell l) (A.disjoint l) (B.disjoint l)
  simp only [sum_const, nsmul_eq_mul, mul_one_div] at h
  exact h

theorem exact_kept (l : L) (K : (ι → T) → X → Y → ℝ) :
    rectangle (A.active l) (B.active l) (A.signed B l K) =
      ∑ j, rectangle (A.surviving l j) (B.surviving l j) (K j) := by
  have he (j : ι → T) :
      rectangle (A.surviving l j) (B.surviving l j) (K j) =
        rectangle (A.kept l j) (B.kept l j) (A.compressed B l K j) :=
    (compress_rect (A.cell l) (B.cell l) (A.disjoint l) (B.disjoint l) (K j) _ _).symm
  simp only [he, kept_eq]
  simp only [rectangle, sum_filter, mask, signed, maskedEntry]
  rw [sum_comm (s := univ) (t := A.active l)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases hx : (A.locks l x \ hits (A.first l x) j).card ≤ p.k <;> simp [hx, ite_mul]
  exact sum_congr rfl fun y _ => by
    by_cases hy : (B.locks l y \ hits (B.first l y) j).card ≤ p.k <;> simp [hy]

def weight (ι T : Type) [Fintype ι] [DecidableEq ι] [Fintype T] :=
  (Fintype.card (ι → T) : ℝ)⁻¹

structure Extraction (l : L) (K : (ι → T) → X → Y → ℝ) : Prop where
  left : ∀ j, ∀ V ⊆ B.part l,
    A.Extract l j (fun x => ∑ y ∈ V, K j x y) (weight ι T)
  right : ∀ j, ∀ U ⊆ A.part l,
    B.Extract l j (fun y => ∑ x ∈ U, K j x y) (weight ι T)

theorem sequential (l : L) (K : (ι → T) → X → Y → ℝ) (h : A.Extraction B l K) :
    |(∑ j, rectangle (A.part l) (B.part l) (K j)) -
      rectangle (A.active l) (B.active l) (A.signed B l K)| ≤ discardCost p.s p.b p.m := by
  rw [A.exact_kept, ← sum_sub_distrib]
  have hw : 0 ≤ weight ι T := by unfold weight; positivity
  have both (j : ι → T) :
      |rectangle (A.part l) (B.part l) (K j) -
        rectangle (A.surviving l j) (B.surviving l j) (K j)| ≤
          weight ι T * (2*p.sideCost) := by
    have ha := A.discard l j _ hw (h.left j _ Subset.rfl)
    have hb := B.discard l j _ hw (h.right j _ (A.surviving_sub l j))
    rw [sum_comm, sum_comm (s := B.surviving l j)] at hb
    unfold rectangle
    rw [two_mul, mul_add]
    exact (abs_sub_le _ _ _).trans (add_le_add ha hb)
  apply le_trans (abs_sum_bound _ _ (fun j _ => both j))
  rw [card_univ, ← mul_assoc, weight, mul_inv_cancel₀ (by positivity), one_mul]
  exact p.discard

end Forest

section Accounting
open scoped Classical

variable {p : Levels} {N : ℝ} {ι T I Z L X Y R : Type}
    [Fintype ι] [DecidableEq ι] [Fintype T] [DecidableEq T] [Nonempty T]
    [Fintype Z] [Fintype L]
    (A : Z → Forest p N ι T L X) (B : Forest p N ι T L Y)
    (K : L → (ι → T) → X → Y → ℝ)
    (a : ∀ z, (A z).Root → R) (b : B.Root → R) (good : L → R → R → Finset I)

def register : Book ι T I Z L where
  X z := (A z).Leaf
  Y := B.Leaf
  A z := (A z).active
  B := B.active
  μ z := (A z).mass
  ν := B.mass
  u z := (A z).first
  v := B.first
  ra z := (A z).locks
  rb := B.locks
  M z l := (A z).compressed B l (K l)
  good z l x y := good l (a z x.1) (b y.1)

def cost (AA : Z → L → Finset X) (BB : L → Finset Y)
    (F : L → (ι → T) → X → Y → ℝ) :=
  (∑ z, ∑ l, ∑ j, rectangle (AA z l) (BB l) (F l j)) / (Fintype.card Z : ℝ)

def totalSize (AA : Z → L → Finset X) (N : ℝ) :=
  ∀ z, ∑ l, ((AA z l).card : ℝ) / N ≤ 1

omit [Fintype Z] in
theorem register_bounds (ha : totalSize (fun z => (A z).part) N)
    {c : ℝ} (hc : 0 ≤ c) (hn : ∀ l, CylinderNorm (K l) (fun _ => 1/N) (fun _ => 1/N) c) :
    (register A B K a b good).Bounds c := by
  refine ⟨hc,fun z => (A z).mass_nn,B.mass_nn,fun z => ?_,fun l => ?_,fun z l =>
    (A z).compressed_norm B l (K l) (hn l)⟩
  · exact (sum_le_sum (fun l _ => (A z).mass_bound l)).trans (ha z)
  · apply (B.mass_bound l).trans
    exact (div_le_one B.pos).mpr ((Nat.cast_le.mpr (card_le_card (B.sub l))).trans B.size)

omit [Fintype Z] [Fintype L] [Fintype T] in
theorem register_count (z : Z) (l : L) :
    (((register A B K a b good).A z l).card : ℝ) *
      ((register A B K a b good).B l).card ≤ cellPairs p.b p.m := by
  rw [← p.cellPairs_eq]
  exact mul_le_mul ((A z).estimates l).1 (B.estimates l).1 (Nat.cast_nonneg _) (dy_pos _).le

variable [Nonempty Z]
theorem register_discard (extract : ∀ z l, (A z).Extraction B l (K l)) :
    |cost (fun z => (A z).part) B.part K - (register A B K a b good).kept p.k| ≤
      Fintype.card L * discardCost p.s p.b p.m := by
  unfold cost Book.kept Book.full
  rw [← sub_div, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  exact average_labels _ fun z l => (A z).sequential B l (K l) (extract z l)

omit [Nonempty Z] [Fintype T] [Fintype L] in
theorem register_charge [DecidableEq I] {J : Finset I} {H : ℝ}
    {P : Type} [Fintype P] [DecidableEq P]
    (restrict : R → P) (allowed : Z → P → Finset L)
    (match_iff : ∀ z l, ((A z).part l).Nonempty → ∀ u v,
      J ⊆ good l u v ↔ restrict u = restrict v ∧ l ∈ allowed z (restrict u))
    (counts : ∀ q, ∑ z, ((allowed z q).card : ℝ) ≤ Fintype.card Z * H) :
    Nonempty ((register A B K a b good).Charge J H) := by
  let route := fun r => restrict (b r)
  refine ⟨⟨P,fun z _ x => restrict (a z x.1),fun _ y => route y.1,allowed,
    fun z l x hx y _ => match_iff z l ((A z).active_spec l x hx).2 _ _,
    preMass B.trunk route N,?_,preMass_total _ _ B.pos B.size,?_,counts⟩⟩
  · exact fun _ => sum_nonneg fun _ _ => div_nonneg (Nat.cast_nonneg _) B.pos.le
  · intro l q
    exact fine_dominated B.trunk route B.pos q (B.start l) (fun _ => inter_subset_left)
      (B.branch l) _ (fun _ hy => (mem_filter.mp hy).2)

end Accounting

section Routing
open K2.Catalogue
open scoped Classical
set_option synthInstance.maxSize 1024

variable {G V C : Type} [Fintype G] [Fintype V] [Fintype C] {D s : ℕ}

abbrev Route (G V : Type) := G → Equiv.Perm V

def agrees (l : LabelWord G V C D) (u v : Route G V) : Finset (G × V) :=
  univ.filter fun i => u i.1 i.2 = v i.1 i.2 ∧
    l (i.1,false) i.2 = l (i.1,true) (u i.1 i.2)

def LegalWord (test : (↥(words G D) → Prop) → Prop) (z : V → C) (l : LabelWord G V C D) :=
  ∃ a : V → Word G → C, (∀ i, a i [] = z i) ∧
    (∀ i, test (fun w => a i w.val = z i)) ∧ labels D a = l

variable (J : Finset (G × V))
def restricted (u : Route G V) : ↥J → V := fun i => u i.val.1 i.val.2
abbrev Restrictions := ↥(Set.range (restricted J))
def restriction (u : Route G V) : Restrictions J := ⟨restricted J u, u, rfl⟩
def completion (r : Restrictions J) := r.property.choose

omit [Fintype G] [Fintype V] in
theorem completed (u : Route G V) (i : G × V) (hi : i ∈ J) :
    completion J (restriction J u) i.1 i.2 = u i.1 i.2 :=
  congrFun (restriction J u).property.choose_spec ⟨i,hi⟩

theorem agrees_iff (test : (↥(words G D) → Prop) → Prop) (z : V → C)
    (l : LabelWord G V C D) (hl : LegalWord test z l) (u v : Route G V) :
    J ⊆ agrees l u v ↔ restriction J u = restriction J v ∧
      l ∈ eligible (completion J (restriction J u)) J test z := by
  constructor
  · intro h
    have hx (i) (hi : i ∈ J) := (mem_filter.mp (h hi)).2
    refine ⟨Subtype.ext (funext fun i => (hx i.val i.prop).1), mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    obtain ⟨a,ha,hb,he⟩ := hl
    refine ⟨a,(transmits_iff _ _ ha).mpr ?_,hb,he⟩
    intro g i hi
    rw [he, completed J u (g,i) hi]
    exact (hx _ hi).2
  · rintro ⟨he,hm⟩ ⟨g,i⟩ hi
    obtain ⟨a,ha,_,hl'⟩ := (mem_filter.mp hm).2
    have hs := (transmits_iff _ _ ha.1).mp ha g i hi
    rw [hl', completed J u (g,i) hi] at hs
    exact mem_filter.mpr ⟨mem_univ _,congrFun (congrArg Subtype.val he) ⟨(g,i),hi⟩,hs⟩

theorem color_rate {s b g n : ℝ} (hs : 65536 ≤ s) (hb : 0 ≤ b) (hg : g ≤ s) (hn : 0 ≤ n) :
    (4/s^7 - 1/(5*s^2)) * b * n ≤ -(3*b)/(40*s^3)*(2*g*n) := by
  have h1 : 1 ≤ s := by linarith
  have h0 : 0 < s := by linarith
  have h5 : 80 ≤ s^5 := by linarith [le_self_pow₀ h1 (by decide : 5 ≠ 0)]
  have he : 4/s^7 ≤ 1/(20*s^2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right h5 (sq_nonneg s)]
  have hx : 4/s^7 - 1/(5*s^2) ≤ -(3:ℝ)/(40*s^3)*(2*g) := by
    refine (sub_le_sub_right he _).trans ?_
    field_simp
    linarith
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx hb) hn).trans_eq ?_
  ring

theorem bits_cast (s : ℕ) : (bits s : ℝ) = dy ((s:ℝ)^100) := by
  rw [← Nat.cast_pow, dy_nat, bits, Nat.cast_pow, Nat.cast_ofNat]

theorem label_words (hg : Fintype.card G ≤ s)
    (hw : (words G D).card ≤ s) (hc : Fintype.card C = 2^bits s) :
    (Fintype.card (LabelWord G V C D) : ℝ) ≤
      labelsCost s (bits s) (2*Fintype.card G*Fintype.card V) := by
  have hb : 0 < bits s := by unfold bits; positivity
  have he := label_count hg hw hc hb
  have hL : Fintype.card (LabelWord G V C D) ≤
      2^(3*s*bits s*(2*Fintype.card G*Fintype.card V)) := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_prod G Bool, Fintype.card_bool]
    refine (Nat.pow_le_pow_left (Nat.pow_le_pow_left he _) _).trans_eq ?_
    rw [← pow_mul, ← pow_mul]
    ring_nf
  unfold labelsCost
  rw [show 3*(s:ℝ)*bits s*↑(2*Fintype.card G*Fintype.card V) =
    (↑(3*s*bits s*(2*Fintype.card G*Fintype.card V)) : ℝ) by push_cast; rfl, dy_nat]
  exact_mod_cast hL

def threshold (s : ℕ) (G V : Type) [Fintype G] [Fintype V] : ℝ :=
  Fintype.card G * (Fintype.card V:ℝ) - (2*Fintype.card G*Fintype.card V:ℝ)/(s:ℝ)^10

theorem eligible_cost_sharp (test : (↥(words G D) → Prop) → Prop) (hs : 65536 ≤ s)
    (hg : Fintype.card G ≤ s) (hw : (words G D).card ≤ s) (hn : 0 < Fintype.card V)
    (hc : Fintype.card C = 2^bits s)
    (hgap : ∀ P : Route G V, Fintype.card V ≤ s * (rejected P test).card)
    (hj : threshold s G V ≤ J.card) (P : Route G V) :
    (∑ z : V → C, ((eligible P J test z).card : ℝ)) ≤
      Fintype.card (V → C) * dy ((4/(s:ℝ)^7 - 1/(5*(s:ℝ)^2)) * bits s * Fintype.card V) := by
  have hsp : 0 < s := by omega
  have hJ : (Fintype.card G * Fintype.card V - J.card) * s^10 ≤
      2*Fintype.card G*Fintype.card V := by
    have hle : J.card ≤ Fintype.card G * Fintype.card V := by
      simpa using card_le_univ J
    unfold threshold at hj
    have hx := (le_div_iff₀ (by positivity : 0 < (s:ℝ)^10)).mp (sub_le_comm.mp hj)
    exact_mod_cast (show ((↑(Fintype.card G * Fintype.card V - J.card):ℝ) * (s:ℝ)^10) ≤
        (2*Fintype.card G*Fintype.card V:ℝ) by rwa [Nat.cast_sub hle, Nat.cast_mul])
  exact eligible_sum P J test hc (show 2 ≤ s by omega) hg hw hn (bits_bound hs) hJ (hgap P)

/-- Equation (14) for legal full words and completions fixed before colors. -/
theorem color_blind_eligible [Nonempty C] (test : (↥(words G D) → Prop) → Prop)
    (hs : 65536 ≤ s) (hg : Fintype.card G ≤ s) (hw : (words G D).card ≤ s)
    (hn : 0 < Fintype.card V) (hc : Fintype.card C = 2^bits s)
    (hgap : ∀ P : Route G V, Fintype.card V ≤ s * (rejected P test).card)
    (hj : threshold s G V ≤ J.card)
    (α : (V → C) → Restrictions J → LabelWord G V C D → ℝ) (β : Restrictions J → ℝ)
    (ha : ∀ z p l, 0 ≤ α z p l) (hb : ∀ p, 0 ≤ β p)
    (ha' : ∀ z, ∑ p, ∑ l ∈ eligible (completion J p) J test z, α z p l ≤ 1)
    (hb' : ∑ p, β p ≤ 1) :
    (∑ z, ∑ p, ∑ l ∈ eligible (completion J p) J test z,
      Real.sqrt (α z p l) * Real.sqrt (β p)) / (Fintype.card (V → C) : ℝ) ≤
      dy ((4/(s:ℝ)^7 - 1/(5*(s:ℝ)^2)) * bits s * Fintype.card V / 2) := by
  rw [← dy_half]
  exact color_blind (fun z p => eligible (completion J p) J test z) α β (dy_pos _).le
    ha hb ha' hb' (fun p => eligible_cost_sharp J test hs hg hw hn hc hgap hj (completion J p))

theorem eligible_cost (test : (↥(words G D) → Prop) → Prop) (hs : 65536 ≤ s)
    (hg : Fintype.card G ≤ s) (hw : (words G D).card ≤ s) (hn : 0 < Fintype.card V)
    (hc : Fintype.card C = 2^bits s)
    (hgap : ∀ P : Route G V, Fintype.card V ≤ s * (rejected P test).card)
    (hj : threshold s G V ≤ J.card) (P : Route G V) :
    (∑ z : V → C, ((eligible P J test z).card : ℝ)) ≤
      Fintype.card (V → C) * colorCost s (bits s) (2*Fintype.card G*Fintype.card V) := by
  refine (eligible_cost_sharp J test hs hg hw hn hc hgap hj P).trans
    (mul_le_mul_of_nonneg_left (dy_mono ?_) (Nat.cast_nonneg _))
  push_cast
  exact color_rate (by exact_mod_cast hs) (Nat.cast_nonneg _) (by exact_mod_cast hg)
    (Nat.cast_nonneg _)

end Routing

section Slices
open K2.Catalogue
open scoped Classical
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000

variable {p : Levels} {N : ℝ} {ι T G V C X Y L Z : Type}
    [Fintype ι] [DecidableEq ι] [Fintype T] [DecidableEq T] [Nonempty T]
    [Fintype G] [Fintype V] [Fintype C] [Nonempty C] {D : ℕ}

omit [Nonempty T] in
theorem blind_cost [Fintype Z] [Nonempty Z] [Fintype L]
    (AA : Z → L → Finset X) (BB : L → Finset Y)
    (K : L → (ι → T) → X → Y → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hp : 0 < N) (ha : totalSize AA N) (hb : ∀ l, ((BB l).card : ℝ) ≤ N)
    (hn : ∀ l, CylinderNorm (K l) (fun _ => 1/N) (fun _ => 1/N) c) :
    |cost AA BB K| ≤ Fintype.card L * c := by
  refine average_labels _ fun z l => ((hn l).unfixed (AA z l) (BB l)).trans ?_
  simp only [sum_const, nsmul_eq_mul, mul_one_div]
  have hx : ((AA z l).card : ℝ) / N ≤ 1 :=
    (single_le_sum (f := fun k => ((AA z k).card : ℝ) / N) (fun k _ => by positivity)
      (mem_univ l)).trans (ha z)
  have hy := (div_le_one hp).mpr (hb l)
  have hx' := Real.sqrt_le_sqrt hx
  have hy' := Real.sqrt_le_sqrt hy
  rw [Real.sqrt_one] at hx' hy'
  exact mul_le_of_le_one_right hc ((mul_le_of_le_one_right (Real.sqrt_nonneg _) hy').trans hx')

abbrev ports (G V : Type) [Fintype G] [Fintype V] := 2*Fintype.card G*Fintype.card V

theorem many_of_active {s : ℝ} {M m : ℕ} (hs : 65536 ≤ s) (hM : 0 < M)
    (h : (M:ℝ)-m < (M:ℝ)/s^15) : 0 < m ∧ M ≤ 2*m := by
  have h1 : 1 ≤ s := by linarith
  have h2 : 2 ≤ s^15 := by linarith [le_self_pow₀ h1 (by decide : 15 ≠ 0)]
  have he := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) M) (by norm_num) h2
  have h' : M ≤ 2*m := by exact_mod_cast (show (M:ℝ) ≤ 2*m by linarith)
  omega

theorem slice_bound (test : (↥(words G D) → Prop) → Prop)
    (hg : Fintype.card G ≤ p.s) (hw : (words G D).card ≤ p.s)
    (hn : 0 < Fintype.card V) (hc : Fintype.card C = 2^bits p.s)
    (hgap : ∀ P : Route G V, Fintype.card V ≤ p.s * (rejected P test).card)
    (hT : (Fintype.card T : ℝ) = dy (p.b^2)) (hm : p.m ≤ ports G V)
    (many : ports G V ≤ 2*p.m)
    (A : (V → C) → Forest p N ι T (LabelWord G V C D) X)
    (B : Forest p N ι T (LabelWord G V C D) Y)
    (K : LabelWord G V C D → (ι → T) → X → Y → ℝ)
    (a : ∀ z, (A z).Root → Route G V) (b : B.Root → Route G V)
    (ha : totalSize (fun z => (A z).part) N)
    (legal : ∀ z l, ((A z).part l).Nonempty → LegalWord test z l)
    (norm : ∀ l, CylinderNorm (K l) (fun _ => 1/N) (fun _ => 1/N) (tensorCost p.b p.m))
    (extract : ∀ z l, (A z).Extraction B l (K l))
    (rigid : ∀ z l, ∀ x ∈ (A z).active l, ∀ y ∈ B.active l,
      ((A z).locks l x ∩ B.locks l y).card < p.d → ∀ j,
      Forest.weight ι T * lowPhase p.b p.m < |rectangle ((A z).cell l x) (B.cell l y) (K l j)| →
      threshold p.s G V ≤ (agrees l (a z x.1) (b y.1)).card) :
    restore p.b (ports G V) p.m * |cost (fun z => (A z).part) B.part K| ≤
      sliceCap p.s p.b (ports G V) := by
  have hbits : (bits p.s : ℝ) = p.b := bits_cast _
  have hl := label_words (V := V) hg hw hc
  rw [hbits] at hl
  have hi : Fintype.card (G × V) ≤ ports G V := by
    rw [Fintype.card_prod, ports, mul_assoc]; omega
  refine many_ports (b := p.b) (register A B K a b agrees) p.hs rfl p.hb hm many B.ports hi hT hl
    p.k_le p.d_ge (threshold p.s G V)
    (register_bounds A B K a b agrees ha (tensorCost_nn _ _) norm)
    (register_count A B K a b agrees) ?_ ?_ (register_discard A B K a b agrees extract)
  · intro z l x hx y hy hd ht
    refine (sum_le_sum (fun j _ => le_of_not_gt fun h =>
      (not_le.mpr ht) (rigid z l x hx y hy hd j h))).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul, Forest.weight, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul]
  · intro J hJ
    refine register_charge A B K a b agrees (restriction J)
      (fun z q => eligible (completion J q) J test z)
      (fun z l hl => agrees_iff J test z l (legal z l hl)) ?_
    intro q
    have h := eligible_cost (C := C) J test p.large hg hw hn hc hgap hJ (completion J q)
    rwa [hbits] at h

end Slices

namespace Geometry
open K2.FourierPFR Module
open K2.Catalogue (Label LabelWord bits words rejected)
open scoped Classical
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

variable {G V C P E J : Type} [Fintype G] [Fintype V] [Fintype C]
    [Fintype P] [DecidableEq P] [Fintype J] [DecidableEq J]
    [AddCommGroup E] [Module F E] [Fintype E] {D : ℕ}

abbrev Site (G V : Type) := (G × V) × Bool

def label (l : LabelWord G V C D) (i : Site G V) := l (i.1.1,i.2) i.1.2

omit [Fintype V] [Fintype C] in
theorem name {test : (↥(words G D) → Prop) → Prop} {z : V → C}
    {l : LabelWord G V C D} (hl : LegalWord test z l) (i j : G × V)
    (he : label l (i,false) = label l (j,true)) : j.1 = i.1 := by
  obtain ⟨a,_,_,rfl⟩ := hl
  exact (congrArg Prod.fst he).symm

omit [Fintype G] in
def fibers (u : Equiv.Perm (G × V)) (hu : ∀ i, (u i).1 = i.1) : Route G V :=
  fun g => Equiv.ofBijective (fun i => (u (g,i)).2)
    (Finite.injective_iff_bijective.mp fun i j he =>
      congrArg Prod.snd (u.injective (Prod.ext ((hu (g,i)).trans (hu (g,j)).symm) he)))

omit [Fintype C] in
theorem fiber_agrees (l : LabelWord G V C D) (u v : Equiv.Perm (G × V))
    (hu : ∀ i, (u i).1 = i.1) (hv : ∀ i, (v i).1 = i.1) :
    goodLinks u v (fun i => label l (i,false)) (fun i => label l (i,true)) =
      agrees l (fibers u hu) (fibers v hv) := by
  ext i
  unfold goodLinks agrees
  simp only [mem_filter, mem_univ, true_and]
  have e : u i = v i ↔ (u i).2 = (v i).2 :=
    ⟨congrArg Prod.snd,fun h => Prod.ext ((hu i).trans (hv i).symm) h⟩
  unfold label
  rw [e,hu]
  rfl

omit [DecidableEq P] in
theorem extract (p : Levels) (i : ℕ) (q : Shifts P E)
    (B : Word P E →ₗ[F] Word P E →ₗ[F] F) (hi : Function.Injective B)
    {U V' : Finset (Word P E)} (hu : (U.card : ℝ) ≤ volume P E)
    (hv : (V'.card : ℝ) ≤ volume P E)
    (h : p.fee i < |rect B (U.image (chart q)) (V'.image (chart q)) / volume P E ^ 2|) :
    ∃ W ⊆ U, Patch (volume P E) (W.image (chart q)) ∧ p.cutoff (volume P E) i ≤ W.card := by
  have hz : 1 ≤ p.K i / 1024 := by
    linarith [p.room,p.increasing (Nat.zero_le i),Nat.cast_nonneg (α := ℝ) p.h]
  have hn := volume_pos (P := P) (E := E)
  rw [Levels.fee, neg_div, dy, Real.rpow_neg (by norm_num), abs_div, abs_of_pos (pow_pos hn 2),
    lt_div_iff₀ (by positivity), inv_mul_eq_div] at h
  have hu' := (Nat.cast_le.mpr (card_image_le (s := U) (f := chart q))).trans hu
  have hv' := (Nat.cast_le.mpr (card_image_le (s := V') (f := chart q))).trans hv
  obtain ⟨R,hr,hp,hs⟩ := extract_patch_real B hi _ _ hz hn word_card hu' hv' h.le
  refine ⟨R.image (chart q),?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz',rfl⟩ := mem_image.mp (hr hy)
    rwa [chart_involutive q z]
  · rw [image_image, (chart_involutive q).comp_self, image_id]
    exact hp
  · rw [card_image_of_injective _ (chart_involutive q).injective]
    rw [show 1024*(p.K i/1024) = p.K i by ring] at hs
    exact hs

variable (site : P ↪ Site G V)
    (C₀ : K2.FourierPFR.Catalogue (Label G C D) J E)

def shiftFor (l : LabelWord G V C D) (j : P → J) :=
  C₀.pattern (label l ∘ site) j

def Loud (K : LabelWord G V C D → (P → J) → Word P E → Word P E → ℝ) :=
  ∀ l j U V' ε, 0 ≤ ε → Forest.weight P J * ε < |rectangle U V' (K l j)| →
    ∃ f : P → E ≃ₗ[F] E, ε < |rect (phase C₀.d f)
      (U.image (chart (shiftFor site C₀ l j))) (V'.image (chart (shiftFor site C₀ l j))) /
        volume P E^2|

structure Rows (P E L : Type) [AddCommGroup E] [Module F E] [Fintype P] (s : P → Bool) where
  all : Finset (Word P E)
  part : L → Finset (Word P E)
  sub : ∀ l, part l ⊆ all
  anchored : Anchored s all

variable {p : Levels} (hp : Fintype.card P = p.m) {s : P → Bool}
    (W : Rows P E (LabelWord G V C D) s)

omit [Fintype G] [Fintype V] [Fintype C] [DecidableEq P] in
theorem rows_size {L : Type} (A : Rows P E L s) : (A.all.card : ℝ) ≤ volume P E := by
  have h := anchored_size A.anchored (0 : Shifts P E)
  rwa [card_image_of_injective _ (chart_involutive _).injective] at h

def forest (hp : Fintype.card P = p.m) (W : Rows P E (LabelWord G V C D) s) :
    Forest p (volume P E) P J (LabelWord G V C D) (Word P E) where
  ports := hp
  pos := volume_pos
  rows := W.all
  size := rows_size W
  part := W.part
  sub := W.sub
  patch l j A := Patch (volume P E) (A.image (chart (shiftFor site C₀ l j)))
  down _ _ _ _ h := by
    rintro ⟨a,H,hv,hu⟩
    exact ⟨a,H,hv,fun x hx => hu x (image_mono _ h hx)⟩

def rootShift (r : (forest site C₀ hp W).Root) := shiftFor site C₀ r.val.2.1 r.val.2.2

omit [Fintype V] [Fintype C] [DecidableEq P] [Fintype J] [DecidableEq J] in
theorem rootPatch (r : (forest site C₀ hp W).Root) :
    Patch (volume P E) (r.val.1.image (chart (rootShift site C₀ hp W r))) :=
  (((forest site C₀ hp W).trunk.good r.val r.property).2.1)

def direction (r : (forest site C₀ hp W).Root) :=
  (rootPatch site C₀ hp W r).choose_spec.choose

def shore (r : (forest site C₀ hp W).Root) :=
  K2.FourierPFR.coarse site s ((direction site C₀ hp W r).map upper)

def route (r : (forest site C₀ hp W).Root) : Route G V :=
  fibers ((shore site C₀ hp W r).predict Prod.fst) ((shore site C₀ hp W r).predict_name Prod.fst)

omit [Fintype V] [Fintype C] [Fintype J] in
theorem affine (l : LabelWord G V C D) (x : (forest site C₀ hp W).Leaf l) :
    InPatch (volume P E)
      (((forest site C₀ hp W).cell l x).image (chart (rootShift site C₀ hp W x.1)))
      (rootPatch site C₀ hp W x.1).choose (direction site C₀ hp W x.1) := by
  have h := (rootPatch site C₀ hp W x.1).choose_spec.choose_spec
  exact ⟨h.1, fun y hy => h.2 y (image_mono _ ((forest site C₀ hp W).cell_root l x) hy)⟩

variable (U : Rows P E (LabelWord G V C D) (signSlot site))
    (V' : Rows P E (LabelWord G V C D) (opp (signSlot site)))
    (K : LabelWord G V C D → (P → J) → Word P E → Word P E → ℝ)

omit [Fintype V] [Fintype C] [DecidableEq P] [Fintype E] in
theorem anchor_sub {A : Finset (Word P E)} (l : LabelWord G V C D) (ha : A ⊆ W.part l) :
    Anchored s A :=
  fun x hx y hy => W.anchored x (W.sub l (ha hx)) y (W.sub l (ha hy))

omit [Fintype V] [Fintype C] [DecidableEq P] in
theorem part_size {A : Finset (Word P E)} (l : LabelWord G V C D) (ha : A ⊆ W.part l) :
    (A.card : ℝ) ≤ volume P E :=
  (Nat.cast_le.mpr (card_le_card (ha.trans (W.sub l)))).trans (rows_size W)

omit [Fintype V] [Fintype C] [DecidableEq J] in
theorem extraction (hl : Loud site C₀ K) (l : LabelWord G V C D) :
    (forest site C₀ hp U).Extraction (forest site C₀ hp V') l (K l) := by
  constructor
  · intro j B hb i A ha h
    obtain ⟨f,hf⟩ := hl l j A B (p.fee i) (dy_pos _).le h
    exact extract p i _ _ (phase_injective C₀.d f) (part_size U l ha) (part_size V' l hb) hf
  · intro j A ha i B hb h
    rw [sum_comm] at h
    obtain ⟨f,hf⟩ := hl l j A B (p.fee i) (dy_pos _).le h
    rw [← rect_flip,phase_symm] at hf
    exact extract p i _ _ (phase_injective C₀.d f) (part_size V' l hb) (part_size U l ha) hf

omit [Fintype C] in
theorem rigid (hl : Loud site C₀ K)
    (hd : finrank F E = (3*(bits p.s)^2)^4)
    (h₁ : K2.Pencil.Property1 C₀.D ((3*(bits p.s)^2)^3)) (h₂ : K2.Pencil.Property2 C₀.D)
    (hm : (ports G V:ℝ) - p.m ≤ (ports G V:ℝ)/(p.s:ℝ)^15)
    (l : LabelWord G V C D)
    (hn : ∀ i j, label l (i,false) = label l (j,true) → j.1 = i.1)
    (x : (forest site C₀ hp U).Leaf l) (hx : x ∈ (forest site C₀ hp U).active l)
    (y : (forest site C₀ hp V').Leaf l)
    (hr : ((forest site C₀ hp U).locks l x ∩ (forest site C₀ hp V').locks l y).card < p.d)
    (j : P → J) (h : Forest.weight P J * lowPhase p.b p.m <
      |rectangle ((forest site C₀ hp U).cell l x) ((forest site C₀ hp V').cell l y) (K l j)|) :
    threshold p.s G V ≤ (agrees l (route site C₀ hp U x.1) (route site C₀ hp V' y.1)).card := by
  let A := forest site C₀ hp U
  let B := forest site C₀ hp V'
  have hb : p.s^1000 ≤ bits p.s := by
    have h' : (p.s:ℝ)^1000 ≤ bits p.s := by rw [bits_cast]; exact p.hb
    exact_mod_cast h'
  have hm' : 2*(Fintype.card (G × V):ℝ) - Fintype.card P ≤
      2*(Fintype.card (G × V):ℝ)/(p.s:ℝ)^15 := by
    simpa only [ports,Fintype.card_prod,Nat.cast_mul,Nat.cast_ofNat,mul_assoc,hp] using hm
  obtain ⟨f,hf⟩ := hl l j _ _ _ (show 0 ≤ lowPhase p.b p.m from (dy_pos _).le) h
  have ht := C₀.rigid site Prod.fst (label l) hn p.large hb hd h₁ h₂ (hp.symm ▸ p.live)
    hm' (anchor_sub U l (A.cell_sub l x)) (anchor_sub V' l (B.cell_sub l y))
    _ _ (affine site C₀ hp U l x) (affine site C₀ hp V' l y)
    (A.charts l x) (B.charts l y) (A.active_spec l x hx).1
    (by rw [two_mul]; exact Nat.add_le_add ((A.branch l x.1).depth x.2) ((B.branch l y.1).depth y.2))
    (A.valid l x) (B.valid l y) (by rw [hp]; exact (Nat.lt_ceil.mp hr).le) j f (by
      rw [bits_cast,hp,show -((dy ((p.s:ℝ)^100))^3 * (p.m:ℝ)) =
        -(p.b^2*p.b)*(p.m:ℝ) by unfold Levels.b; ring]
      exact hf.le)
  unfold route
  rw [← fiber_agrees]
  simpa only [threshold, Fintype.card_prod, Nat.cast_mul, mul_assoc, shore] using ht

set_option maxHeartbeats 2600000 in
theorem bound [Nonempty C] [Nonempty J] (test : (↥(words G D) → Prop) → Prop)
    {s : ℕ} (hs : 65536 ≤ s) (hg : Fintype.card G ≤ s) (hg' : 0 < Fintype.card G)
    (hw : (words G D).card ≤ s) (hn : 0 < Fintype.card V)
    (hc : Fintype.card C = 2^bits s)
    (hgap : ∀ u : Route G V, Fintype.card V ≤ s * (rejected u test).card)
    (hJ : (Fintype.card J : ℝ) = dy ((bits s:ℝ)^2))
    (hd : finrank F E = (3*(bits s)^2)^4)
    (h₁ : K2.Pencil.Property1 C₀.D ((3*(bits s)^2)^3)) (h₂ : K2.Pencil.Property2 C₀.D)
    (A : (V → C) → Rows P E (LabelWord G V C D) (signSlot site))
    (ha : totalSize (fun z => (A z).part) (volume P E))
    (legal : ∀ z l, ((A z).part l).Nonempty → LegalWord test z l)
    (norm : ∀ l, CylinderNorm (K l) (fun _ => 1/volume P E) (fun _ => 1/volume P E)
      (tensorCost (bits s) (Fintype.card P))) (hl : Loud site C₀ K) :
    restore (bits s) (ports G V) (Fintype.card P) * |cost (fun z => (A z).part) V'.part K| ≤
      sliceCap s (bits s) (ports G V) := by
  have hm : Fintype.card P ≤ ports G V := by
    have h := Fintype.card_le_of_injective site site.injective
    simpa only [Site, Fintype.card_prod, Fintype.card_bool, ports, mul_comm _ 2, mul_assoc] using h
  have hM : 0 < ports G V := by unfold ports; positivity
  by_cases h : (ports G V : ℝ)/(s:ℝ)^15 ≤ (ports G V:ℝ) - Fintype.card P
  · have hb : (s:ℝ)^1000 ≤ bits s := by rw [bits_cast]; exact padding_real hs
    apply few_ports (by exact_mod_cast hs) (bits_cast s) hb hm h
    exact (blind_cost _ _ K (tensorCost_nn _ _) volume_pos ha
      (fun l => part_size V' l Subset.rfl) norm).trans
      (mul_le_mul_of_nonneg_right (label_words hg hw hc) (tensorCost_nn _ _))
  obtain ⟨hlive,hmany⟩ := many_of_active (by exact_mod_cast hs : (65536:ℝ) ≤ s) hM
    (lt_of_not_ge h)
  let p : Levels := ⟨s,Fintype.card P,hs,hlive⟩
  have hp : Fintype.card P = p.m := rfl
  have hb : (bits s:ℝ) = p.b := bits_cast _
  rw [hb] at hJ norm ⊢
  refine slice_bound (p := p) (N := volume P E) (ι := P) (T := J) (C := C)
    (X := Word P E) (Y := Word P E) test hg hw hn hc hgap hJ hm hmany
    (fun z => forest site C₀ hp (A z)) (forest site C₀ hp V') K
    (fun z => route site C₀ hp (A z)) (route site C₀ hp V') ha legal norm
    (fun z => extraction site C₀ hp (A z) V' K hl) ?_
  intro z l x hx y _
  exact rigid site C₀ hp (A z) V' K hl hd h₁ h₂ (lt_of_not_ge h).le l
    (name (legal z l ((forest site C₀ hp (A z)).active_spec l x hx).2)) x hx y

end Geometry

namespace Gates
open K2.Catalogue Module
open K2.FourierPFR (Word volume volume_pos gateEntry gate_norm gate_phase ofTensor signSlot opp)
open scoped Classical Matrix.Norms.L2Operator
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

variable {K P E J L : Type} [Field K] [Fintype K] [Fintype J] [Nonempty J]
    [AddCommGroup E] [Module F E] [FiniteDimensional F E] [Fintype E] [Module K E]
    [Fintype P] [DecidableEq P] [DecidableEq J]
    {B : Pairing K E} {A : Index L J → Tensor E} {θ : L → J → Target K} {e : ℕ}

omit [DecidableEq J] in
theorem individual (h : Good B A θ e) (a : L) (j : J) (hd : 0 < finrank F E) :
    L2Bound (fun x y => (physical B).gate (chart A a j) (θ a j).val x y / Fintype.card J)
      (100*(finrank F E:ℝ)^2*price K J / Real.sqrt (Fintype.card J)) := by
  let M := (physical B).gate (chart A a j) (θ a j).val
  have hJ : 0 < (Fintype.card J:ℝ) := by positivity
  have hg : ‖(Fintype.card J:ℝ)⁻¹ • M‖ ≤
      100*(finrank F E:ℝ)^2*price K J / Real.sqrt (Fintype.card J) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (h.individual a j) (inv_nonneg.mpr hJ.le)).trans ?_
    rw [← price_scale (J := J), le_div_iff₀ (by positivity)]
    have h1 : (1:ℝ) ≤ finrank F E := by exact_mod_cast hd
    calc
      _ = price K J := by
        rw [mul_assoc, mul_right_comm _ (price K J), Real.mul_self_sqrt hJ.le,
          ← mul_assoc, inv_mul_cancel₀ hJ.ne', one_mul]
      _ ≤ _ := le_mul_of_one_le_left (by unfold price; positivity) (by nlinarith)
  have hm := L2Bound.of_matrix _ hg
  simpa only [L2Bound,Matrix.smul_apply,smul_eq_mul,div_eq_inv_mul,M] using hm

theorem norm (h : Good B A θ e) (a : P → L) (hd : 0 < finrank F E) :
    CylinderNorm (gateEntry A B θ a) (fun _ => 1/volume P E) (fun _ => 1/volume P E)
      ((100 * (finrank F E:ℝ)^2 * price K J)^Fintype.card P) := by
  let M := fun i j x y => (physical B).gate (chart A (a i) j) (θ (a i) j).val x y /
    (Fintype.card J:ℝ)
  refine cylinder_of_norms M (by unfold price; positivity) volume_pos
    (fun i j => individual h _ _ hd) (fun i => ?_)
  have hm := L2Bound.of_matrix _ (h.average (a i))
  simp only [L2Bound,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,div_eq_inv_mul,M,mul_sum] at hm ⊢
  exact hm

omit [DecidableEq J] in
theorem payoff (B : Pairing K E) (A : Index L J → Tensor E) (θ : L → J → Target K)
    (a : P → L) (x y : Word P E) :
    (∑ j, gateEntry A B θ a j x y) =
      (∏ i, (((physical B).scalar (chart A) θ).pay (a i) (x i) (y i) - (Fintype.card K:ℝ)⁻¹)) /
        volume P E^2 := by
  have he (i : P) :
      (((physical B).scalar (chart A) θ).pay (a i) (x i) (y i) : ℝ) - (Fintype.card K:ℝ)⁻¹ =
      Real.sqrt (Fintype.card (Port E)) *
        ∑ j, (physical B).gate (chart A (a i) j) (θ (a i) j).val (x i) (y i) / Fintype.card J := by
    rw [(physical B).scalar_entry, add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul,
      Matrix.sum_apply, ← sum_div, div_eq_inv_mul]
  simp only [he, prod_mul_distrib, gate_norm, gateEntry]
  rw [← sum_div, Fintype.prod_sum]
  have hn := volume_pos (P := P) (E := E)
  field_simp

variable {G V C : Type} [Fintype G] [Fintype V] [Fintype C] [Nonempty C] {D s : ℕ}

theorem estimate [Module F K] (B : Pairing K E)
    (A : Index (Label G C D) J → Tensor E) (θ : Label G C D → J → Target K)
    (test : (↥(words G D) → Prop) → Prop)
    (hs : 65536 ≤ s) (hg : Fintype.card G ≤ s) (hg' : 0 < Fintype.card G)
    (hw : (words G D).card ≤ s) (hn : 0 < Fintype.card V)
    (hc : Fintype.card C = 2^bits s)
    (hgap : ∀ u : Route G V, Fintype.card V ≤ s * (rejected u test).card)
    (hJ : (Fintype.card J : ℝ) = dy ((bits s:ℝ)^2))
    (hd : finrank F E = (3*(bits s)^2)^4)
    (hprice : price K J = centre (bits s)) (h : Good B A θ ((3*(bits s)^2)^3))
    (site : P ↪ Geometry.Site G V)
    (U : (V → C) → Geometry.Rows P E (LabelWord G V C D) (signSlot site))
    (W : Geometry.Rows P E (LabelWord G V C D) (opp (signSlot site)))
    (ha : totalSize (fun z => (U z).part) (volume P E))
    (legal : ∀ z l, ((U z).part l).Nonempty → LegalWord test z l) :
    restore (bits s) (ports G V) (Fintype.card P) *
      |cost (fun z => (U z).part) W.part
        (fun l => gateEntry A B θ (Geometry.label l ∘ site))| ≤
      sliceCap s (bits s) (ports G V) := by
  refine Geometry.bound site (ofTensor A) W _ test hs hg hg' hw hn hc hgap hJ hd
    h.one h.two U ha legal ?_ ?_
  · intro l
    have hd' : 0 < finrank F E := by rw [hd]; unfold bits; positivity
    have hn' := norm h (Geometry.label l ∘ site) hd'
    rw [hd,hprice] at hn'
    push_cast at hn'
    exact hn'
  · intro l j X Y ε _ he
    obtain ⟨f,hf⟩ := gate_phase A B θ (Geometry.label l ∘ site) j X Y
    exact ⟨f,lt_of_mul_lt_mul_left (he.trans_le hf) (by unfold Forest.weight; positivity)⟩

end Gates

namespace Play
open K2.Catalogue Module
open K2.FourierPFR (Word volume volume_pos signSlot opp gateEntry Anchored)
open K2.PartitionSum.Geometry (Rows Site)
open scoped Classical
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

abbrev Q (P E : Type) := P → Half E

variable {P E L Z : Type} [Fintype P] [DecidableEq P] [AddCommGroup E] [Module F E]
    [Fintype E] [Fintype L] [Fintype Z]

def join (s : P → Bool) (x a : Q P E) : Word P E :=
  fun i => if s i then (a i,x i) else (x i,a i)

def project (s : P → Bool) (x : Word P E) : Q P E :=
  fun i => if s i then (x i).2 else (x i).1

omit [Fintype P] [DecidableEq P] [Fintype E] [AddCommGroup E] [Module F E] in
theorem project_join (s : P → Bool) (x a : Q P E) : project s (join s x a) = x := by
  funext i
  cases h : s i <;> simp [project,join,h]

omit [Fintype P] [DecidableEq P] [Fintype E] [AddCommGroup E] [Module F E] in
theorem join_injective (s : P → Bool) (a : Q P E → Q P E) :
    Function.Injective (fun x => join s x (a x)) :=
  Function.LeftInverse.injective (g := project s) (fun x => project_join s x (a x))

def graph (s : P → Bool) (a : Q P E → Q P E) (parts : L → Finset (Q P E)) :
    Rows P E L s where
  all := univ.image fun x => join s x (a x)
  part l := (parts l).image fun x => join s x (a x)
  sub _ := image_mono _ (subset_univ _)
  anchored := by
    intro x hx y hy hu hw
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hy
    suffices u = v by rw [this]
    funext i
    have h₁ := congrFun hu i
    have h₂ := congrFun hw i
    cases h : s i <;>
      simp [K2.FourierPFR.slots,K2.FourierPFR.upper,K2.FourierPFR.originalW,join,h] at h₁ h₂ <;>
      exact Prod.ext h₁ h₂

theorem qsize : (Fintype.card (Q P E):ℝ) = volume P E := by
  simp only [Q,Half,Fintype.card_fun,Fintype.card_prod,K2.FourierPFR.binary_card (X := E),
    volume,Nat.cast_pow,Nat.cast_ofNat,← pow_add,← pow_mul]
  congr 1
  ring

def left (s : P → Bool) (a : Z → Q P E → Q P E) (S : Z → Finset (Q P E))
    (l : Z → Q P E → L) (z : Z) : Rows P E L s :=
  graph s (a z) fun t => (S z).filter fun x => l z x = t

def right (L : Type) (s : P → Bool) (b : Q P E → Q P E) : Rows P E L s :=
  graph s b fun _ => univ

omit [Fintype L] [Fintype Z] in
theorem left_nonempty (s : P → Bool) (a : Z → Q P E → Q P E) (S : Z → Finset (Q P E))
    (l : Z → Q P E → L) (z : Z) (t : L) (h : ((left s a S l z).part t).Nonempty) :
    ∃ x ∈ S z, l z x = t := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨x,hx,_⟩ := mem_image.mp hw
  exact ⟨x,mem_filter.mp hx⟩

omit [Fintype Z] in
theorem mass (s : P → Bool) (a : Z → Q P E → Q P E) (S : Z → Finset (Q P E))
    (l : Z → Q P E → L) : totalSize (fun z => (left s a S l z).part) (volume P E) := by
  intro z
  simp only [left,graph,card_image_of_injective _ (join_injective s (a z)),← sum_div]
  have h := sum_fiberwise (S z) (l z) (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  rw [h,div_le_one volume_pos,← qsize]
  exact_mod_cast card_le_univ (S z)

variable {J : Type} [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
theorem graph_cost (s : P → Bool) (a : Z → Q P E → Q P E) (b : Q P E → Q P E)
    (S : Z → Finset (Q P E)) (l : Z → Q P E → L)
    (K : L → (P → J) → Word P E → Word P E → ℝ) (R : L → Word P E → Word P E → ℝ)
    (h : ∀ t x y, (∑ j, K t j x y) = R t x y / volume P E^2) :
    cost (fun z => (left s a S l z).part) (right L (opp s) b).part K =
      avg (fun z => avg (fun xy : Q P E × Q P E =>
        if xy.1 ∈ S z then R (l z xy.1) (join s xy.1 (a z xy.1)) (join (opp s) xy.2 (b xy.2))
        else 0)) := by
  unfold cost
  rw [div_eq_inv_mul,avg]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  rw [avg, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, qsize, ← sq, ← div_eq_inv_mul]
  simp only [← ite_sum_zero, ← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [← sum_fiberwise (S z) (l z), sum_div]
  refine sum_congr rfl fun t _ => ?_
  simp only [left,right,graph,rectangle,sum_image (join_injective s (a z)).injOn,
    sum_image (join_injective (opp s) b).injOn]
  rw [sum_comm (s := univ),sum_div]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm,sum_div,(mem_filter.mp hx).2]
  exact sum_congr rfl fun y _ => h t _ _

variable {G V C : Type} [Fintype G] [Fintype V] [Fintype C] [Nonempty C] {D : ℕ}
    {K : Type} [Field K] [Fintype K] [Module K E] [Module F K] [Nonempty J]
    [FiniteDimensional F E] {s : ℕ}

def centered (M : PortTest (Label G C D) (Half E)) (r : ℝ)
    (site : P ↪ Site G V) (l : LabelWord G V C D) (x y : Word P E) :=
  ∏ i, ((M.pay (Geometry.label l (site i)) (x i) (y i) : ℝ) - r)

theorem tables (B : Pairing K E) (A : Index (Label G C D) J → Tensor E)
    (θ : Label G C D → J → Target K) (test : (↥(words G D) → Prop) → Prop)
    (hs : 65536 ≤ s) (hg : Fintype.card G ≤ s) (hg' : 0 < Fintype.card G)
    (hw : (words G D).card ≤ s) (hn : 0 < Fintype.card V)
    (hc : Fintype.card C = 2^bits s)
    (hgap : ∀ u : Route G V, Fintype.card V ≤ s * (rejected u test).card)
    (hJ : (Fintype.card J : ℝ) = dy ((bits s:ℝ)^2))
    (hd : finrank F E = (3*(bits s)^2)^4)
    (hprice : price K J = centre (bits s)) (h : Good B A θ ((3*(bits s)^2)^3))
    (site : P ↪ Site G V) (a : (V → C) → Q P E → Q P E) (b : Q P E → Q P E)
    (S : (V → C) → Finset (Q P E)) (l : (V → C) → Q P E → LabelWord G V C D)
    (legal : ∀ z, ∀ x ∈ S z, LegalWord test z (l z x)) :
    restore (bits s) (ports G V) (Fintype.card P) *
      |avg (fun z => avg (fun xy : Q P E × Q P E =>
        if xy.1 ∈ S z then centered ((physical B).scalar (chart A) θ) (Fintype.card K:ℝ)⁻¹
          site (l z xy.1) (join (signSlot site) xy.1 (a z xy.1))
            (join (opp (signSlot site)) xy.2 (b xy.2)) else 0))| ≤
      sliceCap s (bits s) (ports G V) := by
  let U := left (signSlot site) a S l
  let W := right (LabelWord G V C D) (opp (signSlot site)) b
  have hl (z t) (ht : ((U z).part t).Nonempty) : LegalWord test z t := by
    obtain ⟨x,hx',rfl⟩ := left_nonempty _ a S l z t ht
    exact legal z x hx'
  have bound := Gates.estimate B A θ test hs hg hg' hw hn hc hgap hJ hd hprice h site U W
    (mass _ a S l) hl
  rw [← graph_cost (signSlot site) a b S l
    (fun t => gateEntry A B θ (Geometry.label t ∘ site))
    (centered ((physical B).scalar (chart A) θ) (Fintype.card K:ℝ)⁻¹ site)
    (fun t x y => Gates.payoff B A θ (Geometry.label t ∘ site) x y)]
  exact bound

end Play

namespace Reindex
open K2.Catalogue
open K2.PartitionSum.Geometry (Site)
open K2.FourierPFR (signSlot opp)
open scoped Classical
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

variable {G V H C : Type} {D : ℕ}

def unpack (x : V → Hands G H) (i : Site G V) : H :=
  if i.2 then (x i.1.2 i.1.1).2 else (x i.1.2 i.1.1).1

def hands (x : Site G V → H) (i : V) (g : G) := (x ((g,i),false),x ((g,i),true))

theorem unpack_hands (x : Site G V → H) : unpack (hands x) = x := by
  funext i
  rcases i with ⟨⟨g,i⟩,b⟩
  cases b <;> rfl

abbrev Fixed (S : Finset (Site G V)) (H : Type) := {i // i ∉ S} → H

def fill (S : Finset (Site G V)) (u : Fixed S H) (v : S → H) (i : Site G V) : H :=
  if h : i ∈ S then v ⟨i,h⟩ else u ⟨i,h⟩

theorem fill_live (S : Finset (Site G V)) (u : Fixed S H) (v : S → H) (i : S) :
    fill S u v i = v i := by simp [fill,i.prop]

theorem fill_both (S : Finset (Site G V)) (x : Site G V → H) :
    fill S (fun i => x i) (fun i => x i) = x := by
  funext i
  unfold fill
  split <;> rfl

def input (S : Finset (Site G V)) (u : Fixed S H) (z : V → C) (x : S → H)
    (i : V) : AliceQ G C H := (z i,hands (fill S u x) i)

/-- Only inactive *questions* are held fixed. The colors still come
after the inactive variables, and before the two active question words. -/
def separate (S : Finset (Site G V)) : Questions G V C H ≃
    (Fixed S H × Fixed S H) × ((V → C) × (S → H) × (S → H)) where
  toFun p := ((fun i => unpack (fun j => (p.1 j).2) i.val,fun i => unpack p.2 i.val),
    (fun i => (p.1 i).1), (fun i => unpack (fun j => (p.1 j).2) i.val),fun i => unpack p.2 i.val)
  invFun q := (input S q.1.1 q.2.1 q.2.2.1,hands (fill S q.1.2 q.2.2.2))
  left_inv p := by
    refine Prod.ext (funext fun i => ?_) ?_ <;> simp only [input,fill_both] <;> rfl
  right_inv q := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext rfl (Prod.ext ?_ ?_)) <;>
      funext i <;> simp only [input,unpack_hands] <;> simp [fill,i.prop]

variable [Fintype G]

def word (a : V → AliceA G C H D) : LabelWord G V C D :=
  fun l i => portLabel (a i).1 l

def valid (test : (↥(words G D) → Prop) → Prop) (x : V → AliceQ G C H)
    (a : V → AliceA G C H D) := ∀ i, legal test (x i).1 (a i).1

theorem word_legal (test : (↥(words G D) → Prop) → Prop) (x : V → AliceQ G C H)
    (a : V → AliceA G C H D) (h : valid test x a) :
    LegalWord test (fun i => (x i).1) (word a) := by
  let f (i : V) (w : Word G) := if hw : w ∈ words G D then (a i).1 ⟨w,hw⟩ else (x i).1
  have he (i : V) (w : ↥(words G D)) : f i w.val = (a i).1 w := by
    unfold f; rw [dite_eq_left w.prop]
  refine ⟨f,fun i => ?_,fun i => ?_,?_⟩
  · simpa [f] using (h i).1
  · simp only [he]; exact (h i).2
  · funext l i
    have hhere (w : ↥(short G D)) : w.val ∈ words G D :=
      (mem_words _).mpr ((mem_short _).mp w.prop).le
    have hthere (w : ↥(short G D)) : l :: w.val ∈ words G D :=
      (mem_words _).mpr ((mem_short _).mp w.prop)
    simp only [word,labels,portLabel,f,hhere,hthere,dite_true]

def pair (b : Bool) (x a : H) : H × H := if b then (a,x) else (x,a)

def portPay (M : PortTest (Label G C D) H) (x : V → AliceQ G C H) (y : V → Hands G H)
    (a : V → AliceA G C H D) (b : V → Hands G H) (i : Site G V) : ℝ :=
  M.pay (Geometry.label (word a) i)
    (pair i.2 (unpack (fun j => (x j).2) i) (unpack (fun j => (a j).2) i))
    (pair (!i.2) (unpack y i) (unpack b i))

variable [Fintype V]

theorem product (M : PortTest (Label G C D) H) (test : (↥(words G D) → Prop) → Prop)
    (x : V → AliceQ G C H) (y : V → Hands G H) (a : V → AliceA G C H D) (b : V → Hands G H) :
    (∏ i, (M.payoff test (x i) (y i) (a i) (b i) : ℝ)) =
      if valid test x a then ∏ i, portPay M x y a b i else 0 := by
  by_cases h : valid test x a
  · rw [ite_eq_left h,Fintype.prod_prod_type,Fintype.prod_prod_type_right]
    refine prod_congr rfl fun i _ => ?_
    rw [PortTest.payoff,ite_eq_left (h i),Rat.cast_prod]
    refine prod_congr rfl fun g _ => ?_
    rw [Fintype.prod_bool,Rat.cast_mul,mul_comm]
    rfl
  · rw [ite_eq_right h]
    unfold valid at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact prod_eq_zero (mem_univ i) (by simp [PortTest.payoff,hi])

abbrev First (G V C H : Type) [Fintype G] (D : ℕ) :=
  (V → AliceQ G C H) → V → AliceA G C H D
abbrev Second (G V H : Type) := (V → Hands G H) → V → Hands G H

variable (M : PortTest (Label G C D) H) (test : (↥(words G D) → Prop) → Prop)
    (f : First G V C H D) (g : Second G V H)

def term (b : ℝ) (S : Finset (Site G V)) (q : Questions G V C H) : ℝ :=
  if valid test q.1 (f q.1) then
    ∏ i ∈ S, (portPay M q.1 q.2 (f q.1) (g q.2) i - dy (-(3*b^2)))
  else 0

theorem site_card : Fintype.card (Site G V) = ports G V := by
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_prod,ports]; ring

variable [Fintype C] [Fintype H]

theorem score_expansion (b : ℝ) :
    avg (fun q : Questions G V C H =>
      ∏ i, (M.payoff test (q.1 i) (q.2 i) (f q.1 i) (g q.2 i) : ℝ)) =
      ∑ S, restore b (ports G V) S.card * avg (term M test f g b S) := by
  have eq (q : Questions G V C H) :
      (∏ i, (M.payoff test (q.1 i) (q.2 i) (f q.1 i) (g q.2 i) : ℝ)) =
        ∑ S, restore b (ports G V) S.card * term M test f g b S q := by
    rw [product,active_expansion _ b,site_card]
    by_cases h : valid test q.1 (f q.1) <;> simp only [term,h,ite_true,ite_false,mul_zero,sum_const_zero]
  simp only [avg,eq]
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun _ _ => by rw [← mul_sum,mul_left_comm]

def site (S : Finset (Site G V)) : ↥S ↪ Site G V := ⟨Subtype.val,Subtype.val_injective⟩

def accepted (S : Finset (Site G V)) (u : Fixed S H) (z : V → C) : Finset (S → H) :=
  univ.filter fun x => valid test (input S u z x) (f (input S u z x))

def firstTable (S : Finset (Site G V)) (u : Fixed S H) (z : V → C) (x : S → H) (i : S) :=
  unpack (fun j => (f (input S u z x) j).2) i.val

def secondTable (S : Finset (Site G V)) (u : Fixed S H) (x : S → H) (i : S) :=
  unpack (g (hands (fill S u x))) i.val

def labelsAt (S : Finset (Site G V)) (u : Fixed S H) (z : V → C) (x : S → H) :=
  word (f (input S u z x))

omit [Fintype C] [Fintype V] in
theorem legal_labels (S : Finset (Site G V)) (u : Fixed S H) (z : V → C) (x : S → H)
    (hx : x ∈ accepted test f S u z) : LegalWord test z (labelsAt f S u z x) :=
  word_legal test (input S u z x) (f _) (mem_filter.mp hx).2

variable {E : Type} [Fintype E] (M' : PortTest (Label G C D) (Half E))
    (f' : First G V C (Half E) D) (g' : Second G V (Half E))

omit [Fintype C] [Fintype V] in
theorem term_fixed (b : ℝ) (S : Finset (Site G V)) (u : Fixed S (Half E) × Fixed S (Half E))
    (z : V → C) (x y : S → Half E) :
    term M' test f' g' b S ((separate S).symm (u,z,x,y)) =
      if x ∈ accepted test f' S u.1 z then
        Play.centered M' (dy (-(3*b^2))) (site S) (labelsAt f' S u.1 z x)
          (Play.join (signSlot (site S)) x (firstTable f' S u.1 z x))
          (Play.join (opp (signSlot (site S))) y (secondTable g' S u.2 y)) else 0 := by
  change term M' test f' g' b S (input S u.1 z x,hands (fill S u.2 y)) = _
  unfold term
  simp only [accepted,mem_filter,mem_univ,true_and]
  by_cases h : valid test (input S u.1 z x) (f' (input S u.1 z x))
  · rw [ite_eq_left h,ite_eq_left h,← prod_coe_sort S]
    refine prod_congr rfl fun i _ => ?_
    have he : unpack (fun j => (input S u.1 z x j).2) i.val = x i := by
      change unpack (hands (fill S u.1 x)) i.val = _
      rw [unpack_hands,fill_live]
    simp only [portPay,he,unpack_hands,fill_live]
    rfl
  · rw [ite_eq_right h,ite_eq_right h]

theorem avg_abs {I : Type} [Fintype I] [Nonempty I] (w : I → ℝ) {r t : ℝ}
    (hr : 0 ≤ r) (h : ∀ i, r * |w i| ≤ t) : r * |avg w| ≤ t := by
  have hI : 0 < (Fintype.card I:ℝ) := by positivity
  rw [avg,abs_mul,abs_of_pos (inv_pos.mpr hI),mul_left_comm,inv_mul_le_iff₀ hI]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hr).trans ?_
  rw [mul_sum]
  simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s := univ) (fun i _ => h i)

end Reindex

section Numbering
open K2.Catalogue
open scoped Classical

/-- A change of alphabet numbering transports the entire strategies, not
just coordinatewise strategies. Both question words remain uniform. -/
theorem val_congr {R S : RatFreeGame}
    (X : Fin R.qA ≃ Fin S.qA) (Y : Fin R.qB ≃ Fin S.qB)
    (A : Fin R.aA ≃ Fin S.aA) (B : Fin R.aB ≃ Fin S.aB)
    (pay : ∀ x y a b, R.payoff x y a b = S.payoff (X x) (Y y) (A a) (B b))
    (n : ℕ) : R.val n = S.val n :=
  RatFreeGame.val_congr_equiv X Y A B pay n

/-- A printer can supply its own decoders. No effectiveness of the
classical `Fintype.equivFin` used internally by `ratGame` is required. -/
theorem table_val {R : RatFreeGame} {G C H : Type} [Fintype G] [Fintype C] [Fintype H]
    [Nonempty C] [Nonempty H] {D : ℕ}
    (M : PortTest (Label G C D) H) (test : (↥(words G D) → Prop) → Prop)
    (X : Fin R.qA ≃ AliceQ G C H) (Y : Fin R.qB ≃ Hands G H)
    (A : Fin R.aA ≃ AliceA G C H D) (B : Fin R.aB ≃ Hands G H)
    (pay : ∀ x y a b, R.payoff x y a b = M.payoff test (X x) (Y y) (A a) (B b))
    (n : ℕ) : R.val n = (M.ratGame test).val n := by
  refine val_congr (R := R) (S := M.ratGame test)
    (X.trans (Fintype.equivFin _)) (Y.trans (Fintype.equivFin _))
    (A.trans (Fintype.equivFin _)) (B.trans (Fintype.equivFin _)) ?_ n
  intro x y a b
  change _ = M.payoff test
    ((Fintype.equivFin _).symm (Fintype.equivFin _ (X x)))
    ((Fintype.equivFin _).symm (Fintype.equivFin _ (Y y)))
    ((Fintype.equivFin _).symm (Fintype.equivFin _ (A a)))
    ((Fintype.equivFin _).symm (Fintype.equivFin _ (B b)))
  simpa only [Equiv.symm_apply_apply] using pay x y a b

end Numbering

section Final
open K2.Catalogue Module Reindex
open scoped Classical K2.Catalogue
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

variable {G V C K E J : Type} [Fintype G] [Fintype V] [Fintype C] [Nonempty C]
    [Field K] [Fintype K] [Module F K] [AddCommGroup E] [Fintype E] [Module F E]
    [FiniteDimensional F E] [Module K E] [Fintype J] [DecidableEq J] [Nonempty J]
    {D s : ℕ}

theorem no_strategy (B : Pairing K E) (A : Index (Label G C D) J → Tensor E)
    (θ : Label G C D → J → Target K) (test : (↥(words G D) → Prop) → Prop)
    (hs : 65536 ≤ s) (hg : Fintype.card G ≤ s) (hg' : 0 < Fintype.card G)
    (hw : (words G D).card ≤ s) (hn : 0 < Fintype.card V)
    (hc : Fintype.card C = 2^bits s)
    (hgap : ∀ u : Route G V, Fintype.card V ≤ s * (rejected u test).card)
    (hJ : (Fintype.card J : ℝ) = dy ((bits s:ℝ)^2))
    (hd : finrank F E = (3*(bits s)^2)^4)
    (hprice : price K J = centre (bits s)) (h : Good B A θ ((3*(bits s)^2)^3))
    (hk : dy (-(3*(bits s:ℝ)^2)) = (Fintype.card K:ℝ)⁻¹)
    (f : First G V C (Half E) D) (g : Second G V (Half E)) :
    avg (fun q : Questions G V C (Half E) =>
      ∏ i, (((physical B).scalar (chart A) θ).payoff test
        (q.1 i) (q.2 i) (f q.1 i) (g q.2 i) : ℝ)) ≤
      (benchmark (price K J) (Fintype.card G) / 4)^Fintype.card V := by
  let M := (physical B).scalar (chart A) θ
  rw [hprice]
  refine no_of_active hs hg' hn site_card (bits_cast s)
    (fun S => avg (term M test f g (bits s) S)) (score_expansion M test f g (bits s)) ?_
  intro S
  rw [avg_equiv (separate S),avg_prod]
  refine avg_abs _ (restore_pos _ _ _).le fun u => ?_
  rw [avg_prod]
  have h₀ := Play.tables B A θ test hs hg hg' hw hn hc hgap hJ hd hprice h (site S)
    (firstTable f S u.1) (secondTable g S u.2) (accepted test f S u.1)
    (labelsAt f S u.1) (legal_labels test f S u.1)
  rw [Fintype.card_coe, ← hk] at h₀
  apply le_trans _ h₀
  apply le_of_eq
  congr 2
  apply congrArg avg
  funext z
  apply congrArg avg
  funext xy
  obtain ⟨x,y⟩ := xy
  exact term_fixed test M f g _ _ u z x y

theorem price_eq {s : ℕ} (hs : 65536 ≤ s) :
    price (Extension (Catalogue.scale s)) (Secret (Catalogue.scale s)) = centre (bits s) := by
  rw [concrete_price (scale_large hs),centre,dy,Real.rpow_neg (by norm_num),scale_sq,
    show (2:ℝ)*(bits s:ℝ)^2 = ((2*bits s^2 : ℕ):ℝ) by push_cast; rfl,
    Real.rpow_natCast]

/-- Soundness depends on the sizes and the catalogue inequalities, not
on a particular presentation of the field or its binary vector space. -/
theorem no_val_of_sizes (B : Pairing K E) (A : Index (Label G C D) J → Tensor E)
    (θ : Label G C D → J → Target K) (test : (↥(words G D) → Prop) → Prop)
    (hs : 65536 ≤ s) (hg : Fintype.card G ≤ s) (hg' : 0 < Fintype.card G)
    (hw : (words G D).card ≤ s) {n : ℕ} (hn : 0 < n)
    (hc : Fintype.card C = 2^bits s) (hJ : Fintype.card J = 2^Catalogue.scale s)
    (hp : Fintype.card K = Fintype.card J^3) (hd : finrank F E = (3*Catalogue.scale s)^4)
    (h : Good B A θ ((3*Catalogue.scale s)^3))
    (hgap : ∀ P : Route G (Fin n), Fintype.card (Fin n) ≤ s * (rejected P test).card) :
    (((physical B).scalar (chart A) θ).ratGame test).val n ≤
      ((u (Fintype.card G) s:ℝ) / 4)^n := by
  have hJ' : (Fintype.card J:ℝ) = dy ((bits s:ℝ)^2) := by
    rw [hJ,scale_sq,← Nat.cast_pow (bits s),dy_nat,Nat.cast_pow,Nat.cast_ofNat]
  have hk : dy (-(3*(bits s:ℝ)^2)) = (Fintype.card K:ℝ)⁻¹ := by
    rw [hp,hJ,← pow_mul,mul_comm (Catalogue.scale s) 3,scale_sq,dy,Real.rpow_neg (by norm_num),
      show 3*(bits s:ℝ)^2 = ((3*bits s^2 : ℕ):ℝ) by push_cast; rfl,Real.rpow_natCast,
      Nat.cast_pow,Nat.cast_ofNat]
  have he : price K J = price (Extension (Catalogue.scale s)) (Secret (Catalogue.scale s)) := by
    rw [price_cube hp,price_cube (field_cube (scale_large hs)),hJ,Fintype.card_fin]
  apply PortTest.val_le
  intro f g
  have hn' : 0 < Fintype.card (Fin n) := by rwa [Fintype.card_fin]
  have h₁ := no_strategy B A θ test hs hg hg' hw hn' hc hgap hJ' (by rwa [← scale_sq])
    (he.trans (price_eq hs)) (by rwa [← scale_sq]) hk f g
  rw [he,benchmark_eq hs,Fintype.card_fin] at h₁
  refine le_trans (le_of_eq ?_) h₁
  unfold PortTest.score
  exact congrArg (fun inst : Fintype (Questions G (Fin n) C (Half E)) => @avg _ inst (fun q =>
      ∏ i, (((physical B).scalar (chart A) θ).payoff test
        (q.1 i) (q.2 i) (f q.1 i) (g q.2 i) : ℝ)))
    (Subsingleton.elim _ _)

theorem no_val (C₀ : Directory G D s) (test : (↥(words G D) → Prop) → Prop)
    (hs : 65536 ≤ s) (hg : Fintype.card G ≤ s) (hg' : 0 < Fintype.card G)
    (hw : (words G D).card ≤ s) {n : ℕ} (hn : 0 < n)
    (hgap : ∀ P : Route G (Fin n), Fintype.card (Fin n) ≤ s * (rejected P test).card) :
    (C₀.table.ratGame test).val n ≤ ((u (Fintype.card G) s:ℝ) / 4)^n :=
  no_val_of_sizes (blockDot _) C₀.A C₀.θ test hs hg hg' hw hn (Fintype.card_fin _)
    (Fintype.card_fin _) (field_cube (scale_large hs)) (block_rank (scale_large hs)) C₀.good hgap

open SubgroupTestValue (SubgroupTestData FiniteAction)

theorem source_no_val {T : SubgroupTestData} {η : ℕ} (C₀ : SourceBook T η)
    (hg : 0 < T.nGen) (hw : 0 < T.totalWeight) (hη : 0 < η)
    (gap : ∀ σ : FiniteAction T.nGen, 1/(η:ℝ) ≤ 1 - T.value σ)
    {n : ℕ} (hn : 0 < n) :
    (C₀.table.ratGame (accepts T)).val n ≤ ((u T.nGen (width T η):ℝ) / 4)^n := by
  have hg' : 0 < Fintype.card (Fin T.nGen) := by rwa [Fintype.card_fin]
  have h := no_val C₀ (accepts T) (width_min T η) (width_gen T η) hg' (width_words T η) hn
    (fun P => action_rejected T ⟨n,hn,P⟩ hw hη (width_den T η) (gap _))
  rwa [Fintype.card_fin] at h

theorem source_no_root {T : SubgroupTestData} {η : ℕ} (C₀ : SourceBook T η)
    (hg : 0 < T.nGen) (hw : 0 < T.totalWeight) (hη : 0 < η)
    (gap : ∀ σ : FiniteAction T.nGen, 1/(η:ℝ) ≤ 1 - T.value σ) :
    (C₀.table.ratGame (accepts T)).root ≤ (u T.nGen (width T η):ℝ) / 4 :=
  RatFreeGame.root_le_of_val_le_pow _ (div_nonneg (Rat.cast_nonneg.mpr (u_pos _ _).le)
    (by norm_num)) (fun _ hn => source_no_val C₀ hg hw hη gap hn)

/-- The index is chosen once, before the block length. The enumeration
need not decide which of its entries realizes a good catalogue. -/
theorem enumerated_no {T : SubgroupTestData} {η : ℕ} {ι : Type*} (games : ι → RatFreeGame)
    (covers : ∀ C₀ : SourceBook T η, ∃ k, ∀ n, (games k).val n =
      (C₀.table.ratGame (accepts T)).val n)
    (hg : 0 < T.nGen) (hw : 0 < T.totalWeight) (hη : 0 < η)
    (gap : ∀ σ : FiniteAction T.nGen, 1/(η:ℝ) ≤ 1 - T.value σ) :
    ∃ k, ∀ n : ℕ, 0 < n → (games k).val n ≤ ((u T.nGen (width T η):ℝ) / 4)^n := by
  obtain ⟨C₀⟩ := source_exists T η
  obtain ⟨k,hk⟩ := covers C₀
  exact ⟨k,fun n hn => (hk n).trans_le (source_no_val C₀ hg hw hη gap hn)⟩

end Final

#print axioms Play.graph_cost
#print axioms Play.tables
#print axioms Reindex.score_expansion
#print axioms Reindex.term_fixed
#print axioms val_congr
#print axioms table_val
#print axioms no_strategy
#print axioms no_val_of_sizes
#print axioms no_val
#print axioms source_no_val
#print axioms source_no_root
#print axioms enumerated_no
#print axioms Geometry.extraction
#print axioms Geometry.rigid
#print axioms Geometry.bound
#print axioms Gates.norm
#print axioms Gates.payoff
#print axioms Gates.estimate
#print axioms Forest.disjoint
#print axioms Forest.sequential
#print axioms register_charge
#print axioms agrees_iff
#print axioms agreement_indicator
#print axioms eligible_cost_sharp
#print axioms color_blind_eligible
#print axioms eligible_cost
#print axioms blind_cost
#print axioms slice_bound
#print axioms inactive_bound_sharp
#print axioms inactive_bound
#print axioms overlap_loss_sharp
#print axioms overlap_loss
#print axioms discard_loss
#print axioms phase_loss_at
#print axioms phase_loss
#print axioms color_loss_sharp
#print axioms color_loss
#print axioms many_ports
#print axioms active_expansion
#print axioms no_of_active
#print axioms Levels.count
#print axioms Levels.discard
#print axioms cylinder_of_norms
#print axioms CylinderNorm.compress
#print axioms Book.retained_bound
#print axioms coarse
#print axioms fine
#print axioms tree_estimates
#print axioms fine_dominated
#print axioms one_shore
#print axioms mismatched_pairs
#print axioms expand_exact
#print axioms expand_bound
#print axioms coeff_l1
#print axioms net_exponent
#print axioms eqSum_bound
#print axioms frozen_sum
#print axioms color_blind_weighted
#print axioms color_blind
#print axioms color_rectangles
#print axioms ledger
#print axioms no_of_ledger

end K2.PartitionSum
