module

public import PositiveMultiUser.SecretSharing
public import PositiveMultiUser.ClosureAlgorithm

/-!
# Exact up-set cut test (Theorem 1)

`score` is the signed entropy objective with an arbitrary additive reward.
The two time sets in a cut are arbitrary finite types: their disjoint sum
allows any partition, not just contiguous cuts. We quantify over finite
sample spaces and real laws, so in particular the sample space may be the
whole word alphabet with the identity random variable.

`sharp_loss` gives an attained worst normalized loss, `cut_criterion` is
the iff for unchanged marginals, `single_letter` gives an i.i.d. optimizer,
and `picard_criterion` reduces the test to one sparse rational s-t cut.
`algorithm_criterion` and `computed_worst_loss` use the executable
integer solver with the bounds in `Closure.polynomial_bounds`.
`rejection_certificate` turns its minimum cut into a worst-case law
using at most one binary slot per listed term in each half.
-/

@[expose] public section

noncomputable section

namespace PositiveMultiUser.UpSetCutTest

open Finset
open scoped Classical

variable {d n : ℕ} {A : Fin d → Type} {T U Ω Ψ : Type}
  [Fintype T] [Fintype U] [Fintype Ω] [Fintype Ψ]

def joint (Y : Ω → Word A T) (Z : Ω → Word A U) (w : Ω) : Word A (T ⊕ U) :=
  Sum.elim (Y w) (Z w)

def separate (Y : Ω → Word A T) (Z : Ψ → Word A U) (w : Ω × Ψ) : Word A (T ⊕ U) :=
  Sum.elim (Y w.1) (Z w.2)

def reward (g : Letter A → ℝ) (p : Law Ω) (X : Ω → Word A T) :=
  ∑ t, expected p (fun w => g (X w t))

def score (a : Coeff d) (g : Letter A → ℝ) (p : Law Ω) (X : Ω → Word A T) :=
  (∑ S, (a S : ℝ) * H p (fun w => project S (X w))) + reward g p X

/-- Loss is signed: original score minus score after independent resampling. -/
def loss (a : Coeff d) (g : Letter A → ℝ) (p : Law Ω) (Y : Ω → Word A T) (Z : Ω → Word A U) :=
  score a g p (joint Y Z) - score a g (prodLaw p p) (separate Y Z)

variable (a : Coeff d) (g : Letter A → ℝ) (p : Law Ω) (q : Law Ψ)

theorem score_map (f : Ω → Ψ) (X : Ψ → Word A T) :
    score a g (push p f) X = score a g p (fun w => X (f w)) := by
  simp only [score, reward, H_map, expected_map]

/-- Independent resampling really induces the product of the two old
block marginals; the law inside each half is unchanged. -/
theorem product_marginals [∀ i, Fintype (A i)] (Y : Ω → Word A T) (Z : Ω → Word A U) :
    push (prodLaw p p) (fun w => (Y w.1, Z w.2)) = prodLaw (push p Y) (push p Z) := by
  apply Subtype.ext
  funext x
  exact mass_prod p p Y Z x.1 x.2

theorem reward_joint (Y : Ω → Word A T) (Z : Ω → Word A U) :
    reward g p (joint Y Z) = reward g p Y + reward g p Z := by
  rw [reward, Fintype.sum_sum_type]
  rfl

theorem reward_product (Y : Ω → Word A T) (Z : Ψ → Word A U) :
    reward g (prodLaw p q) (separate Y Z) = reward g p Y + reward g q Z := by
  rw [reward, Fintype.sum_sum_type]
  exact congrArg₂ (· + ·)
    (sum_congr rfl fun t _ => expected_fst p q (fun w => g (Y w t)))
    (sum_congr rfl fun t _ => expected_snd p q (fun w => g (Z w t)))

theorem reward_unchanged (Y : Ω → Word A T) (Z : Ω → Word A U) :
    reward g (prodLaw p p) (separate Y Z) = reward g p (joint Y Z) := by
  rw [reward_product, reward_joint]

omit [Fintype T] [Fintype U] in
theorem H_joint (Y : Ω → Word A T) (Z : Ω → Word A U) (S : Term d) :
    H p (fun w => project S (joint Y Z w)) =
      H p (fun w => (project S (Y w), project S (Z w))) := by
  apply H_congr
  intro i k
  simp [funext_iff, project, joint]

theorem score_product (Y : Ω → Word A T) (Z : Ψ → Word A U) :
    score a g (prodLaw p q) (separate Y Z) = score a g p Y + score a g q Z := by
  have he (S : Term d) :
      H (prodLaw p q) (fun w => project S (separate Y Z w)) =
        H p (fun w => project S (Y w)) + H q (fun w => project S (Z w)) := by
    rw [← H_prod]
    apply H_congr
    intro i k
    simp [funext_iff, project, separate]
  simp only [score, he, reward_product, mul_add, sum_add_distrib]
  ring

theorem cut_identity (Y : Ω → Word A T) (Z : Ω → Word A U) :
    loss a g p Y Z = ∑ S, -(a S : ℝ) * cutInfo p Y Z S := by
  rw [loss, score_product]
  simp only [score, H_joint, reward_joint, cutInfo, info, neg_mul, mul_add, mul_sub,
    sum_neg_distrib, sum_sub_distrib, sum_add_distrib]
  ring

theorem indicator_loss (Y : Ω → Word A T) (Z : Ω → Word A U) {D : Finset (Term d)}
    (h : ∀ S, cutInfo p Y Z S = if S ∈ D then 1 else 0) :
    loss a g p Y Z = (weight a D : ℝ) := by
  rw [cut_identity]
  simp only [h, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter, sum_neg_distrib,
    weight, Rat.cast_neg, Rat.cast_sum]

/-- The sharp estimate also holds at zero cut information. -/
theorem loss_bound (Y : Ω → Word A T) (Z : Ω → Word A U) :
    loss a g p Y Z ≤ info p Y Z * (maxLoss a : ℝ) := by
  rw [cut_identity]
  exact layer_bound a _ (cutInfo_mono p Y Z) (info_nonneg p Y Z) (cutInfo_bounds p Y Z)

theorem cut_sufficient (ha : Test a) (Y : Ω → Word A T) (Z : Ω → Word A U) :
    score a g p (joint Y Z) ≤ score a g (prodLaw p p) (separate Y Z) := by
  have h := loss_bound a g p Y Z
  rw [loss, (test_iff_maxLoss_zero a).mp ha, Rat.cast_zero, mul_zero, sub_nonpos] at h
  exact h

/-- The universal test concerns replacing the law, not reoptimizing it. -/
def CutSafe (a : Coeff d) (g : Letter A → ℝ) : Prop :=
  ∀ (T U Ω : Type) [Fintype T] [Fintype U] [Fintype Ω] [Nonempty T] [Nonempty U]
    (p : Law Ω) (Y : Ω → Word A T) (Z : Ω → Word A U),
      score a g p (joint Y Z) ≤ score a g (prodLaw p p) (separate Y Z)

def normalizedLosses (a : Coeff d) (g : Letter A → ℝ) : Set ℝ :=
  {r | ∃ (T U Ω : Type) (_ : Fintype T) (_ : Fintype U) (_ : Fintype Ω)
    (_ : Nonempty T) (_ : Nonempty U) (p : Law Ω) (Y : Ω → Word A T) (Z : Ω → Word A U),
    0 < info p Y Z ∧ max 0 (loss a g p Y Z / info p Y Z) = r}

section Exact

variable [∀ i, Fintype (A i)] [∀ i, Nontrivial (A i)]

theorem attain_weight {D : Finset (Term d)} (hD : Upper D) (hne : D.Nonempty) :
    ∃ (T Ω : Type) (_ : Fintype T) (_ : Fintype Ω) (_ : Nonempty T)
      (p : Law Ω) (Y Z : Ω → Word A T), info p Y Z = 1 ∧ loss a g p Y Z = (weight a D : ℝ) := by
  obtain ⟨Ω, T, _, _, _, p, Y, Z, _, hi, h⟩ := indicator_law A hD hne
  exact ⟨T, Ω, inferInstance, inferInstance, inferInstance, p, Y, Z, hi, indicator_loss a g p Y Z h⟩

/-- Theorem 1(ii), for each fixed nontrivial product alphabet and each reward. -/
theorem cut_criterion : CutSafe a g ↔ Test a := by
  constructor
  · intro h D hD
    rcases D.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨T, Ω, _, _, _, p, Y, Z, _, hw⟩ := attain_weight a g hD hne
    have hle : loss a g p Y Z ≤ 0 := sub_nonpos.mpr (h T T Ω p Y Z)
    rw [hw, Rat.cast_nonpos, weight, neg_nonpos] at hle
    exact hle
  · intro h T U Ω _ _ _ _ _ p Y Z
    exact cut_sufficient a g p h Y Z

/-- Theorem 1(i). Even when the empty family maximizes, there is a witness
with *positive* cut information and clipped loss zero, provided `d > 0`. -/
theorem sharp_loss (hd : 0 < d) :
    IsGreatest (normalizedLosses a g) (maxLoss a : ℝ) := by
  constructor
  · obtain ⟨D, hD, hne, he⟩ :
        ∃ D, Upper D ∧ D.Nonempty ∧ max 0 (weight a D) = maxLoss a := by
      obtain ⟨D, hD, he⟩ := (maxLoss_spec a).1
      rcases D.eq_empty_or_nonempty with rfl | hne
      · have hz : maxLoss a = 0 := he.symm.trans (by simp [weight])
        have hu : weight a univ ≤ maxLoss a := (maxLoss_spec a).2 ⟨_, upper_univ, rfl⟩
        exact ⟨univ, upper_univ, ⟨⟨{⟨0, hd⟩}, singleton_nonempty _⟩, mem_univ _⟩,
          (max_eq_left (hu.trans hz.le)).trans hz.symm⟩
      · exact ⟨D, hD, hne, by rw [he, max_eq_right (maxLoss_nonneg a)]⟩
    obtain ⟨T, Ω, _, _, _, p, Y, Z, hi, hw⟩ := attain_weight a g hD hne
    refine ⟨T, T, Ω, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      p, Y, Z, by rw [hi]; norm_num, ?_⟩
    rw [hi, hw, div_one]
    exact_mod_cast he
  · rintro _ ⟨T, U, Ω, _, _, _, _, _, p, Y, Z, hi, rfl⟩
    refine max_le (by exact_mod_cast maxLoss_nonneg a) ((div_le_iff₀ hi).mpr ?_)
    rw [mul_comm]
    exact loss_bound a g p Y Z

theorem worst_loss_per_bit (hd : 0 < d) :
    sSup (normalizedLosses a g) = (maxLoss a : ℝ) := (sharp_loss a g hd).csSup_eq

/-- Theorem 1(iii). Neither the support reduction nor the test depends
on the reward. In particular `V` need not contain any zero coefficient. -/
theorem picard_criterion (V : Finset (Term d)) (hv : ∀ i ∉ V, a i = 0) :
    CutSafe a g ↔ Picard.minCut V (Picard.network a V) = Picard.positive a V :=
  (cut_criterion a g).trans (Picard.test_iff_minCut a V hv)

theorem list_criterion (xs : Picard.Input d) :
    CutSafe (Picard.coeff xs) g ↔
      Picard.minCut (Picard.vertices xs) (Picard.network (Picard.coeff xs) (Picard.vertices xs)) =
        Picard.positive (Picard.coeff xs) (Picard.vertices xs) :=
  picard_criterion _ g _ (Picard.support xs)

theorem algorithm_criterion (xs : Picard.Input d) :
    Closure.accepts xs = true ↔ CutSafe (Picard.coeff xs) g :=
  (Closure.accepts_iff xs).trans (cut_criterion _ g).symm

theorem computed_worst_loss (hd : 0 < d) (xs : Picard.Input d) :
    IsGreatest (normalizedLosses (Picard.coeff xs) g) ((Closure.solve xs).1 : ℝ) := by
  rw [Closure.solve_eq]
  exact sharp_loss _ g hd

/-- The actual computed source side generates an indicator law. Even if
its up-set is exponentially large, the witness needs at most `2m` letters. -/
theorem rejection_certificate (xs : Picard.Input d) (h : Closure.accepts xs = false) :
    let a := Picard.coeff xs
    let D := Picard.extend (Closure.minimumSide xs)
    ∃ (Ω T : Type) (_ : Fintype Ω) (_ : Fintype T) (_ : Nonempty T)
      (p : Law Ω) (Y Z : Ω → Word A T), Fintype.card T ≤ xs.length ∧ info p Y Z = 1 ∧
      (∀ S, cutInfo p Y Z S = if S ∈ D then 1 else 0) ∧
      loss a g p Y Z = ((Closure.solve xs).1 : ℝ) ∧ 0 < loss a g p Y Z := by
  intro a D
  obtain ⟨ha, hc, hw, _⟩ := Closure.minimumSide_spec xs
  have he : weight a D = (Closure.solve xs).1 :=
    (Picard.extend_weight a _ (Picard.support xs) hc).trans hw
  have hp : 0 < (Closure.solve xs).1 := by
    refine lt_of_le_of_ne (by rw [Closure.solve_eq]; exact maxLoss_nonneg _) ?_
    intro hz
    simp [Closure.accepts, hz.symm] at h
  have hne : D.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    intro hz
    rw [← he, hz, weight, sum_empty, neg_zero] at hp
    exact lt_irrefl _ hp
  obtain ⟨Ω, T, _, _, _, p, Y, Z, ht, hi, hD⟩ := indicator_law A (Picard.extend_upper _) hne
  refine ⟨Ω, T, inferInstance, inferInstance, inferInstance, p, Y, Z, ?_, hi, hD, ?_⟩
  · rw [ht]
    exact (Sharing.slots_le_generators _).trans ((card_le_card ha).trans
      (Nat.le_of_add_le_add_right (Picard.sparse_size xs).1))
  · rw [indicator_loss a g p Y Z hD, he]
    exact ⟨rfl, by exact_mod_cast hp⟩

end Exact

/-! ## Single-letter optimum without any existence hypothesis -/

def single (x : Letter A) : Word A Unit := fun _ => x

theorem score_peel (X : Ω → Word A (Fin (n + 1))) :
    score a g p X = score a g p
      (joint (fun w => single (X w 0)) (fun w (i : Fin n) => X w i.succ)) := by
  unfold score
  apply congrArg₂ (· + ·)
  · refine sum_congr rfl fun S _ => congrArg ((a S : ℝ) * ·) ?_
    apply H_congr
    intro i k
    simp [project, joint, single, funext_iff, Fin.forall_fin_succ]
  · simp [reward, Fin.sum_univ_succ, Fintype.sum_sum_type, joint, single]

theorem score_empty (X : Ω → Word A (Fin 0)) : score a g p X = 0 := by
  have h (S : Term d) : H p (fun w => project S (X w)) = 0 :=
    (H_congr p _ (fun _ => ()) (by simp [funext_iff])).trans (H_const p ())
  simp [score, h, reward]

variable [∀ i, Fintype (A i)]

def singleScore (a : Coeff d) (g : Letter A → ℝ) (p : Law (Letter A)) := score a g p single

theorem singleScore_continuous : Continuous (singleScore a g) := by
  unfold singleScore score reward expected
  refine Continuous.add (continuous_finsetSum _ fun S _ => continuous_const.mul
    (H_continuous (fun x : Letter A => project S (single x)))) ?_
  exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun x _ =>
    ((continuous_apply x).comp continuous_subtype_val).mul continuous_const

theorem score_le_marginals (ha : Test a) (X : Ω → Word A (Fin n)) :
    score a g p X ≤ ∑ i, singleScore a g (push p (fun w => X w i)) := by
  induction n with
  | zero => simp [score_empty]
  | succ n ih =>
    rw [score_peel, Fin.sum_univ_succ]
    refine (cut_sufficient a g p ha _ _).trans ?_
    rw [score_product, singleScore, score_map]
    exact add_le_add le_rfl (ih fun w i => X w i.succ)

/-- The full product law, not merely a tuple of equal marginals. -/
def iid (p : Law (Letter A)) (n : ℕ) : Law (Word A (Fin n)) :=
  ⟨fun x => ∏ i, p (x i), fun _ => prod_nonneg fun _ _ => p.zero_le _, by
    rw [← Fintype.prod_sum (fun (_ : Fin n) x => p x)]
    simp [p.sum_eq_one]⟩

theorem iid_succ (p : Law (Letter A)) (n : ℕ) :
    iid p (n + 1) = push (prodLaw p (iid p n)) (Fin.consEquiv (fun _ : Fin (n + 1) => Letter A)) := by
  let e := Fin.consEquiv (fun _ : Fin (n + 1) => Letter A)
  apply Subtype.ext
  funext x
  change (∏ i, p (x i)) = mass (prodLaw p (iid p n)) e x
  rw [Fin.prod_univ_succ, mass, sum_filter]
  simp only [← e.eq_symm_apply, Fintype.sum_ite_eq']
  rfl

theorem score_iid (p : Law (Letter A)) (n : ℕ) :
    score a g (iid p n) id = n * singleScore a g p := by
  induction n with
  | zero => simp [score_empty]
  | succ n ih =>
    rw [iid_succ, score_map, score_peel]
    simp only [id_eq, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    change score a g (prodLaw p (iid p n)) (separate single id) = _
    rw [score_product, ih, Nat.cast_succ, add_mul, one_mul, add_comm]
    rfl

theorem single_letter [∀ i, Nonempty (A i)] (ha : Test a) :
    ∃ p : Law (Letter A), IsGreatest (Set.range (singleScore a g)) (singleScore a g p) ∧
      ∀ n : ℕ, IsGreatest (Set.range fun q : Law (Word A (Fin n)) => score a g q id)
        (score a g (iid p n) id) ∧ score a g (iid p n) id = n * singleScore a g p := by
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMaxOn
    ⟨uniform (Letter A), Set.mem_univ _⟩ (singleScore_continuous a g).continuousOn
  have h (q : Law (Letter A)) : singleScore a g q ≤ singleScore a g p := hp (Set.mem_univ q)
  refine ⟨p, ⟨Set.mem_range_self p, ?_⟩, fun n =>
    ⟨⟨Set.mem_range_self (iid p n), ?_⟩, score_iid a g p n⟩⟩
  · rintro _ ⟨q, rfl⟩
    exact h q
  · rintro _ ⟨q, rfl⟩
    refine (score_le_marginals a g q ha id).trans ?_
    rw [score_iid]
    simpa using sum_le_card_nsmul (univ : Finset (Fin n))
      (fun i => singleScore a g (push q (fun x => x i))) (singleScore a g p) (fun _ _ => h _)

theorem block_optimum [∀ i, Nonempty (A i)] (ha : Test a) (n : ℕ) :
    sSup (Set.range fun q : Law (Word A (Fin n)) => score a g q id) =
      n * sSup (Set.range (singleScore a g)) := by
  obtain ⟨p, hp, hall⟩ := single_letter a g ha
  rw [(hall n).1.csSup_eq, hp.csSup_eq, (hall n).2]

#print axioms score_map
#print axioms product_marginals
#print axioms reward_joint
#print axioms reward_product
#print axioms reward_unchanged
#print axioms H_joint
#print axioms score_product
#print axioms cut_identity
#print axioms indicator_loss
#print axioms loss_bound
#print axioms cut_sufficient
#print axioms attain_weight
#print axioms cut_criterion
#print axioms sharp_loss
#print axioms worst_loss_per_bit
#print axioms picard_criterion
#print axioms list_criterion
#print axioms algorithm_criterion
#print axioms computed_worst_loss
#print axioms rejection_certificate
#print axioms score_peel
#print axioms score_empty
#print axioms singleScore_continuous
#print axioms score_le_marginals
#print axioms iid_succ
#print axioms score_iid
#print axioms single_letter
#print axioms block_optimum

end PositiveMultiUser.UpSetCutTest
