module

public import Mathlib

/-!
# Signed up-set weights, level sets and Picard's cut

The maximum over the whole Boolean lattice is a mathematical specification.
The reduction uses only a supplied support `V`, including for constructing
the implication arcs. A cut is represented by the item vertices on the
source side; the source is always there, the sink never is.
-/

@[expose] public section

namespace PositiveMultiUser.UpSetCutTest

open Finset

abbrev Term (d : ℕ) := {S : Finset (Fin d) // S.Nonempty}
abbrev Coeff (d : ℕ) := Term d → ℚ

variable {d : ℕ} (a : Coeff d)

def Upper (U : Finset (Term d)) : Prop :=
  ∀ S ∈ U, ∀ T : Term d, S ≤ T → T ∈ U

instance (U : Finset (Term d)) : Decidable (Upper U) := by
  unfold Upper
  infer_instance

def weight (U : Finset (Term d)) := -(∑ S ∈ U, a S)

def Test (a : Coeff d) : Prop := ∀ U, Upper U → 0 ≤ ∑ S ∈ U, a S

theorem upper_empty : Upper (∅ : Finset (Term d)) := by simp [Upper]

theorem upper_univ : Upper (univ : Finset (Term d)) := by simp [Upper]

def maxLoss : ℚ :=
  (univ.filter (@Upper d)).sup' ⟨∅, mem_filter.mpr ⟨mem_univ _, upper_empty⟩⟩ (weight a)

theorem maxLoss_spec :
    IsGreatest {r | ∃ U, Upper U ∧ weight a U = r} (maxLoss a) := by
  constructor
  · obtain ⟨U, hU, he⟩ := exists_mem_eq_sup'
      (show (univ.filter (@Upper d)).Nonempty from
        ⟨∅, mem_filter.mpr ⟨mem_univ _, upper_empty⟩⟩) (weight a)
    exact ⟨U, (mem_filter.mp hU).2, he.symm⟩
  · rintro _ ⟨U, hU, rfl⟩
    exact le_sup' (weight a) (mem_filter.mpr ⟨mem_univ U, hU⟩)

theorem maxLoss_nonneg : 0 ≤ maxLoss a := by
  simpa [weight] using (maxLoss_spec a).2 ⟨∅, upper_empty, rfl⟩

theorem test_iff_maxLoss_zero : Test a ↔ maxLoss a = 0 := by
  constructor
  · intro h
    obtain ⟨U, hU, he⟩ := (maxLoss_spec a).1
    exact le_antisymm (he ▸ (show weight a U ≤ 0 from neg_nonpos.mpr (h U hU))) (maxLoss_nonneg a)
  · intro h U hU
    exact neg_nonpos.mp (((maxLoss_spec a).2 ⟨U, hU, rfl⟩).trans h.le)

open MeasureTheory in
/-- Integrate signed weights on the upper level sets, including all
ties at a level. No strict positivity of the total information is needed. -/
theorem layer_bound (x : Term d → ℝ) (hmono : Monotone x)
    {M : ℝ} (hM : 0 ≤ M) (hx : ∀ S, 0 ≤ x S ∧ x S ≤ M) :
    ∑ S, -(a S : ℝ) * x S ≤ M * (maxLoss a : ℝ) := by
  let f (S : Term d) := (Set.Ioc 0 (x S)).indicator (fun _ => -(a S : ℝ))
  let g := (Set.Ioc 0 M).indicator (fun _ => (maxLoss a : ℝ))
  have hf (S) (_ : S ∈ (univ : Finset (Term d))) : Integrable (f S) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
  have hg : Integrable g :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
  have hfg : (fun u => ∑ S, f S u) ≤ g := by
    intro u
    by_cases hu : u ∈ Set.Ioc 0 M
    · let U := univ.filter fun S => u ∈ Set.Ioc 0 (x S)
      have hU : Upper U := by
        intro S hS T hST
        exact mem_filter.mpr ⟨mem_univ _, hu.1, (mem_filter.mp hS).2.2.trans (hmono hST)⟩
      have hw : (weight a U : ℝ) ≤ (maxLoss a : ℝ) := by
        exact_mod_cast (maxLoss_spec a).2 ⟨U, hU, rfl⟩
      rw [weight, Rat.cast_neg, Rat.cast_sum, ← sum_neg_distrib] at hw
      unfold g
      rw [Set.indicator_of_mem hu]
      refine Eq.trans_le ?_ hw
      unfold U
      rw [sum_filter]
      apply sum_congr rfl
      intro S _
      by_cases h : u ∈ Set.Ioc 0 (x S) <;> simp [f, h]
    · have hout (S : Term d) : u ∉ Set.Ioc 0 (x S) :=
        fun h => hu ⟨h.1, h.2.trans (hx S).2⟩
      simp [f, g, Set.indicator_of_notMem hu, Set.indicator_of_notMem (hout _)]
  have h := integral_mono (integrable_finsetSum univ hf) hg hfg
  rw [integral_finsetSum univ hf] at h
  have ev (S) : ∫ u, f S u = -(a S : ℝ) * x S := by
    unfold f
    rw [integral_indicator_const _ measurableSet_Ioc,
      Real.volume_real_Ioc_of_le (hx S).1, sub_zero, smul_eq_mul, mul_comm]
  simpa only [ev, g, integral_indicator_const _ measurableSet_Ioc,
    Real.volume_real_Ioc_of_le hM, sub_zero, smul_eq_mul] using h

namespace Picard

variable (V : Finset (Term d))

/-- `source i c` is the arc `s → i`, `sink i c` is `i → t`. -/
inductive Arc (d : ℕ) where
  | source (i : Term d) (c : ℚ)
  | sink (i : Term d) (c : ℚ)
  | link (i k : Term d) (c : ℚ)
  deriving DecidableEq

def Arc.capacity : Arc d → ℚ
  | .source _ c | .sink _ c | .link _ _ c => c

def Arc.crossing (A : Finset (Term d)) : Arc d → ℚ
  | .source i c => if i ∉ A then c else 0
  | .sink i c => if i ∈ A then c else 0
  | .link i k c => if i ∈ A ∧ k ∉ A then c else 0

def cut (arcs : Multiset (Arc d)) (A : Finset (Term d)) : ℚ :=
  (arcs.map (Arc.crossing A)).sum

/-- Specification of an s-t minimum cut value, not part of the reduction. -/
def minCut (arcs : Multiset (Arc d)) : ℚ :=
  V.powerset.inf' ⟨∅, mem_powerset.mpr (empty_subset _)⟩ (cut arcs)

theorem minCut_spec (arcs : Multiset (Arc d)) :
    IsLeast {r | ∃ A ⊆ V, cut arcs A = r} (minCut V arcs) := by
  constructor
  · obtain ⟨A, hA, he⟩ := exists_mem_eq_inf'
      (show V.powerset.Nonempty from ⟨∅, mem_powerset.mpr (empty_subset _)⟩) (cut arcs)
    exact ⟨A, mem_powerset.mp hA, he.symm⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact inf'_le (cut arcs) (mem_powerset.mpr hA)

def positive := ∑ i ∈ V, max 0 (-a i)
def barrier := 1 + ∑ i ∈ V, |a i|

def terminal (i : Term d) : Arc d :=
  if a i < 0 then .source i |a i| else .sink i |a i|

def pairs := (V ×ˢ V).filter fun e => e.1 < e.2

/-- One terminal arc per listed term; one implication per strict inclusion.
No enumeration of unlisted subsets or of cuts is used here. -/
def network : Multiset (Arc d) :=
  let c := barrier a V
  V.val.map (terminal a) + (pairs V).val.map (fun e => .link e.1 e.2 c)

theorem size : (network a V).card ≤ V.card + V.card ^ 2 := by
  simp only [network, Multiset.card_add, Multiset.card_map, card_val, sq]
  exact Nat.add_le_add_left (by rw [← card_product]; exact card_filter_le _ _) _

theorem capacity_nonneg (e : Arc d) (he : e ∈ network a V) : 0 ≤ e.capacity := by
  rcases Multiset.mem_add.mp he with he | he
  · obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp he
    unfold terminal
    split <;> exact abs_nonneg _
  · obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp he
    exact add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => abs_nonneg _)

def Closed (A : Finset (Term d)) : Prop :=
  ∀ i ∈ A, ∀ k ∈ V, i ≤ k → k ∈ A

def violations (A : Finset (Term d)) :=
  (pairs V).filter fun e => e.1 ∈ A ∧ e.2 ∉ A

theorem violations_eq_empty {A : Finset (Term d)} (hA : A ⊆ V) :
    violations V A = ∅ ↔ Closed V A := by
  rw [violations, filter_eq_empty_iff]
  constructor
  · intro h i hi k hk hik
    rcases hik.eq_or_lt with rfl | hlt
    · exact hi
    by_contra hnot
    exact h (x := (i, k)) (mem_filter.mpr ⟨mem_product.mpr ⟨hA hi, hk⟩, hlt⟩) ⟨hi, hnot⟩
  · intro h e he hbad
    obtain ⟨hp, hlt⟩ := mem_filter.mp he
    exact hbad.2 (h e.1 hbad.1 e.2 (mem_product.mp hp).2 hlt.le)

theorem cut_formula {A : Finset (Term d)} (hA : A ⊆ V) :
    cut (network a V) A =
      positive a V - weight a A + (violations V A).card * barrier a V := by
  have price (i : Term d) : Arc.crossing A (terminal a i) =
      max 0 (-a i) + if i ∈ A then a i else 0 := by
    by_cases ha : a i < 0
    · simp only [terminal, ite_eq_left ha, Arc.crossing, abs_of_neg ha,
        max_eq_right (neg_nonneg.mpr ha.le)]
      by_cases hi : i ∈ A <;> simp [hi]
    · simp [terminal, ha, Arc.crossing, abs_of_nonneg (not_lt.mp ha),
        max_eq_left (neg_nonpos.mpr (not_lt.mp ha))]
  simp only [cut, network, Multiset.map_add, Multiset.map_map, Multiset.sum_add]
  change (∑ i ∈ V, Arc.crossing A (terminal a i)) +
    (∑ e ∈ pairs V, if e.1 ∈ A ∧ e.2 ∉ A then barrier a V else 0) = _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  simp only [price, sum_add_distrib, sum_ite_mem, inter_eq_right.mpr hA, positive,
    weight, sub_neg_eq_add, violations]

theorem closed_cost {A : Finset (Term d)} (hA : A ⊆ V) (hc : Closed V A) :
    cut (network a V) A = positive a V - weight a A := by
  rw [cut_formula a V hA, (violations_eq_empty V hA).mpr hc]
  simp

/-- The barrier is finite. Cuts crossing a link are possible, but strictly
more expensive than the empty cut; only minimum cuts must be closed. -/
theorem expensive {A : Finset (Term d)} (hA : A ⊆ V) (hc : ¬ Closed V A) :
    positive a V < cut (network a V) A := by
  have hw : weight a A ≤ ∑ i ∈ V, |a i| := by
    rw [weight, ← sum_neg_distrib]
    exact (sum_le_sum fun i _ => neg_le_abs (a i)).trans
      (sum_le_sum_of_subset_of_nonneg hA fun i _ _ => abs_nonneg _)
  have hn : 1 ≤ ((violations V A).card : ℚ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      (fun hz => hc ((violations_eq_empty V hA).mp (card_eq_zero.mp hz)))
  have hb : 0 ≤ barrier a V := add_nonneg zero_le_one (sum_nonneg fun _ _ => abs_nonneg _)
  rw [cut_formula a V hA]
  have h := mul_le_mul_of_nonneg_right hn hb
  unfold barrier at *
  linarith

theorem minimum_closed {A : Finset (Term d)} (hA : A ⊆ V)
    (hmin : cut (network a V) A = minCut V (network a V)) : Closed V A := by
  by_contra hc
  have h := (minCut_spec V (network a V)).2 ⟨∅, empty_subset _, rfl⟩
  rw [← hmin, closed_cost a V (empty_subset _) (by simp [Closed]), weight, sum_empty,
    neg_zero, sub_zero] at h
  exact (expensive a V hA hc).not_ge h

def extend (A : Finset (Term d)) := univ.filter fun k => ∃ i ∈ A, i ≤ k

theorem extend_upper (A : Finset (Term d)) : Upper (extend A) := by
  intro i hi k h
  obtain ⟨j, hj, hji⟩ := (mem_filter.mp hi).2
  exact mem_filter.mpr ⟨mem_univ _, j, hj, hji.trans h⟩

theorem extend_weight (hv : ∀ i ∉ V, a i = 0) {A : Finset (Term d)} (hc : Closed V A) :
    weight a (extend A) = weight a A := by
  have hs : A ⊆ extend A := fun i hi => mem_filter.mpr ⟨mem_univ _, i, hi, le_rfl⟩
  unfold weight
  apply congrArg Neg.neg
  symm
  apply sum_subset hs
  intro i hi hnot
  obtain ⟨k, hk, hki⟩ := (mem_filter.mp hi).2
  exact hv i fun h => hnot (hc k hk i h hki)

/-- Exact maximum closure on the full lattice from a single sparse s-t cut. -/
theorem maxLoss_eq (hv : ∀ i ∉ V, a i = 0) :
    maxLoss a = positive a V - minCut V (network a V) := by
  apply le_antisymm
  · obtain ⟨U, hU, he⟩ := (maxLoss_spec a).1
    have hc : Closed V (U ∩ V) := by
      intro i hi k hk hik
      exact mem_inter.mpr ⟨hU i (mem_inter.mp hi).1 k hik, hk⟩
    have hw : weight a (U ∩ V) = weight a U :=
      congrArg Neg.neg (sum_subset inter_subset_left fun i hi hn =>
        hv i fun h => hn (mem_inter.mpr ⟨hi, h⟩))
    have h := (minCut_spec V (network a V)).2 ⟨U ∩ V, inter_subset_right, rfl⟩
    rw [closed_cost a V inter_subset_right hc, hw, he] at h
    exact le_sub_comm.mp h
  · obtain ⟨A, hA, hm⟩ := (minCut_spec V (network a V)).1
    have hc := minimum_closed a V hA hm
    rw [← hm, closed_cost a V hA hc, sub_sub_cancel, ← extend_weight a V hv hc]
    exact (maxLoss_spec a).2 ⟨_, extend_upper A, rfl⟩

theorem test_iff_minCut (hv : ∀ i ∉ V, a i = 0) :
    Test a ↔ minCut V (network a V) = positive a V := by
  rw [test_iff_maxLoss_zero, maxLoss_eq a V hv, sub_eq_zero, eq_comm]

theorem bits_of_le_pow {x k : ℕ} (h : x ≤ 2 ^ k) : x.size ≤ k + 1 := by
  rw [Nat.size_le, pow_succ]
  have : 0 < 2 ^ k := by positivity
  omega

/-- Clearing denominators uses only the listed coefficients. -/
def denom := ∏ i ∈ V, (a i).den

def units (D : ℕ) (i : Term d) : ℤ := -(a i).num * ↑(D / (a i).den)

theorem denom_pos : 0 < denom a V := prod_pos fun i _ => (a i).den_pos

theorem denom_le {B : ℕ} (hb : ∀ i ∈ V, (a i).den ≤ 2 ^ B) :
    denom a V ≤ 2 ^ (B * V.card) := by
  rw [pow_mul, ← prod_const]
  exact prod_le_prod hb

theorem units_le {B : ℕ} (hb : ∀ i ∈ V, (a i).num.natAbs ≤ 2 ^ B ∧ (a i).den ≤ 2 ^ B)
    (i : Term d) (hi : i ∈ V) : (units a (denom a V) i).natAbs ≤ 2 ^ (B * (V.card + 1)) := by
  rw [units, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast, mul_add, mul_one, pow_add,
    mul_comm (2 ^ (B * V.card))]
  exact Nat.mul_le_mul (hb i hi).1
    ((Nat.div_le_self _ _).trans (denom_le a V fun i hi => (hb i hi).2))

theorem units_div (i : Term d) (hi : i ∈ V) :
    (units a (denom a V) i : ℚ) / denom a V = -a i := by
  have hdiv : (a i).den ∣ denom a V := dvd_prod_of_mem (fun i => (a i).den) hi
  have hp : (0 : ℚ) < (a i).den := by exact_mod_cast (a i).den_pos
  have hd : (0 : ℚ) < denom a V := by exact_mod_cast denom_pos a V
  rw [units, Int.cast_mul, Int.cast_neg, Int.cast_natCast, neg_mul, neg_div, neg_inj]
  refine Eq.trans ?_ (Rat.num_div_den (a i))
  rw [div_eq_div_iff hd.ne' hp.ne', mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel hdiv]

theorem weight_units {A : Finset (Term d)} (ha : A ⊆ V) :
    ((∑ i ∈ A, units a (denom a V) i : ℤ) : ℚ) / denom a V = weight a A := by
  rw [Int.cast_sum, sum_div, weight, ← sum_neg_distrib]
  exact sum_congr rfl fun i hi => units_div a V i (ha hi)

/-- All arc capacities, including the barrier, can be written over a
single positive denominator with polynomially many bits. -/
theorem capacity_bits (B : ℕ)
    (hb : ∀ i ∈ V, (a i).num.natAbs ≤ 2 ^ B ∧ (a i).den ≤ 2 ^ B) :
    ∃ D : ℕ, 0 < D ∧ D.size ≤ B * V.card + 1 ∧ ∀ e ∈ network a V,
      ∃ N : ℕ, N.size ≤ V.card + B * (V.card + 1) + 1 ∧ e.capacity = (N : ℚ) / D := by
  let D := denom a V
  let r (i) := (units a D i).natAbs
  let M := 2 ^ (B * (V.card + 1))
  have hd : 0 < D := denom_pos a V
  have hd' : D ≤ 2 ^ (B * V.card) := denom_le a V fun i hi => (hb i hi).2
  have hdM : D ≤ M :=
    hd'.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left B (Nat.le_succ _)))
  have hr (i) (hi : i ∈ V) : r i ≤ M := units_le a V hb i hi
  have heq (i) (hi : i ∈ V) : |a i| = (r i : ℚ) / D := by
    have hh := congrArg abs (units_div a V i hi)
    rw [abs_div, abs_neg, abs_of_pos (show (0 : ℚ) < denom a V by exact_mod_cast hd),
      ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at hh
    exact hh.symm
  have enc {x : ℕ} (h : x ≤ (V.card + 1) * M) :
      x.size ≤ V.card + B * (V.card + 1) + 1 := by
    apply bits_of_le_pow
    rw [pow_add]
    exact h.trans (Nat.mul_le_mul_right M Nat.lt_two_pow_self)
  refine ⟨D, hd, bits_of_le_pow hd', fun e he => ?_⟩
  rcases Multiset.mem_add.mp he with h | h
  · obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp h
    refine ⟨r i, enc ((hr i hi).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))), ?_⟩
    unfold terminal
    split <;> exact heq i hi
  · obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp h
    refine ⟨D + ∑ i ∈ V, r i, enc ?_, ?_⟩
    · rw [add_mul, one_mul, add_comm D]
      exact Nat.add_le_add (by simpa using sum_le_card_nsmul V r M hr) hdM
    · change barrier a V = _
      rw [barrier, Nat.cast_add, Nat.cast_sum, add_div, div_self (by positivity), Finset.sum_div]
      exact congrArg (1 + ·) (sum_congr rfl heq)

abbrev Input (d : ℕ) := List (Term d × ℚ)

def vertices (xs : Input d) := (xs.map Prod.fst).toFinset

def coeff (xs : Input d) (i : Term d) : ℚ := (xs.lookup i).getD 0

theorem support (xs : Input d) : ∀ i ∉ vertices xs, coeff xs i = 0 := by
  intro i hi
  have h : xs.lookup i = none := List.lookup_eq_none_iff.mpr fun p hp =>
    bne_iff_ne.mpr fun he => hi (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, he.symm⟩))
  simp [coeff, h]

theorem sparse_size (xs : Input d) :
    (vertices xs).card + 2 ≤ xs.length + 2 ∧
    (network (coeff xs) (vertices xs)).card ≤ xs.length + xs.length ^ 2 := by
  have h : (vertices xs).card ≤ xs.length := by
    simpa [vertices] using List.toFinset_card_le (xs.map Prod.fst)
  exact ⟨Nat.add_le_add_right h _, (size _ _).trans (Nat.add_le_add h (Nat.pow_le_pow_left h _))⟩

/-- The executable one-query reduction. The oracle input, unlike the
specification of `maxLoss`, is built only from the explicit list. -/
def evaluate (solve : Finset (Term d) → Multiset (Arc d) → ℚ) (xs : Input d) :=
  let V := vertices xs
  let a := coeff xs
  positive a V - solve V (network a V)

theorem evaluate_eq (solve : Finset (Term d) → Multiset (Arc d) → ℚ)
    (correct : ∀ V E, (∀ e ∈ E, 0 ≤ Arc.capacity e) → solve V E = minCut V E)
    (xs : Input d) : evaluate solve xs = maxLoss (coeff xs) := by
  dsimp only [evaluate]
  rw [correct _ _ (capacity_nonneg _ _), maxLoss_eq _ _ (support xs)]

end Picard

#print axioms upper_empty
#print axioms upper_univ
#print axioms maxLoss_spec
#print axioms maxLoss_nonneg
#print axioms test_iff_maxLoss_zero
#print axioms layer_bound
#print axioms Picard.minCut_spec
#print axioms Picard.size
#print axioms Picard.capacity_nonneg
#print axioms Picard.violations_eq_empty
#print axioms Picard.cut_formula
#print axioms Picard.closed_cost
#print axioms Picard.expensive
#print axioms Picard.minimum_closed
#print axioms Picard.extend_upper
#print axioms Picard.extend_weight
#print axioms Picard.maxLoss_eq
#print axioms Picard.test_iff_minCut
#print axioms Picard.bits_of_le_pow
#print axioms Picard.denom_pos
#print axioms Picard.denom_le
#print axioms Picard.units_le
#print axioms Picard.units_div
#print axioms Picard.weight_units
#print axioms Picard.capacity_bits
#print axioms Picard.support
#print axioms Picard.sparse_size
#print axioms Picard.evaluate_eq

end PositiveMultiUser.UpSetCutTest
