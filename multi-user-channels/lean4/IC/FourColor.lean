module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Four-color stability on a product of complete graphs

The input is uniform on `Word N`. A row of `K` is the conditional law of one
output given that input; the two output draws are conditionally independent.
The decomposition works even for `N = 0`; selecting a coordinate requires `N > 0`.
`conditional_mean` and `conditional_loss` identify the retained components and
the exact squared prediction loss when any subset of letters is observed.
`coincidence_by_degree` groups the subset expansion by degree, and
`projection_error_bound` measures loss against the actual output indicator.
`degree_two_level` identifies the mixed terms; `slice_error_bound` controls
the indicator loss at any coordinate maximizing the first-level energy.
`four_color_rounding_at_max` recovers all four rounded classes on a coordinate
chosen by maximizing the first-level energy of any one color.
`four_color_observable` reads a color from a larger output; `four_color_ports`
applies the bound simultaneously to the letters of an output word.
-/

noncomputable section

set_option autoImplicit false

namespace IC.FourColor

open Finset
open scoped BigOperators

abbrev Word (N : ℕ) := Fin N → Fin 4

variable {N : ℕ}

def step (a b : Fin 4) : ℝ := if a = b then 0 else 1 / 3

def transition (x y : Word N) : ℝ := ∏ i, step (x i) (y i)

/-- Coincidence probability when every input letter changes independently. -/
def coincidence (K : Word N → Fin 4 → ℝ) : ℝ :=
  𝔼 x, ∑ y, transition x y * ∑ a, K x a * K y a

/-- One-copy probability of an incorrect prediction. -/
def error (K : Word N → Fin 4 → ℝ) (i : Fin N) (σ : Equiv.Perm (Fin 4)) : ℝ :=
  𝔼 x, (1 - K x (σ (x i)))

theorem step_apply (g : Fin 4 → ℝ) (a : Fin 4) :
    ∑ b, step a b * g b = (4 * (𝔼 b, g b) - g a) / 3 := by
  have h (b : Fin 4) : step a b * g b = (g b - if a = b then g b else 0) / 3 := by
    unfold step
    split <;> ring
  simp only [h, div_eq_mul_inv, ← sum_mul, sum_sub_distrib, Fintype.sum_ite_eq,
    Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  push_cast
  ring

theorem step_eigenvalue (g : Fin 4 → ℝ) (hg : 𝔼 b, g b = 0) (a : Fin 4) :
    ∑ b, step a b * g b = (-1 / 3) * g a := by
  rw [step_apply, hg]
  ring

theorem transition_nonneg (x y : Word N) : 0 ≤ transition x y :=
  prod_nonneg fun _ _ => by unfold step; split <;> norm_num

theorem transition_pos_iff (x y : Word N) :
    0 < transition x y ↔ ∀ i, x i ≠ y i := by
  constructor
  · intro h i hi
    exact h.ne' (prod_eq_zero (mem_univ i) (by simp [step, hi]))
  · intro h
    exact prod_pos fun i _ => by norm_num [step, h i]

theorem transition_symm (x y : Word N) : transition x y = transition y x :=
  prod_congr rfl fun i _ => by simp only [step, @eq_comm _ (x i)]

theorem transition_sum (x : Word N) : ∑ y, transition x y = 1 := by
  have hs (a : Fin 4) : ∑ b, step a b = 1 := by
    have h := step_apply (fun _ => 1) a
    simpa only [mul_one, Fintype.expect_const, show ((4 : ℝ) - 1) / 3 = 1 by norm_num] using h
  unfold transition
  rw [← Fintype.prod_sum (fun i b => step (x i) b)]
  simp [hs]

theorem transition_col_sum (y : Word N) : ∑ x, transition x y = 1 := by
  simp_rw [transition_symm _ y]
  exact transition_sum y

/-! ## Resampling and the orthogonal Efron-Stein decomposition -/

theorem resample (i : Fin N) (f : Word N → ℝ) :
    𝔼 x, f x = 𝔼 x, 𝔼 b, f (Function.update x i b) := by
  let swap : Word N × Fin 4 → Word N × Fin 4 :=
    fun p => (Function.update p.1 i p.2, p.1 i)
  have inv : Function.Involutive swap := by
    rintro ⟨x, b⟩
    simp [swap, Function.update_idem]
  calc
    _ = 𝔼 x, 𝔼 _ : Fin 4, f x := by simp only [Fintype.expect_const]
    _ = _ := by
      rw [← expect_product', ← expect_product', univ_product_univ]
      apply Fintype.expect_equiv (show _ ≃ _ from ⟨swap, swap, inv, inv⟩)
      rintro ⟨x, b⟩
      change f x = f (Function.update (Function.update x i b) i (x i))
      rw [Function.update_idem, Function.update_eq_self]

theorem marginal (i : Fin N) (h : Fin 4 → ℝ) :
    𝔼 x : Word N, h (x i) = 𝔼 b, h b := by
  rw [resample i]
  simp only [Function.update_self, Fintype.expect_const]

def mean (f : Word N → ℝ) : ℝ := 𝔼 x, f x

/-- Conditional mean at a fixed input letter. -/
def slice (f : Word N → ℝ) (i : Fin N) (b : Fin 4) : ℝ :=
  𝔼 x, f (Function.update x i b)

theorem slice_mean (f : Word N → ℝ) (i : Fin N) : 𝔼 b, slice f i b = mean f := by
  unfold slice mean
  rw [expect_comm, ← resample i]

theorem slice_mul (f : Word N → ℝ) (i : Fin N) (h : Fin 4 → ℝ) :
    𝔼 x, h (x i) * f x = 𝔼 b, h b * slice f i b := by
  rw [resample i, expect_comm]
  simp only [Function.update_self, slice, mul_expect]

def first (f : Word N → ℝ) (i : Fin N) (b : Fin 4) : ℝ := slice f i b - mean f

theorem first_centered (f : Word N → ℝ) (i : Fin N) : 𝔼 b, first f i b = 0 := by
  simp only [first, expect_sub_distrib, slice_mean, Fintype.expect_const, sub_self]

/-- Reproducing kernel of the mean-zero subspace, with respect to uniform measure. -/
def contrast (a b : Fin 4) : ℝ := (if a = b then 4 else 0) - 1

theorem contrast_apply (a : Fin 4) (h : Fin 4 → ℝ) :
    𝔼 b, contrast a b * h b = h a - 𝔼 b, h b := by
  simp only [contrast, sub_mul, one_mul, expect_sub_distrib]
  congr 1
  rw [Fintype.expect_eq_sum_div_card]
  simp only [ite_mul, zero_mul, Fintype.sum_ite_eq, Fintype.card_fin]
  push_cast
  ring

theorem contrast_centered (a : Fin 4) : 𝔼 b, contrast b a = 0 := by
  simpa only [contrast, @eq_comm _ a, mul_one, Fintype.expect_const, sub_self] using
    contrast_apply a (fun _ => 1)

def tensor (s : Finset (Fin N)) (x y : Word N) : ℝ :=
  ∏ i ∈ s, contrast (x i) (y i)

def component (f : Word N → ℝ) (s : Finset (Fin N)) (x : Word N) : ℝ :=
  𝔼 y, tensor s x y * f y

def energy (f : Word N → ℝ) (s : Finset (Fin N)) : ℝ := 𝔼 x, component f s x ^ 2

theorem energy_nonneg (f : Word N → ℝ) (s : Finset (Fin N)) : 0 ≤ energy f s :=
  expect_nonneg fun _ _ => sq_nonneg _

theorem component_empty (f : Word N → ℝ) (x : Word N) : component f ∅ x = mean f := by
  simp only [component, tensor, prod_empty, one_mul, mean]

theorem tensor_update {s : Finset (Fin N)} {i : Fin N} (hi : i ∉ s)
    (x y : Word N) (b : Fin 4) : tensor s (Function.update x i b) y = tensor s x y := by
  apply prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]

theorem component_update (f : Word N → ℝ) {s : Finset (Fin N)} {i : Fin N} (hi : i ∉ s)
    (x : Word N) (b : Fin 4) : component f s (Function.update x i b) = component f s x := by
  simp only [component, tensor_update hi]

theorem component_centered (f : Word N → ℝ) {s : Finset (Fin N)} {i : Fin N} (hi : i ∈ s)
    (x : Word N) : 𝔼 b, component f s (Function.update x i b) = 0 := by
  have h (b : Fin 4) (y : Word N) :
      tensor s (Function.update x i b) y = contrast b (y i) * tensor (s.erase i) x y := by
    unfold tensor
    rw [← mul_prod_erase s _ hi, Function.update_self]
    exact congrArg (contrast b (y i) * ·) (tensor_update (notMem_erase i s) x y b)
  unfold component
  rw [expect_comm]
  simp only [h, ← expect_mul, contrast_centered, zero_mul, expect_const_zero]

theorem component_orthogonal (f g : Word N → ℝ) {s t : Finset (Fin N)} (hst : s ≠ t) :
    𝔼 x, component f s x * component g t x = 0 := by
  by_cases h : s ⊆ t
  · obtain ⟨i, hi, hj⟩ := not_subset.mp (show ¬ t ⊆ s from fun ht => hst (Subset.antisymm h ht))
    rw [resample i]
    simp only [component_update f hj, ← mul_expect, component_centered g hi, mul_zero,
      expect_const_zero]
  · obtain ⟨i, hi, hj⟩ := not_subset.mp h
    rw [resample i]
    simp only [component_update g hj, ← expect_mul, component_centered f hi, zero_mul,
      expect_const_zero]

theorem tensor_expansion (r : ℝ) (x y : Word N) :
    ∑ s : Finset (Fin N), r ^ s.card * tensor s x y =
      ∏ i, (r * contrast (x i) (y i) + 1) := by
  rw [Fintype.prod_add]
  simp only [tensor, prod_mul_distrib, prod_const, one_pow, mul_one]

theorem decomposition (f : Word N → ℝ) (x : Word N) : ∑ s, component f s x = f x := by
  have hd (y : Word N) : ∑ s, tensor s x y = if x = y then (Fintype.card (Word N) : ℝ) else 0 := by
    have h := tensor_expansion 1 x y
    simp only [one_pow, one_mul, contrast, sub_add_cancel] at h
    rw [h]
    by_cases he : x = y
    · subst y
      simp [Word]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp he
      rw [ite_eq_right he]
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  simp only [component, ← expect_sum_comm, ← sum_mul, hd, expect_boole_mul]

theorem conditional_component (f : Word N → ℝ) (s t : Finset (Fin N)) (x : Word N) :
    𝔼 y, component f t (s.piecewise x y) = if t ⊆ s then component f t x else 0 := by
  by_cases h : t ⊆ s
  · have ht (y z : Word N) : tensor t (s.piecewise x y) z = tensor t x z := by
      unfold tensor
      exact prod_congr rfl fun j hj => by rw [s.piecewise_eq_of_mem x y (h hj)]
    simp only [ite_eq_left h, component, ht, Fintype.expect_const]
  · rw [ite_eq_right h]
    obtain ⟨i, hi, hs⟩ := not_subset.mp h
    rw [resample i]
    simp only [← update_piecewise_of_notMem _ _ _ hs, component_centered f hi, expect_const_zero]

/-- Fix the letters of `x` in `s` and resample the rest. Exactly the components
supported on subsets of the observed coordinates survive. -/
theorem conditional_mean (f : Word N → ℝ) (s : Finset (Fin N)) (x : Word N) :
    𝔼 y, f (s.piecewise x y) = ∑ t ∈ s.powerset, component f t x := by
  calc
    _ = 𝔼 y, ∑ t, component f t (s.piecewise x y) := by simp only [decomposition]
    _ = _ := by
      simp only [expect_sum_comm, conditional_component, ← sum_filter,
        show (univ.filter fun t => t ⊆ s) = s.powerset by ext t; simp]

theorem component_singleton (f : Word N → ℝ) (i : Fin N) (x : Word N) :
    component f {i} x = first f i (x i) := by
  have hs : ({i} : Finset (Fin N)).powerset = {∅, {i}} := by
    rw [← insert_empty_eq i, powerset_insert]
    simp
  have h := conditional_mean f {i} x
  simp only [piecewise_singleton, hs, sum_pair (empty_ne_singleton i), component_empty] at h
  exact eq_sub_of_add_eq' h.symm

theorem project (f : Word N → ℝ) (s : Finset (Fin N)) :
    𝔼 x, f x * component f s x = energy f s := by
  calc
    _ = 𝔼 x, (∑ t, component f t x) * component f s x := by simp only [decomposition]
    _ = _ := by
      simp only [sum_mul, expect_sum_comm]
      rw [Fintype.sum_eq_single s (fun t ht => component_orthogonal f f ht)]
      simp only [energy, sq]

theorem parseval (f : Word N → ℝ) : 𝔼 x, f x ^ 2 = ∑ s, energy f s := by
  simp only [← project, ← expect_sum_comm, ← mul_sum, decomposition, sq]

theorem noise_expansion (f : Word N → ℝ) (x : Word N) :
    ∑ y, transition x y * f y =
      ∑ s : Finset (Fin N), (-1 / 3 : ℝ) ^ s.card * component f s x := by
  have hd (y : Word N) : ∑ s : Finset (Fin N), (-1 / 3 : ℝ) ^ s.card * tensor s x y =
      Fintype.card (Word N) * transition x y := by
    rw [tensor_expansion]
    calc
      _ = ∏ i, 4 * step (x i) (y i) := by
        apply prod_congr rfl
        intro i _
        unfold contrast step
        split <;> norm_num
      _ = _ := by simp [prod_mul_distrib, Word, transition]
  simp only [component, mul_expect, ← expect_sum_comm, ← mul_assoc, ← sum_mul, hd]
  simp only [mul_assoc, ← mul_expect, Fintype.card_mul_expect]

theorem component_component (f : Word N → ℝ) (s t : Finset (Fin N)) (x : Word N) :
    component (component f s) t x = if t = s then component f s x else 0 := by
  have h (t : Finset (Fin N)) (ht : t ≠ s) : component (component f s) t x = 0 := by
    have he : energy (component f s) t = 0 := by
      rw [← project]
      exact component_orthogonal f (component f s) ht.symm
    exact sq_eq_zero_iff.mp ((expect_eq_zero_iff_of_nonneg
      (fun y _ => sq_nonneg (component (component f s) t y))).mp he x (mem_univ x))
  split
  · subst t
    exact (Fintype.sum_eq_single s h).symm.trans (decomposition (component f s) x)
  · exact h t ‹t ≠ s›

theorem component_eigenvalue (f : Word N → ℝ) (s : Finset (Fin N)) (x : Word N) :
    ∑ y, transition x y * component f s y = (-1 / 3 : ℝ) ^ s.card * component f s x := by
  rw [noise_expansion]
  simp only [component_component, mul_ite, mul_zero, Fintype.sum_ite_eq']

/-- The degree-`k` part, grouping all coordinate sets of size `k`. -/
def level (f : Word N → ℝ) (k : ℕ) (x : Word N) : ℝ :=
  ∑ s : Finset (Fin N) with s.card = k, component f s x

theorem level_decomposition (f : Word N → ℝ) (x : Word N) :
    ∑ k ∈ range (N + 1), level f k x = f x := by
  unfold level
  refine (sum_fiberwise_of_maps_to (g := Finset.card) ?_ (fun s => component f s x)).trans
    (decomposition f x)
  intro s _
  exact mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ s))

theorem level_orthogonal (f g : Word N → ℝ) {k l : ℕ} (hkl : k ≠ l) :
    𝔼 x, level f k x * level g l x = 0 := by
  simp only [level, sum_mul]
  simp only [mul_sum, expect_sum_comm]
  refine sum_eq_zero fun s hs => sum_eq_zero fun t ht => component_orthogonal f g ?_
  rintro rfl
  exact hkl ((mem_filter.mp hs).2.symm.trans (mem_filter.mp ht).2)

theorem components_energy (f : Word N → ℝ) (u : Finset (Finset (Fin N))) :
    𝔼 x, (∑ s ∈ u, component f s x) ^ 2 = ∑ s ∈ u, energy f s := by
  simp only [sq, sum_mul]
  simp only [mul_sum, expect_sum_comm]
  refine sum_congr rfl fun s hs => ?_
  rw [sum_eq_single_of_mem s hs (fun t _ ht => component_orthogonal f f ht.symm)]
  simp only [energy, sq]

theorem level_energy (f : Word N → ℝ) (k : ℕ) :
    𝔼 x, level f k x ^ 2 = ∑ s : Finset (Fin N) with s.card = k, energy f s :=
  components_energy f _

theorem level_eigenvalue (f : Word N → ℝ) (k : ℕ) (x : Word N) :
    ∑ y, transition x y * level f k y = (-1 / 3 : ℝ) ^ k * level f k x := by
  simp only [level, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  rw [component_eigenvalue, (mem_filter.mp hs).2]

/-! ## Coincidence and the low-degree projection -/

def second (g : Fin 4 → ℝ) : ℝ := 𝔼 b, g b ^ 2

theorem second_nonneg (g : Fin 4 → ℝ) : 0 ≤ second g :=
  expect_nonneg fun _ _ => sq_nonneg _

def mass (f : Word N → ℝ) : ℝ := ∑ i, second (first f i)

def conditionalVariance (f : Word N → ℝ) : ℝ := 𝔼 x, f x * (1 - f x)

def residual (f : Word N → ℝ) : ℝ := mean f - mean f ^ 2 - mass f

theorem energy_empty (f : Word N → ℝ) : energy f ∅ = mean f ^ 2 := by
  simp only [energy, component_empty, Fintype.expect_const]

theorem energy_singleton (f : Word N → ℝ) (i : Fin N) :
    energy f {i} = second (first f i) := by
  simp only [energy, component_singleton]
  exact marginal i (fun b => first f i b ^ 2)

theorem split_levels (w : Finset (Fin N) → ℝ) :
    ∑ s, w s = w ∅ + (∑ i, w {i}) + ∑ s with 2 ≤ s.card, w s := by
  have h (s : Finset (Fin N)) :
      w s = (if s = ∅ then w s else 0) + (∑ i, if s = {i} then w s else 0) +
        (if 2 ≤ s.card then w s else 0) := by
    by_cases h0 : s.card = 0
    · rw [card_eq_zero.mp h0]
      simp
    by_cases h1 : s.card = 1
    · obtain ⟨i, rfl⟩ := card_eq_one.mp h1
      simp
    have h2 : 2 ≤ s.card := by omega
    have hn (i : Fin N) : s ≠ {i} := fun he => h1 (he ▸ card_singleton i)
    simp only [ite_eq_right (mt card_eq_zero.mpr h0), ite_eq_right (hn _), sum_const_zero,
      ite_eq_left h2, zero_add]
  calc
    _ = ∑ s : Finset (Fin N), ((if s = ∅ then w s else 0) +
        (∑ i, if s = {i} then w s else 0) + (if 2 ≤ s.card then w s else 0)) :=
      sum_congr rfl fun s _ => h s
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, Fintype.sum_ite_eq', sum_comm]
      simp only [Fintype.sum_ite_eq', sum_filter]

theorem parseval_levels (f : Word N → ℝ) :
    𝔼 x, f x ^ 2 = mean f ^ 2 + mass f + ∑ s with 2 ≤ s.card, energy f s := by
  rw [parseval, split_levels]
  simp only [energy_empty, energy_singleton, mass]

theorem conditionalVariance_eq (f : Word N → ℝ) :
    conditionalVariance f = mean f - 𝔼 x, f x ^ 2 := by
  simp only [conditionalVariance, mul_sub, mul_one, expect_sub_distrib, mean, sq]

theorem residual_eq (f : Word N → ℝ) :
    residual f = conditionalVariance f + ∑ s with 2 ≤ s.card, energy f s := by
  rw [conditionalVariance_eq, parseval_levels, residual]
  ring

def colorCost (f : Word N → ℝ) : ℝ :=
  4 / 3 * (mean f - 1 / 4) ^ 2 + 1 / 3 * conditionalVariance f +
    ∑ s : Finset (Fin N) with 2 ≤ s.card, (1 / 3 + (-1 / 3 : ℝ) ^ s.card) * energy f s

theorem spectral_identity (f : Word N → ℝ) :
    𝔼 x, f x * (∑ y, transition x y * f y) =
      ∑ s : Finset (Fin N), (-1 / 3 : ℝ) ^ s.card * energy f s := by
  simp only [noise_expansion, mul_sum, expect_sum_comm]
  refine sum_congr rfl fun s _ => ?_
  simp only [mul_left_comm (f _) ((-1 / 3 : ℝ) ^ s.card), ← mul_expect, project]

theorem color_identity (f : Word N → ℝ) :
    𝔼 x, f x * (∑ y, transition x y * f y) =
      colorCost f + (1 / 3 * mean f - 1 / 12) := by
  rw [spectral_identity, split_levels]
  unfold colorCost
  rw [conditionalVariance_eq, parseval_levels]
  simp only [card_empty, pow_zero, one_mul, energy_empty, card_singleton, pow_one,
    energy_singleton, mass, add_mul, sum_add_distrib, ← mul_sum]
  ring

/-- The conditional variance term accounts for randomness in the output kernel. -/
theorem coincidence_expansion (K : Word N → Fin 4 → ℝ) (h1 : ∀ x, ∑ a, K x a = 1) :
    coincidence K = ∑ a, colorCost (fun x => K x a) := by
  have hm : ∑ a, mean (fun x => K x a) = 1 := by
    simp only [mean, ← expect_sum_comm, h1, Fintype.expect_const]
  calc
    _ = ∑ a, 𝔼 x, K x a * (∑ y, transition x y * K y a) := by
      unfold coincidence
      rw [← expect_sum_comm]
      refine expect_congr rfl fun x _ => ?_
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_congr rfl fun y _ => by ring
    _ = ∑ a, (colorCost (fun x => K x a) + (1 / 3 * mean (fun x => K x a) - 1 / 12)) :=
      sum_congr rfl fun a _ => color_identity (fun x => K x a)
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hm]
      norm_num

theorem coincidence_by_degree (K : Word N → Fin 4 → ℝ) (h1 : ∀ x, ∑ a, K x a = 1) :
    coincidence K = ∑ a, (4 / 3 * (mean (fun x => K x a) - 1 / 4) ^ 2 +
      1 / 3 * conditionalVariance (fun x => K x a) +
      ∑ k ∈ Icc 2 N, (1 / 3 + (-1 / 3 : ℝ) ^ k) * 𝔼 x, level (fun y => K y a) k x ^ 2) := by
  have hcard (s : Finset (Fin N)) : s.card ≤ N := by simpa using card_le_univ s
  rw [coincidence_expansion K h1]
  refine sum_congr rfl fun a _ => ?_
  rw [colorCost]
  congr 1
  simp only [level_energy, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm (s := Icc 2 N)]
  simp only [sum_ite_eq, mem_Icc, hcard, and_true]

theorem high_weight {n : ℕ} (hn : 2 ≤ n) :
    (1 / 4 : ℝ) ≤ 1 / 3 + (-1 / 3 : ℝ) ^ n := by
  rcases eq_or_lt_of_le hn with h | h
  · subst n
    norm_num
  have ht : |(-1 / 3 : ℝ) ^ n| ≤ (1 / 3 : ℝ) ^ 3 := by
    rw [abs_pow, show |(-1 / 3 : ℝ)| = 1 / 3 by norm_num]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  linarith [(abs_le.mp ht).1]

theorem cost_bounds (f : Word N → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ residual f ∧ (mean f - 1 / 4) ^ 2 + 1 / 4 * residual f ≤ colorCost f := by
  have hc : 0 ≤ conditionalVariance f :=
    expect_nonneg fun x _ => mul_nonneg (hf x).1 (sub_nonneg.mpr (hf x).2)
  have he : 0 ≤ ∑ s with 2 ≤ s.card, energy f s := sum_nonneg fun s _ => energy_nonneg f s
  have hw : 1 / 4 * (∑ s with 2 ≤ s.card, energy f s) ≤
      ∑ s : Finset (Fin N) with 2 ≤ s.card, (1 / 3 + (-1 / 3 : ℝ) ^ s.card) * energy f s := by
    rw [mul_sum]
    exact sum_le_sum fun s hs =>
      mul_le_mul_of_nonneg_right (high_weight (mem_filter.mp hs).2) (energy_nonneg f s)
  rw [residual_eq]
  unfold colorCost
  exact ⟨add_nonneg hc he, by linarith [sq_nonneg (mean f - 1 / 4)]⟩

theorem row_bounds (K : Word N → Fin 4 → ℝ) (h0 : ∀ x a, 0 ≤ K x a)
    (h1 : ∀ x, ∑ a, K x a = 1) (a : Fin 4) (x : Word N) : 0 ≤ K x a ∧ K x a ≤ 1 :=
  ⟨h0 x a, (single_le_sum (fun b _ => h0 x b) (mem_univ a)).trans_eq (h1 x)⟩

theorem color_bounds (K : Word N → Fin 4 → ℝ) (h0 : ∀ x a, 0 ≤ K x a)
    (h1 : ∀ x, ∑ a, K x a = 1) (a : Fin 4) :
    (mean (fun x => K x a) - 1 / 4) ^ 2 ≤ coincidence K ∧
    residual (fun x => K x a) ≤ 4 * coincidence K := by
  have hb (b : Fin 4) := cost_bounds (fun x => K x b) (row_bounds K h0 h1 b)
  have hc (b : Fin 4) : 0 ≤ colorCost (fun x => K x b) :=
    le_trans (add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (hb b).1)) (hb b).2
  have hp : colorCost (fun x => K x a) ≤ coincidence K := by
    rw [coincidence_expansion K h1]
    exact single_le_sum (fun b _ => hc b) (mem_univ a)
  constructor <;> linarith [(hb a).1, (hb a).2, sq_nonneg (mean (fun x => K x a) - 1 / 4)]

theorem coincidence_nonneg (K : Word N → Fin 4 → ℝ) (h0 : ∀ x a, 0 ≤ K x a)
    (h1 : ∀ x, ∑ a, K x a = 1) : 0 ≤ coincidence K :=
  le_trans (sq_nonneg _) (color_bounds K h0 h1 0).1

/-! ## Dimension-free moments of independent centered increments

Insert one coordinate at a time. Centering kills singleton blocks, and each
block of size at least two costs at most its coordinate's second moment.
At order six the surviving block sizes are `6`, `4+2`, `3+3`, `2+2+2`,
with respective multiplicities `1`, `15`, `10`, `15`.
-/

def partialSum (g : Fin N → Fin 4 → ℝ) (s : Finset (Fin N)) (x : Word N) : ℝ :=
  ∑ i ∈ s, g i (x i)

theorem partialSum_update (g : Fin N → Fin 4 → ℝ) {i : Fin N} {s : Finset (Fin N)}
    (hi : i ∈ s) (x : Word N) (b : Fin 4) :
    partialSum g s (Function.update x i b) = partialSum g (s.erase i) x + g i b := by
  unfold partialSum
  rw [← sum_erase_add _ _ hi, Function.update_self]
  congr 1
  exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

theorem insert_expect (g : Fin N → Fin 4 → ℝ) {i : Fin N} {s : Finset (Fin N)}
    (hi : i ∉ s) (H : ℝ → ℝ) :
    𝔼 x, H (partialSum g (insert i s) x) = 𝔼 x, 𝔼 b, H (partialSum g s x + g i b) := by
  rw [resample i]
  simp only [partialSum_update g (mem_insert_self i s), erase_insert hi]

theorem partial_centered (g : Fin N → Fin 4 → ℝ) (h0 : ∀ i, 𝔼 b, g i b = 0)
    (s : Finset (Fin N)) : 𝔼 x, partialSum g s x = 0 := by
  simp only [partialSum, expect_sum_comm, marginal, h0, sum_const_zero]

theorem partial_second (g : Fin N → Fin 4 → ℝ) (h0 : ∀ i, 𝔼 b, g i b = 0)
    (s : Finset (Fin N)) : 𝔼 x, partialSum g s x ^ 2 = ∑ i ∈ s, second (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [partialSum]
  | @insert i s hi ih =>
    have h (a : ℝ) : 𝔼 b, (a + g i b) ^ 2 = a ^ 2 + second (g i) := by
      simp only [add_sq, expect_add_distrib, Fintype.expect_const, ← mul_expect, h0,
        mul_zero, add_zero, second]
    rw [insert_expect g hi (fun a => a ^ 2), sum_insert hi]
    simp only [h, expect_add_distrib, Fintype.expect_const, ih]
    rw [add_comm]

private theorem moment_insert (g : Fin N → Fin 4 → ℝ) {i : Fin N} {s : Finset (Fin N)}
    (hi : i ∉ s) (k : ℕ) :
    𝔼 x, partialSum g (insert i s) x ^ k =
      ∑ j ∈ range (k + 1), (𝔼 x, partialSum g s x ^ j) * (𝔼 b, g i b ^ (k - j)) * k.choose j := by
  rw [insert_expect g hi (fun a => a ^ k)]
  simp only [add_pow, expect_sum_comm, ← expect_mul, ← mul_expect]

theorem partial_moments (g : Fin N → Fin 4 → ℝ) (h0 : ∀ i, 𝔼 b, g i b = 0)
    (hb : ∀ i b, |g i b| ≤ 1) (s : Finset (Fin N)) :
    let v := ∑ i ∈ s, second (g i)
    |𝔼 x, partialSum g s x ^ 3| ≤ v ∧
      (𝔼 x, partialSum g s x ^ 4) ≤ v + 3 * v ^ 2 ∧
      (𝔼 x, partialSum g s x ^ 6) ≤ v + 25 * v ^ 2 + 15 * v ^ 3 := by
  induction s using Finset.induction_on with
  | empty => simp [partialSum]
  | @insert i s hi ih =>
    have h (k : ℕ) (hk : 2 ≤ k) : |𝔼 b, g i b ^ k| ≤ second (g i) := by
      refine (abs_expect_le _ _).trans (expect_le_expect fun b _ => ?_)
      rw [abs_pow, ← sq_abs (g i b)]
      exact pow_le_pow_of_le_one (abs_nonneg _) (hb i b) hk
    have h3 := moment_insert g hi 3
    have h4 := moment_insert g hi 4
    have h6 := moment_insert g hi 6
    norm_num [sum_range_succ, Nat.choose, Fintype.expect_const, h0, partial_centered g h0,
      partial_second g h0, show (𝔼 b, g i b ^ 2) = second (g i) from rfl] at h3 h4 h6
    dsimp only at ih ⊢
    obtain ⟨ih3, ih4, ih6⟩ := ih
    rw [sum_insert hi, h3, h4, h6]
    have hv : 0 ≤ ∑ j ∈ s, second (g j) := sum_nonneg fun _ _ => second_nonneg _
    have hw := second_nonneg (g i)
    have hb4 := le_of_abs_le (h 4 (by decide))
    refine ⟨(abs_add_le _ _).trans (add_le_add (h 3 (by decide)) ih3), ?_, ?_⟩
    · linear_combination hb4 + ih4 + 3 * sq_nonneg (second (g i))
    · have h33 := le_of_abs_le ((abs_mul _ _).trans_le
        (mul_le_mul ih3 (h 3 (by decide)) (abs_nonneg _) hv))
      have hrem : 0 ≤ (25 + 45 * (∑ j ∈ s, second (g j)) + 15 * second (g i)) *
          second (g i) ^ 2 := by positivity
      linear_combination le_of_abs_le (h 6 (by decide)) + 15 * mul_le_mul_of_nonneg_left hb4 hv +
        20 * h33 + 15 * mul_le_mul_of_nonneg_right ih4 hw + ih6 + hrem

theorem fourth_moment (g : Fin N → Fin 4 → ℝ) (h0 : ∀ i, 𝔼 b, g i b = 0)
    (hb : ∀ i b, |g i b| ≤ 1) (hv : ∑ i, second (g i) ≤ 1)
    (s : Finset (Fin N)) : 𝔼 x, partialSum g s x ^ 4 ≤ 22 * ∑ i ∈ s, second (g i) := by
  have hs : ∑ j ∈ s, second (g j) ≤ 1 :=
    (sum_le_univ_sum_of_nonneg (fun j => second_nonneg (g j))).trans hv
  have hn : 0 ≤ ∑ j ∈ s, second (g j) := sum_nonneg fun _ _ => second_nonneg _
  exact (partial_moments g h0 hb s).2.1.trans (by nlinarith)

theorem sixth_moment_le_41 (g : Fin N → Fin 4 → ℝ) (h0 : ∀ i, 𝔼 b, g i b = 0)
    (hb : ∀ i b, |g i b| ≤ 1) (hv : ∑ i, second (g i) ≤ 1) :
    𝔼 x : Word N, (∑ i, g i (x i)) ^ 6 ≤ 41 := by
  have hn : 0 ≤ ∑ i, second (g i) := sum_nonneg fun _ _ => second_nonneg _
  refine (partial_moments g h0 hb univ).2.2.trans ?_
  calc
    _ ≤ (1 : ℝ) + 25 * 1 ^ 2 + 15 * 1 ^ 3 := by gcongr
    _ = 41 := by norm_num

theorem sixth_moment (g : Fin N → Fin 4 → ℝ) (h0 : ∀ i, 𝔼 b, g i b = 0)
    (hb : ∀ i b, |g i b| ≤ 1) (hv : ∑ i, second (g i) ≤ 1) :
    𝔼 x : Word N, (∑ i, g i (x i)) ^ 6 ≤ (6 : ℝ) ^ 6 :=
  (sixth_moment_le_41 g h0 hb hv).trans (by norm_num)

/-! ## The degree-two obstruction

For a quadratic in a partial sum, inserting a fresh increment `t` gives three
orthogonal pieces: the old quadratic with adjusted constant, a centered
quadratic in `t`, and the interaction `2 * oldSum * t`.
For the Boolean defect we identify each interaction by its two-coordinate
projection and use Parseval to retain exactly those terms in the lower bound.
-/

theorem quadratic_step (g : Fin N → Fin 4 → ℝ) (h0 : ∀ i, 𝔼 b, g i b = 0)
    {s : Finset (Fin N)} {i : Fin N} (hi : i ∉ s) (b d : ℝ) :
    𝔼 x, (partialSum g (insert i s) x ^ 2 + b * partialSum g (insert i s) x + d) ^ 2 =
      (𝔼 x, (partialSum g s x ^ 2 + b * partialSum g s x + (d + second (g i))) ^ 2) +
      (𝔼 y, (g i y ^ 2 + b * g i y - second (g i)) ^ 2) +
      4 * (∑ j ∈ s, second (g j)) * second (g i) := by
  let A (u : ℝ) := u ^ 2 + b * u + (d + second (g i))
  let B (t : ℝ) := t ^ 2 + b * t - second (g i)
  have hB : 𝔼 y, B (g i y) = 0 := by
    simp only [B, expect_sub_distrib, expect_add_distrib, Fintype.expect_const,
      ← mul_expect, h0, mul_zero, add_zero, second, sub_self]
  have he (u t : ℝ) : ((u + t) ^ 2 + b * (u + t) + d) ^ 2 =
      A u ^ 2 + B t ^ 2 + 4 * u ^ 2 * t ^ 2 + 2 * A u * B t +
        4 * A u * u * t + 4 * u * (t * B t) := by
    unfold A B
    ring
  rw [insert_expect g hi (fun z => (z ^ 2 + b * z + d) ^ 2)]
  simp only [he, expect_add_distrib, Fintype.expect_const, ← mul_expect, ← expect_mul,
    h0, hB, mul_zero, zero_mul, add_zero, partial_centered g h0, partial_second g h0]
  rfl

theorem pair_energy_lower (g : Fin N → Fin 4 → ℝ) (h0 : ∀ i, 𝔼 b, g i b = 0)
    (s : Finset (Fin N)) (b d : ℝ) :
    2 * ((∑ i ∈ s, second (g i)) ^ 2 - ∑ i ∈ s, second (g i) ^ 2) ≤
      𝔼 x, (partialSum g s x ^ 2 + b * partialSum g s x + d) ^ 2 := by
  induction s using Finset.induction_on generalizing d with
  | empty =>
    simp only [sum_empty, partialSum, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_self, mul_zero]
    exact expect_nonneg fun _ _ => sq_nonneg _
  | @insert i s hi ih =>
    rw [quadratic_step g h0 hi, sum_insert hi, sum_insert hi]
    have hn : 0 ≤ 𝔼 y, (g i y ^ 2 + b * g i y - second (g i)) ^ 2 :=
      expect_nonneg fun _ _ => sq_nonneg _
    linear_combination ih (d + second (g i)) + hn

/-- The two contrasts kill every term except the mixed product on their own pair. -/
theorem degree_two_component (g : Fin N → Fin 4 → ℝ) (h0 : ∀ i, 𝔼 b, g i b = 0)
    (μ : ℝ) {i j : Fin N} (hij : i ≠ j) (x : Word N) :
    component (fun y => (μ + ∑ k, g k (y k)) ^ 2 - (μ + ∑ k, g k (y k))) {i, j} x =
      2 * g i (x i) * g j (x j) := by
  have hc (a : Fin 4) : 𝔼 b, contrast a b = 0 := by
    simpa only [contrast, @eq_comm _ a] using contrast_centered a
  have h (z : ℝ) (a b : Fin 4) :
      contrast (x i) a * contrast (x j) b *
          ((μ + (z + g j b + g i a)) ^ 2 - (μ + (z + g j b + g i a))) =
        (contrast (x i) a * (g i a ^ 2 + (2 * (μ + z) - 1) * g i a)) * contrast (x j) b +
        contrast (x i) a * (contrast (x j) b * ((μ + z + g j b) ^ 2 - (μ + z + g j b))) +
        2 * (contrast (x i) a * g i a) * (contrast (x j) b * g j b) := by ring
  change component (fun y => (μ + partialSum g univ y) ^ 2 - (μ + partialSum g univ y))
    {i, j} x = _
  rw [component, resample i, resample j]
  have hj : j ∈ (univ : Finset (Fin N)).erase i := mem_erase.mpr ⟨hij.symm, mem_univ _⟩
  simp only [tensor, prod_insert (notMem_singleton.mpr hij), prod_singleton,
    Function.update_self, Function.update_of_ne hij.symm, partialSum_update g (mem_univ i),
    partialSum_update g hj, h, expect_add_distrib, ← expect_mul, ← mul_expect, hc,
    contrast_apply _ (g i), contrast_apply _ (g j), h0, sub_zero, zero_mul, mul_zero,
    add_zero, zero_add, Fintype.expect_const]

private theorem sum_two_subsets (F : Finset (Fin N) → ℝ) (G : Fin N → Fin N → ℝ)
    (h : ∀ i j, i ≠ j → F {i, j} = G i j) :
    ∑ s : Finset (Fin N) with s.card = 2, F s = ∑ i, ∑ j with i < j, G i j := by
  symm
  rw [sum_sigma']
  refine sum_bij (fun ij _ => {ij.1, ij.2}) ?_ ?_ ?_ ?_
  · intro ij hij
    exact mem_filter.mpr ⟨mem_univ _, card_pair (mem_filter.mp (mem_sigma.mp hij).2).2.ne⟩
  · rintro ⟨i, j⟩ hij ⟨k, l⟩ hkl he
    simp only [mem_sigma, mem_univ, mem_filter, true_and] at hij hkl
    have hp := coe_inj.mpr he
    rw [coe_pair, coe_pair, Set.pair_eq_pair_iff] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (lt_asymm hij hkl).elim
  · intro s hs
    obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp (mem_filter.mp hs).2
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact ⟨⟨i, j⟩, by simp [hlt], rfl⟩
    · exact ⟨⟨j, i⟩, by simp [hlt], pair_comm _ _⟩
  · exact fun ij hij => (h _ _ (mem_filter.mp (mem_sigma.mp hij).2).2.ne).symm

/-- The entire degree-two part of the Boolean defect, with each pair counted once. -/
theorem degree_two_level (g : Fin N → Fin 4 → ℝ) (h0 : ∀ i, 𝔼 b, g i b = 0)
    (μ : ℝ) (x : Word N) :
    level (fun y => (μ + ∑ k, g k (y k)) ^ 2 - (μ + ∑ k, g k (y k))) 2 x =
      2 * ∑ i, ∑ j with i < j, g i (x i) * g j (x j) := by
  simp only [level, mul_sum]
  refine sum_two_subsets _ _ fun i j hij => ?_
  rw [degree_two_component g h0 μ hij, mul_assoc]

theorem degree_two_level_energy (g : Fin N → Fin 4 → ℝ) (h0 : ∀ i, 𝔼 b, g i b = 0) (μ : ℝ) :
    𝔼 x, level (fun y => (μ + ∑ k, g k (y k)) ^ 2 - (μ + ∑ k, g k (y k))) 2 x ^ 2 =
      4 * ∑ i, ∑ j with i < j, second (g i) * second (g j) := by
  rw [level_energy]
  simp only [mul_sum]
  refine sum_two_subsets _ _ fun i j hij => ?_
  simp only [energy, degree_two_component g h0 μ hij]
  rw [resample i]
  simp only [Function.update_self, Function.update_of_ne hij.symm, mul_pow,
    ← mul_expect, ← expect_mul, marginal j (fun b => g j b ^ 2), second]
  norm_num [mul_assoc]

private theorem twice_pair_sum (a : Fin N → ℝ) :
    2 * (∑ i, ∑ j with i < j, a i * a j) = (∑ i, a i) ^ 2 - ∑ i, a i ^ 2 := by
  have h (i j : Fin N) :
      (if i < j then a i * a j else 0) + (if j < i then a j * a i else 0) =
        a i * a j - (if j = i then a i ^ 2 else 0) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.not_gt, h.ne']
    · simp [sq]
    · simp [h, h.not_gt, h.ne, mul_comm]
  simp only [sum_filter, two_mul]
  conv_lhs => rhs; rw [sum_comm]
  simp only [← sum_add_distrib, h, sum_sub_distrib, Fintype.sum_ite_eq', ← mul_sum, ← sum_mul, sq]

theorem degree_two_energy (g : Fin N → Fin 4 → ℝ) (h0 : ∀ i, 𝔼 b, g i b = 0) (μ : ℝ) :
    ∑ s : Finset (Fin N) with s.card = 2,
        energy (fun x => (μ + ∑ k, g k (x k)) ^ 2 - (μ + ∑ k, g k (x k))) s =
      2 * ((∑ i, second (g i)) ^ 2 - ∑ i, second (g i) ^ 2) := by
  rw [← level_energy, degree_two_level_energy g h0 μ, ← twice_pair_sum (fun i => second (g i)),
    ← mul_assoc]
  norm_num

theorem degree_two_energy_lower (g : Fin N → Fin 4 → ℝ) (h0 : ∀ i, 𝔼 b, g i b = 0)
    (μ : ℝ) (i : Fin N) (hmax : ∀ j, second (g j) ≤ second (g i)) :
    2 * (∑ j, second (g j)) * ((∑ j, second (g j)) - second (g i)) ≤
      ∑ s : Finset (Fin N) with s.card = 2,
        energy (fun x => (μ + ∑ j, g j (x j)) ^ 2 - (μ + ∑ j, g j (x j))) s := by
  have h : ∑ j, second (g j) ^ 2 ≤ (∑ j, second (g j)) * second (g i) := by
    rw [sum_mul]
    exact sum_le_sum fun j _ => by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (hmax j) (second_nonneg _)
  rw [degree_two_energy g h0 μ]
  linear_combination 2 * h

theorem degree_two_lower (g : Fin N → Fin 4 → ℝ) (h0 : ∀ i, 𝔼 b, g i b = 0)
    (μ : ℝ) (i : Fin N) (hmax : ∀ j, second (g j) ≤ second (g i)) :
    2 * (∑ j, second (g j)) * ((∑ j, second (g j)) - second (g i)) ≤
      𝔼 x : Word N, ((μ + ∑ j, g j (x j)) ^ 2 - (μ + ∑ j, g j (x j))) ^ 2 := by
  rw [parseval]
  exact (degree_two_energy_lower g h0 μ i hmax).trans
    (sum_le_univ_sum_of_nonneg (energy_nonneg _))

/-! ## Recovering an almost Boolean degree-one function -/

def projection (f : Word N → ℝ) (x : Word N) : ℝ :=
  mean f + ∑ i, first f i (x i)

theorem projection_eq_levels (f : Word N → ℝ) (x : Word N) :
    projection f x = level f 0 x + level f 1 x := by
  simp only [level, univ_filter_card_eq, powersetCard_zero, powersetCard_one, sum_singleton,
    sum_map, Function.Embedding.coeFn_mk, component_empty, component_singleton, projection]

/-- Conditional squared loss of a prediction `z` for a Bernoulli variable of mean `t`. -/
def loss (t z : ℝ) : ℝ := t * (1 - z) ^ 2 + (1 - t) * z ^ 2

theorem indicator_loss (K : Word N → Fin 4 → ℝ) (h1 : ∀ x, ∑ a, K x a = 1)
    (a : Fin 4) (x : Word N) (z : ℝ) :
    ∑ b, K x b * ((if b = a then 1 else 0) - z) ^ 2 = loss (K x a) z := by
  have h (b : Fin 4) : K x b * ((if b = a then 1 else 0) - z) ^ 2 =
      (if b = a then K x b * ((1 - z) ^ 2 - z ^ 2) else 0) + K x b * z ^ 2 := by
    split <;> ring
  simp only [h, sum_add_distrib, Fintype.sum_ite_eq', ← sum_mul, h1, loss]
  ring

theorem loss_nonneg {t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1) (z : ℝ) : 0 ≤ loss t z :=
  add_nonneg (mul_nonneg ht.1 (sq_nonneg _)) (mul_nonneg (sub_nonneg.mpr ht.2) (sq_nonneg _))

/-- The squared loss against the random indicator includes both the kernel variance
and the energy of the omitted components. -/
theorem tail_loss (f g : Word N → ℝ) (u : Finset (Finset (Fin N)))
    (h : ∀ x, f x - g x = ∑ t ∈ u, component f t x) :
    𝔼 x, loss (f x) (g x) = conditionalVariance f + ∑ t ∈ u, energy f t := by
  have hl (a b : ℝ) : loss a b = a * (1 - a) + (a - b) ^ 2 := by unfold loss; ring
  simp only [hl, h, expect_add_distrib, components_energy, conditionalVariance]

theorem conditional_loss (f : Word N → ℝ) (s : Finset (Fin N)) :
    𝔼 x, loss (f x) (𝔼 y, f (s.piecewise x y)) =
      conditionalVariance f + ∑ t ∈ s.powersetᶜ, energy f t := by
  apply tail_loss
  intro x
  rw [conditional_mean, sub_eq_iff_eq_add', sum_add_sum_compl, decomposition]

theorem projection_inner (f : Word N → ℝ) :
    𝔼 x, f x * projection f x = mean f ^ 2 + mass f := by
  have h (i : Fin N) : 𝔼 x, f x * first f i (x i) = second (first f i) := by
    simpa only [component_singleton, energy_singleton] using project f {i}
  simp only [projection, mul_add, mul_sum, expect_add_distrib, expect_sum_comm, h, ← expect_mul]
  rw [sq]
  rfl

theorem projection_second (f : Word N → ℝ) :
    𝔼 x, projection f x ^ 2 = mean f ^ 2 + mass f := by
  change 𝔼 x, (mean f + partialSum (first f) univ x) ^ 2 = _
  simp only [add_sq, expect_add_distrib, Fintype.expect_const, ← mul_expect,
    partial_centered _ (first_centered f), partial_second _ (first_centered f),
    mul_zero, add_zero, mass]

theorem projection_loss (f : Word N → ℝ) :
    𝔼 x, loss (f x) (projection f x) = residual f := by
  rw [residual_eq]
  apply tail_loss
  intro x
  have h := (decomposition f x).symm.trans (split_levels (fun s => component f s x))
  simp only [component_empty, component_singleton] at h
  exact sub_eq_of_eq_add' h

/-- `E[(F_a - G_a)^2]` includes the variance of the conditional draw of the color. -/
theorem projection_error_bound (K : Word N → Fin 4 → ℝ) (h0 : ∀ x a, 0 ≤ K x a)
    (h1 : ∀ x, ∑ a, K x a = 1) (a : Fin 4) :
    (𝔼 x, ∑ b, K x b * ((if b = a then 1 else 0) - projection (fun y => K y a) x) ^ 2) ≤
      4 * coincidence K := by
  simp only [indicator_loss K h1 a, projection_loss]
  exact (color_bounds K h0 h1 a).2

theorem mean_bounds (f : Word N → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ mean f ∧ mean f ≤ 1 :=
  ⟨expect_nonneg fun x _ => (hf x).1, expect_le univ_nonempty fun x _ => (hf x).2⟩

theorem slice_bounds (f : Word N → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (i : Fin N) (b : Fin 4) : 0 ≤ slice f i b ∧ slice f i b ≤ 1 :=
  ⟨expect_nonneg fun _ _ => (hf _).1, expect_le univ_nonempty fun _ _ => (hf _).2⟩

theorem first_bounded (f : Word N → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (i : Fin N) (b : Fin 4) : |first f i b| ≤ 1 := by
  rw [first, abs_sub_le_iff]
  obtain ⟨hm, hm'⟩ := mean_bounds f hf
  obtain ⟨hs, hs'⟩ := slice_bounds f hf i b
  constructor <;> linarith

theorem mass_le (f : Word N → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : mass f ≤ 1 := by
  have h := (cost_bounds f hf).1
  unfold residual at h
  linarith [(mean_bounds f hf).2, sq_nonneg (mean f)]

theorem projection_sixth (f : Word N → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    𝔼 x, (1 + |projection f x|) ^ 6 ≤ (2 : ℝ) ^ 24 := by
  have hm : |mean f| ≤ 1 := by
    rw [abs_of_nonneg (mean_bounds f hf).1]
    exact (mean_bounds f hf).2
  have h (a : ℝ) : (1 + |mean f + a|) ^ 6 ≤ 2 ^ 5 * (2 ^ 6 + a ^ 6) := by
    have ha : 1 + |mean f + a| ≤ 2 + |a| := by linarith [abs_add_le (mean f) a]
    have ht := add_pow_le (show (0 : ℝ) ≤ 2 by norm_num) (abs_nonneg a) 6
    rw [(show Even 6 from ⟨3, rfl⟩).pow_abs] at ht
    exact (pow_le_pow_left₀ (by positivity) ha 6).trans ht
  have hs := sixth_moment (first f) (first_centered f) (first_bounded f hf) (mass_le f hf)
  calc
    _ ≤ 𝔼 x : Word N, 2 ^ 5 * (2 ^ 6 + (∑ i, first f i (x i)) ^ 6) :=
      expect_le_expect fun _ _ => h _
    _ ≤ _ := by
      rw [← mul_expect, expect_add_distrib, Fintype.expect_const]
      linarith

private theorem defect_pointwise {t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1) (z : ℝ) :
    (z ^ 2 - z) ^ 2 ≤ Real.sqrt (loss t z) * (1 + |z|) ^ 3 := by
  have hz : |z| ≤ 1 + |z| := by linarith
  have ho : |1 - z| ≤ 1 + |z| := by simpa only [abs_one] using abs_sub (1 : ℝ) z
  rcases le_total z (1 / 2) with h | h
  · have hs : |z| ≤ Real.sqrt (loss t z) := by
      apply Real.le_sqrt_of_sq_le
      rw [sq_abs, loss]
      nlinarith [ht.1]
    calc
      _ = |z| * |z| * |1 - z| ^ 2 := by rw [← sq, sq_abs, sq_abs]; ring
      _ ≤ Real.sqrt (loss t z) * (1 + |z|) * (1 + |z|) ^ 2 := by gcongr
      _ = _ := by ring
  · have hs : |1 - z| ≤ Real.sqrt (loss t z) := by
      apply Real.le_sqrt_of_sq_le
      rw [sq_abs, loss]
      nlinarith [ht.2]
    calc
      _ = |1 - z| * |1 - z| * |z| ^ 2 := by rw [← sq, sq_abs, sq_abs]; ring
      _ ≤ Real.sqrt (loss t z) * (1 + |z|) * (1 + |z|) ^ 2 := by gcongr
      _ = _ := by ring

/-- Cauchy-Schwarz with the true randomized-output loss, not just the loss against `f`. -/
theorem boolean_defect_cs (f : Word N → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    𝔼 x, (projection f x ^ 2 - projection f x) ^ 2 ≤
      Real.sqrt (𝔼 x, loss (f x) (projection f x)) *
        Real.sqrt (𝔼 x, (1 + |projection f x|) ^ 6) := by
  let u (x : Word N) := Real.sqrt (loss (f x) (projection f x))
  let v (x : Word N) := (1 + |projection f x|) ^ 3
  calc
    _ ≤ 𝔼 x, u x * v x := expect_le_expect fun x _ => defect_pointwise (hf x) _
    _ ≤ _ := by
      rw [← Real.sqrt_mul (expect_nonneg fun x _ => loss_nonneg (hf x) _)]
      apply Real.le_sqrt_of_sq_le
      simpa only [u, v, Real.sq_sqrt (loss_nonneg (hf _) _), ← pow_mul] using
        expect_mul_sq_le_sq_mul_sq univ u v

theorem boolean_defect (f : Word N → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    {p : ℝ} (hp : 0 ≤ p) (hr : residual f ≤ 4 * p) :
    𝔼 x, (projection f x ^ 2 - projection f x) ^ 2 ≤ 2 ^ 13 * Real.sqrt p := by
  have h := boolean_defect_cs f hf
  rw [← Real.sqrt_mul (expect_nonneg fun x _ => loss_nonneg (hf x) _), projection_loss] at h
  refine h.trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
  rw [mul_pow, Real.sq_sqrt hp]
  exact (mul_le_mul hr (projection_sixth f hf) (expect_nonneg fun _ _ => by positivity)
    (by positivity)).trans_eq (by ring)

/-! ## Rounding a color class to a single letter -/

def sliceVariance (f : Word N → ℝ) (i : Fin N) : ℝ :=
  𝔼 b, slice f i b * (1 - slice f i b)

theorem slice_loss (f : Word N → ℝ) (i : Fin N) :
    𝔼 x, loss (f x) (slice f i (x i)) = sliceVariance f i := by
  rw [resample i, expect_comm]
  refine expect_congr rfl fun b _ => ?_
  simp only [Function.update_self, loss, expect_add_distrib, ← expect_mul, expect_sub_distrib,
    Fintype.expect_const, slice]
  ring

theorem sliceVariance_eq (f : Word N → ℝ) (i : Fin N) :
    sliceVariance f i = residual f + (mass f - second (first f i)) := by
  have h (b : Fin 4) : slice f i b * (1 - slice f i b) =
      (mean f - mean f ^ 2) + (1 - 2 * mean f) * first f i b - first f i b ^ 2 := by
    unfold first
    ring
  simp only [sliceVariance, h, expect_sub_distrib, expect_add_distrib, Fintype.expect_const,
    ← mul_expect, first_centered, mul_zero, add_zero, second, residual]
  ring

theorem sliceVariance_le_of_max (f : Word N → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    {p : ℝ} (hp : 0 ≤ p) (hs : 2 ^ 32 * Real.sqrt p < 1)
    (hm : (mean f - 1 / 4) ^ 2 ≤ p) (hr : residual f ≤ 4 * p)
    (i : Fin N) (hmax : ∀ j, second (first f j) ≤ second (first f i)) :
    sliceVariance f i ≤ 2 ^ 16 * Real.sqrt p := by
  have ht := Real.sqrt_nonneg p
  have hu : Real.sqrt p ≤ 1 := by linarith
  have hps : p ≤ Real.sqrt p := by nlinarith [Real.sq_sqrt hp]
  have hμ := abs_le.mp (show |mean f - 1 / 4| ≤ Real.sqrt p from
    Real.le_sqrt_of_sq_le (by rwa [sq_abs]))
  have hv : 1 / 8 ≤ mass f := by
    unfold residual at hr
    nlinarith only [hm, hr, hμ.1, hps, hs]
  have hd : 2 * mass f * (mass f - second (first f i)) ≤ 2 ^ 13 * Real.sqrt p :=
    (degree_two_lower (first f) (first_centered f) (mean f) i hmax).trans (boolean_defect f hf hp hr)
  have hdiff : 0 ≤ mass f - second (first f i) :=
    sub_nonneg.mpr (single_le_sum (fun j _ => second_nonneg (first f j)) (mem_univ i))
  rw [sliceVariance_eq]
  nlinarith only [hr, hps, ht, hd, mul_le_mul_of_nonneg_right hv hdiff]

/-- At any maximizing coordinate, predict the random color indicator by its conditional mean. -/
theorem slice_error_bound (K : Word N → Fin 4 → ℝ) (h0 : ∀ x a, 0 ≤ K x a)
    (h1 : ∀ x, ∑ a, K x a = 1) (hs : 2 ^ 32 * Real.sqrt (coincidence K) < 1)
    (a : Fin 4) (i : Fin N)
    (hmax : ∀ j, second (first (fun x => K x a) j) ≤ second (first (fun x => K x a) i)) :
    (𝔼 x, ∑ b, K x b * ((if b = a then 1 else 0) - slice (fun y => K y a) i (x i)) ^ 2) ≤
      2 ^ 16 * Real.sqrt (coincidence K) := by
  simp only [indicator_loss K h1 a, slice_loss]
  obtain ⟨hm, hr⟩ := color_bounds K h0 h1 a
  exact sliceVariance_le_of_max _ (row_bounds K h0 h1 a) (coincidence_nonneg K h0 h1) hs hm hr i hmax

private theorem exists_first_max (hN : 0 < N) (f : Word N → ℝ) :
    ∃ i, ∀ j, second (first f j) ≤ second (first f i) := by
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun j => second (first f j))
    (univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN))
  exact ⟨i, fun j => hi j (mem_univ j)⟩

theorem large_coordinate (hN : 0 < N) (f : Word N → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    {p : ℝ} (hp : 0 ≤ p) (hs : 2 ^ 32 * Real.sqrt p < 1)
    (hm : (mean f - 1 / 4) ^ 2 ≤ p) (hr : residual f ≤ 4 * p) :
    ∃ i, sliceVariance f i ≤ 2 ^ 16 * Real.sqrt p := by
  obtain ⟨i, hi⟩ := exists_first_max hN f
  exact ⟨i, sliceVariance_le_of_max f hf hp hs hm hr i hi⟩

def rounded (f : Word N → ℝ) (i : Fin N) : Finset (Fin 4) :=
  univ.filter fun b => 1 / 2 ≤ slice f i b

/-- Error for predicting the binary event of one output color by an input letter set. -/
def classError (f : Word N → ℝ) (i : Fin N) (t : Finset (Fin 4)) : ℝ :=
  𝔼 x, if x i ∈ t then 1 - f x else f x

theorem classError_eq (f : Word N → ℝ) (i : Fin N) (t : Finset (Fin 4)) :
    classError f i t = 𝔼 b, if b ∈ t then 1 - slice f i b else slice f i b := by
  rw [classError, resample i, expect_comm]
  refine expect_congr rfl fun b _ => ?_
  by_cases h : b ∈ t <;>
    simp only [Function.update_self, h, ↓reduceIte, expect_sub_distrib, Fintype.expect_const, slice]

theorem rounding_error (f : Word N → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (i : Fin N) :
    classError f i (rounded f i) ≤ 2 * sliceVariance f i := by
  rw [classError_eq, sliceVariance, mul_expect]
  refine expect_le_expect fun b _ => ?_
  obtain ⟨h0, h1⟩ := slice_bounds f hf i b
  simp only [rounded, mem_filter, mem_univ, true_and]
  split <;> nlinarith

theorem class_mass (f : Word N → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (i : Fin N) (t : Finset (Fin 4)) :
    |(t.card : ℝ) / 4 - mean f| ≤ classError f i t := by
  have h : 𝔼 b, (if b ∈ t then (1 : ℝ) else 0) = (t.card : ℝ) / 4 := by
    rw [Fintype.expect_eq_sum_div_card, sum_boole]
    simp
  rw [← h, ← slice_mean f i, ← expect_sub_distrib, classError_eq]
  refine (abs_expect_le _ _).trans (expect_le_expect fun b _ => ?_)
  obtain ⟨h0, h1⟩ := slice_bounds f hf i b
  by_cases hb : b ∈ t
  · simp only [ite_eq_left hb, abs_of_nonneg (sub_nonneg.mpr h1), le_refl]
  · simp only [ite_eq_right hb, zero_sub, abs_neg, abs_of_nonneg h0, le_refl]

theorem singleton_rounding_of_max (f : Word N → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    {p : ℝ} (hp : 0 ≤ p) (hs : 2 ^ 32 * Real.sqrt p < 1)
    (hm : (mean f - 1 / 4) ^ 2 ≤ p) (hr : residual f ≤ 4 * p)
    (i : Fin N) (hmax : ∀ j, second (first f j) ≤ second (first f i)) :
    ∃ b, rounded f i = {b} ∧ classError f i {b} ≤ 2 ^ 17 * Real.sqrt p := by
  have hi := sliceVariance_le_of_max f hf hp hs hm hr i hmax
  have he : classError f i (rounded f i) ≤ 2 ^ 17 * Real.sqrt p := by
    linarith [rounding_error f hf i]
  have hμ := abs_le.mp (show |mean f - 1 / 4| ≤ Real.sqrt p from
    Real.le_sqrt_of_sq_le (by rwa [sq_abs]))
  have ht := abs_le.mp (class_mass f hf i (rounded f i))
  have hlo : (0 : ℝ) < (rounded f i).card := by linarith
  have hhi : ((rounded f i).card : ℝ) < 2 := by linarith
  have h0 : 0 < (rounded f i).card := by exact_mod_cast hlo
  have h2 : (rounded f i).card < 2 := by exact_mod_cast hhi
  obtain ⟨b, hb⟩ := card_eq_one.mp (show (rounded f i).card = 1 by omega)
  exact ⟨b, hb, hb ▸ he⟩

theorem singleton_rounding (hN : 0 < N) (f : Word N → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    {p : ℝ} (hp : 0 ≤ p) (hs : 2 ^ 32 * Real.sqrt p < 1)
    (hm : (mean f - 1 / 4) ^ 2 ≤ p) (hr : residual f ≤ 4 * p) :
    ∃ i b, rounded f i = {b} ∧ classError f i {b} ≤ 2 ^ 17 * Real.sqrt p := by
  obtain ⟨i, hi⟩ := exists_first_max hN f
  exact ⟨i, singleton_rounding_of_max f hf hp hs hm hr i hi⟩

/-! ## Consistency of the four predictions -/

def overlap (i : Fin N) (b : Fin 4) (j : Fin N) (c : Fin 4) : ℝ :=
  𝔼 x : Word N, if x i = b ∧ x j = c then 1 else 0

theorem letter_average (b : Fin 4) (r : ℝ) : 𝔼 a, (if a = b then r else 0) = r / 4 := by
  rw [Fintype.expect_eq_sum_div_card]
  simp

theorem overlap_same (i : Fin N) (b : Fin 4) : overlap i b i b = 1 / 4 := by
  simp only [overlap, and_self]
  rw [marginal i (fun a => if a = b then (1 : ℝ) else 0), letter_average]

theorem overlap_distinct {i j : Fin N} (hij : i ≠ j) (b c : Fin 4) :
    overlap i b j c = 1 / 16 := by
  rw [overlap, resample i]
  calc
    _ = 𝔼 x : Word N, (if x j = c then (1 / 4 : ℝ) else 0) := by
      refine expect_congr rfl fun x _ => ?_
      by_cases h : x j = c <;>
        simp only [Function.update_self, Function.update_of_ne hij.symm, h, and_true, and_false,
          ↓reduceIte, letter_average, expect_const_zero]
    _ = _ := by
      rw [marginal j (fun a => if a = c then (1 / 4 : ℝ) else 0), letter_average]
      norm_num

theorem overlap_le (f g : Word N → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (hfg : ∀ x, f x + g x ≤ 1) (i : Fin N) (b : Fin 4) (j : Fin N) (c : Fin 4) :
    overlap i b j c ≤ classError f i {b} + classError g j {c} := by
  unfold overlap classError
  rw [← expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  by_cases h : x i = b <;> by_cases h' : x j = c <;>
    simp only [mem_singleton, h, h', and_true, and_false, ↓reduceIte] <;>
    linarith [hf x, hg x, hfg x]

theorem aligned (K : Word N → Fin 4 → ℝ) (h0 : ∀ x a, 0 ≤ K x a)
    (h1 : ∀ x, ∑ a, K x a = 1) {δ : ℝ} (hs : 2 ^ 32 * δ < 1)
    (i : Fin 4 → Fin N) (b : Fin 4 → Fin 4)
    (he : ∀ a, classError (fun x => K x a) (i a) {b a} ≤ 2 ^ 17 * δ)
    {a c : Fin 4} (hac : a ≠ c) : i a = i c ∧ b a ≠ b c := by
  have hsum (x : Word N) : K x a + K x c ≤ 1 := by
    rw [← sum_pair (f := K x) hac]
    exact (sum_le_univ_sum_of_nonneg (h0 x)).trans_eq (h1 x)
  have hov := overlap_le (fun x => K x a) (fun x => K x c)
    (fun x => h0 x a) (fun x => h0 x c) hsum (i a) (b a) (i c) (b c)
  have hlt : overlap (i a) (b a) (i c) (b c) < 1 / 16 := by linarith [he a, he c]
  by_cases hi : i a = i c
  · refine ⟨hi, fun hb => ?_⟩
    rw [hi, hb, overlap_same] at hlt
    norm_num at hlt
  · rw [overlap_distinct hi] at hlt
    exact False.elim (lt_irrefl _ hlt)

/-- A wrong prediction changes exactly two class indicators, the true and predicted ones. -/
theorem sum_classError_eq (K : Word N → Fin 4 → ℝ) (h1 : ∀ x, ∑ a, K x a = 1)
    (i : Fin N) (e : Equiv.Perm (Fin 4)) :
    ∑ a, classError (fun x => K x a) i {e a} = 2 * error K i e.symm := by
  unfold error classError
  rw [← expect_sum_comm, mul_expect]
  refine expect_congr rfl fun x _ => ?_
  have h (a : Fin 4) : (if x i ∈ ({e a} : Finset _) then 1 - K x a else K x a) =
      K x a + if e.symm (x i) = a then 1 - 2 * K x a else 0 := by
    simp only [mem_singleton, Equiv.symm_apply_eq]
    split <;> ring
  simp only [h, sum_add_distrib, h1, Fintype.sum_ite_eq]
  ring

theorem error_le_class_sum (K : Word N → Fin 4 → ℝ) (h0 : ∀ x a, 0 ≤ K x a)
    (h1 : ∀ x, ∑ a, K x a = 1) (i : Fin N) (e : Equiv.Perm (Fin 4)) :
    error K i e.symm ≤ ∑ a, classError (fun x => K x a) i {e a} := by
  rw [sum_classError_eq K h1]
  exact le_mul_of_one_le_left (expect_nonneg fun x _ =>
    sub_nonneg.mpr (row_bounds K h0 h1 _ x).2) (by norm_num)

/-- A maximizer for any one color suffices: the other three singleton events
must use that very coordinate, and the four letters determine the permutation. -/
theorem four_color_rounding_at_max (K : Word N → Fin 4 → ℝ) (h0 : ∀ x a, 0 ≤ K x a)
    (h1 : ∀ x, ∑ a, K x a = 1) (hs : 2 ^ 32 * Real.sqrt (coincidence K) < 1)
    (a₀ : Fin 4) (i₀ : Fin N)
    (hmax : ∀ j, second (first (fun x => K x a₀) j) ≤ second (first (fun x => K x a₀) i₀)) :
    ∃ σ : Equiv.Perm (Fin 4),
      (∀ a, rounded (fun x => K x a) i₀ = {σ.symm a} ∧
        classError (fun x => K x a) i₀ {σ.symm a} ≤ 2 ^ 17 * Real.sqrt (coincidence K)) ∧
      error K i₀ σ ≤ 2 ^ 18 * Real.sqrt (coincidence K) := by
  have hp := coincidence_nonneg K h0 h1
  have h (a : Fin 4) : ∃ i b, (a = a₀ → i = i₀) ∧ rounded (fun x => K x a) i = {b} ∧
      classError (fun x => K x a) i {b} ≤ 2 ^ 17 * Real.sqrt (coincidence K) := by
    obtain ⟨hm, hr⟩ := color_bounds K h0 h1 a
    by_cases ha : a = a₀
    · subst a
      obtain ⟨b, hb⟩ := singleton_rounding_of_max _ (row_bounds K h0 h1 a₀) hp hs hm hr i₀ hmax
      exact ⟨i₀, b, fun _ => rfl, hb⟩
    obtain ⟨i, b, hb⟩ := singleton_rounding i₀.pos _ (row_bounds K h0 h1 a) hp hs hm hr
    exact ⟨i, b, fun he => (ha he).elim, hb⟩
  choose i b hi₀ hr he using h
  have hi (a : Fin 4) : i a = i₀ := by
    by_cases ha : a = a₀
    · exact hi₀ a ha
    exact (aligned K h0 h1 hs i b he ha).1.trans (hi₀ a₀ rfl)
  have hb : Function.Injective b := by
    intro a c hac
    by_contra hne
    exact (aligned K h0 h1 hs i b he hne).2 hac
  let e := Equiv.ofBijective b (Finite.injective_iff_bijective.mp hb)
  have hall (a : Fin 4) : rounded (fun x => K x a) i₀ = {e a} ∧
      classError (fun x => K x a) i₀ {e a} ≤ 2 ^ 17 * Real.sqrt (coincidence K) := by
    rw [← hi a]
    exact ⟨hr a, he a⟩
  refine ⟨e.symm, hall, ?_⟩
  have hsum := sum_le_sum (s := univ) fun a _ => (hall a).2
  rw [sum_classError_eq K h1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  norm_num at hsum ⊢
  linarith

/-- In the small-coincidence regime the four thresholded slices are the four fibers
of one permutation on one coordinate. The same witness controls the prediction error. -/
theorem four_color_rounding (hN : 0 < N) (K : Word N → Fin 4 → ℝ) (h0 : ∀ x a, 0 ≤ K x a)
    (h1 : ∀ x, ∑ a, K x a = 1) (hs : 2 ^ 32 * Real.sqrt (coincidence K) < 1) :
    ∃ (i : Fin N) (σ : Equiv.Perm (Fin 4)),
      (∀ a, rounded (fun x => K x a) i = {σ.symm a} ∧
        classError (fun x => K x a) i {σ.symm a} ≤ 2 ^ 17 * Real.sqrt (coincidence K)) ∧
      error K i σ ≤ 2 ^ 18 * Real.sqrt (coincidence K) := by
  obtain ⟨i, hi⟩ := exists_first_max hN (fun x => K x 0)
  exact ⟨i, four_color_rounding_at_max K h0 h1 hs 0 i hi⟩

theorem four_color_small (hN : 0 < N) (K : Word N → Fin 4 → ℝ) (h0 : ∀ x a, 0 ≤ K x a)
    (h1 : ∀ x, ∑ a, K x a = 1) (hs : 2 ^ 32 * Real.sqrt (coincidence K) < 1) :
    ∃ (i : Fin N) (σ : Equiv.Perm (Fin 4)),
      error K i σ ≤ 2 ^ 19 * Real.sqrt (coincidence K) := by
  obtain ⟨i, σ, _, h⟩ := four_color_rounding hN K h0 h1 hs
  exact ⟨i, σ, h.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))⟩

/-- Four-color lemma for a randomized kernel on a nonempty product of four-letter alphabets. -/
theorem four_color (hN : 0 < N) (K : Word N → Fin 4 → ℝ) (h0 : ∀ x a, 0 ≤ K x a)
    (h1 : ∀ x, ∑ a, K x a = 1) :
    ∃ (i : Fin N) (σ : Equiv.Perm (Fin 4)),
      error K i σ ≤ 2 ^ 32 * Real.sqrt (coincidence K) := by
  rcases lt_or_ge (2 ^ 32 * Real.sqrt (coincidence K)) 1 with hs | hs
  · obtain ⟨i, σ, h⟩ := four_color_small hN K h0 h1 hs
    exact ⟨i, σ, h.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _))⟩
  · refine ⟨⟨0, hN⟩, Equiv.refl _, le_trans ?_ hs⟩
    exact expect_le univ_nonempty fun x _ => sub_le_self _ (h0 x _)

/-- Read one color `C` from each of two independent conditional draws from `P`.
For a word-valued output, `C` can select any port, without independence between ports. -/
theorem four_color_observable {Ω : Type*} [Fintype Ω] (hN : 0 < N)
    (P : Word N → Ω → ℝ) (h0 : ∀ x u, 0 ≤ P x u) (h1 : ∀ x, ∑ u, P x u = 1)
    (C : Ω → Fin 4) :
    ∃ (i : Fin N) (σ : Equiv.Perm (Fin 4)),
      (𝔼 x, ∑ u, P x u * (if C u = σ (x i) then 0 else 1)) ≤
        2 ^ 32 * Real.sqrt (𝔼 x, ∑ y, transition x y *
          ∑ u, ∑ v, P x u * P y v * (if C u = C v then 1 else 0)) := by
  let K (x : Word N) (a : Fin 4) := ∑ u with C u = a, P x u
  have hK0 (x : Word N) (a : Fin 4) : 0 ≤ K x a := sum_nonneg fun u _ => h0 x u
  have hK1 (x : Word N) : ∑ a, K x a = 1 := (sum_fiberwise univ C (P x)).trans (h1 x)
  have hpair (x y : Word N) : ∑ a, K x a * K y a =
      ∑ u, ∑ v, P x u * P y v * (if C u = C v then 1 else 0) := by
    simp only [K, sum_filter, sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    simp only [Fintype.sum_ite_eq, mul_sum, mul_ite, mul_one, mul_zero]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by simp only [@eq_comm _ (C v)]
  obtain ⟨i, σ, h⟩ := four_color hN K hK0 hK1
  simp only [coincidence, hpair] at h
  refine ⟨i, σ, le_trans (le_of_eq ?_) h⟩
  refine expect_congr rfl fun x _ => ?_
  simp only [K, sum_filter, mul_ite, mul_one, mul_zero]
  rw [← h1 x, ← sum_sub_distrib]
  exact sum_congr rfl fun u _ => by split <;> simp

/-- From the total coincidence budget (9), fix all the predictions at once.
The output letters may be correlated, and the selected indices need not yet be distinct. -/
theorem four_color_ports {Ω : Type*} [Fintype Ω] (hN : 0 < N)
    (P : Word N → Ω → ℝ) (h0 : ∀ x u, 0 ≤ P x u) (h1 : ∀ x, ∑ u, P x u = 1)
    (R : Ω → Word N) {ρ : ℝ}
    (hp : (∑ j, 𝔼 x, ∑ y, transition x y *
      ∑ u, ∑ v, P x u * P y v * (if R u j = R v j then 1 else 0)) ≤ ρ * N) :
    ∃ (i : Fin N → Fin N) (σ : Fin N → Equiv.Perm (Fin 4)),
      (∑ j, 𝔼 x, ∑ u, P x u * (if R u j = σ j (x (i j)) then 0 else 1)) ≤
        2 ^ 32 * Real.sqrt ρ * N := by
  choose i σ he using fun j => four_color_observable hN P h0 h1 (fun u => R u j)
  refine ⟨i, σ, (sum_le_sum fun j _ => he j).trans ?_⟩
  rw [← mul_sum, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hsum (p : Fin N → ℝ) (hn : ∀ j, 0 ≤ p j) (h : ∑ j, p j ≤ ρ * N) :
      ∑ j, Real.sqrt (p j) ≤ Real.sqrt ρ * N := by
    have hcs := sum_mul_sq_le_sq_mul_sq univ (fun j => Real.sqrt (p j)) (fun _ => (1 : ℝ))
    simp only [mul_one, Real.sq_sqrt (hn _), one_pow, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hcs
    calc
      _ ≤ Real.sqrt (ρ * (N : ℝ) ^ 2) := by
        apply Real.le_sqrt_of_sq_le
        rw [sq (N : ℝ), ← mul_assoc]
        exact hcs.trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))
      _ = _ := by rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  refine hsum _ (fun j => ?_) hp
  exact expect_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg (transition_nonneg x y)
    (sum_nonneg fun u _ => sum_nonneg fun v _ =>
      mul_nonneg (mul_nonneg (h0 x u) (h0 y v)) (by split <;> norm_num))

end IC.FourColor

#print axioms IC.FourColor.decomposition
#print axioms IC.FourColor.component_orthogonal
#print axioms IC.FourColor.conditional_component
#print axioms IC.FourColor.conditional_mean
#print axioms IC.FourColor.component_singleton
#print axioms IC.FourColor.components_energy
#print axioms IC.FourColor.component_component
#print axioms IC.FourColor.step_eigenvalue
#print axioms IC.FourColor.component_eigenvalue
#print axioms IC.FourColor.level_decomposition
#print axioms IC.FourColor.level_orthogonal
#print axioms IC.FourColor.level_energy
#print axioms IC.FourColor.level_eigenvalue
#print axioms IC.FourColor.coincidence_expansion
#print axioms IC.FourColor.coincidence_by_degree
#print axioms IC.FourColor.projection_eq_levels
#print axioms IC.FourColor.tail_loss
#print axioms IC.FourColor.conditional_loss
#print axioms IC.FourColor.projection_loss
#print axioms IC.FourColor.projection_error_bound
#print axioms IC.FourColor.partial_moments
#print axioms IC.FourColor.sixth_moment_le_41
#print axioms IC.FourColor.sixth_moment
#print axioms IC.FourColor.boolean_defect_cs
#print axioms IC.FourColor.boolean_defect
#print axioms IC.FourColor.degree_two_component
#print axioms IC.FourColor.degree_two_level
#print axioms IC.FourColor.degree_two_level_energy
#print axioms IC.FourColor.degree_two_energy
#print axioms IC.FourColor.degree_two_energy_lower
#print axioms IC.FourColor.degree_two_lower
#print axioms IC.FourColor.sliceVariance_le_of_max
#print axioms IC.FourColor.slice_error_bound
#print axioms IC.FourColor.singleton_rounding_of_max
#print axioms IC.FourColor.singleton_rounding
#print axioms IC.FourColor.sum_classError_eq
#print axioms IC.FourColor.four_color_rounding_at_max
#print axioms IC.FourColor.four_color_rounding
/-- info: 'IC.FourColor.four_color' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IC.FourColor.four_color
#print axioms IC.FourColor.four_color_observable
#print axioms IC.FourColor.four_color_ports
