module

public import K2.BoolAndTransfer.Booleanization

@[expose] public section

open scoped BigOperators
open Finset

set_option linter.unusedSectionVars false

noncomputable section

namespace K2.BoolAndTransfer

/-! ## Section 2: Finite-Alphabet Base-2 Shannon Entropy & Sharp Fano's Inequality -/

section Entropy

/-- Single base-2 entropy term `x ↦ -x log₂ x` (with `hTerm 0 = 0`). -/
def hTerm (x : ℝ) : ℝ := -(x * Real.logb 2 x)

lemma hTerm_eq_negMulLog (x : ℝ) : hTerm x = Real.negMulLog x / Real.log 2 := by
  unfold hTerm Real.negMulLog Real.logb
  ring

@[simp] lemma hTerm_zero : hTerm 0 = 0 := by simp [hTerm]
@[simp] lemma hTerm_one : hTerm 1 = 0 := by simp [hTerm]

lemma hTerm_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ hTerm x := by
  rw [hTerm_eq_negMulLog]
  exact div_nonneg (Real.negMulLog_nonneg h0 h1) (Real.log_pos (by norm_num)).le

lemma continuous_hTerm : Continuous hTerm := by
  have heq : hTerm = fun x => Real.negMulLog x / Real.log 2 := funext hTerm_eq_negMulLog
  rw [heq]
  exact Real.continuous_negMulLog.div_const _

/-- Binary entropy function `h₂(t) = -t log₂ t - (1 - t) log₂ (1 - t)`. -/
def h2 (t : ℝ) : ℝ := hTerm t + hTerm (1 - t)

@[simp] lemma h2_zero : h2 0 = 0 := by simp [h2]
@[simp] lemma h2_one : h2 1 = 0 := by simp [h2]

lemma continuous_h2 : Continuous h2 :=
  continuous_hTerm.add (continuous_hTerm.comp (continuous_const.sub continuous_id))

lemma h2_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ h2 t :=
  add_nonneg (hTerm_nonneg h0 h1) (hTerm_nonneg (by linarith) (by linarith))

/-- `h₂` is monotone increasing on `[0, 1/2]`. -/
lemma h2_mono_on_Icc_half {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1 / 2) :
    h2 s ≤ h2 t := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2),
      HasDerivAt h2 ((Real.log (1 - x) - Real.log x) / Real.log 2) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    have hd1 : HasDerivAt hTerm ((-Real.log x - 1) / Real.log 2) x := by
      have heq : hTerm = fun y => Real.negMulLog y / Real.log 2 := funext hTerm_eq_negMulLog
      rw [heq]
      exact (Real.hasDerivAt_negMulLog hx0).div_const _
    have hd2 : HasDerivAt (fun y => hTerm (1 - y)) (-((-Real.log (1 - x) - 1) / Real.log 2)) x := by
      have heq : (fun y => hTerm (1 - y)) = fun y => Real.negMulLog (1 - y) / Real.log 2 :=
        funext fun y => hTerm_eq_negMulLog (1 - y)
      rw [heq]
      have hc : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
        have h0 := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
        have hf : (fun y : ℝ => 1 - y) = ((fun _ : ℝ => (1 : ℝ)) - id) := by funext y; simp
        rw [hf]
        convert h0 using 1
        norm_num
      have hcomp := (Real.hasDerivAt_negMulLog hx1).comp x hc
      exact (hcomp.div_const (Real.log 2)).congr_deriv (by ring)
    have hsum := hd1.add hd2
    have hh2 : h2 = (hTerm + fun y => hTerm (1 - y)) := rfl
    rw [hh2]
    convert hsum using 1
    ring
  have hmono : MonotoneOn h2 (Set.Icc (0 : ℝ) (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) continuous_h2.continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x hx).deriv]
      apply div_nonneg _ hlog2.le
      have hlt : x < 1 - x := by linarith [hx.2]
      linarith [Real.log_lt_log hx.1 hlt]
  exact hmono ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩ hst

lemma h2_symm (t : ℝ) : h2 (1 - t) = h2 t := by
  unfold h2
  ring_nf

lemma h2_half : h2 (1 / 2) = 1 := by
  unfold h2 hTerm
  have hlog : Real.logb 2 ((1 : ℝ) / 2) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  norm_num [hlog]

lemma h2_le_one {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : h2 t ≤ 1 := by
  rcases le_total t (1 / 2) with ht | ht
  · calc h2 t ≤ h2 (1 / 2) := h2_mono_on_Icc_half h0 ht le_rfl
      _ = 1 := h2_half
  · rw [← h2_symm t]
    calc h2 (1 - t) ≤ h2 (1 / 2) := h2_mono_on_Icc_half (by linarith) (by linarith) le_rfl
      _ = 1 := h2_half

/-- A finite probability distribution on a `Fintype α`. -/
@[ext]
structure FinDist (α : Type*) [Fintype α] where
  p : α → ℝ
  nonneg : ∀ a, 0 ≤ p a
  sum_eq_one : ∑ a, p a = 1

namespace FinDist

variable {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

lemma le_one (μ : FinDist α) (a : α) : μ.p a ≤ 1 := by
  calc
    μ.p a ≤ ∑ b : α, μ.p b :=
      Finset.single_le_sum (fun b _ => μ.nonneg b) (Finset.mem_univ a)
    _ = 1 := μ.sum_eq_one

/-- Uniform distribution on a nonempty finite type. -/
def uniform (α : Type*) [Fintype α] [Nonempty α] : FinDist α where
  p _ := (Fintype.card α : ℝ)⁻¹
  nonneg _ := by positivity
  sum_eq_one := by
    have hne : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_ne_zero (α := α))
    simp [mul_inv_cancel₀ hne]

/-- Point mass at `a₀`. -/
def dirac [DecidableEq α] (a₀ : α) : FinDist α where
  p a := if a = a₀ then 1 else 0
  nonneg a := by split_ifs <;> norm_num
  sum_eq_one := by simp

/-- Pushforward distribution along a map `f : α → β`. -/
def map [DecidableEq β] (μ : FinDist α) (f : α → β) : FinDist β where
  p b := ∑ a ∈ Finset.univ.filter (fun a => f a = b), μ.p a
  nonneg b := Finset.sum_nonneg fun a _ => μ.nonneg a
  sum_eq_one := by
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
    exact μ.sum_eq_one

/-- Pushforward along an equivalence `e : α ≃ β`. -/
def mapEquiv (μ : FinDist α) (e : α ≃ β) : FinDist β where
  p b := μ.p (e.symm b)
  nonneg b := μ.nonneg _
  sum_eq_one := by rw [Equiv.sum_comp e.symm]; exact μ.sum_eq_one

/-- First marginal of a joint distribution. -/
def fst (μ : FinDist (α × β)) : FinDist α where
  p a := ∑ b : β, μ.p (a, b)
  nonneg a := Finset.sum_nonneg fun b _ => μ.nonneg (a, b)
  sum_eq_one := by rw [← Fintype.sum_prod_type]; exact μ.sum_eq_one

/-- Second marginal of a joint distribution. -/
def snd (μ : FinDist (α × β)) : FinDist β where
  p b := ∑ a : α, μ.p (a, b)
  nonneg b := Finset.sum_nonneg fun a _ => μ.nonneg (a, b)
  sum_eq_one := by rw [← Fintype.sum_prod_type_right]; exact μ.sum_eq_one

/-- Independent product of two distributions. -/
def prod (μ : FinDist α) (ν : FinDist β) : FinDist (α × β) where
  p x := μ.p x.1 * ν.p x.2
  nonneg x := mul_nonneg (μ.nonneg x.1) (ν.nonneg x.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ν.sum_eq_one, mul_one]
    exact μ.sum_eq_one

/-- Swap coordinates of a joint distribution. -/
def swap (μ : FinDist (α × β)) : FinDist (β × α) :=
  μ.mapEquiv (Equiv.prodComm α β)

/-- Joint distribution from a prior `μ : FinDist α` and Markov kernel `K : α → FinDist β`. -/
def bindJoint (μ : FinDist α) (K : α → FinDist β) : FinDist (α × β) where
  p x := μ.p x.1 * (K x.1).p x.2
  nonneg x := mul_nonneg (μ.nonneg x.1) ((K x.1).nonneg x.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, fun a => (K a).sum_eq_one, mul_one]
    exact μ.sum_eq_one

/-- Conditional distribution of the first coordinate given `snd = b` (when `μ.snd.p b > 0`). -/
def condGivenSnd (μ : FinDist (α × β)) (b : β) (hb : 0 < μ.snd.p b) : FinDist α where
  p a := μ.p (a, b) / μ.snd.p b
  nonneg a := div_nonneg (μ.nonneg (a, b)) hb.le
  sum_eq_one := by
    rw [← Finset.sum_div]
    exact div_self hb.ne'

lemma prod_fst (μ : FinDist α) (ν : FinDist β) : (μ.prod ν).fst = μ := by
  cases μ; cases ν
  simp only [prod, fst, FinDist.mk.injEq]
  funext a
  simp_rw [← Finset.mul_sum]
  simp [*]

lemma prod_snd (μ : FinDist α) (ν : FinDist β) : (μ.prod ν).snd = ν := by
  cases μ; cases ν
  simp only [prod, snd, FinDist.mk.injEq]
  funext b
  simp_rw [← Finset.sum_mul]
  simp [*]

lemma map_fst_eq_fst [DecidableEq α] (μ : FinDist (α × β)) : μ.map Prod.fst = μ.fst := by
  ext a
  simp only [map, fst, Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ a' : α, (∑ b : β, if a' = a then μ.p (a', b) else 0) =
      if a' = a then ∑ b : β, μ.p (a', b) else 0 := by
    intro a'; split_ifs <;> simp
  simp_rw [hinner]
  simp

lemma map_snd_eq_snd [DecidableEq β] (μ : FinDist (α × β)) : μ.map Prod.snd = μ.snd := by
  ext b
  simp only [map, snd, Finset.sum_filter]
  rw [Fintype.sum_prod_type_right]
  have hinner : ∀ b' : β, (∑ a : α, if b' = b then μ.p (a, b') else 0) =
      if b' = b then ∑ a : α, μ.p (a, b') else 0 := by
    intro b'; split_ifs <;> simp
  simp_rw [hinner]
  simp

lemma map_map [DecidableEq β] [DecidableEq γ] (μ : FinDist α) (f : α → β) (g : β → γ) :
    (μ.map f).map g = μ.map (g ∘ f) := by
  ext c
  simp only [map, Function.comp_apply, Finset.sum_filter]
  have hinner : ∀ b : β, (if g b = c then ∑ a : α, if f a = b then μ.p a else 0 else 0) =
      ∑ a : α, if g b = c then (if f a = b then μ.p a else 0) else 0 := by
    intro b; split_ifs <;> simp
  simp_rw [hinner]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  have h1 : ∀ b : β, (if g b = c then if f a = b then μ.p a else 0 else 0) =
      if b = f a then (if g (f a) = c then μ.p a else 0) else 0 := by
    intro b
    by_cases hb : b = f a
    · subst hb; simp
    · have hne : f a ≠ b := Ne.symm hb
      simp [hb, hne]
  simp_rw [h1]
  simp

lemma map_equiv_eq_mapEquiv [DecidableEq β] (μ : FinDist α) (e : α ≃ β) :
    μ.map e = μ.mapEquiv e := by
  cases μ
  simp only [map, mapEquiv, FinDist.mk.injEq]
  funext b
  have hfilt : Finset.univ.filter (fun a : α => e a = b) = {e.symm b} := by
    ext a
    simp [Equiv.apply_eq_iff_eq_symm_apply]
  rw [hfilt, Finset.sum_singleton]

end FinDist

/-- Base-2 Shannon entropy `H(μ) = ∑_a -p(a) log₂ p(a)`. -/
def H {α : Type*} [Fintype α] (μ : FinDist α) : ℝ :=
  ∑ a : α, hTerm (μ.p a)

/-- Conditional base-2 Shannon entropy `H(X | Y) = H(X, Y) - H(Y)`. -/
def Hcond {α β : Type*} [Fintype α] [Fintype β] (μ : FinDist (α × β)) : ℝ :=
  H μ - H μ.snd

/-- Base-2 mutual information `I(X; Y) = H(X) + H(Y) - H(X, Y)`. -/
def MI {α β : Type*} [Fintype α] [Fintype β] (μ : FinDist (α × β)) : ℝ :=
  H μ.fst + H μ.snd - H μ

section EntropyProps

variable {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

lemma H_nonneg (μ : FinDist α) : 0 ≤ H μ :=
  Finset.sum_nonneg fun a _ => hTerm_nonneg (μ.nonneg a) (μ.le_one a)

/-- Core Gibbs / KL inequality in base 2:
for any nonnegative `q` positive on `supp(μ)`, `∑_{p > 0} p a * log₂ (q a / p a) ≤ (∑ q - 1) / ln 2`. -/
theorem gibbs_log_ineq (μ : FinDist α) (q : α → ℝ) (hq_nn : ∀ a, 0 ≤ q a)
    (hq_pos : ∀ a, 0 < μ.p a → 0 < q a) :
    (∑ a ∈ Finset.univ.filter (fun a => 0 < μ.p a), μ.p a * Real.log (q a / μ.p a)) ≤
      (∑ a : α, q a) - 1 := by
  have h1 :
      (∑ a ∈ Finset.univ.filter (fun a => 0 < μ.p a), μ.p a * Real.log (q a / μ.p a)) ≤
      ∑ a ∈ Finset.univ.filter (fun a => 0 < μ.p a), μ.p a * (q a / μ.p a - 1) := by
    apply Finset.sum_le_sum
    intro a ha
    have hpa : 0 < μ.p a := (Finset.mem_filter.1 ha).2
    have hqa : 0 < q a := hq_pos a hpa
    exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hqa hpa)) hpa.le
  have h2 :
      (∑ a ∈ Finset.univ.filter (fun a => 0 < μ.p a), μ.p a * (q a / μ.p a - 1)) =
        (∑ a ∈ Finset.univ.filter (fun a => 0 < μ.p a), q a) - 1 := by
    have hterm : ∀ a ∈ Finset.univ.filter (fun a => 0 < μ.p a),
        μ.p a * (q a / μ.p a - 1) = q a - μ.p a := by
      intro a ha
      have hpa : μ.p a ≠ 0 := (Finset.mem_filter.1 ha).2.ne'
      field_simp [hpa]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    congr 1
    rw [← μ.sum_eq_one]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro a _ ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
    exact le_antisymm ha (μ.nonneg a)
  have h3 : (∑ a ∈ Finset.univ.filter (fun a => 0 < μ.p a), q a) ≤ ∑ a : α, q a :=
    Finset.sum_le_univ_sum_of_nonneg hq_nn
  linarith

/-- Jensen's inequality for `log₂`: `∑_{p > 0} p a * log₂ (f a) ≤ log₂ (∑_{p > 0} p a * f a)`. -/
theorem jensen_logb (μ : FinDist α) (f : α → ℝ)
    (hf_pos : ∀ a, 0 < μ.p a → 0 < f a) :
    (∑ a ∈ Finset.univ.filter (fun a => 0 < μ.p a), μ.p a * Real.logb 2 (f a)) ≤
      Real.logb 2 (∑ a ∈ Finset.univ.filter (fun a => 0 < μ.p a), μ.p a * f a) := by
  set S := Finset.univ.filter (fun a => 0 < μ.p a)
  have hS_ne : S.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hzero : ∀ a : α, μ.p a = 0 := by
      intro a
      have ha : a ∉ S := by simp [hne]
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
      exact le_antisymm ha (μ.nonneg a)
    have h1 := μ.sum_eq_one
    simp [hzero] at h1
  set E := ∑ a ∈ S, μ.p a * f a
  have hE_pos : 0 < E := by
    obtain ⟨a0, ha0⟩ := hS_ne
    have hpa0 : 0 < μ.p a0 := (Finset.mem_filter.1 ha0).2
    calc
      0 < μ.p a0 * f a0 := mul_pos hpa0 (hf_pos a0 hpa0)
      _ ≤ ∑ a ∈ S, μ.p a * f a :=
        Finset.single_le_sum (fun a ha => mul_nonneg (μ.nonneg a) (hf_pos a (Finset.mem_filter.1 ha).2).le) ha0
  have hsum_p : ∑ a ∈ S, μ.p a = 1 := by
    rw [← μ.sum_eq_one]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro a _ ha
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
    exact le_antisymm ha (μ.nonneg a)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln : (∑ a ∈ S, μ.p a * Real.log (f a)) ≤ Real.log E := by
    have hdiff : (∑ a ∈ S, μ.p a * Real.log (f a)) - Real.log E =
        ∑ a ∈ S, μ.p a * Real.log (f a / E) := by
      have hterm : ∀ a ∈ S, μ.p a * Real.log (f a / E) = μ.p a * Real.log (f a) - μ.p a * Real.log E := by
        intro a ha
        have hfa : 0 < f a := hf_pos a (Finset.mem_filter.1 ha).2
        rw [Real.log_div hfa.ne' hE_pos.ne']
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_p, one_mul]
    have hle : (∑ a ∈ S, μ.p a * Real.log (f a / E)) ≤ 0 := by
      calc
        ∑ a ∈ S, μ.p a * Real.log (f a / E)
            ≤ ∑ a ∈ S, μ.p a * (f a / E - 1) := by
              apply Finset.sum_le_sum; intro a ha
              have hpa : 0 < μ.p a := (Finset.mem_filter.1 ha).2
              exact mul_le_mul_of_nonneg_left
                (Real.log_le_sub_one_of_pos (div_pos (hf_pos a hpa) hE_pos)) hpa.le
        _ = (∑ a ∈ S, μ.p a * f a) / E - ∑ a ∈ S, μ.p a := by
              simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, mul_div_assoc', ← Finset.sum_div]
        _ = E / E - 1 := by rw [hsum_p]
        _ = 0 := by rw [div_self hE_pos.ne', sub_self]
    linarith
  simp only [Real.logb, ← mul_div_assoc, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right hln hlog2.le

/-- Support-size upper bound on entropy: if `μ` is supported on `S`, then `H(μ) ≤ log₂ |S|`. -/
theorem H_le_logb_card_support (μ : FinDist α) (S : Finset α)
    (hsupp : ∀ a, 0 < μ.p a → a ∈ S) :
    H μ ≤ Real.logb 2 (S.card : ℝ) := by
  have hS_pos : 0 < S.card := by
    by_contra h0
    simp only [not_lt, Nat.le_zero, Finset.card_eq_zero] at h0
    have hz : ∀ a, μ.p a = 0 := by
      intro a
      by_contra hne
      have hpos : 0 < μ.p a := lt_of_le_of_ne (μ.nonneg a) (Ne.symm hne)
      have := hsupp a hpos
      simp [h0] at this
    have h1 := μ.sum_eq_one
    simp [hz] at h1
  have hS_rpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS_pos
  have hH_eq : H μ = ∑ a ∈ Finset.univ.filter (fun a => 0 < μ.p a), μ.p a * Real.logb 2 ((μ.p a)⁻¹) := by
    unfold H
    symm
    calc
      ∑ a ∈ Finset.univ.filter (fun a => 0 < μ.p a), μ.p a * Real.logb 2 (μ.p a)⁻¹
          = ∑ a ∈ Finset.univ.filter (fun a => 0 < μ.p a), hTerm (μ.p a) := by
            apply Finset.sum_congr rfl; intro a _
            unfold hTerm; rw [Real.logb_inv]; ring
      _ = ∑ a : α, hTerm (μ.p a) := by
            apply Finset.sum_subset (Finset.filter_subset _ _)
            intro a _ ha
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
            rw [le_antisymm ha (μ.nonneg a), hTerm_zero]
  rw [hH_eq]
  calc
    ∑ a ∈ Finset.univ.filter (fun a => 0 < μ.p a), μ.p a * Real.logb 2 (μ.p a)⁻¹
        ≤ Real.logb 2 (∑ a ∈ Finset.univ.filter (fun a => 0 < μ.p a), μ.p a * (μ.p a)⁻¹) :=
          jensen_logb μ (fun a => (μ.p a)⁻¹) (fun a ha => inv_pos.2 ha)
    _ ≤ Real.logb 2 (S.card : ℝ) := by
          have hsum_eq : (∑ a ∈ Finset.univ.filter (fun a => 0 < μ.p a), μ.p a * (μ.p a)⁻¹) =
              ((Finset.univ.filter (fun a => 0 < μ.p a)).card : ℝ) := by
            calc
              ∑ a ∈ Finset.univ.filter (fun a => 0 < μ.p a), μ.p a * (μ.p a)⁻¹
                  = ∑ _a ∈ Finset.univ.filter (fun a => 0 < μ.p a), (1 : ℝ) := by
                    apply Finset.sum_congr rfl; intro a ha
                    exact mul_inv_cancel₀ (Finset.mem_filter.1 ha).2.ne'
              _ = ((Finset.univ.filter (fun a => 0 < μ.p a)).card : ℝ) := by simp
          rw [hsum_eq]
          have hpos_card : 0 < (Finset.univ.filter (fun a => 0 < μ.p a)).card := by
            by_contra h0
            simp only [not_lt, Nat.le_zero, Finset.card_eq_zero] at h0
            have hz : ∀ a, μ.p a = 0 := by
              intro a
              have ha : a ∉ Finset.univ.filter (fun a => 0 < μ.p a) := by simp [h0]
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
              exact le_antisymm ha (μ.nonneg a)
            have h1 := μ.sum_eq_one
            simp [hz] at h1
          apply Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hpos_card)
          exact_mod_cast Finset.card_le_card (fun a ha => hsupp a (Finset.mem_filter.1 ha).2)

theorem H_le_logb_card (μ : FinDist α) : H μ ≤ Real.logb 2 (Fintype.card α : ℝ) := by
  simpa using H_le_logb_card_support μ Finset.univ (fun _ _ => Finset.mem_univ _)

theorem H_uniform (α : Type*) [Fintype α] [Nonempty α] :
    H (FinDist.uniform α) = Real.logb 2 (Fintype.card α : ℝ) := by
  unfold H FinDist.uniform hTerm
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.logb_inv]
  have hne : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  field_simp [hne]

theorem H_mapEquiv (μ : FinDist α) (e : α ≃ β) : H (μ.mapEquiv e) = H μ := by
  unfold H FinDist.mapEquiv
  exact Equiv.sum_comp e.symm (fun a => hTerm (μ.p a))

theorem H_swap (μ : FinDist (α × β)) : H μ.swap = H μ :=
  H_mapEquiv μ (Equiv.prodComm α β)

theorem H_prod (μ : FinDist α) (ν : FinDist β) : H (μ.prod ν) = H μ + H ν := by
  unfold H FinDist.prod
  simp_rw [hTerm_eq_negMulLog, Real.negMulLog_mul, add_div]
  rw [Fintype.sum_prod_type]
  dsimp only
  have hrow : ∀ a : α,
      (∑ b : β, (ν.p b * Real.negMulLog (μ.p a) / Real.log 2 + μ.p a * Real.negMulLog (ν.p b) / Real.log 2)) =
      Real.negMulLog (μ.p a) / Real.log 2 + μ.p a * ∑ b : β, Real.negMulLog (ν.p b) / Real.log 2 := by
    intro a
    rw [Finset.sum_add_distrib]
    have h1 : (∑ b : β, ν.p b * Real.negMulLog (μ.p a) / Real.log 2) = Real.negMulLog (μ.p a) / Real.log 2 := by
      simp_rw [mul_div_assoc, ← Finset.sum_mul, ν.sum_eq_one, one_mul]
    have h2 : (∑ b : β, μ.p a * Real.negMulLog (ν.p b) / Real.log 2) =
        μ.p a * ∑ b : β, Real.negMulLog (ν.p b) / Real.log 2 := by
      simp_rw [mul_div_assoc, ← Finset.mul_sum]
    rw [h1, h2]
  rw [Finset.sum_congr rfl (fun a _ => hrow a), Finset.sum_add_distrib, ← Finset.sum_mul,
    μ.sum_eq_one, one_mul]

theorem H_le_logb_card_univ (μ : FinDist α) : H μ ≤ Real.logb 2 (Fintype.card α : ℝ) :=
  H_le_logb_card μ

/-- Subadditivity of entropy: `H(X, Y) ≤ H(X) + H(Y)`. -/
theorem H_le_H_fst_add_H_snd (μ : FinDist (α × β)) : H μ ≤ H μ.fst + H μ.snd := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let q : α × β → ℝ := fun x => μ.fst.p x.1 * μ.snd.p x.2
  have hq_nn : ∀ x, 0 ≤ q x := fun x => mul_nonneg (μ.fst.nonneg x.1) (μ.snd.nonneg x.2)
  have hq_pos : ∀ x, 0 < μ.p x → 0 < q x := by
    intro ⟨a, b⟩ hab
    have h1 : 0 < μ.fst.p a := lt_of_lt_of_le hab
      (Finset.single_le_sum (fun b' _ => μ.nonneg (a, b')) (Finset.mem_univ b))
    have h2 : 0 < μ.snd.p b := lt_of_lt_of_le hab
      (Finset.single_le_sum (fun a' _ => μ.nonneg (a', b)) (Finset.mem_univ a))
    exact mul_pos h1 h2
  have hq_sum : ∑ x : α × β, q x = 1 := (μ.fst.prod μ.snd).sum_eq_one
  have hgibbs := gibbs_log_ineq μ q hq_nn hq_pos
  rw [hq_sum, sub_self] at hgibbs
  -- Rewrite `∑_{p > 0} p(a,b) ln (p_X(a) p_Y(b) / p(a,b))` as `(H(X,Y) - H(X) - H(Y)) * ln 2`.
  have hident :
      (∑ x ∈ Finset.univ.filter (fun x : α × β => 0 < μ.p x), μ.p x * Real.log (q x / μ.p x)) =
        (H μ - H μ.fst - H μ.snd) * Real.log 2 := by
    have hterm : ∀ x ∈ Finset.univ.filter (fun x : α × β => 0 < μ.p x),
        μ.p x * Real.log (q x / μ.p x) =
          Real.negMulLog (μ.p x) + μ.p x * Real.log (μ.fst.p x.1) + μ.p x * Real.log (μ.snd.p x.2) := by
      intro ⟨a, b⟩ hx
      have hp : 0 < μ.p (a, b) := (Finset.mem_filter.1 hx).2
      have h1 : 0 < μ.fst.p a := lt_of_lt_of_le hp
        (Finset.single_le_sum (fun b' _ => μ.nonneg (a, b')) (Finset.mem_univ b))
      have h2 : 0 < μ.snd.p b := lt_of_lt_of_le hp
        (Finset.single_le_sum (fun a' _ => μ.nonneg (a', b)) (Finset.mem_univ a))
      dsimp only [q, Real.negMulLog]
      rw [Real.log_div (mul_pos h1 h2).ne' hp.ne', Real.log_mul h1.ne' h2.ne']
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hs1 : (∑ x ∈ Finset.univ.filter (fun x : α × β => 0 < μ.p x), Real.negMulLog (μ.p x)) =
        H μ * Real.log 2 := by
      unfold H
      simp_rw [hTerm_eq_negMulLog, ← Finset.sum_div, div_mul_cancel₀ _ hlog2.ne']
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro x _ hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
      rw [le_antisymm hx (μ.nonneg x), Real.negMulLog_zero]
    have hs2 : (∑ x ∈ Finset.univ.filter (fun x : α × β => 0 < μ.p x),
        μ.p x * Real.log (μ.fst.p x.1)) = -(H μ.fst * Real.log 2) := by
      have hsub :
          (∑ x ∈ Finset.univ.filter (fun x : α × β => 0 < μ.p x), μ.p x * Real.log (μ.fst.p x.1)) =
          ∑ x : α × β, μ.p x * Real.log (μ.fst.p x.1) := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro x _ hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
        rw [le_antisymm hx (μ.nonneg x), zero_mul]
      rw [hsub, Fintype.sum_prod_type]
      simp_rw [← Finset.sum_mul]
      unfold H
      simp_rw [hTerm_eq_negMulLog, ← Finset.sum_div, div_mul_cancel₀ _ hlog2.ne',
        ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro a _
      unfold FinDist.fst Real.negMulLog
      ring
    have hs3 : (∑ x ∈ Finset.univ.filter (fun x : α × β => 0 < μ.p x),
        μ.p x * Real.log (μ.snd.p x.2)) = -(H μ.snd * Real.log 2) := by
      have hsub :
          (∑ x ∈ Finset.univ.filter (fun x : α × β => 0 < μ.p x), μ.p x * Real.log (μ.snd.p x.2)) =
          ∑ x : α × β, μ.p x * Real.log (μ.snd.p x.2) := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro x _ hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
        rw [le_antisymm hx (μ.nonneg x), zero_mul]
      rw [hsub, Fintype.sum_prod_type_right]
      simp_rw [← Finset.sum_mul]
      unfold H
      simp_rw [hTerm_eq_negMulLog, ← Finset.sum_div, div_mul_cancel₀ _ hlog2.ne',
        ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro b _
      unfold FinDist.snd Real.negMulLog
      ring
    rw [hs1, hs2, hs3]
    ring
  rw [hident] at hgibbs
  have hle : H μ - H μ.fst - H μ.snd ≤ 0 := nonpos_of_mul_nonpos_left hgibbs hlog2
  linarith

theorem MI_nonneg (μ : FinDist (α × β)) : 0 ≤ MI μ := by
  unfold MI
  linarith [H_le_H_fst_add_H_snd μ]

/-- Exact fiber formula for conditional entropy:
`H(X | Y) = ∑_{y : p_Y(y) > 0} p_Y(y) * H(X | Y = y)`. -/
theorem Hcond_eq_sum_condGivenSnd (μ : FinDist (α × β)) :
    Hcond μ =
      ∑ b : β, if h : 0 < μ.snd.p b then μ.snd.p b * H (μ.condGivenSnd b h) else 0 := by
  unfold Hcond H
  rw [Fintype.sum_prod_type_right, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro b _
  by_cases hb : 0 < μ.snd.p b
  · rw [dif_pos hb]
    unfold FinDist.condGivenSnd hTerm
    rw [Finset.mul_sum]
    have hterm : ∀ a : α,
        μ.snd.p b * -(μ.p (a, b) / μ.snd.p b * Real.logb 2 (μ.p (a, b) / μ.snd.p b)) =
          -(μ.p (a, b) * Real.logb 2 (μ.p (a, b))) + μ.p (a, b) * Real.logb 2 (μ.snd.p b) := by
      intro a
      by_cases hab : μ.p (a, b) = 0
      · simp [hab]
      · rw [Real.logb_div hab hb.ne']
        field_simp [hb.ne']
        ring
    rw [Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_add_distrib, ← Finset.sum_mul]
    change _ = _ + μ.snd.p b * Real.logb 2 (μ.snd.p b)
    ring
  · rw [dif_neg hb]
    have hb0 : μ.snd.p b = 0 := le_antisymm (not_lt.1 hb) (μ.snd.nonneg b)
    have hall : ∀ a : α, μ.p (a, b) = 0 := by
      intro a
      have hle : μ.p (a, b) ≤ μ.snd.p b :=
        Finset.single_le_sum (fun a' _ => μ.nonneg (a', b)) (Finset.mem_univ a)
      linarith [μ.nonneg (a, b)]
    simp [hb0, hall]

theorem Hcond_nonneg (μ : FinDist (α × β)) : 0 ≤ Hcond μ := by
  rw [Hcond_eq_sum_condGivenSnd]
  apply Finset.sum_nonneg; intro b _
  split_ifs with hb
  · exact mul_nonneg hb.le (H_nonneg _)
  · exact le_rfl

theorem Hcond_le_H_fst (μ : FinDist (α × β)) : Hcond μ ≤ H μ.fst := by
  unfold Hcond
  linarith [H_le_H_fst_add_H_snd μ]

theorem H_fst_le_H (μ : FinDist (α × β)) : H μ.fst ≤ H μ := by
  have := Hcond_nonneg μ.swap
  unfold Hcond at this
  rw [H_swap] at this
  have hsnd : μ.swap.snd = μ.fst := by
    cases μ; simp [FinDist.swap, FinDist.mapEquiv, FinDist.snd, FinDist.fst]
  rw [hsnd] at this
  linarith

theorem H_snd_le_H (μ : FinDist (α × β)) : H μ.snd ≤ H μ := by
  have h := Hcond_nonneg μ
  unfold Hcond at h
  linarith

/-- Adding a deterministic function `f(X)` does not change entropy: `H(X, f(X)) = H(X)`. -/
theorem H_pair_det [DecidableEq α] [DecidableEq β] (μ : FinDist α) (f : α → β) :
    H (μ.map (fun a => (a, f a))) = H μ := by
  unfold H FinDist.map
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro a _
  have h1 : ∀ b : β,
      hTerm (∑ a' ∈ Finset.univ.filter (fun a' : α => (a', f a') = (a, b)), μ.p a') =
        if b = f a then hTerm (μ.p a) else 0 := by
    intro b
    by_cases hbf : b = f a
    · subst hbf
      have hfilt : Finset.univ.filter (fun a' : α => (a', f a') = (a, f a)) = {a} := by
        ext a'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.mem_singleton]
        exact ⟨fun h => h.1, fun h => ⟨h, congrArg f h⟩⟩
      rw [hfilt, Finset.sum_singleton, if_pos rfl]
    · have hfilt : Finset.univ.filter (fun a' : α => (a', f a') = (a, b)) = ∅ := by
        ext a'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, Finset.notMem_empty,
          iff_false, not_and]
        intro ha'; subst ha'; exact Ne.symm hbf
      rw [hfilt, Finset.sum_empty, hTerm_zero, if_neg hbf]
  simp_rw [h1]
  simp

/-- Deterministic maps cannot increase entropy: `H(f(X)) ≤ H(X)`. -/
theorem H_map_le [DecidableEq α] [DecidableEq β] (μ : FinDist α) (f : α → β) :
    H (μ.map f) ≤ H μ := by
  rw [← H_pair_det μ f]
  have hsnd : (μ.map (fun a => (a, f a))).snd = μ.map f := by
    rw [← FinDist.map_snd_eq_snd, FinDist.map_map]
    rfl
  rw [← hsnd]
  exact H_snd_le_H _

/-- If `Y` is a deterministic function of `X` on the support of `μ`, then `H(Y | X) = 0`. -/
theorem Hcond_det_eq_zero [DecidableEq α] [DecidableEq β] (μ : FinDist α) (f : α → β) :
    Hcond (μ.map (fun a => (f a, a))) = 0 := by
  unfold Hcond
  have hsnd : (μ.map (fun a => (f a, a))).snd = μ := by
    ext a
    simp only [FinDist.snd, FinDist.map, Finset.sum_filter]
    rw [Finset.sum_comm]
    have h1 : ∀ a' : α, (∑ b : β, if (f a', a') = (b, a) then μ.p a' else 0) =
        if a' = a then μ.p a' else 0 := by
      intro a'
      by_cases ha : a' = a
      · subst ha; simp
      · simp [ha]
    simp_rw [h1]
    simp
  have hsw : (μ.map (fun a => (f a, a))).swap = μ.map (fun a => (a, f a)) := by
    rw [FinDist.swap, ← FinDist.map_equiv_eq_mapEquiv, FinDist.map_map]
    rfl
  rw [← H_swap, hsw, H_pair_det, hsnd, sub_self]

/-- Marginalizing out the second component of the first pair in `((α × β) × γ)`. -/
def FinDist.dropSnd (μ : FinDist ((α × β) × γ)) : FinDist (α × γ) where
  p x := ∑ b : β, μ.p ((x.1, b), x.2)
  nonneg x := Finset.sum_nonneg (fun b _ => μ.nonneg _)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    have h1 : (∑ a : α, ∑ c : γ, ∑ b : β, μ.p ((a, b), c)) =
        ∑ a : α, ∑ b : β, ∑ c : γ, μ.p ((a, b), c) := by
      apply Finset.sum_congr rfl; intro a _
      exact Finset.sum_comm
    rw [h1]
    simpa [Fintype.sum_prod_type] using μ.sum_eq_one

/-- Marginalizing out the first component of the first pair in `((α × β) × γ)`. -/
def FinDist.dropFst (μ : FinDist ((α × β) × γ)) : FinDist (β × γ) where
  p x := ∑ a : α, μ.p ((a, x.1), x.2)
  nonneg x := Finset.sum_nonneg (fun a _ => μ.nonneg _)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    have h1 : (∑ b : β, ∑ c : γ, ∑ a : α, μ.p ((a, b), c)) =
        ∑ b : β, ∑ a : α, ∑ c : γ, μ.p ((a, b), c) := by
      apply Finset.sum_congr rfl; intro b _
      exact Finset.sum_comm
    rw [h1, Finset.sum_comm]
    simpa [Fintype.sum_prod_type] using μ.sum_eq_one

theorem FinDist.dropSnd_snd (μ : FinDist ((α × β) × γ)) : μ.dropSnd.snd = μ.snd := by
  ext c
  simp [FinDist.dropSnd, FinDist.snd, Fintype.sum_prod_type]

theorem FinDist.dropFst_snd (μ : FinDist ((α × β) × γ)) : μ.dropFst.snd = μ.snd := by
  ext c
  simp [FinDist.dropFst, FinDist.snd, Fintype.sum_prod_type_right]

theorem FinDist.dropSnd_fst (μ : FinDist ((α × β) × γ)) : μ.dropSnd.fst = μ.fst.fst := by
  ext a
  simp only [FinDist.dropSnd, FinDist.fst]
  exact Finset.sum_comm

theorem FinDist.dropFst_fst (μ : FinDist ((α × β) × γ)) : μ.dropFst.fst = μ.fst.snd := by
  ext b
  simp only [FinDist.dropFst, FinDist.fst, FinDist.snd]
  exact Finset.sum_comm

/-- Conditional subadditivity: `H(X, Y | Z) ≤ H(X | Z) + H(Y | Z)`. -/
theorem Hcond_pair_le_add (μ : FinDist ((α × β) × γ)) :
    Hcond μ ≤ Hcond μ.dropSnd + Hcond μ.dropFst := by
  rw [Hcond_eq_sum_condGivenSnd μ, Hcond_eq_sum_condGivenSnd μ.dropSnd,
    Hcond_eq_sum_condGivenSnd μ.dropFst, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro c _
  have hs1 : μ.dropSnd.snd.p c = μ.snd.p c := congrFun (congrArg FinDist.p μ.dropSnd_snd) c
  have hs2 : μ.dropFst.snd.p c = μ.snd.p c := congrFun (congrArg FinDist.p μ.dropFst_snd) c
  by_cases hc : 0 < μ.snd.p c
  · have hc1 : 0 < μ.dropSnd.snd.p c := hs1 ▸ hc
    have hc2 : 0 < μ.dropFst.snd.p c := hs2 ▸ hc
    rw [dif_pos hc, dif_pos hc1, dif_pos hc2, hs1, hs2, ← mul_add]
    have hcond1 : μ.dropSnd.condGivenSnd c hc1 = (μ.condGivenSnd c hc).fst := by
      ext a
      dsimp only [FinDist.condGivenSnd, FinDist.fst]
      rw [hs1]
      dsimp only [FinDist.dropSnd]
      rw [Finset.sum_div]
    have hcond2 : μ.dropFst.condGivenSnd c hc2 = (μ.condGivenSnd c hc).snd := by
      ext b
      dsimp only [FinDist.condGivenSnd]
      rw [hs2]
      dsimp only [FinDist.snd, FinDist.dropFst]
      rw [Finset.sum_div]
    rw [hcond1, hcond2]
    exact mul_le_mul_of_nonneg_left (H_le_H_fst_add_H_snd (μ.condGivenSnd c hc)) hc.le
  · have hc1 : ¬ 0 < μ.dropSnd.snd.p c := hs1 ▸ hc
    have hc2 : ¬ 0 < μ.dropFst.snd.p c := hs2 ▸ hc
    rw [dif_neg hc, dif_neg hc1, dif_neg hc2, add_zero]

/-- Conditioning reduces entropy: `H(X | Y, Z) ≤ H(X | Z)`. -/
theorem Hcond_le_of_more_cond (μ : FinDist (α × β × γ)) :
    Hcond μ ≤ Hcond (μ.mapEquiv (Equiv.prodAssoc α β γ).symm).dropSnd := by
  let μ' : FinDist ((α × β) × γ) := μ.mapEquiv (Equiv.prodAssoc α β γ).symm
  have hH : H μ = H μ' := (H_mapEquiv μ (Equiv.prodAssoc α β γ).symm).symm
  have hsnd : μ'.dropFst = μ.snd := by
    ext ⟨b, c⟩
    rfl
  have hsub := Hcond_pair_le_add μ'
  have hds := μ'.dropFst_snd
  unfold Hcond at hsub ⊢
  rw [hH, ← hsnd]
  rw [hds] at hsub
  linarith

/-- Map-form of conditioning reduces entropy: `H(f(D) | g(D), h(D)) ≤ H(f(D) | h(D))`. -/
theorem Hcond_map_le_of_more_cond [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
    (ν : FinDist δ) (f : δ → α) (g : δ → β) (h : δ → γ) :
    Hcond (ν.map (fun d => (f d, (g d, h d)))) ≤ Hcond (ν.map (fun d => (f d, h d))) := by
  have h1 := Hcond_le_of_more_cond (ν.map (fun d => (f d, (g d, h d))))
  have heq : ((ν.map (fun d => (f d, (g d, h d)))).mapEquiv
      (Equiv.prodAssoc α β γ).symm).dropSnd = ν.map (fun d => (f d, h d)) := by
    ext ⟨a, c⟩
    simp only [FinDist.dropSnd, FinDist.mapEquiv, FinDist.map, Equiv.prodAssoc_apply]
    have hbij :
        (∑ b : β, ∑ d ∈ Finset.univ.filter (fun d : δ => (f d, (g d, h d)) = (a, (b, c))), ν.p d) =
        ∑ d ∈ Finset.univ.filter (fun d : δ => (f d, h d) = (a, c)), ν.p d := by
      rw [← Finset.sum_biUnion]
      · congr 1
        ext d
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Prod.mk.injEq]
        constructor
        · rintro ⟨_, ha, _, hc⟩; exact ⟨ha, hc⟩
        · rintro ⟨ha, hc⟩; exact ⟨g d, ha, rfl, hc⟩
      · intro b₁ _ b₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro d hd1 hd2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hd1 hd2
        exact hne (hd1.2.1.symm.trans hd2.2.1)
    exact hbij
  rw [heq] at h1
  exact h1

/-- Conditioning on a deterministic function of `Y` cannot decrease conditional entropy:
`H(X | Y) ≤ H(X | f(Y))`. -/
theorem Hcond_le_Hcond_map [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : FinDist (α × β)) (f : β → γ) :
    Hcond μ ≤ Hcond (μ.map (fun x => (x.1, f x.2))) := by
  let ν : FinDist (α × β × γ) := μ.map (fun x => (x.1, (x.2, f x.2)))
  have hν_eq : Hcond ν = Hcond μ := by
    unfold Hcond
    have hH1 : H ν = H μ := by
      have hmap : ν = (μ.map (fun x => (x, f x.2))).mapEquiv (Equiv.prodAssoc α β γ) := by
        rw [← FinDist.map_equiv_eq_mapEquiv, FinDist.map_map]
        rfl
      rw [hmap, H_mapEquiv, H_pair_det]
    have hH2 : H ν.snd = H μ.snd := by
      have hsnd : ν.snd = μ.snd.map (fun b => (b, f b)) := by
        rw [← FinDist.map_snd_eq_snd, ← FinDist.map_snd_eq_snd, FinDist.map_map, FinDist.map_map]
        rfl
      rw [hsnd, H_pair_det]
    rw [hH1, hH2]
  rw [← hν_eq]
  exact Hcond_map_le_of_more_cond μ Prod.fst Prod.snd (fun x => f x.2)

theorem MI_swap (μ : FinDist (α × β)) : MI μ.swap = MI μ := by
  unfold MI
  have hf : μ.swap.fst = μ.snd := by ext b; rfl
  have hs : μ.swap.snd = μ.fst := by ext a; rfl
  rw [hf, hs, H_swap]
  ring

theorem MI_eq_H_fst_sub_Hcond (μ : FinDist (α × β)) : MI μ = H μ.fst - Hcond μ := by
  unfold MI Hcond; ring

/-- Data processing inequality on the second argument: `I(X; f(Y)) ≤ I(X; Y)`. -/
theorem MI_map_snd_le [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (μ : FinDist (α × β)) (f : β → γ) :
    MI (μ.map (fun x => (x.1, f x.2))) ≤ MI μ := by
  rw [MI_eq_H_fst_sub_Hcond, MI_eq_H_fst_sub_Hcond]
  have hfst : (μ.map (fun x => (x.1, f x.2))).fst = μ.fst := by
    rw [← FinDist.map_fst_eq_fst, ← FinDist.map_fst_eq_fst, FinDist.map_map]
    rfl
  rw [hfst]
  linarith [Hcond_le_Hcond_map μ f]

/-- Independent-messages mutual information bound:
if `M₁, M₂` are independent (i.e. `μ.fst = μA.prod μB`), then
`I(M₁; G) + I(M₂; G) ≤ H(G)`. -/
theorem MI_indep_pair_add_le (μ : FinDist ((α × β) × γ)) (μA : FinDist α) (μB : FinDist β)
    (hind : μ.fst = μA.prod μB) :
    MI μ.dropSnd + MI μ.dropFst ≤ H μ.snd := by
  rw [MI_eq_H_fst_sub_Hcond, MI_eq_H_fst_sub_Hcond, μ.dropSnd_fst, μ.dropFst_fst, hind]
  have hfstA : (μA.prod μB).fst = μA := by
    ext a
    simp [FinDist.prod, FinDist.fst, ← Finset.mul_sum, μB.sum_eq_one]
  have hsndB : (μA.prod μB).snd = μB := by
    ext b
    simp [FinDist.prod, FinDist.snd, ← Finset.sum_mul, μA.sum_eq_one]
  rw [hfstA, hsndB]
  have hprod : H μA + H μB = H μ.fst := by rw [hind, H_prod]
  have hsub := Hcond_pair_le_add μ
  have hMI_le : H μ.fst - Hcond μ ≤ H μ.snd := by
    have hnn := Hcond_nonneg μ.swap
    unfold Hcond at hnn ⊢
    rw [H_swap] at hnn
    have hs : μ.swap.snd = μ.fst := by ext x; rfl
    rw [hs] at hnn
    linarith
  linarith

/-- Product distribution over a finite index type `ι`. -/
def FinDist.pi {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*} [∀ i, Fintype (β i)]
    (q : ∀ i, FinDist (β i)) : FinDist (∀ i, β i) where
  p f := ∏ i : ι, (q i).p (f i)
  nonneg f := Finset.prod_nonneg (fun i _ => (q i).nonneg (f i))
  sum_eq_one := by
    rw [← Fintype.prod_sum (fun i b => (q i).p b)]
    exact Finset.prod_eq_one (fun i _ => (q i).sum_eq_one)

/-- Coordinate marginal of `FinDist.pi`: evaluating at `i₀` has law `q i₀`. -/
theorem FinDist.pi_eval_margin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (q : ∀ i, FinDist (β i)) (i₀ : ι) (b₀ : β i₀) :
    (∑ f ∈ Finset.univ.filter (fun f : ∀ i, β i => f i₀ = b₀), (FinDist.pi q).p f) =
      (q i₀).p b₀ := by
  let rest := {i : ι // i ≠ i₀}
  let e : (∀ i : rest, β i.1) ≃ {f : ∀ i, β i // f i₀ = b₀} :=
    { toFun := fun g =>
        ⟨fun i => if h : i = i₀ then h ▸ b₀ else g ⟨i, h⟩, by simp⟩
      invFun := fun f i => f.1 i.1
      left_inv := fun g => by
        funext ⟨i, hi⟩
        simp [hi]
      right_inv := fun ⟨f, hf⟩ => by
        apply Subtype.ext
        funext i
        by_cases h : i = i₀
        · subst h; simp [hf]
        · simp [h] }
  have hsum :
      (∑ f ∈ Finset.univ.filter (fun f : ∀ i, β i => f i₀ = b₀), (FinDist.pi q).p f) =
      ∑ f : {f : ∀ i, β i // f i₀ = b₀}, (FinDist.pi q).p f.1 := by
    exact Finset.sum_subtype (Finset.univ.filter (fun f : ∀ i, β i => f i₀ = b₀))
      (p := fun f : ∀ i, β i => f i₀ = b₀) (fun f => by simp) (fun f => (FinDist.pi q).p f)
  rw [hsum, ← Equiv.sum_comp e]
  have hterm : ∀ g : ∀ i : rest, β i.1,
      (FinDist.pi q).p (e g).1 = (q i₀).p b₀ * ∏ i : rest, (q i.1).p (g i) := by
    intro g
    unfold FinDist.pi
    dsimp only
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have h0 : (e g).1 i₀ = b₀ := (e g).2
    rw [h0]
    congr 1
    rw [Finset.prod_subtype (Finset.univ.erase i₀) (p := fun i : ι => i ≠ i₀) (fun i => by simp)]
    apply Finset.prod_congr rfl; intro ⟨i, hi⟩ _
    simp [e, hi]
  simp_rw [hterm, ← Finset.mul_sum, ← Fintype.prod_sum (fun (i : rest) b => (q i.1).p b)]
  simp [(fun i : rest => (q i.1).sum_eq_one)]

/-- Product of identical distributions on `Fin n → α`. -/
def FinDist.uniformPi (ι α : Type*) [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α] :
    FinDist (ι → α) :=
  FinDist.uniform (ι → α)

theorem FinDist.uniformPi_eq_pi (ι α : Type*) [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α] :
    FinDist.uniform (ι → α) = FinDist.pi (fun _ : ι => FinDist.uniform α) := by
  ext f
  simp [FinDist.uniform, FinDist.pi, Fintype.card_fun]

/-- **Sharp Fano's inequality** for any finite joint distribution `μ : FinDist (α × β)` and
deterministic decoder `g : β → α`:
`H(X | Y) ≤ h₂(p_err) + p_err * log₂ |α|`. -/
theorem fano_ineq [DecidableEq α] [DecidableEq β] (μ : FinDist (α × β)) (g : β → α) :
    let p_err : ℝ := ∑ x : α × β, if g x.2 ≠ x.1 then μ.p x else 0
    Hcond μ ≤ h2 p_err + p_err * Real.logb 2 (Fintype.card α : ℝ) := by
  intro p_err
  let err : α × β → Bool := fun x => decide (g x.2 ≠ x.1)
  -- Error-indicator marginal distribution `μE` on `Bool`.
  let μE : FinDist Bool := μ.map err
  have hμE_true : μE.p true = p_err := by
    simp only [μE, FinDist.map, p_err, err]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro x _
    by_cases h : g x.2 ≠ x.1 <;> simp [h]
  have hμE_false : μE.p false = 1 - p_err := by
    have hsum := μE.sum_eq_one
    rw [Fintype.sum_bool, hμE_true] at hsum
    linarith
  have hH_E : H μE = h2 p_err := by
    unfold H h2
    rw [Fintype.sum_bool, hμE_true, hμE_false]
  -- Joint law `ν` of `(X, (E, Y))` on `α × (Bool × β)`.
  let ν : FinDist (α × Bool × β) := μ.map (fun x => (x.1, (err x, x.2)))
  -- Joint law `μEY` of `(E, Y)` on `Bool × β`.
  let μEY : FinDist (Bool × β) := μ.map (fun x => (err x, x.2))
  have hν_snd : ν.snd = μEY := by
    rw [← FinDist.map_snd_eq_snd, FinDist.map_map]
    rfl
  have hEY_fst : μEY.fst = μE := by
    rw [← FinDist.map_fst_eq_fst, FinDist.map_map]
    rfl
  have hEY_snd : μEY.snd = μ.snd := by
    rw [← FinDist.map_snd_eq_snd, FinDist.map_map]
    exact FinDist.map_snd_eq_snd μ
  -- Adding deterministic `err` leaves `H(X, Y)` unchanged: `H ν = H μ`.
  have hHν : H ν = H μ := by
    let ePerm : (α × β) × Bool ≃ α × Bool × β :=
      { toFun := fun x => (x.1.1, (x.2, x.1.2))
        invFun := fun x => ((x.1, x.2.2), x.2.1)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hmap : ν = (μ.map (fun x => (x, err x))).mapEquiv ePerm := by
      rw [← FinDist.map_equiv_eq_mapEquiv, FinDist.map_map]
      rfl
    rw [hmap, H_mapEquiv, H_pair_det]
  -- Chain rule: `H(X | Y) = H(E | Y) + H(X | E, Y)`.
  have hchain : Hcond μ = Hcond μEY + Hcond ν := by
    unfold Hcond
    rw [hHν, hν_snd, hEY_snd]
    ring
  -- Step 1: `H(E | Y) ≤ H(E) = h2 p_err`.
  have h1 : Hcond μEY ≤ h2 p_err := by
    calc Hcond μEY ≤ H μEY.fst := Hcond_le_H_fst μEY
      _ = h2 p_err := by rw [hEY_fst, hH_E]
  -- Step 2: `H(X | E, Y) ≤ p_err * log₂ |α|`.
  have h2_bound : Hcond ν ≤ p_err * Real.logb 2 (Fintype.card α : ℝ) := by
    rw [Hcond_eq_sum_condGivenSnd ν, Fintype.sum_prod_type, Fintype.sum_bool]
    -- On `E = false`, every supported `a` satisfies `a = g b`, so conditional entropy = 0.
    have hfalse :
        (∑ b : β, if h : 0 < ν.snd.p (false, b)
          then ν.snd.p (false, b) * H (ν.condGivenSnd (false, b) h) else 0) ≤ 0 := by
      apply Finset.sum_nonpos; intro b _
      split_ifs with hb
      · have hle0 : H (ν.condGivenSnd (false, b) hb) ≤ 0 := by
          have hsupp : ∀ a : α, 0 < (ν.condGivenSnd (false, b) hb).p a → a ∈ ({g b} : Finset α) := by
            intro a ha
            simp only [FinDist.condGivenSnd] at ha
            have hnum : 0 < ν.p (a, (false, b)) := (div_pos_iff_of_pos_right hb).1 ha
            simp only [ν, FinDist.map] at hnum
            have hne : (Finset.univ.filter (fun x : α × β => (x.1, (err x, x.2)) = (a, (false, b)))).Nonempty := by
              by_contra hemp
              rw [Finset.not_nonempty_iff_eq_empty] at hemp
              rw [hemp, Finset.sum_empty] at hnum
              exact lt_irrefl 0 hnum
            rcases hne with ⟨x, hx⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq, err] at hx
            rcases hx with ⟨hx1, hxerr, hx2⟩
            rw [hx1, hx2] at hxerr
            simp only [decide_eq_false_iff_not, ne_eq, not_not] at hxerr
            simp [hxerr]
          have hlog := H_le_logb_card_support (ν.condGivenSnd (false, b) hb) {g b} hsupp
          simpa using hlog
        exact mul_nonpos_of_nonneg_of_nonpos hb.le hle0
      · exact le_rfl
    -- On `E = true`, each conditional entropy is `≤ log₂ |α|`.
    have htrue :
        (∑ b : β, if h : 0 < ν.snd.p (true, b)
          then ν.snd.p (true, b) * H (ν.condGivenSnd (true, b) h) else 0) ≤
        p_err * Real.logb 2 (Fintype.card α : ℝ) := by
      have hcard_nn : 0 ≤ Real.logb 2 (Fintype.card α : ℝ) := by
        by_cases hemp : IsEmpty α
        · simp [Fintype.card_eq_zero]
        · rw [not_isEmpty_iff] at hemp
          exact Real.logb_nonneg (by norm_num) (by exact_mod_cast Fintype.card_pos (α := α))
      calc
        (∑ b : β, if h : 0 < ν.snd.p (true, b)
            then ν.snd.p (true, b) * H (ν.condGivenSnd (true, b) h) else 0)
            ≤ ∑ b : β, ν.snd.p (true, b) * Real.logb 2 (Fintype.card α : ℝ) := by
              apply Finset.sum_le_sum; intro b _
              split_ifs with hb
              · exact mul_le_mul_of_nonneg_left (H_le_logb_card_univ _) hb.le
              · exact mul_nonneg (ν.snd.nonneg _) hcard_nn
        _ = (∑ b : β, ν.snd.p (true, b)) * Real.logb 2 (Fintype.card α : ℝ) := by
              rw [← Finset.sum_mul]
        _ = p_err * Real.logb 2 (Fintype.card α : ℝ) := by
              congr 1
              have hsum_true : (∑ b : β, ν.snd.p (true, b)) = μE.p true := by
                rw [hν_snd, ← hEY_fst]
                rfl
              rw [hsum_true, hμE_true]
    linarith
  linarith

end EntropyProps

end Entropy

/-!
## Section 3: Winning-Word Count `A_n(H) = |Q|^n * v_n(H)` and Matching-Table Entropy Bound

For a Boolean free game `H`, let `WinQuad H` be the finite type of winning quadruples
`(qA, qB, aA, aB)` with `H.pred qA qB aA aB = true`.
For any blocklength `n` and pair of whole-word tables `(fA, fB)`, the number of raw winning words
`w : Fin n → WinQuad H` matched by `(fA, fB)` is bounded by `maxGoodCard H n`, and
`maxGoodCard H n = (H.qA * H.qB)^n * boolVal H n`.

By drawing independent random whole-word tables from the conditional laws `p(T₁ | V₁)` and
`p(T₂ | V₂)` (§6.1), every distribution `p` on `Fin n → WinQuad H` satisfies
`H(G₀) - H(T₁ | V₁) - H(T₂ | V₂) ≤ log₂ (maxGoodCard H n)`.
-/

section WinningWords

/-- A winning quadruple of a Boolean free game `H`. -/
abbrev WinQuad (H : BoolFreeGame) : Type :=
  { q : (Fin H.qA × Fin H.qB) × (Fin H.aA × Fin H.aB) //
      H.pred q.1.1 q.1.2 q.2.1 q.2.2 = true }

/-- Projections of a winning quadruple to questions and answers. -/
def WinQuad.qA {H : BoolFreeGame} (w : WinQuad H) : Fin H.qA := w.1.1.1
def WinQuad.qB {H : BoolFreeGame} (w : WinQuad H) : Fin H.qB := w.1.1.2
def WinQuad.aA {H : BoolFreeGame} (w : WinQuad H) : Fin H.aA := w.1.2.1
def WinQuad.aB {H : BoolFreeGame} (w : WinQuad H) : Fin H.aB := w.1.2.2

/-- Coordinates of a raw winning word `w : Fin n → WinQuad H`. -/
def wordVA {H : BoolFreeGame} {n : ℕ} (w : Fin n → WinQuad H) : Fin n → Fin H.qA := fun i => (w i).qA
def wordVB {H : BoolFreeGame} {n : ℕ} (w : Fin n → WinQuad H) : Fin n → Fin H.qB := fun i => (w i).qB
def wordTA {H : BoolFreeGame} {n : ℕ} (w : Fin n → WinQuad H) : Fin n → Fin H.aA := fun i => (w i).aA
def wordTB {H : BoolFreeGame} {n : ℕ} (w : Fin n → WinQuad H) : Fin n → Fin H.aB := fun i => (w i).aB

/-- Number of question-pair words `(qA, qB)` won by whole-word tables `(fA, fB)`. -/
def tableWinCount (H : BoolFreeGame) (n : ℕ)
    (fA : (Fin n → Fin H.qA) → (Fin n → Fin H.aA))
    (fB : (Fin n → Fin H.qB) → (Fin n → Fin H.aB)) : ℕ :=
  (Finset.univ.filter (fun q : (Fin n → Fin H.qA) × (Fin n → Fin H.qB) =>
    ∀ i : Fin n, H.pred (q.1 i) (q.2 i) (fA q.1 i) (fB q.2 i) = true)).card

/-- Maximum winning question-pair count `A_n(H) = max_{fA, fB} tableWinCount H n fA fB`. -/
def maxGoodCard (H : BoolFreeGame) (n : ℕ) : ℕ :=
  haveI : Nonempty (Fin H.aA) := ⟨⟨0, H.haA⟩⟩
  haveI : Nonempty (Fin H.aB) := ⟨⟨0, H.haB⟩⟩
  Finset.univ.sup' Finset.univ_nonempty
    (fun fg : ((Fin n → Fin H.qA) → (Fin n → Fin H.aA)) ×
              ((Fin n → Fin H.qB) → (Fin n → Fin H.aB)) =>
      tableWinCount H n fg.1 fg.2)

theorem tableWinCount_le_maxGoodCard (H : BoolFreeGame) (n : ℕ)
    (fA : (Fin n → Fin H.qA) → (Fin n → Fin H.aA))
    (fB : (Fin n → Fin H.qB) → (Fin n → Fin H.aB)) :
    tableWinCount H n fA fB ≤ maxGoodCard H n := by
  haveI : Nonempty (Fin H.aA) := ⟨⟨0, H.haA⟩⟩
  haveI : Nonempty (Fin H.aB) := ⟨⟨0, H.haB⟩⟩
  exact Finset.le_sup'
    (fun fg : ((Fin n → Fin H.qA) → (Fin n → Fin H.aA)) ×
              ((Fin n → Fin H.qB) → (Fin n → Fin H.aB)) =>
      tableWinCount H n fg.1 fg.2)
    (Finset.mem_univ (fA, fB))

theorem exists_table_eq_maxGoodCard (H : BoolFreeGame) (n : ℕ) :
    ∃ (fA : (Fin n → Fin H.qA) → (Fin n → Fin H.aA))
      (fB : (Fin n → Fin H.qB) → (Fin n → Fin H.aB)),
      tableWinCount H n fA fB = maxGoodCard H n := by
  haveI : Nonempty (Fin H.aA) := ⟨⟨0, H.haA⟩⟩
  haveI : Nonempty (Fin H.aB) := ⟨⟨0, H.haB⟩⟩
  obtain ⟨⟨fA, fB⟩, _, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun fg : ((Fin n → Fin H.qA) → (Fin n → Fin H.aA)) ×
              ((Fin n → Fin H.qB) → (Fin n → Fin H.aB)) =>
      tableWinCount H n fg.1 fg.2)
  exact ⟨fA, fB, hmax.symm⟩

/-- Exact identity `A_n(H) = (H.qA * H.qB)^n * v_n(H)`. -/
theorem maxGoodCard_eq_mul_boolVal (H : BoolFreeGame) (n : ℕ) :
    (maxGoodCard H n : ℝ) = ((H.qA * H.qB : ℕ) : ℝ) ^ n * boolVal H n := by
  have hQpos : (0 : ℝ) < ((H.qA * H.qB : ℕ) : ℝ) ^ n := by
    exact pow_pos (Nat.cast_pos.2 (Nat.mul_pos H.hqA H.hqB)) n
  -- Relate `ratScore H.toRatFreeGame n fA fB` to `tableWinCount H n fA fB`.
  have hscore : ∀ fA fB,
      ((H.qA * H.qB : ℕ) : ℝ) ^ n * ratScore H.toRatFreeGame n fA fB =
        (tableWinCount H n fA fB : ℝ) := by
    intro fA fB
    unfold ratScore Poly.ratScore tableWinCount
    dsimp only [BoolFreeGame.toRatFreeGame, RatFreeGame.toPoly, Poly.RatFreeGame.weight]
    have hcard : ((Fintype.card (Fin H.qA) : ℝ) ^ n * (Fintype.card (Fin H.qB) : ℝ) ^ n) =
        ((H.qA * H.qB : ℕ) : ℝ) ^ n := by
      simp [Fintype.card_fin, Nat.cast_mul, mul_pow]
    rw [hcard, ← mul_assoc, mul_inv_cancel₀ hQpos.ne', one_mul, ← Fintype.sum_prod_type']
    have hterm : ∀ q : (Fin n → Fin H.qA) × (Fin n → Fin H.qB),
        (∏ i : Fin n, ((if H.pred (q.1 i) (q.2 i) (fA q.1 i) (fB q.2 i) = true then (1 : ℕ) else 0 : ℕ) : ℝ) / (1 : ℝ)) =
          if (∀ i : Fin n, H.pred (q.1 i) (q.2 i) (fA q.1 i) (fB q.2 i) = true) then (1 : ℝ) else 0 := by
      intro q
      by_cases hall : ∀ i : Fin n, H.pred (q.1 i) (q.2 i) (fA q.1 i) (fB q.2 i) = true
      · rw [if_pos hall]
        exact Finset.prod_eq_one (fun i _ => by simp [hall i])
      · rw [if_neg hall]
        push_neg at hall
        rcases hall with ⟨i₀, hi₀⟩
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
    simp_rw [Nat.cast_one, hterm]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  apply le_antisymm
  · obtain ⟨fA, fB, hmax⟩ := exists_table_eq_maxGoodCard H n
    rw [← hmax, ← hscore fA fB]
    exact mul_le_mul_of_nonneg_left (ratScore_le_ratVal H.toRatFreeGame n fA fB) hQpos.le
  · obtain ⟨fA, fB, hmax⟩ := exists_strat_eq_ratVal H.toRatFreeGame n
    unfold boolVal
    rw [← hmax, hscore fA fB]
    exact_mod_cast tableWinCount_le_maxGoodCard H n fA fB

/-- Any table pair `(fA, fB)` matches at most `tableWinCount H n fA fB` raw winning words. -/
theorem card_matched_words_le (H : BoolFreeGame) (n : ℕ)
    (fA : (Fin n → Fin H.qA) → (Fin n → Fin H.aA))
    (fB : (Fin n → Fin H.qB) → (Fin n → Fin H.aB)) :
    (Finset.univ.filter (fun w : Fin n → WinQuad H =>
      wordTA w = fA (wordVA w) ∧ wordTB w = fB (wordVB w))).card ≤
      tableWinCount H n fA fB := by
  let S := Finset.univ.filter (fun w : Fin n → WinQuad H =>
    wordTA w = fA (wordVA w) ∧ wordTB w = fB (wordVB w))
  let T := Finset.univ.filter (fun q : (Fin n → Fin H.qA) × (Fin n → Fin H.qB) =>
    ∀ i : Fin n, H.pred (q.1 i) (q.2 i) (fA q.1 i) (fB q.2 i) = true)
  refine Finset.card_le_card_of_injOn (fun w => (wordVA w, wordVB w)) ?_ ?_
  · intro w hw
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    intro i
    have h1 : fA (wordVA w) i = (w i).aA := congrFun hw.1.symm i
    have h2 : fB (wordVB w) i = (w i).aB := congrFun hw.2.symm i
    rw [h1, h2]
    exact (w i).2
  · intro w₁ hw₁ w₂ hw₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
    simp only [Prod.mk.injEq] at heq
    funext i
    apply Subtype.ext
    have hqA : (w₁ i).qA = (w₂ i).qA := congrFun heq.1 i
    have hqB : (w₁ i).qB = (w₂ i).qB := congrFun heq.2 i
    have haA : (w₁ i).aA = (w₂ i).aA := by
      have := congrFun (hw₁.1.trans (congrArg fA heq.1 |>.trans hw₂.1.symm)) i
      exact this
    have haB : (w₁ i).aB = (w₂ i).aB := by
      have := congrFun (hw₁.2.trans (congrArg fB heq.2 |>.trans hw₂.2.symm)) i
      exact this
    exact Prod.ext (Prod.ext hqA hqB) (Prod.ext haA haB)

/-- Every raw winning word exists implies `0 < maxGoodCard H n`. -/
theorem maxGoodCard_pos_of_nonempty (H : BoolFreeGame) (n : ℕ) [Nonempty (WinQuad H)] :
    0 < maxGoodCard H n := by
  let w0 : WinQuad H := Classical.arbitrary _
  let fA : (Fin n → Fin H.qA) → (Fin n → Fin H.aA) := fun _ _ => w0.aA
  let fB : (Fin n → Fin H.qB) → (Fin n → Fin H.aB) := fun _ _ => w0.aB
  have hmem : (fun _ : Fin n => w0.qA, fun _ : Fin n => w0.qB) ∈
      Finset.univ.filter (fun q : (Fin n → Fin H.qA) × (Fin n → Fin H.qB) =>
        ∀ i : Fin n, H.pred (q.1 i) (q.2 i) (fA q.1 i) (fB q.2 i) = true) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, fA, fB]
    intro _
    exact w0.2
  exact lt_of_lt_of_le (Finset.card_pos.2 ⟨_, hmem⟩) (tableWinCount_le_maxGoodCard H n fA fB)

/-- **Matching-Table Entropy Bound** (§6.1):
for ANY distribution `p` on `Fin n → WinQuad H`,
`H(G₀) - H(T₁ | V₁) - H(T₂ | V₂) ≤ log₂ (maxGoodCard H n)`. -/
theorem matching_table_entropy_bound (G : BoolFreeGame) (n : ℕ)
    (p : FinDist (Fin n → WinQuad G)) :
    let μ1 : FinDist ((Fin n → Fin G.aA) × (Fin n → Fin G.qA)) :=
      p.map (fun w => (wordTA w, wordVA w))
    let μ2 : FinDist ((Fin n → Fin G.aB) × (Fin n → Fin G.qB)) :=
      p.map (fun w => (wordTB w, wordVB w))
    H p - Hcond μ1 - Hcond μ2 ≤ Real.logb 2 (maxGoodCard G n : ℝ) := by
  intro μ1 μ2
  haveI : Nonempty (Fin G.aA) := ⟨⟨0, G.haA⟩⟩
  haveI : Nonempty (Fin G.aB) := ⟨⟨0, G.haB⟩⟩
  -- `p` has total mass 1, so `WinQuad G` is nonempty (or `n = 0`, in which case `maxGoodCard ≥ 1`).
  have hmax_pos : 0 < maxGoodCard G n := by
    have hne : (Finset.univ : Finset (Fin n → WinQuad G)).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h1 := p.sum_eq_one
      rw [hemp, Finset.sum_empty] at h1
      norm_num at h1
    rcases hne with ⟨w0, _⟩
    let fA : (Fin n → Fin G.qA) → (Fin n → Fin G.aA) := fun _ => wordTA w0
    let fB : (Fin n → Fin G.qB) → (Fin n → Fin G.aB) := fun _ => wordTB w0
    have hmem : (wordVA w0, wordVB w0) ∈
        Finset.univ.filter (fun q : (Fin n → Fin G.qA) × (Fin n → Fin G.qB) =>
          ∀ i : Fin n, G.pred (q.1 i) (q.2 i) (fA q.1 i) (fB q.2 i) = true) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, fA, fB, wordVA, wordVB, wordTA, wordTB]
      intro i; exact (w0 i).2
    exact lt_of_lt_of_le (Finset.card_pos.2 ⟨_, hmem⟩) (tableWinCount_le_maxGoodCard G n fA fB)
  -- Conditional answer laws given question words.
  let q1 : (Fin n → Fin G.qA) → FinDist (Fin n → Fin G.aA) := fun v =>
    if h : 0 < μ1.snd.p v then μ1.condGivenSnd v h else FinDist.uniform _
  let q2 : (Fin n → Fin G.qB) → FinDist (Fin n → Fin G.aB) := fun v =>
    if h : 0 < μ2.snd.p v then μ2.condGivenSnd v h else FinDist.uniform _
  let ρ1 := FinDist.pi q1
  let ρ2 := FinDist.pi q2
  -- For every supported `w`, `μ1.p (wordTA w, wordVA w) > 0` and `μ1.snd.p (wordVA w) > 0` (and for `μ2`).
  have hpos1 : ∀ w, 0 < p.p w → 0 < μ1.p (wordTA w, wordVA w) := by
    intro w hw
    simp only [μ1, FinDist.map]
    exact lt_of_lt_of_le hw (Finset.single_le_sum (fun w' _ => p.nonneg w') (by simp))
  have hpos1_s : ∀ w, 0 < p.p w → 0 < μ1.snd.p (wordVA w) := by
    intro w hw
    exact lt_of_lt_of_le (hpos1 w hw)
      (Finset.single_le_sum (fun a _ => μ1.nonneg (a, wordVA w)) (Finset.mem_univ (wordTA w)))
  have hpos2 : ∀ w, 0 < p.p w → 0 < μ2.p (wordTB w, wordVB w) := by
    intro w hw
    simp only [μ2, FinDist.map]
    exact lt_of_lt_of_le hw (Finset.single_le_sum (fun w' _ => p.nonneg w') (by simp))
  have hpos2_s : ∀ w, 0 < p.p w → 0 < μ2.snd.p (wordVB w) := by
    intro w hw
    exact lt_of_lt_of_le (hpos2 w hw)
      (Finset.single_le_sum (fun b _ => μ2.nonneg (b, wordVB w)) (Finset.mem_univ (wordTB w)))
  -- Match probability `r w` of a supported `w` under independent random tables `(fA, fB) ~ ρ1 × ρ2`.
  let r : (Fin n → WinQuad G) → ℝ := fun w =>
    (q1 (wordVA w)).p (wordTA w) * (q2 (wordVB w)).p (wordTB w)
  have hr_eq : ∀ w, 0 < p.p w →
      r w = (μ1.p (wordTA w, wordVA w) / μ1.snd.p (wordVA w)) *
            (μ2.p (wordTB w, wordVB w) / μ2.snd.p (wordVB w)) := by
    intro w hw
    simp only [r, q1, q2, dif_pos (hpos1_s w hw), dif_pos (hpos2_s w hw), FinDist.condGivenSnd]
  have hr_pos : ∀ w, 0 < p.p w → 0 < r w := by
    intro w hw
    rw [hr_eq w hw]
    exact mul_pos (div_pos (hpos1 w hw) (hpos1_s w hw)) (div_pos (hpos2 w hw) (hpos2_s w hw))
  -- Expected number of matched supported words is `∑_{p w > 0} r w ≤ maxGoodCard G n`.
  have hsum_r_le : (∑ w ∈ Finset.univ.filter (fun w => 0 < p.p w), r w) ≤ (maxGoodCard G n : ℝ) := by
    have hr_prob : ∀ w : Fin n → WinQuad G,
        r w = ∑ fg : ((Fin n → Fin G.qA) → (Fin n → Fin G.aA)) ×
                     ((Fin n → Fin G.qB) → (Fin n → Fin G.aB)),
          if wordTA w = fg.1 (wordVA w) ∧ wordTB w = fg.2 (wordVB w)
          then (ρ1.prod ρ2).p fg else 0 := by
      intro w
      rw [Fintype.sum_prod_type]
      have hsplit : ∀ fA,
          (∑ fB, if wordTA w = fA (wordVA w) ∧ wordTB w = fB (wordVB w)
            then (ρ1.prod ρ2).p (fA, fB) else 0) =
          (if wordTA w = fA (wordVA w) then ρ1.p fA else 0) *
          (∑ fB, if wordTB w = fB (wordVB w) then ρ2.p fB else 0) := by
        intro fA
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro fB _
        by_cases h1 : wordTA w = fA (wordVA w) <;>
        by_cases h2 : wordTB w = fB (wordVB w) <;>
        simp [h1, h2, FinDist.prod]
      simp_rw [hsplit, ← Finset.sum_mul]
      have hm1 : (∑ fA, if wordTA w = fA (wordVA w) then ρ1.p fA else 0) =
          (q1 (wordVA w)).p (wordTA w) := by
        have := FinDist.pi_eval_margin q1 (wordVA w) (wordTA w)
        rw [Finset.sum_filter] at this
        rw [← this]
        apply Finset.sum_congr rfl; intro fA _
        by_cases h : wordTA w = fA (wordVA w) <;> simp [h, eq_comm, ρ1]
      have hm2 : (∑ fB, if wordTB w = fB (wordVB w) then ρ2.p fB else 0) =
          (q2 (wordVB w)).p (wordTB w) := by
        have := FinDist.pi_eval_margin q2 (wordVB w) (wordTB w)
        rw [Finset.sum_filter] at this
        rw [← this]
        apply Finset.sum_congr rfl; intro fB _
        by_cases h : wordTB w = fB (wordVB w) <;> simp [h, eq_comm, ρ2]
      rw [hm1, hm2]
    simp_rw [hr_prob]
    rw [Finset.sum_comm]
    calc
      (∑ fg, ∑ w ∈ Finset.univ.filter (fun w => 0 < p.p w),
          if wordTA w = fg.1 (wordVA w) ∧ wordTB w = fg.2 (wordVB w)
          then (ρ1.prod ρ2).p fg else 0)
        ≤ ∑ fg, (maxGoodCard G n : ℝ) * (ρ1.prod ρ2).p fg := by
          apply Finset.sum_le_sum; intro fg _
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ ((ρ1.prod ρ2).nonneg fg)
          have hsub :
              (Finset.univ.filter (fun w => 0 < p.p w)).filter
                (fun w => wordTA w = fg.1 (wordVA w) ∧ wordTB w = fg.2 (wordVB w)) ⊆
              Finset.univ.filter
                (fun w => wordTA w = fg.1 (wordVA w) ∧ wordTB w = fg.2 (wordVB w)) := by
            intro w hw; simp only [Finset.mem_filter] at hw ⊢; exact ⟨Finset.mem_univ _, hw.2⟩
          exact_mod_cast (Finset.card_le_card hsub).trans
            ((card_matched_words_le G n fg.1 fg.2).trans (tableWinCount_le_maxGoodCard G n fg.1 fg.2))
      _ = (maxGoodCard G n : ℝ) * ∑ fg, (ρ1.prod ρ2).p fg := by rw [← Finset.mul_sum]
      _ = (maxGoodCard G n : ℝ) := by rw [(ρ1.prod ρ2).sum_eq_one, mul_one]
  -- Apply Jensen's inequality to `g w = r w / p.p w`.
  let g : (Fin n → WinQuad G) → ℝ := fun w => if 0 < p.p w then r w / p.p w else 1
  have hg_pos : ∀ w, 0 < p.p w → 0 < g w := fun w hw => by
    simp only [g, if_pos hw]; exact div_pos (hr_pos w hw) hw
  have hjensen := jensen_logb p g hg_pos
  have hsum_pg : (∑ w, p.p w * g w) = ∑ w ∈ Finset.univ.filter (fun w => 0 < p.p w), r w := by
    rw [← Finset.sum_filter_of_ne (p := fun w => 0 < p.p w)]
    · apply Finset.sum_congr rfl; intro w hw
      have hpw : 0 < p.p w := (Finset.mem_filter.1 hw).2
      simp only [g, if_pos hpw]
      exact mul_div_cancel₀ _ hpw.ne'
    · intro w _ hne
      by_contra hle
      push_neg at hle
      exact hne (by rw [le_antisymm hle (p.nonneg w), zero_mul])
  have hsum_pg_pos : 0 < ∑ w, p.p w * g w := by
    rw [hsum_pg]
    have hne : (Finset.univ.filter (fun w => 0 < p.p w)).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : ∑ w, p.p w = 0 := Finset.sum_eq_zero fun w _ => by
        by_contra hne0
        have hpos : 0 < p.p w := lt_of_le_of_ne (p.nonneg w) (Ne.symm hne0)
        have : w ∈ Finset.univ.filter (fun w => 0 < p.p w) := by simp [hpos]
        rw [hemp] at this; exact Finset.notMem_empty _ this
      linarith [p.sum_eq_one]
    exact Finset.sum_pos (fun w hw => hr_pos w (Finset.mem_filter.1 hw).2) hne
  have hlog_le : Real.logb 2 (∑ w, p.p w * g w) ≤ Real.logb 2 (maxGoodCard G n : ℝ) := by
    rw [hsum_pg]
    exact Real.logb_le_logb_of_le (by norm_num) (hsum_pg ▸ hsum_pg_pos) hsum_r_le
  -- Identify `∑_{p w > 0} p.p w * log₂ (r w / p.p w) = H p - Hcond μ1 - Hcond μ2`.
  have hident :
      (∑ w ∈ Finset.univ.filter (fun w => 0 < p.p w), p.p w * Real.logb 2 (g w)) =
        H p - Hcond μ1 - Hcond μ2 := by
    have hterm : ∀ w ∈ Finset.univ.filter (fun w => 0 < p.p w),
        p.p w * Real.logb 2 (g w) =
          hTerm (p.p w) +
          (p.p w * Real.logb 2 (μ1.p (wordTA w, wordVA w)) -
            p.p w * Real.logb 2 (μ1.snd.p (wordVA w))) +
          (p.p w * Real.logb 2 (μ2.p (wordTB w, wordVB w)) -
            p.p w * Real.logb 2 (μ2.snd.p (wordVB w))) := by
      intro w hw
      have hpw : 0 < p.p w := (Finset.mem_filter.1 hw).2
      have h1 := hpos1 w hpw
      have h1s := hpos1_s w hpw
      have h2 := hpos2 w hpw
      have h2s := hpos2_s w hpw
      simp only [g, if_pos hpw, hr_eq w hpw, hTerm]
      rw [Real.logb_div (mul_pos (div_pos h1 h1s) (div_pos h2 h2s)).ne' hpw.ne',
        Real.logb_mul (div_pos h1 h1s).ne' (div_pos h2 h2s).ne',
        Real.logb_div h1.ne' h1s.ne', Real.logb_div h2.ne' h2s.ne']
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    -- Helper: for any map `φ`, `∑_{p w > 0} p.p w * log₂ ((p.map φ).p (φ w)) = -H (p.map φ)`.
    have hpush : ∀ {γ : Type} [Fintype γ] [DecidableEq γ] (φ : (Fin n → WinQuad G) → γ),
        (∑ w ∈ Finset.univ.filter (fun w => 0 < p.p w), p.p w * Real.logb 2 ((p.map φ).p (φ w))) =
          -H (p.map φ) := by
      intro γ _ _ φ
      have hsub :
          (∑ w ∈ Finset.univ.filter (fun w => 0 < p.p w), p.p w * Real.logb 2 ((p.map φ).p (φ w))) =
          ∑ w, p.p w * Real.logb 2 ((p.map φ).p (φ w)) := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro w _ hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hw
        rw [le_antisymm hw (p.nonneg w), zero_mul]
      rw [hsub]
      unfold H hTerm
      rw [← Finset.sum_neg_distrib]
      have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
        (g := φ) (fun _ _ => Finset.mem_univ _)
        (f := fun w => p.p w * Real.logb 2 ((p.map φ).p (φ w)))
      rw [← hfib]
      apply Finset.sum_congr rfl; intro c _
      have hcongr : (∑ w ∈ Finset.univ.filter (fun w => φ w = c),
          p.p w * Real.logb 2 ((p.map φ).p (φ w))) =
          (∑ w ∈ Finset.univ.filter (fun w => φ w = c), p.p w) *
            Real.logb 2 ((p.map φ).p c) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro w hw
        rw [(Finset.mem_filter.1 hw).2]
      rw [hcongr]
      simp [FinDist.map]
    have hHp : (∑ w ∈ Finset.univ.filter (fun w => 0 < p.p w), hTerm (p.p w)) = H p := by
      unfold H
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro w _ hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hw
      rw [le_antisymm hw (p.nonneg w), hTerm_zero]
    have hμ1s_map : μ1.snd = p.map wordVA := by
      rw [← FinDist.map_snd_eq_snd, FinDist.map_map]; rfl
    have hμ2s_map : μ2.snd = p.map wordVB := by
      rw [← FinDist.map_snd_eq_snd, FinDist.map_map]; rfl
    rw [hHp, hμ1s_map, hμ2s_map]
    dsimp only [μ1, μ2]
    rw [hpush (fun w => (wordTA w, wordVA w)), hpush wordVA,
      hpush (fun w => (wordTB w, wordVB w)), hpush wordVB]
    unfold Hcond
    rw [← hμ1s_map, ← hμ2s_map]
    ring
  have hsub_pg : (∑ a ∈ Finset.univ.filter (fun a => 0 < p.p a), p.p a * g a) =
      ∑ w, p.p w * g w := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro w _ hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hw
    rw [le_antisymm hw (p.nonneg w), zero_mul]
  rw [hsub_pg] at hjensen
  linarith [hjensen, hlog_le, hident]

end WinningWords


end K2.BoolAndTransfer

end
