module

public import IC.Channel
public import IC.FourColor

set_option synthInstance.maxSize 4096

@[expose] public section

/-!
# Sections 5–7: Two-Reading Comparison, Bijection Extraction, and NO-Instance Converse

This file completes the formalization of `two-user-interference.md` Sections 5–7:
- **Section 5 (Two-reading comparison, eqs. (6)–(8))**: Conditioning Sender 1 on the registry
  label vector `Λ = (L⁺, L⁻)`, applying `IC.Probe.H_probePair_ge` / `H_probePair_le` for eq. (7),
  coupling `S` to the uniform cube `Word N` via `IC.Registry.sequential_kernel`, and obtaining the
  general doubly-stochastic comparison inequality eq. (8).
- **Section 6 (Four-color stability, missing coordinates, and fixed bijection extraction)**:
  Applying eq. (8) to `IC.FourColor.transition`, invoking `IC.FourColor.four_color_ports`,
  bounding the missing-coordinate set `I = univ \ image i₀` via the involutive flip on `I`, and
  extracting a fixed permutation `iPerm : Equiv.Perm (Fin N)` with total prediction error `≤ 6τN`.
- **Section 7 (Label-preserving derangement contradiction)**:
  Choosing per-port separating matchings `r_j : Fin 3` via `IC.Probe.exists_separating_matching`,
  applying eq. (8) to the corresponding involutive derangement, and contradicting
  `IC.Registry.no_mismatch` to conclude `I₁ + I₂ ≤ n(B - ε)` and `C(W_T) ≤ B - ε`.
-/

namespace IC

open Finset K2.BoolAndTransfer IC.Probe
open IC.Registry (Port)
open SubgroupTestValue (SubgroupTestData FiniteAction)
open scoped BigOperators

section EntropyBridges

/-- Bridge from `K2.BoolAndTransfer.H (p.map Z)` to `IC.Registry.entropy (IC.Registry.law p.p Z)`. -/
lemma map_entropy {Ω A : Type} [Fintype Ω] [Fintype A] [DecidableEq A]
    (p : FinDist Ω) (Z : Ω → A) :
    H (p.map Z) = IC.Registry.entropy (IC.Registry.law p.p Z) := by
  simp only [H, hTerm_eq_negMulLog, FinDist.map, sum_filter, IC.Registry.entropy, IC.Registry.law,
    sum_div]
  congr 1
  funext x
  congr 2
  exact sum_congr rfl fun ω _ => by by_cases h : Z ω = x <;> simp [h]

/-- Two maps that agree on the support of `ν` induce the same pushforward distribution. -/
lemma FinDist.map_congr_support {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (ν : FinDist α) {f g : α → β} (hfg : ∀ x, ν.p x ≠ 0 → f x = g x) :
    ν.map f = ν.map g := by
  ext y
  simp only [FinDist.map, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : ν.p x = 0
  · simp [hx]
  · rw [hfg x hx]

/-- Change of variables for expectations under `ν.map f`. -/
lemma sum_mul_map_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (ν : FinDist α) (f : α → β) (g : β → ℝ) :
    ∑ y : β, (ν.map f).p y * g y = ∑ x : α, ν.p x * g (f x) := by
  have hfib : ∑ y : β, (∑ x ∈ univ.filter (fun x => f x = y), ν.p x) * g y =
      ∑ y : β, ∑ x ∈ univ.filter (fun x => f x = y), ν.p x * g (f x) := by
    refine sum_congr rfl fun y _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
  calc ∑ y : β, (ν.map f).p y * g y
      = ∑ y : β, (∑ x ∈ univ.filter (fun x => f x = y), ν.p x) * g y := rfl
    _ = ∑ y : β, ∑ x ∈ univ.filter (fun x => f x = y), ν.p x * g (f x) := hfib
    _ = ∑ x : α, ν.p x * g (f x) :=
        Finset.sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _

/-- Marginal second projection of `ν.map (fun x => (f x, g x))` equals `ν.map g`. -/
lemma map_pair_snd {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ]
    (ν : FinDist α) (f : α → β) (g : α → γ) :
    (ν.map (fun x => (f x, g x))).snd = ν.map g := by
  rw [← FinDist.map_snd_eq_snd, FinDist.map_map]; rfl

/-- Marginal first projection of `ν.map (fun x => (f x, g x))` equals `ν.map f`. -/
lemma map_pair_fst {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ]
    (ν : FinDist α) (f : α → β) (g : α → γ) :
    (ν.map (fun x => (f x, g x))).fst = ν.map f := by
  rw [← FinDist.map_fst_eq_fst, FinDist.map_map]; rfl

/-- Conditional distribution of `ν` given `g x = c` (when `(ν.map g).p c > 0`). -/
noncomputable def condGiven {α γ : Type*} [Fintype α] [Fintype γ]
    [DecidableEq α] [DecidableEq γ]
    (ν : FinDist α) (g : α → γ) (c : γ) (hc : 0 < (ν.map g).p c) : FinDist α :=
  (ν.map (fun x => (x, g x))).condGivenSnd c (by rw [map_pair_snd]; exact hc)

lemma condGiven_p {α γ : Type*} [Fintype α] [Fintype γ]
    [DecidableEq α] [DecidableEq γ]
    (ν : FinDist α) (g : α → γ) (c : γ) (hc : 0 < (ν.map g).p c) (x : α) :
    (condGiven ν g c hc).p x = if g x = c then ν.p x / (ν.map g).p c else 0 := by
  change (ν.map (fun x => (x, g x))).p (x, c) / (ν.map (fun x => (x, g x))).snd.p c = _
  rw [map_pair_snd]
  have hnum : (ν.map (fun y => (y, g y))).p (x, c) = if g x = c then ν.p x else 0 := by
    simp only [FinDist.map, sum_filter]
    have hpt : ∀ y : α, (if (y, g y) = (x, c) then ν.p y else 0) =
        if y = x then (if g x = c then ν.p x else 0) else 0 := by
      intro y
      by_cases hy : y = x
      · subst hy; simp
      · simp [hy]
    simp_rw [hpt, sum_ite_eq', mem_univ, ite_true]
  rw [hnum]
  split_ifs <;> simp

lemma condGiven_support {α γ : Type*} [Fintype α] [Fintype γ]
    [DecidableEq α] [DecidableEq γ]
    (ν : FinDist α) (g : α → γ) (c : γ) (hc : 0 < (ν.map g).p c) {x : α}
    (hx : (condGiven ν g c hc).p x ≠ 0) : g x = c := by
  rw [condGiven_p] at hx
  by_contra hne
  exact hx (ite_eq_right hne)

lemma condGivenSnd_map_pair {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (ν : FinDist α) (f : α → β) (g : α → γ) (c : γ)
    (hc : 0 < (ν.map (fun x => (f x, g x))).snd.p c)
    (hc' : 0 < (ν.map g).p c) :
    (ν.map (fun x => (f x, g x))).condGivenSnd c hc = (condGiven ν g c hc').map f := by
  ext y
  change (ν.map (fun x => (f x, g x))).p (y, c) / (ν.map (fun x => (f x, g x))).snd.p c =
    ((condGiven ν g c hc').map f).p y
  rw [map_pair_snd]
  simp only [FinDist.map, sum_filter, condGiven_p, sum_div]
  refine sum_congr rfl fun x _ => ?_
  by_cases hfx : f x = y <;> by_cases hgx : g x = c <;> simp [hfx, hgx]

/-- Chain-rule decomposition `H(f | g) = ∑_c p_g(c) H(f | g = c)`. -/
lemma Hcond_map_eq_sum_condGiven {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (ν : FinDist α) (f : α → β) (g : α → γ) :
    Hcond (ν.map (fun x => (f x, g x))) =
      ∑ c : γ, (ν.map g).p c *
        if hc : 0 < (ν.map g).p c then H ((condGiven ν g c hc).map f) else 0 := by
  rw [Hcond_eq_sum_condGivenSnd]
  refine sum_congr rfl fun c _ => ?_
  have hsnd : (ν.map (fun x => (f x, g x))).snd.p c = (ν.map g).p c :=
    congrFun (congrArg FinDist.p (map_pair_snd ν f g)) c
  by_cases hc : 0 < (ν.map g).p c
  · have hc' : 0 < (ν.map (fun x => (f x, g x))).snd.p c := hsnd ▸ hc
    rw [dite_eq_left hc', dite_eq_left hc, hsnd, condGivenSnd_map_pair ν f g c hc' hc]
  · have hc' : ¬ 0 < (ν.map (fun x => (f x, g x))).snd.p c := hsnd ▸ hc
    rw [dite_eq_right hc', dite_eq_right hc, mul_zero]

/-- Nested chain-rule decomposition `H(f | h, g) = ∑_c p_g(c) H(f | h, g = c)`. -/
lemma Hcond_map_pair_eq_sum_condGiven {α β δ γ : Type*}
    [Fintype α] [Fintype β] [Fintype δ] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq δ] [DecidableEq γ]
    (ν : FinDist α) (f : α → β) (h : α → δ) (g : α → γ) :
    Hcond (ν.map (fun x => (f x, (h x, g x)))) =
      ∑ c : γ, (ν.map g).p c *
        if hc : 0 < (ν.map g).p c then
          Hcond ((condGiven ν g c hc).map (fun x => (f x, h x)))
        else 0 := by
  have hHfhg : H (ν.map (fun x => (f x, (h x, g x)))) =
      H (ν.map (fun x => ((f x, h x), g x))) :=
    H_map_eq_of_factors ν _ _ (fun p => (p.1.1, (p.1.2, p.2))) (fun p => ((p.1, p.2.1), p.2.2))
      (fun _ => rfl) (fun _ => rfl)
  have h1 : Hcond (ν.map (fun x => (f x, (h x, g x)))) =
      Hcond (ν.map (fun x => ((f x, h x), g x))) - Hcond (ν.map (fun x => (h x, g x))) := by
    unfold Hcond
    rw [hHfhg, map_pair_snd, map_pair_snd, map_pair_snd]
    ring
  rw [h1, Hcond_map_eq_sum_condGiven ν (fun x => (f x, h x)) g,
    Hcond_map_eq_sum_condGiven ν h g, ← sum_sub_distrib]
  refine sum_congr rfl fun c _ => ?_
  by_cases hc : 0 < (ν.map g).p c
  · rw [dite_eq_left hc, dite_eq_left hc, dite_eq_left hc, ← mul_sub]
    congr 1
    unfold Hcond
    rw [map_pair_snd]
  · rw [dite_eq_right hc, dite_eq_right hc, dite_eq_right hc]; ring

/-- Subadditivity for two-reading comparison:
`H(a₁, a₂) ≤ H(d₁, d₂) + H(a₁ | d₁) + H(a₂ | d₂)`. -/
lemma H_pair_le_pair_add_Hcond {Ω α₁ α₂ δ₁ δ₂ : Type*}
    [Fintype Ω] [Fintype α₁] [Fintype α₂] [Fintype δ₁] [Fintype δ₂]
    [DecidableEq Ω] [DecidableEq α₁] [DecidableEq α₂] [DecidableEq δ₁] [DecidableEq δ₂]
    (ν : FinDist Ω) (a1 : Ω → α₁) (a2 : Ω → α₂) (d1 : Ω → δ₁) (d2 : Ω → δ₂) :
    H (ν.map (fun x => (a1 x, a2 x))) ≤
      H (ν.map (fun x => (d1 x, d2 x))) +
        Hcond (ν.map (fun x => (a1 x, d1 x))) +
        Hcond (ν.map (fun x => (a2 x, d2 x))) := by
  let μ := ν.map (fun x => ((a1 x, a2 x), (d1 x, d2 x)))
  have hfst : μ.fst = ν.map (fun x => (a1 x, a2 x)) := map_pair_fst ν _ _
  have hsnd : μ.snd = ν.map (fun x => (d1 x, d2 x)) := map_pair_snd ν _ _
  have hle1 : H (ν.map (fun x => (a1 x, a2 x))) ≤ H μ := by
    rw [← hfst]; exact H_fst_le_H μ
  have hchain : H μ = H (ν.map (fun x => (d1 x, d2 x))) + Hcond μ := by
    unfold Hcond; rw [hsnd]; ring
  have hpair := Hcond_pair_le_add μ
  have hdropSnd : μ.dropSnd = ν.map (fun x => (a1 x, (d1 x, d2 x))) := by
    ext ⟨y1, z⟩
    simp only [FinDist.dropSnd, μ, FinDist.map, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    have hpt : ∀ y2 : α₂,
        (if ((a1 x, a2 x), (d1 x, d2 x)) = ((y1, y2), z) then ν.p x else 0) =
        if y2 = a2 x then (if (a1 x, (d1 x, d2 x)) = (y1, z) then ν.p x else 0) else 0 := by
      intro y2
      by_cases hy2 : y2 = a2 x
      · subst hy2; simp [Prod.mk.injEq]
      · have hne : a2 x ≠ y2 := Ne.symm hy2
        simp [Prod.mk.injEq, hy2, hne]
    simp_rw [hpt, sum_ite_eq', mem_univ, ite_true]
  have hdropFst : μ.dropFst = ν.map (fun x => (a2 x, (d1 x, d2 x))) := by
    ext ⟨y2, z⟩
    simp only [FinDist.dropFst, μ, FinDist.map, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    have hpt : ∀ y1 : α₁,
        (if ((a1 x, a2 x), (d1 x, d2 x)) = ((y1, y2), z) then ν.p x else 0) =
        if y1 = a1 x then (if (a2 x, (d1 x, d2 x)) = (y2, z) then ν.p x else 0) else 0 := by
      intro y1
      by_cases hy1 : y1 = a1 x
      · subst hy1; simp [Prod.mk.injEq]
      · have hne : a1 x ≠ y1 := Ne.symm hy1
        simp [Prod.mk.injEq, hy1, hne]
    simp_rw [hpt, sum_ite_eq', mem_univ, ite_true]
  have hc1 : Hcond (ν.map (fun x => (a1 x, (d1 x, d2 x)))) ≤
      Hcond (ν.map (fun x => (a1 x, d1 x))) := by
    have hswap : Hcond (ν.map (fun x => (a1 x, (d1 x, d2 x)))) =
        Hcond (ν.map (fun x => (a1 x, (d2 x, d1 x)))) := by
      unfold Hcond
      have hA : H (ν.map (fun x => (a1 x, (d1 x, d2 x)))) =
          H (ν.map (fun x => (a1 x, (d2 x, d1 x)))) :=
        H_map_eq_of_factors ν _ _ (fun p => (p.1, (p.2.2, p.2.1)))
          (fun p => (p.1, (p.2.2, p.2.1))) (fun _ => rfl) (fun _ => rfl)
      have hB : H (ν.map (fun x => (d1 x, d2 x))) = H (ν.map (fun x => (d2 x, d1 x))) :=
        H_map_eq_of_factors ν _ _ Prod.swap Prod.swap (fun _ => rfl) (fun _ => rfl)
      rw [map_pair_snd, map_pair_snd, hA, hB]
    rw [hswap]
    exact Hcond_map_le_of_more_cond ν a1 d2 d1
  have hc2 : Hcond (ν.map (fun x => (a2 x, (d1 x, d2 x)))) ≤
      Hcond (ν.map (fun x => (a2 x, d2 x))) :=
    Hcond_map_le_of_more_cond ν a2 d1 d2
  rw [hdropSnd, hdropFst] at hpair
  linarith

end EntropyBridges

section CombinatorialHelpers

/-- Lipschitz bound on `dDist` with respect to Hamming changes in its two 4-ary arguments. -/
lemma dDist_sub_le {L m : ℕ} (l : Fin L) (a a' b b' : Fin 4) :
    (dDist L m l a a' : ℝ) - (dDist L m l b b' : ℝ) ≤
      ((m : ℝ) + (4 * L : ℝ)) *
        ((if b = a then (0 : ℝ) else 1) + (if b' = a' then (0 : ℝ) else 1)) := by
  by_cases h1 : b = a
  · by_cases h2 : b' = a'
    · subst h1; subst h2; simp
    · simp only [h1, ite_true, h2, ite_false, zero_add, mul_one]
      have hle : (dDist L m l a a' : ℝ) ≤ (m : ℝ) + (4 * L : ℝ) := by
        exact_mod_cast dDist_le l a a'
      linarith [Nat.cast_nonneg (α := ℝ) (dDist L m l a b')]
  · have hge1 : (1 : ℝ) ≤ (if b = a then (0 : ℝ) else 1) + (if b' = a' then (0 : ℝ) else 1) := by
      simp only [h1, ite_false]
      split_ifs <;> norm_num
    have hle : (dDist L m l a a' : ℝ) ≤ (m : ℝ) + (4 * L : ℝ) := by
      exact_mod_cast dDist_le l a a'
    have hmw : (0 : ℝ) ≤ (m : ℝ) + (4 * L : ℝ) := by positivity
    nlinarith [Nat.cast_nonneg (α := ℝ) (dDist L m l b b')]

/-- Coordinatewise Lipschitz bound on summed probe distances in terms of Hamming distance `dH`. -/
lemma sum_dDist_le_add_dH {N L m : ℕ} (l : Fin N → Fin L)
    (v v' s s' : IC.FourColor.Word N) :
    ∑ k : Fin N, (dDist L m (l k) (v k) (v' k) : ℝ) ≤
      ∑ k : Fin N, (dDist L m (l k) (s k) (s' k) : ℝ) +
        ((m : ℝ) + (4 * L : ℝ)) * (IC.Registry.dH s v + IC.Registry.dH s' v') := by
  have hsum :
      ∑ k : Fin N, ((dDist L m (l k) (v k) (v' k) : ℝ) - (dDist L m (l k) (s k) (s' k) : ℝ)) ≤
      ∑ k : Fin N, ((m : ℝ) + (4 * L : ℝ)) *
        ((if s k = v k then (0 : ℝ) else 1) + (if s' k = v' k then (0 : ℝ) else 1)) :=
    sum_le_sum fun k _ => dDist_sub_le (l k) (v k) (v' k) (s k) (s' k)
  rw [sum_sub_distrib, ← mul_sum, sum_add_distrib] at hsum
  have herr : ∀ a b : IC.FourColor.Word N,
      (∑ k : Fin N, if a k = b k then (0 : ℝ) else 1) = IC.Registry.dH a b := fun a b =>
    sum_congr rfl fun k _ => by unfold IC.Registry.err; split_ifs <;> rfl
  rw [herr s v, herr s' v'] at hsum
  linarith

/-- Uniform expectation invariance under the first marginal of a doubly stochastic kernel. -/
lemma expect_doubly_stochastic_fst {N : ℕ} (Q : IC.FourColor.Word N → IC.FourColor.Word N → ℝ)
    (hrow : ∀ v, ∑ v', Q v v' = 1) (f : IC.FourColor.Word N → ℝ) :
    (𝔼 v, ∑ v', Q v v' * f v) = 𝔼 v, f v := by
  refine Finset.expect_congr rfl fun v _ => ?_
  rw [← sum_mul, hrow v, one_mul]

/-- Uniform expectation invariance under the second marginal of a doubly stochastic kernel. -/
lemma expect_doubly_stochastic_snd {N : ℕ} (Q : IC.FourColor.Word N → IC.FourColor.Word N → ℝ)
    (hcol : ∀ v', ∑ v, Q v v' = 1) (f : IC.FourColor.Word N → ℝ) :
    (𝔼 v, ∑ v', Q v v' * f v') = 𝔼 v', f v' := by
  simp only [Fintype.expect_eq_sum_div_card]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun v' _ => ?_
  rw [← sum_mul, hcol v', one_mul]

/-- An involution `φ` on `Word N` defines a doubly stochastic deterministic transition kernel. -/
lemma doubly_stochastic_of_involutive {N : ℕ} (φ : IC.FourColor.Word N → IC.FourColor.Word N)
    (hφ : Function.Involutive φ) :
    let Q : IC.FourColor.Word N → IC.FourColor.Word N → ℝ := fun v v' => if v' = φ v then 1 else 0
    (∀ v v', 0 ≤ Q v v') ∧ (∀ v, ∑ v', Q v v' = 1) ∧ (∀ v', ∑ v, Q v v' = 1) := by
  intro Q
  refine ⟨fun v v' => by dsimp [Q]; split_ifs <;> norm_num,
    fun v => by simp [Q], fun v' => ?_⟩
  have heq : ∀ v, Q v v' = if v = φ v' then 1 else 0 := by
    intro v
    dsimp [Q]
    have hiff : v' = φ v ↔ v = φ v' :=
      ⟨fun h => by rw [h, hφ v], fun h => by rw [h, hφ v']⟩
    simp [hiff]
  simp_rw [heq]
  simp

/-- Pure finite combinatorics (Section 6, fixed bijection extraction):
any map `i0 : Fin N → Fin N` agrees with a permutation `iPerm : Equiv.Perm (Fin N)` outside at
most `|univ \ image i0|` coordinates. -/
lemma exists_perm_disagree_le_missing {N : ℕ} (i0 : Fin N → Fin N) :
    ∃ iPerm : Equiv.Perm (Fin N),
      (univ.filter (fun j => iPerm j ≠ i0 j)).card ≤ (univ \ univ.image i0).card := by
  classical
  let Img : Finset (Fin N) := univ.image i0
  let rep : ∀ k ∈ Img, Fin N := fun k hk => Classical.choose (mem_image.mp hk)
  have hrep : ∀ k (hk : k ∈ Img), i0 (rep k hk) = k :=
    fun k hk => (Classical.choose_spec (mem_image.mp hk)).2
  let Skeep : Finset (Fin N) := Img.attach.image (fun x => rep x.1 x.2)
  have hSkeep_card : Skeep.card = Img.card := by
    have hinj : Set.InjOn (fun x : {k // k ∈ Img} => rep x.1 x.2) (Img.attach : Set {k // k ∈ Img}) := by
      intro x _ y _ hxy
      dsimp only at hxy
      exact Subtype.ext (by rw [← hrep x.1 x.2, ← hrep y.1 y.2, hxy])
    rw [card_image_of_injOn hinj, card_attach]
  have hi0_inj_Skeep : ∀ j1 ∈ Skeep, ∀ j2 ∈ Skeep, i0 j1 = i0 j2 → j1 = j2 := by
    intro j1 hj1 j2 hj2 heq
    rcases mem_image.mp hj1 with ⟨⟨k1, hk1⟩, _, rfl⟩
    rcases mem_image.mp hj2 with ⟨⟨k2, hk2⟩, _, rfl⟩
    have hk : k1 = k2 := by rw [← hrep k1 hk1, ← hrep k2 hk2, heq]
    subst hk; rfl
  let Rem : Finset (Fin N) := univ \ Skeep
  let Miss : Finset (Fin N) := univ \ Img
  have hcard_eq : Rem.card = Miss.card := by
    simp only [Rem, Miss, card_sdiff, inter_univ, card_univ, hSkeep_card]
  let eRem : {j // j ∈ Rem} ≃ {k // k ∈ Miss} := Finset.equivOfCardEq hcard_eq
  let f : Fin N → Fin N := fun j =>
    if hj : j ∈ Skeep then i0 j else (eRem ⟨j, mem_sdiff.mpr ⟨mem_univ j, hj⟩⟩).1
  have hf_inj : Function.Injective f := by
    intro j1 j2 heq
    dsimp only [f] at heq
    by_cases h1 : j1 ∈ Skeep <;> by_cases h2 : j2 ∈ Skeep
    · simp only [dite_eq_left h1, dite_eq_left h2] at heq
      exact hi0_inj_Skeep j1 h1 j2 h2 heq
    · simp only [dite_eq_left h1, dite_eq_right h2] at heq
      have hmemImg : i0 j1 ∈ Img := mem_image.mpr ⟨j1, mem_univ _, rfl⟩
      have hmemMiss : (eRem ⟨j2, mem_sdiff.mpr ⟨mem_univ j2, h2⟩⟩).1 ∈ Miss :=
        (eRem ⟨j2, mem_sdiff.mpr ⟨mem_univ j2, h2⟩⟩).2
      rw [← heq] at hmemMiss
      exact False.elim ((mem_sdiff.mp hmemMiss).2 hmemImg)
    · simp only [dite_eq_right h1, dite_eq_left h2] at heq
      have hmemImg : i0 j2 ∈ Img := mem_image.mpr ⟨j2, mem_univ _, rfl⟩
      have hmemMiss : (eRem ⟨j1, mem_sdiff.mpr ⟨mem_univ j1, h1⟩⟩).1 ∈ Miss :=
        (eRem ⟨j1, mem_sdiff.mpr ⟨mem_univ j1, h1⟩⟩).2
      rw [heq] at hmemMiss
      exact False.elim ((mem_sdiff.mp hmemMiss).2 hmemImg)
    · simp only [dite_eq_right h1, dite_eq_right h2] at heq
      have hsub : eRem ⟨j1, mem_sdiff.mpr ⟨mem_univ j1, h1⟩⟩ =
          eRem ⟨j2, mem_sdiff.mpr ⟨mem_univ j2, h2⟩⟩ := Subtype.ext heq
      exact congrArg Subtype.val (eRem.injective hsub)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), ?_⟩
  have hsub : univ.filter (fun j => f j ≠ i0 j) ⊆ Rem := by
    intro j hj
    have hne : f j ≠ i0 j := (mem_filter.mp hj).2
    refine mem_sdiff.mpr ⟨mem_univ j, fun hS => hne ?_⟩
    dsimp only [f]
    exact dite_eq_left hS
  exact (card_le_card hsub).trans (le_of_eq hcard_eq)

end CombinatorialHelpers

section ModularConverseSteps

/-- **Eq. (8) (General doubly-stochastic two-reading comparison)**:
lifts the pointwise two-reading probe inequality eq. (7) through a row-stochastic coupling
kernel `P` and any doubly-stochastic test kernel `Q` on `Word N`. -/
theorem eq8_of_eq7 {N L m w J : ℕ} {Ω₂ : Type*} [Fintype Ω₂]
    (hw_eq : (w : ℝ) = 4 * (L : ℝ)) (hJ_pos : (0 : ℝ) < (J : ℝ))
    (μ2p : Ω₂ → ℝ) (SIdx RIdx : Ω₂ → IC.FourColor.Word N)
    (P : IC.FourColor.Word N → Ω₂ → ℝ)
    (hP0 : ∀ v u, 0 ≤ P v u) (hP1 : ∀ v, ∑ u, P v u = 1) (hPm : ∀ u, (𝔼 v, P v u) = μ2p u)
    (lam : (Fin N → Fin L) × (Fin N → Fin L))
    (aVal : ℝ) (bVal : IC.FourColor.Word N → IC.FourColor.Word N → ℝ)
    (h7 : ∀ s s' r r' : IC.FourColor.Word N,
      (J : ℝ) * ∑ k : Fin N, (dDist L m (lam.1 k) (s k) (s' k) : ℝ) ≤
        (J : ℝ) * ∑ j : Fin N, (dDist L m (lam.2 j) (r j) (r' j) : ℝ) +
          aVal + bVal s r + bVal s' r')
    (Q : IC.FourColor.Word N → IC.FourColor.Word N → ℝ)
    (hQ0 : ∀ v v', 0 ≤ Q v v') (hQrow : ∀ v, ∑ v', Q v v' = 1) (hQcol : ∀ v', ∑ v, Q v v' = 1) :
    (𝔼 v, ∑ v', Q v v' * ∑ k : Fin N, (dDist L m (lam.1 k) (v k) (v' k) : ℝ)) ≤
      (𝔼 v, ∑ v', Q v v' * ∑ u, ∑ u', P v u * P v' u' *
        ∑ j : Fin N, (dDist L m (lam.2 j) (RIdx u j) (RIdx u' j) : ℝ)) +
      ((aVal + 2 * ∑ u, μ2p u * bVal (SIdx u) (RIdx u)) / (J : ℝ) +
        2 * ((m : ℝ) + (w : ℝ)) *
          (𝔼 v : IC.FourColor.Word N, ∑ u, P v u * IC.Registry.dH (SIdx u) v)) := by
  have hpt : ∀ v v' u u',
      ∑ k : Fin N, (dDist L m (lam.1 k) (v k) (v' k) : ℝ) ≤
        ∑ j : Fin N, (dDist L m (lam.2 j) (RIdx u j) (RIdx u' j) : ℝ) +
          (aVal + bVal (SIdx u) (RIdx u) + bVal (SIdx u') (RIdx u')) / (J : ℝ) +
          ((m : ℝ) + (w : ℝ)) * (IC.Registry.dH (SIdx u) v + IC.Registry.dH (SIdx u') v') := by
    intro v v' u u'
    have hlip := sum_dDist_le_add_dH (m := m) lam.1 v v' (SIdx u) (SIdx u')
    rw [← hw_eq] at hlip
    have h7' : ∑ k : Fin N, (dDist L m (lam.1 k) (SIdx u k) (SIdx u' k) : ℝ) ≤
        ∑ j : Fin N, (dDist L m (lam.2 j) (RIdx u j) (RIdx u' j) : ℝ) +
          (aVal + bVal (SIdx u) (RIdx u) + bVal (SIdx u') (RIdx u')) / (J : ℝ) := by
      have hmul : (J : ℝ) * ∑ k : Fin N, (dDist L m (lam.1 k) (SIdx u k) (SIdx u' k) : ℝ) ≤
          (J : ℝ) * (∑ j : Fin N, (dDist L m (lam.2 j) (RIdx u j) (RIdx u' j) : ℝ) +
            (aVal + bVal (SIdx u) (RIdx u) + bVal (SIdx u') (RIdx u')) / (J : ℝ)) := by
        have hJne : (J : ℝ) ≠ 0 := hJ_pos.ne'
        have hrhs : (J : ℝ) * (∑ j : Fin N, (dDist L m (lam.2 j) (RIdx u j) (RIdx u' j) : ℝ) +
              (aVal + bVal (SIdx u) (RIdx u) + bVal (SIdx u') (RIdx u')) / (J : ℝ)) =
            (J : ℝ) * ∑ j : Fin N, (dDist L m (lam.2 j) (RIdx u j) (RIdx u' j) : ℝ) +
              aVal + bVal (SIdx u) (RIdx u) + bVal (SIdx u') (RIdx u') := by
          field_simp [hJne]; ring
        rw [hrhs]; exact h7 (SIdx u) (SIdx u') (RIdx u) (RIdx u')
      exact le_of_mul_le_mul_left hmul hJ_pos
    linarith
  have hvv' : ∀ v v',
      ∑ k : Fin N, (dDist L m (lam.1 k) (v k) (v' k) : ℝ) ≤
        (∑ u, ∑ u', P v u * P v' u' *
          ∑ j : Fin N, (dDist L m (lam.2 j) (RIdx u j) (RIdx u' j) : ℝ)) +
        aVal / (J : ℝ) +
        (∑ u, P v u * bVal (SIdx u) (RIdx u)) / (J : ℝ) +
        (∑ u', P v' u' * bVal (SIdx u') (RIdx u')) / (J : ℝ) +
        ((m : ℝ) + (w : ℝ)) * (∑ u, P v u * IC.Registry.dH (SIdx u) v) +
        ((m : ℝ) + (w : ℝ)) * (∑ u', P v' u' * IC.Registry.dH (SIdx u') v') := by
    intro v v'
    have hPsum : ∑ u, ∑ u', P v u * P v' u' = 1 := by
      simp_rw [← mul_sum, hP1 v', mul_one, hP1 v]
    have hL : ∑ k : Fin N, (dDist L m (lam.1 k) (v k) (v' k) : ℝ) =
        ∑ u, ∑ u', P v u * P v' u' *
          ∑ k : Fin N, (dDist L m (lam.1 k) (v k) (v' k) : ℝ) := by
      simp_rw [← sum_mul, hPsum, one_mul]
    rw [hL]
    have hineq : ∑ u, ∑ u', P v u * P v' u' *
          ∑ k : Fin N, (dDist L m (lam.1 k) (v k) (v' k) : ℝ) ≤
        ∑ u, ∑ u', P v u * P v' u' *
          (∑ j : Fin N, (dDist L m (lam.2 j) (RIdx u j) (RIdx u' j) : ℝ) +
            (aVal + bVal (SIdx u) (RIdx u) + bVal (SIdx u') (RIdx u')) / (J : ℝ) +
            ((m : ℝ) + (w : ℝ)) *
              (IC.Registry.dH (SIdx u) v + IC.Registry.dH (SIdx u') v')) :=
      sum_le_sum fun u _ => sum_le_sum fun u' _ =>
        mul_le_mul_of_nonneg_left (hpt v v' u u') (mul_nonneg (hP0 v u) (hP0 v' u'))
    refine hineq.trans_eq ?_
    have h1 : ∀ (c : ℝ), ∑ u, ∑ u', P v u * P v' u' * c = c := fun c => by
      simp_rw [← sum_mul, hPsum, one_mul]
    have h2 : ∀ (f : Ω₂ → ℝ), ∑ u, ∑ u', P v u * P v' u' * f u = ∑ u, P v u * f u := fun f => by
      refine sum_congr rfl fun u _ => ?_
      calc ∑ u', P v u * P v' u' * f u = (∑ u', P v' u') * (P v u * f u) := by
            rw [sum_mul]; exact sum_congr rfl fun u' _ => by ring
        _ = P v u * f u := by rw [hP1 v', one_mul]
    have h3 : ∀ (f : Ω₂ → ℝ), ∑ u, ∑ u', P v u * P v' u' * f u' = ∑ u', P v' u' * f u' := fun f => by
      rw [sum_comm]
      refine sum_congr rfl fun u' _ => ?_
      calc ∑ u, P v u * P v' u' * f u' = (∑ u, P v u) * (P v' u' * f u') := by
            rw [sum_mul]; exact sum_congr rfl fun u _ => by ring
        _ = P v' u' * f u' := by rw [hP1 v, one_mul]
    have hsplit : ∀ u u',
        P v u * P v' u' *
          (∑ j : Fin N, (dDist L m (lam.2 j) (RIdx u j) (RIdx u' j) : ℝ) +
            (aVal + bVal (SIdx u) (RIdx u) + bVal (SIdx u') (RIdx u')) / (J : ℝ) +
            ((m : ℝ) + (w : ℝ)) *
              (IC.Registry.dH (SIdx u) v + IC.Registry.dH (SIdx u') v')) =
        P v u * P v' u' * (∑ j : Fin N, (dDist L m (lam.2 j) (RIdx u j) (RIdx u' j) : ℝ)) +
        P v u * P v' u' * (aVal / (J : ℝ)) +
        P v u * P v' u' * (bVal (SIdx u) (RIdx u) / (J : ℝ)) +
        P v u * P v' u' * (bVal (SIdx u') (RIdx u') / (J : ℝ)) +
        P v u * P v' u' * (((m : ℝ) + (w : ℝ)) * IC.Registry.dH (SIdx u) v) +
        P v u * P v' u' * (((m : ℝ) + (w : ℝ)) * IC.Registry.dH (SIdx u') v') := by
      intro u u'; ring
    simp_rw [hsplit, sum_add_distrib, h1, h2, h3, ← mul_div_assoc, ← sum_div]
    have hm1 : ∑ u, P v u * (((m : ℝ) + (w : ℝ)) * IC.Registry.dH (SIdx u) v) =
        ((m : ℝ) + (w : ℝ)) * ∑ u, P v u * IC.Registry.dH (SIdx u) v := by
      rw [mul_sum]; exact sum_congr rfl fun u _ => by ring
    have hm2 : ∑ u', P v' u' * (((m : ℝ) + (w : ℝ)) * IC.Registry.dH (SIdx u') v') =
        ((m : ℝ) + (w : ℝ)) * ∑ u', P v' u' * IC.Registry.dH (SIdx u') v' := by
      rw [mul_sum]; exact sum_congr rfl fun u' _ => by ring
    rw [hm1, hm2]
  have hQineq :
      (𝔼 v, ∑ v', Q v v' * ∑ k : Fin N, (dDist L m (lam.1 k) (v k) (v' k) : ℝ)) ≤
      (𝔼 v, ∑ v', Q v v' *
        ((∑ u, ∑ u', P v u * P v' u' *
          ∑ j : Fin N, (dDist L m (lam.2 j) (RIdx u j) (RIdx u' j) : ℝ)) +
        aVal / (J : ℝ) +
        (∑ u, P v u * bVal (SIdx u) (RIdx u)) / (J : ℝ) +
        (∑ u', P v' u' * bVal (SIdx u') (RIdx u')) / (J : ℝ) +
        ((m : ℝ) + (w : ℝ)) * (∑ u, P v u * IC.Registry.dH (SIdx u) v) +
        ((m : ℝ) + (w : ℝ)) * (∑ u', P v' u' * IC.Registry.dH (SIdx u') v'))) :=
    expect_le_expect fun v _ => sum_le_sum fun v' _ =>
      mul_le_mul_of_nonneg_left (hvv' v v') (hQ0 v v')
  refine hQineq.trans_eq ?_
  simp_rw [mul_add, sum_add_distrib, expect_add_distrib,
    expect_doubly_stochastic_fst Q hQrow, expect_doubly_stochastic_snd Q hQcol,
    Fintype.expect_const]
  have hEb : (𝔼 v : IC.FourColor.Word N, ∑ u, P v u * bVal (SIdx u) (RIdx u)) =
      ∑ u, μ2p u * bVal (SIdx u) (RIdx u) := by
    rw [expect_sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [← expect_mul, hPm u]
  have hEb_div : (𝔼 v : IC.FourColor.Word N,
      (∑ u, P v u * bVal (SIdx u) (RIdx u)) / (J : ℝ)) =
      (∑ u, μ2p u * bVal (SIdx u) (RIdx u)) / (J : ℝ) := by
    simp only [div_eq_mul_inv, ← expect_mul, hEb]
  have hEdH_mul : (𝔼 v : IC.FourColor.Word N,
      ((m : ℝ) + (w : ℝ)) * ∑ u, P v u * IC.Registry.dH (SIdx u) v) =
      ((m : ℝ) + (w : ℝ)) *
        (𝔼 v : IC.FourColor.Word N, ∑ u, P v u * IC.Registry.dH (SIdx u) v) := by
    rw [← mul_expect]
  rw [hEb_div, hEdH_mul]
  ring

/-- Specialization of eq. (8) to any deterministic involution `φ` on `Word N`. -/
lemma eq8_of_involutive {N L m : ℕ} {Ω₂ : Type*} [Fintype Ω₂]
    (P : IC.FourColor.Word N → Ω₂ → ℝ) (RIdx : Ω₂ → IC.FourColor.Word N)
    (lam : (Fin N → Fin L) × (Fin N → Fin L)) (eVal : ℝ)
    (heq8 : ∀ (Q : IC.FourColor.Word N → IC.FourColor.Word N → ℝ),
      (∀ v v', 0 ≤ Q v v') → (∀ v, ∑ v', Q v v' = 1) → (∀ v', ∑ v, Q v v' = 1) →
      (𝔼 v, ∑ v', Q v v' * ∑ k : Fin N, (dDist L m (lam.1 k) (v k) (v' k) : ℝ)) ≤
        (𝔼 v, ∑ v', Q v v' * ∑ u, ∑ u', P v u * P v' u' *
          ∑ j : Fin N, (dDist L m (lam.2 j) (RIdx u j) (RIdx u' j) : ℝ)) + eVal)
    (φ : IC.FourColor.Word N → IC.FourColor.Word N) (hφ : Function.Involutive φ) :
    (𝔼 v, ∑ k : Fin N, (dDist L m (lam.1 k) (v k) (φ v k) : ℝ)) ≤
      (𝔼 v, ∑ u, ∑ u', P v u * P (φ v) u' *
        ∑ j : Fin N, (dDist L m (lam.2 j) (RIdx u j) (RIdx u' j) : ℝ)) + eVal := by
  let Q : IC.FourColor.Word N → IC.FourColor.Word N → ℝ := fun v v' => if v' = φ v then 1 else 0
  have hQ := doubly_stochastic_of_involutive φ hφ
  have h := heq8 Q hQ.1 hQ.2.1 hQ.2.2
  have h1 : (𝔼 v, ∑ v', Q v v' * ∑ k : Fin N, (dDist L m (lam.1 k) (v k) (v' k) : ℝ)) =
      𝔼 v, ∑ k : Fin N, (dDist L m (lam.1 k) (v k) (φ v k) : ℝ) :=
    expect_congr rfl fun v _ => by simp [Q]
  have h2 : (𝔼 v, ∑ v', Q v v' * ∑ u, ∑ u', P v u * P v' u' *
        ∑ j : Fin N, (dDist L m (lam.2 j) (RIdx u j) (RIdx u' j) : ℝ)) =
      𝔼 v, ∑ u, ∑ u', P v u * P (φ v) u' *
        ∑ j : Fin N, (dDist L m (lam.2 j) (RIdx u j) (RIdx u' j) : ℝ) :=
    expect_congr rfl fun v _ => by simp [Q]
  rw [h1, h2] at h
  exact h

/-- **Section 6a, eq. (9)**: total coincidence probability across all `N` negative ports under
`IC.FourColor.transition` is at most `ρ * N`. -/
theorem coincidence_bound_eq9 {N L m w : ℕ} {Ω₂ : Type*} [Fintype Ω₂]
    (hN_pos : (0 : ℝ) < (N : ℝ)) (hm_pos : (0 : ℝ) < (m : ℝ))
    (hw_eq : (w : ℝ) = 4 * (L : ℝ))
    (α ρ : ℝ) (hrho : ((w : ℝ) + 2 * α) / (m : ℝ) ≤ ρ)
    (pLam : FinDist ((Fin N → Fin L) × (Fin N → Fin L)))
    (eLam : (Fin N → Fin L) × (Fin N → Fin L) → ℝ)
    (heLam_avg : ∑ lam, pLam.p lam * eLam lam ≤ 2 * α * (N : ℝ))
    (P : IC.FourColor.Word N → Ω₂ → ℝ) (hP0 : ∀ v u, 0 ≤ P v u) (hP1 : ∀ v, ∑ u, P v u = 1)
    (RIdx : Ω₂ → IC.FourColor.Word N)
    (heq8_trans : ∀ lam, 0 < pLam.p lam →
      (𝔼 v, ∑ v', IC.FourColor.transition v v' *
        ∑ k : Fin N, (dDist L m (lam.1 k) (v k) (v' k) : ℝ)) ≤
      (𝔼 v, ∑ v', IC.FourColor.transition v v' * ∑ u, ∑ u', P v u * P v' u' *
        ∑ j : Fin N, (dDist L m (lam.2 j) (RIdx u j) (RIdx u' j) : ℝ)) + eLam lam) :
    (∑ j : Fin N, 𝔼 v, ∑ v', IC.FourColor.transition v v' *
      ∑ u, ∑ u', P v u * P v' u' * (if RIdx u j = RIdx u' j then (1 : ℝ) else 0)) ≤
      ρ * (N : ℝ) := by
  let coincSum : ℝ := ∑ j : Fin N, 𝔼 v, ∑ v', IC.FourColor.transition v v' *
    ∑ u, ∑ u', P v u * P v' u' * (if RIdx u j = RIdx u' j then (1 : ℝ) else 0)
  have hlam_bound : ∀ lam, 0 < pLam.p lam →
      (m : ℝ) * coincSum ≤ (N : ℝ) * (w : ℝ) + eLam lam := by
    intro lam hlam
    have h8 := heq8_trans lam hlam
    have hLHS : (N : ℝ) * (m : ℝ) ≤
        𝔼 v, ∑ v', IC.FourColor.transition v v' *
          ∑ k : Fin N, (dDist L m (lam.1 k) (v k) (v' k) : ℝ) := by
      have hconst : (N : ℝ) * (m : ℝ) =
          𝔼 v : IC.FourColor.Word N, ∑ v', IC.FourColor.transition v v' * ((N : ℝ) * (m : ℝ)) := by
        rw [expect_doubly_stochastic_fst _ IC.FourColor.transition_sum, Fintype.expect_const]
      rw [hconst]
      refine expect_le_expect fun v _ => sum_le_sum fun v' _ => ?_
      by_cases ht : 0 < IC.FourColor.transition v v'
      · have hne : ∀ k, v k ≠ v' k := (IC.FourColor.transition_pos_iff v v').mp ht
        refine mul_le_mul_of_nonneg_left ?_ ht.le
        have hNm : (N : ℝ) * (m : ℝ) = ∑ _k : Fin N, (m : ℝ) := by simp
        rw [hNm]
        exact sum_le_sum fun k _ => by exact_mod_cast m_le_dDist_of_ne (lam.1 k) (hne k)
      · have ht0 : IC.FourColor.transition v v' = 0 :=
          le_antisymm (not_lt.mp ht) (IC.FourColor.transition_nonneg v v')
        simp [ht0]
    have hRHS :
        (𝔼 v, ∑ v', IC.FourColor.transition v v' * ∑ u, ∑ u', P v u * P v' u' *
          ∑ j : Fin N, (dDist L m (lam.2 j) (RIdx u j) (RIdx u' j) : ℝ)) ≤
        (N : ℝ) * (m : ℝ) - (m : ℝ) * coincSum + (N : ℝ) * (w : ℝ) := by
      have hpt : ∀ u u',
          ∑ j : Fin N, (dDist L m (lam.2 j) (RIdx u j) (RIdx u' j) : ℝ) ≤
            (N : ℝ) * (m : ℝ) + (N : ℝ) * (w : ℝ) -
              (m : ℝ) * ∑ j : Fin N, (if RIdx u j = RIdx u' j then (1 : ℝ) else 0) := by
        intro u u'
        have hsum_le : ∑ j : Fin N, (dDist L m (lam.2 j) (RIdx u j) (RIdx u' j) : ℝ) ≤
            ∑ j : Fin N, ((m : ℝ) + (w : ℝ) -
              (m : ℝ) * (if RIdx u j = RIdx u' j then (1 : ℝ) else 0)) := by
          refine sum_le_sum fun j _ => ?_
          have hd : (dDist L m (lam.2 j) (RIdx u j) (RIdx u' j) : ℝ) ≤
              ((if RIdx u j = RIdx u' j then (0 : ℝ) else (m : ℝ)) + (w : ℝ)) := by
            rw [hw_eq]
            have hnat := dDist_le_ite_add_w (m := m) (lam.2 j) (RIdx u j) (RIdx u' j)
            by_cases hEq : RIdx u j = RIdx u' j
            · simp only [hEq, ite_true, zero_add] at hnat ⊢
              exact_mod_cast hnat
            · simp only [hEq, ite_false] at hnat ⊢
              exact_mod_cast hnat
          split_ifs at hd ⊢ <;> linarith
        refine hsum_le.trans_eq ?_
        simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← mul_sum]
      have hstep :
          (𝔼 v, ∑ v', IC.FourColor.transition v v' * ∑ u, ∑ u', P v u * P v' u' *
            ∑ j : Fin N, (dDist L m (lam.2 j) (RIdx u j) (RIdx u' j) : ℝ)) ≤
          (𝔼 v, ∑ v', IC.FourColor.transition v v' * ∑ u, ∑ u', P v u * P v' u' *
            ((N : ℝ) * (m : ℝ) + (N : ℝ) * (w : ℝ) -
              (m : ℝ) * ∑ j : Fin N, (if RIdx u j = RIdx u' j then (1 : ℝ) else 0))) :=
        expect_le_expect fun v _ => sum_le_sum fun v' _ =>
          mul_le_mul_of_nonneg_left
            (sum_le_sum fun u _ => sum_le_sum fun u' _ =>
              mul_le_mul_of_nonneg_left (hpt u u') (mul_nonneg (hP0 v u) (hP0 v' u')))
            (IC.FourColor.transition_nonneg v v')
      refine hstep.trans_eq ?_
      have hinner : ∀ v v',
          ∑ u, ∑ u', P v u * P v' u' *
            ((N : ℝ) * (m : ℝ) + (N : ℝ) * (w : ℝ) -
              (m : ℝ) * ∑ j : Fin N, (if RIdx u j = RIdx u' j then (1 : ℝ) else 0)) =
          ((N : ℝ) * (m : ℝ) + (N : ℝ) * (w : ℝ)) -
            (m : ℝ) * ∑ j : Fin N, ∑ u, ∑ u', P v u * P v' u' *
              (if RIdx u j = RIdx u' j then (1 : ℝ) else 0) := by
        intro v v'
        have hPsum : ∑ u, ∑ u', P v u * P v' u' = 1 := by
          simp_rw [← mul_sum, hP1 v', mul_one, hP1 v]
        simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hPsum, one_mul]
        congr 1
        have hswap : ∑ u, ∑ u', P v u * P v' u' *
            ((m : ℝ) * ∑ j : Fin N, if RIdx u j = RIdx u' j then (1 : ℝ) else 0) =
            (m : ℝ) * ∑ u, ∑ u', ∑ j : Fin N, P v u * P v' u' *
              (if RIdx u j = RIdx u' j then (1 : ℝ) else 0) := by
          simp_rw [mul_sum]
          refine sum_congr rfl fun u _ => sum_congr rfl fun u' _ => sum_congr rfl fun j _ => by ring
        rw [hswap]
        congr 1
        rw [sum_comm]
        conv_lhs =>
          arg 2; ext u'
          rw [sum_comm]
        rw [sum_comm]
        refine sum_congr rfl fun j _ => sum_comm
      simp_rw [hinner, mul_sub, sum_sub_distrib, expect_sub_distrib,
        expect_doubly_stochastic_fst _ IC.FourColor.transition_sum, Fintype.expect_const]
      have hcoinc_eq :
          (𝔼 v, ∑ v', IC.FourColor.transition v v' *
            ((m : ℝ) * ∑ j : Fin N, ∑ u, ∑ u', P v u * P v' u' *
              (if RIdx u j = RIdx u' j then (1 : ℝ) else 0))) =
          (m : ℝ) * coincSum := by
        dsimp only [coincSum]
        rw [mul_sum]
        simp_rw [mul_expect]
        rw [← expect_sum_comm]
        refine Finset.expect_congr rfl fun v _ => ?_
        calc ∑ v', IC.FourColor.transition v v' *
                ((m : ℝ) * ∑ j : Fin N, ∑ u, ∑ u', P v u * P v' u' *
                  (if RIdx u j = RIdx u' j then (1 : ℝ) else 0))
            = ∑ v', ∑ j : Fin N, (m : ℝ) * (IC.FourColor.transition v v' *
                ∑ u, ∑ u', P v u * P v' u' *
                  (if RIdx u j = RIdx u' j then (1 : ℝ) else 0)) := by
              refine sum_congr rfl fun v' _ => ?_
              rw [← mul_assoc, mul_sum]
              exact sum_congr rfl fun j _ => by ring
          _ = ∑ j : Fin N, ∑ v', (m : ℝ) * (IC.FourColor.transition v v' *
                ∑ u, ∑ u', P v u * P v' u' *
                  (if RIdx u j = RIdx u' j then (1 : ℝ) else 0)) := sum_comm
          _ = ∑ j : Fin N, (m : ℝ) * ∑ v', IC.FourColor.transition v v' *
                ∑ u, ∑ u', P v u * P v' u' *
                  (if RIdx u j = RIdx u' j then (1 : ℝ) else 0) :=
              sum_congr rfl fun j _ => (mul_sum ..).symm
      rw [hcoinc_eq]; ring
    linarith
  have havg : (m : ℝ) * coincSum ≤ (N : ℝ) * (w : ℝ) + ∑ lam, pLam.p lam * eLam lam := by
    have hL : (m : ℝ) * coincSum = ∑ lam, pLam.p lam * ((m : ℝ) * coincSum) := by
      rw [← sum_mul, pLam.sum_eq_one, one_mul]
    have hR : (N : ℝ) * (w : ℝ) + ∑ lam, pLam.p lam * eLam lam =
        ∑ lam, pLam.p lam * ((N : ℝ) * (w : ℝ) + eLam lam) := by
      simp_rw [mul_add, sum_add_distrib, ← sum_mul, pLam.sum_eq_one, one_mul]
    rw [hL, hR]
    refine sum_le_sum fun lam _ => ?_
    by_cases hlam : 0 < pLam.p lam
    · exact mul_le_mul_of_nonneg_left (hlam_bound lam hlam) hlam.le
    · have h0 : pLam.p lam = 0 := le_antisymm (not_lt.mp hlam) (pLam.nonneg lam)
      simp [h0]
  have hdiv : coincSum ≤ (((w : ℝ) + 2 * α) / (m : ℝ)) * (N : ℝ) := by
    have hmul : (m : ℝ) * coincSum ≤ (m : ℝ) * ((((w : ℝ) + 2 * α) / (m : ℝ)) * (N : ℝ)) := by
      have hsimp : (m : ℝ) * ((((w : ℝ) + 2 * α) / (m : ℝ)) * (N : ℝ)) =
          ((w : ℝ) + 2 * α) * (N : ℝ) := by
        field_simp [hm_pos.ne']
      rw [hsimp]
      linarith [havg, heLam_avg]
    exact le_of_mul_le_mul_left hmul hm_pos
  exact hdiv.trans (mul_le_mul_of_nonneg_right hrho hN_pos.le)

/-- **Section 6b (Missing-coordinate bound)**: flipping only the unused positive coordinates
`I = univ \ image i0` leaves every predicted output unchanged, yielding `|I| ≤ 5 τ N`. -/
theorem missing_coords_bound {N L m w : ℕ} {Ω₂ : Type*} [Fintype Ω₂]
    (hm_pos : (0 : ℝ) < (m : ℝ)) (hw_eq : (w : ℝ) = 4 * (L : ℝ)) (hwm : (w : ℝ) ≤ (m : ℝ))
    (α τ : ℝ) (hτ_nonneg : 0 ≤ τ) (h2am : 2 * α ≤ (m : ℝ) * τ)
    (pLam : FinDist ((Fin N → Fin L) × (Fin N → Fin L)))
    (eLam : (Fin N → Fin L) × (Fin N → Fin L) → ℝ)
    (heLam_avg : ∑ lam, pLam.p lam * eLam lam ≤ 2 * α * (N : ℝ))
    (P : IC.FourColor.Word N → Ω₂ → ℝ) (hP0 : ∀ v u, 0 ≤ P v u) (hP1 : ∀ v, ∑ u, P v u = 1)
    (RIdx : Ω₂ → IC.FourColor.Word N)
    (i0 : Fin N → Fin N) (σ : Fin N → Equiv.Perm (Fin 4))
    (hi0_err : (∑ j : Fin N, 𝔼 v, ∑ u, P v u *
      (if RIdx u j = σ j (v (i0 j)) then (0 : ℝ) else 1)) ≤ τ * (N : ℝ))
    (heq8_inv : ∀ (φ : IC.FourColor.Word N → IC.FourColor.Word N), Function.Involutive φ →
      ∀ lam, 0 < pLam.p lam →
        (𝔼 v, ∑ k : Fin N, (dDist L m (lam.1 k) (v k) (φ v k) : ℝ)) ≤
        (𝔼 v, ∑ u, ∑ u', P v u * P (φ v) u' *
          ∑ j : Fin N, (dDist L m (lam.2 j) (RIdx u j) (RIdx u' j) : ℝ)) + eLam lam) :
    (((univ \ univ.image i0).card : ℝ)) ≤ 5 * τ * (N : ℝ) := by
  let I : Finset (Fin N) := univ \ univ.image i0
  let flipI : IC.FourColor.Word N → IC.FourColor.Word N :=
    fun v k => if k ∈ I then partner 0 (v k) else v k
  have hflipI_inv : Function.Involutive flipI := by
    intro v; ext k; dsimp only [flipI]
    split_ifs <;> simp [partner_self]
  have hlam_I : ∀ lam, 0 < pLam.p lam →
      (m : ℝ) * (I.card : ℝ) ≤
        2 * ((m : ℝ) + (w : ℝ)) * (τ * (N : ℝ)) + eLam lam := by
    intro lam hlam
    have h8 := heq8_inv flipI hflipI_inv lam hlam
    have hLHS : (m : ℝ) * (I.card : ℝ) ≤
        𝔼 v, ∑ k : Fin N, (dDist L m (lam.1 k) (v k) (flipI v k) : ℝ) := by
      rw [← Fintype.expect_const (ι := IC.FourColor.Word N) ((m : ℝ) * (I.card : ℝ))]
      refine expect_le_expect fun v _ => ?_
      have hI_sum : (m : ℝ) * (I.card : ℝ) = ∑ _k ∈ I, (m : ℝ) := by simp [mul_comm]
      rw [hI_sum]
      refine (sum_le_sum fun k hk => ?_).trans
        (sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _)
      have hne : v k ≠ flipI v k := by
        dsimp only [flipI]; rw [ite_eq_left hk]; exact (partner_ne 0 (v k)).symm
      exact_mod_cast m_le_dDist_of_ne (lam.1 k) hne
    have hRHS :
        (𝔼 v, ∑ u, ∑ u', P v u * P (flipI v) u' *
          ∑ j : Fin N, (dDist L m (lam.2 j) (RIdx u j) (RIdx u' j) : ℝ)) ≤
        2 * ((m : ℝ) + (w : ℝ)) * (τ * (N : ℝ)) := by
      have hpt : ∀ v u u' j,
          (dDist L m (lam.2 j) (RIdx u j) (RIdx u' j) : ℝ) ≤
            ((m : ℝ) + (w : ℝ)) *
              ((if RIdx u j = σ j (v (i0 j)) then (0 : ℝ) else 1) +
                (if RIdx u' j = σ j (flipI v (i0 j)) then (0 : ℝ) else 1)) := by
        intro v u u' j
        have hnotI : i0 j ∉ I := by
          simp only [I, mem_sdiff, mem_image, mem_univ, true_and, not_not]
          exact ⟨j, rfl⟩
        have hflip_eq : flipI v (i0 j) = v (i0 j) := by
          dsimp only [flipI]; rw [ite_eq_right hnotI]
        have hd : (dDist L m (lam.2 j) (RIdx u j) (RIdx u' j) : ℝ) ≤ (m : ℝ) + (w : ℝ) := by
          rw [hw_eq]; exact_mod_cast dDist_le (m := m) (lam.2 j) (RIdx u j) (RIdx u' j)
        by_cases h1 : RIdx u j = σ j (v (i0 j))
        · by_cases h2 : RIdx u' j = σ j (flipI v (i0 j))
          · have hEq : RIdx u j = RIdx u' j := by rw [h1, h2, hflip_eq]
            rw [ite_eq_left h1, ite_eq_left h2, hEq, dDist_self]
            norm_num
          · rw [ite_eq_left h1, ite_eq_right h2]; linarith
        · have hge1 : (1 : ℝ) ≤
              (if RIdx u j = σ j (v (i0 j)) then (0 : ℝ) else 1) +
              (if RIdx u' j = σ j (flipI v (i0 j)) then (0 : ℝ) else 1) := by
            rw [ite_eq_right h1]; split_ifs <;> norm_num
          have hmw_nn : (0 : ℝ) ≤ (m : ℝ) + (w : ℝ) := by positivity
          nlinarith
      have hstep :
          (𝔼 v, ∑ u, ∑ u', P v u * P (flipI v) u' *
            ∑ j : Fin N, (dDist L m (lam.2 j) (RIdx u j) (RIdx u' j) : ℝ)) ≤
          (𝔼 v, ∑ u, ∑ u', P v u * P (flipI v) u' *
            ∑ j : Fin N, ((m : ℝ) + (w : ℝ)) *
              ((if RIdx u j = σ j (v (i0 j)) then (0 : ℝ) else 1) +
                (if RIdx u' j = σ j (flipI v (i0 j)) then (0 : ℝ) else 1))) :=
        expect_le_expect fun v _ => sum_le_sum fun u _ => sum_le_sum fun u' _ =>
          mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hpt v u u' j)
            (mul_nonneg (hP0 v u) (hP0 (flipI v) u'))
      have heq_rhs :
          (𝔼 v, ∑ u, ∑ u', P v u * P (flipI v) u' *
            ∑ j : Fin N, ((m : ℝ) + (w : ℝ)) *
              ((if RIdx u j = σ j (v (i0 j)) then (0 : ℝ) else 1) +
                (if RIdx u' j = σ j (flipI v (i0 j)) then (0 : ℝ) else 1))) =
          2 * ((m : ℝ) + (w : ℝ)) *
            (∑ j : Fin N, 𝔼 v, ∑ u, P v u *
              (if RIdx u j = σ j (v (i0 j)) then (0 : ℝ) else 1)) := by
        have hinner : ∀ v,
            ∑ u, ∑ u', P v u * P (flipI v) u' *
              ∑ j : Fin N, ((m : ℝ) + (w : ℝ)) *
                ((if RIdx u j = σ j (v (i0 j)) then (0 : ℝ) else 1) +
                  (if RIdx u' j = σ j (flipI v (i0 j)) then (0 : ℝ) else 1)) =
            ((m : ℝ) + (w : ℝ)) *
              ((∑ j : Fin N, ∑ u, P v u *
                  (if RIdx u j = σ j (v (i0 j)) then (0 : ℝ) else 1)) +
                (∑ j : Fin N, ∑ u', P (flipI v) u' *
                  (if RIdx u' j = σ j (flipI v (i0 j)) then (0 : ℝ) else 1))) := by
          intro v
          have h1 : ∀ u u',
              P v u * P (flipI v) u' *
                ∑ j : Fin N, ((m : ℝ) + (w : ℝ)) *
                  ((if RIdx u j = σ j (v (i0 j)) then (0 : ℝ) else 1) +
                    (if RIdx u' j = σ j (flipI v (i0 j)) then (0 : ℝ) else 1)) =
              ((m : ℝ) + (w : ℝ)) *
                ((P v u * P (flipI v) u' *
                    ∑ j : Fin N, (if RIdx u j = σ j (v (i0 j)) then (0 : ℝ) else 1)) +
                  (P v u * P (flipI v) u' *
                    ∑ j : Fin N, (if RIdx u' j = σ j (flipI v (i0 j)) then (0 : ℝ) else 1))) := by
            intro u u'; rw [← mul_sum, sum_add_distrib]; ring
          simp_rw [h1]
          simp_rw [← mul_sum]
          simp_rw [sum_add_distrib]
          congr 1; congr 1
          · have hA : ∑ u, ∑ u', P v u * P (flipI v) u' *
                  ∑ j : Fin N, (if RIdx u j = σ j (v (i0 j)) then (0 : ℝ) else 1) =
                ∑ u, P v u *
                  ∑ j : Fin N, (if RIdx u j = σ j (v (i0 j)) then (0 : ℝ) else 1) := by
              refine sum_congr rfl fun u _ => ?_
              let g : ℝ := ∑ j : Fin N, (if RIdx u j = σ j (v (i0 j)) then (0 : ℝ) else 1)
              calc ∑ u', P v u * P (flipI v) u' * g
                  = (∑ u', P (flipI v) u') * (P v u * g) := by
                      rw [sum_mul]; exact sum_congr rfl fun u' _ => by ring
                _ = P v u * g := by rw [hP1 (flipI v), one_mul]
            rw [hA]
            simp_rw [mul_sum]
            exact sum_comm
          · have hB : ∑ u, ∑ u', P v u * P (flipI v) u' *
                  ∑ j : Fin N, (if RIdx u' j = σ j (flipI v (i0 j)) then (0 : ℝ) else 1) =
                ∑ u', P (flipI v) u' *
                  ∑ j : Fin N, (if RIdx u' j = σ j (flipI v (i0 j)) then (0 : ℝ) else 1) := by
              rw [sum_comm]
              refine sum_congr rfl fun u' _ => ?_
              let g : ℝ := ∑ j : Fin N, (if RIdx u' j = σ j (flipI v (i0 j)) then (0 : ℝ) else 1)
              calc ∑ u, P v u * P (flipI v) u' * g
                  = (∑ u, P v u) * (P (flipI v) u' * g) := by
                      rw [sum_mul]; exact sum_congr rfl fun u _ => by ring
                _ = P (flipI v) u' * g := by rw [hP1 v, one_mul]
            rw [hB]
            simp_rw [mul_sum]
            exact sum_comm
        simp_rw [hinner]
        rw [← mul_expect, expect_add_distrib]
        have hinv : (𝔼 v, ∑ j : Fin N, ∑ u', P (flipI v) u' *
              (if RIdx u' j = σ j (flipI v (i0 j)) then (0 : ℝ) else 1)) =
            𝔼 v, ∑ j : Fin N, ∑ u, P v u *
              (if RIdx u j = σ j (v (i0 j)) then (0 : ℝ) else 1) :=
          Fintype.expect_equiv hflipI_inv.toPerm _ _ fun _ => rfl
        rw [hinv, expect_sum_comm]
        ring
      rw [heq_rhs] at hstep
      exact hstep.trans (mul_le_mul_of_nonneg_left hi0_err (by positivity))
    linarith
  have havg : (m : ℝ) * (I.card : ℝ) ≤
      2 * ((m : ℝ) + (w : ℝ)) * (τ * (N : ℝ)) + ∑ lam, pLam.p lam * eLam lam := by
    have hL : (m : ℝ) * (I.card : ℝ) = ∑ lam, pLam.p lam * ((m : ℝ) * (I.card : ℝ)) := by
      rw [← sum_mul, pLam.sum_eq_one, one_mul]
    have hR : 2 * ((m : ℝ) + (w : ℝ)) * (τ * (N : ℝ)) + ∑ lam, pLam.p lam * eLam lam =
        ∑ lam, pLam.p lam * (2 * ((m : ℝ) + (w : ℝ)) * (τ * (N : ℝ)) + eLam lam) := by
      simp_rw [mul_add, sum_add_distrib, ← sum_mul, pLam.sum_eq_one, one_mul]
    rw [hL, hR]
    refine sum_le_sum fun lam _ => ?_
    by_cases hlam : 0 < pLam.p lam
    · exact mul_le_mul_of_nonneg_left (hlam_I lam hlam) hlam.le
    · have h0 : pLam.p lam = 0 := le_antisymm (not_lt.mp hlam) (pLam.nonneg lam)
      simp [h0]
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have h1 : 2 * ((m : ℝ) + (w : ℝ)) * (τ * (N : ℝ)) ≤ 4 * (m : ℝ) * (τ * (N : ℝ)) := by
    have hτN : 0 ≤ τ * (N : ℝ) := mul_nonneg hτ_nonneg hN_nn
    nlinarith [hwm]
  have h2 : 2 * α * (N : ℝ) ≤ (m : ℝ) * (τ * (N : ℝ)) := by
    have := mul_le_mul_of_nonneg_right h2am hN_nn
    linarith
  have htot : (m : ℝ) * (I.card : ℝ) ≤ (m : ℝ) * (5 * τ * (N : ℝ)) := by
    linarith [havg, heLam_avg, h1, h2]
  exact le_of_mul_le_mul_left htot hm_pos

/-- **Section 6c (Fixed bijection extraction)**: repairs `i0` into a fixed permutation
`iPerm : Equiv.Perm (Fin N)` with total prediction error at most `6 τ N`. -/
theorem bijection_prediction_error {N : ℕ} {Ω₂ : Type*} [Fintype Ω₂]
    (τ : ℝ) (P : IC.FourColor.Word N → Ω₂ → ℝ)
    (hP0 : ∀ v u, 0 ≤ P v u) (hP1 : ∀ v, ∑ u, P v u = 1)
    (RIdx : Ω₂ → IC.FourColor.Word N)
    (i0 : Fin N → Fin N) (σ : Fin N → Equiv.Perm (Fin 4))
    (hi0_err : (∑ j : Fin N, 𝔼 v, ∑ u, P v u *
      (if RIdx u j = σ j (v (i0 j)) then (0 : ℝ) else 1)) ≤ τ * (N : ℝ))
    (hI_card : ((univ \ univ.image i0).card : ℝ) ≤ 5 * τ * (N : ℝ)) :
    ∃ iPerm : Equiv.Perm (Fin N),
      (∑ j : Fin N, 𝔼 v, ∑ u, P v u *
        (if RIdx u j = σ j (v (iPerm j)) then (0 : ℝ) else 1)) ≤ 6 * τ * (N : ℝ) := by
  obtain ⟨iPerm, hiPerm_disagree⟩ := exists_perm_disagree_le_missing i0
  refine ⟨iPerm, ?_⟩
  have hpt : ∀ j : Fin N,
      (𝔼 v, ∑ u, P v u * (if RIdx u j = σ j (v (iPerm j)) then (0 : ℝ) else 1)) ≤
      (𝔼 v, ∑ u, P v u * (if RIdx u j = σ j (v (i0 j)) then (0 : ℝ) else 1)) +
        (if iPerm j ≠ i0 j then (1 : ℝ) else 0) := by
    intro j
    by_cases hEq : iPerm j = i0 j
    · simp [hEq]
    · simp only [hEq, ne_eq, not_false_eq_true, ite_true]
      have hle1 : (𝔼 v, ∑ u, P v u *
          (if RIdx u j = σ j (v (iPerm j)) then (0 : ℝ) else 1)) ≤ 1 := by
        have hstep : (𝔼 v, ∑ u, P v u *
            (if RIdx u j = σ j (v (iPerm j)) then (0 : ℝ) else 1)) ≤
            𝔼 v : IC.FourColor.Word N, ∑ u, P v u := by
          refine expect_le_expect fun v _ => sum_le_sum fun u _ => ?_
          have h1 : (if RIdx u j = σ j (v (iPerm j)) then (0 : ℝ) else 1) ≤ 1 := by
            split_ifs <;> norm_num
          nlinarith [hP0 v u]
        refine hstep.trans_eq ?_
        simp_rw [hP1, Fintype.expect_const]
      have hnn : 0 ≤ 𝔼 v, ∑ u, P v u *
          (if RIdx u j = σ j (v (i0 j)) then (0 : ℝ) else 1) :=
        expect_nonneg fun v _ => sum_nonneg fun u _ =>
          mul_nonneg (hP0 v u) (by split_ifs <;> norm_num)
      linarith
  have hsum := sum_le_sum fun j (_ : j ∈ univ) => hpt j
  rw [sum_add_distrib] at hsum
  have hcard_dis : (∑ j : Fin N, if iPerm j ≠ i0 j then (1 : ℝ) else 0) =
      ((univ.filter (fun j => iPerm j ≠ i0 j)).card : ℝ) := by
    rw [Finset.sum_boole]
  have hdis_le : ((univ.filter (fun j => iPerm j ≠ i0 j)).card : ℝ) ≤
      ((univ \ univ.image i0).card : ℝ) := by
    exact_mod_cast hiPerm_disagree
  linarith

/-- **Section 7 (Label-preserving derangement bound)**: applying per-port separating matchings
`exists_separating_matching` to the fixed bijection `iPerm` bounds the expected label mismatches
by `12 w τ N + E[e_Λ]`. -/
theorem derangement_label_mismatch_bound {N L m w : ℕ} {Ω₂ : Type*} [Fintype Ω₂]
    (hw_eq : (w : ℝ) = 4 * (L : ℝ)) (τ : ℝ)
    (pLam : FinDist ((Fin N → Fin L) × (Fin N → Fin L)))
    (eLam : (Fin N → Fin L) × (Fin N → Fin L) → ℝ)
    (P : IC.FourColor.Word N → Ω₂ → ℝ) (hP0 : ∀ v u, 0 ≤ P v u) (hP1 : ∀ v, ∑ u, P v u = 1)
    (RIdx : Ω₂ → IC.FourColor.Word N)
    (iPerm : Equiv.Perm (Fin N)) (σ : Fin N → Equiv.Perm (Fin 4))
    (hiPerm_err : (∑ j : Fin N, 𝔼 v, ∑ u, P v u *
      (if RIdx u j = σ j (v (iPerm j)) then (0 : ℝ) else 1)) ≤ 6 * τ * (N : ℝ))
    (heq8_inv : ∀ (φ : IC.FourColor.Word N → IC.FourColor.Word N), Function.Involutive φ →
      ∀ lam, 0 < pLam.p lam →
        (𝔼 v, ∑ k : Fin N, (dDist L m (lam.1 k) (v k) (φ v k) : ℝ)) ≤
        (𝔼 v, ∑ u, ∑ u', P v u * P (φ v) u' *
          ∑ j : Fin N, (dDist L m (lam.2 j) (RIdx u j) (RIdx u' j) : ℝ)) + eLam lam) :
    (∑ lam, pLam.p lam * ∑ j : Fin N, (if lam.1 (iPerm j) ≠ lam.2 j then (1 : ℝ) else 0)) ≤
      12 * (w : ℝ) * τ * (N : ℝ) + ∑ lam, pLam.p lam * eLam lam := by
  have hlam_mismatch : ∀ lam, 0 < pLam.p lam →
      (∑ j : Fin N, if lam.1 (iPerm j) ≠ lam.2 j then (1 : ℝ) else 0) ≤
        12 * (w : ℝ) * τ * (N : ℝ) + eLam lam := by
    intro lam hlam
    choose r hr using fun j : Fin N =>
      exists_separating_matching (lam.1 (iPerm j)) (lam.2 j) (σ j)
    have hr_real : ∀ j : Fin N,
        (if lam.1 (iPerm j) ≠ lam.2 j then (1 : ℝ) else 0) ≤
          (tVal L (lam.1 (iPerm j)) (r j) : ℝ) -
            (tVal L (lam.2 j) (permMatching (σ j) (r j)) : ℝ) := by
      intro j
      have hInt := hr j
      by_cases hne : lam.1 (iPerm j) ≠ lam.2 j
      · rw [ite_eq_left hne] at hInt ⊢
        exact_mod_cast hInt
      · rw [ite_eq_right hne] at hInt ⊢
        exact_mod_cast hInt
    let flipR : IC.FourColor.Word N → IC.FourColor.Word N :=
      fun v k => partner (r (iPerm.symm k)) (v k)
    have hflipR_inv : Function.Involutive flipR := by
      intro v; funext k; exact partner_self _ _
    have h8 := heq8_inv flipR hflipR_inv lam hlam
    have hLHS :
        (𝔼 v, ∑ k : Fin N, (dDist L m (lam.1 k) (v k) (flipR v k) : ℝ)) =
        ∑ j : Fin N, ((m : ℝ) + (tVal L (lam.1 (iPerm j)) (r j) : ℝ)) := by
      have hconst : ∀ v : IC.FourColor.Word N,
          ∑ k : Fin N, (dDist L m (lam.1 k) (v k) (flipR v k) : ℝ) =
            ∑ j : Fin N, ((m : ℝ) + (tVal L (lam.1 (iPerm j)) (r j) : ℝ)) := by
        intro v
        rw [← Equiv.sum_comp iPerm (fun k => (dDist L m (lam.1 k) (v k) (flipR v k) : ℝ))]
        refine sum_congr rfl fun j _ => ?_
        have hfl : flipR v (iPerm j) = partner (r j) (v (iPerm j)) := by
          dsimp only [flipR]; rw [Equiv.symm_apply_apply]
        rw [hfl, dDist_partner]; push_cast; rfl
      simp_rw [hconst, Fintype.expect_const]
    have hRHS :
        (𝔼 v, ∑ u, ∑ u', P v u * P (flipR v) u' *
          ∑ j : Fin N, (dDist L m (lam.2 j) (RIdx u j) (RIdx u' j) : ℝ)) ≤
        (∑ j : Fin N, ((m : ℝ) + (tVal L (lam.2 j) (permMatching (σ j) (r j)) : ℝ))) +
          12 * (w : ℝ) * τ * (N : ℝ) := by
      have hpt : ∀ v u u' j,
          (dDist L m (lam.2 j) (RIdx u j) (RIdx u' j) : ℝ) ≤
            ((m : ℝ) + (tVal L (lam.2 j) (permMatching (σ j) (r j)) : ℝ)) +
              (w : ℝ) *
                ((if RIdx u j = σ j (v (iPerm j)) then (0 : ℝ) else 1) +
                  (if RIdx u' j = σ j (flipR v (iPerm j)) then (0 : ℝ) else 1)) := by
        intro v u u' j
        have hfl : flipR v (iPerm j) = partner (r j) (v (iPerm j)) := by
          dsimp only [flipR]; rw [Equiv.symm_apply_apply]
        have hd : (dDist L m (lam.2 j) (RIdx u j) (RIdx u' j) : ℝ) ≤ (m : ℝ) + (w : ℝ) := by
          rw [hw_eq]; exact_mod_cast dDist_le (m := m) (lam.2 j) (RIdx u j) (RIdx u' j)
        by_cases h1 : RIdx u j = σ j (v (iPerm j))
        · by_cases h2 : RIdx u' j = σ j (flipR v (iPerm j))
          · rw [h1, h2, hfl, dDist_partner_perm]
            simp only [ite_true, add_zero, mul_zero]
            push_cast; exact le_rfl
          · rw [ite_eq_left h1, ite_eq_right h2]
            linarith [Nat.cast_nonneg (α := ℝ) (tVal L (lam.2 j) (permMatching (σ j) (r j)))]
        · have hge1 : (1 : ℝ) ≤
              (if RIdx u j = σ j (v (iPerm j)) then (0 : ℝ) else 1) +
              (if RIdx u' j = σ j (flipR v (iPerm j)) then (0 : ℝ) else 1) := by
            rw [ite_eq_right h1]; split_ifs <;> norm_num
          have hw_nn : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg _
          nlinarith [Nat.cast_nonneg (α := ℝ) (tVal L (lam.2 j) (permMatching (σ j) (r j)))]
      have hstep :
          (𝔼 v, ∑ u, ∑ u', P v u * P (flipR v) u' *
            ∑ j : Fin N, (dDist L m (lam.2 j) (RIdx u j) (RIdx u' j) : ℝ)) ≤
          (𝔼 v, ∑ u, ∑ u', P v u * P (flipR v) u' *
            ∑ j : Fin N, (((m : ℝ) + (tVal L (lam.2 j) (permMatching (σ j) (r j)) : ℝ)) +
              (w : ℝ) *
                ((if RIdx u j = σ j (v (iPerm j)) then (0 : ℝ) else 1) +
                  (if RIdx u' j = σ j (flipR v (iPerm j)) then (0 : ℝ) else 1)))) :=
        expect_le_expect fun v _ => sum_le_sum fun u _ => sum_le_sum fun u' _ =>
          mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => hpt v u u' j)
            (mul_nonneg (hP0 v u) (hP0 (flipR v) u'))
      have heq_rhs :
          (𝔼 v, ∑ u, ∑ u', P v u * P (flipR v) u' *
            ∑ j : Fin N, (((m : ℝ) + (tVal L (lam.2 j) (permMatching (σ j) (r j)) : ℝ)) +
              (w : ℝ) *
                ((if RIdx u j = σ j (v (iPerm j)) then (0 : ℝ) else 1) +
                  (if RIdx u' j = σ j (flipR v (iPerm j)) then (0 : ℝ) else 1)))) =
          (∑ j : Fin N, ((m : ℝ) + (tVal L (lam.2 j) (permMatching (σ j) (r j)) : ℝ))) +
            2 * (w : ℝ) *
              (∑ j : Fin N, 𝔼 v, ∑ u, P v u *
                (if RIdx u j = σ j (v (iPerm j)) then (0 : ℝ) else 1)) := by
        have hinner : ∀ v,
            ∑ u, ∑ u', P v u * P (flipR v) u' *
              ∑ j : Fin N, (((m : ℝ) + (tVal L (lam.2 j) (permMatching (σ j) (r j)) : ℝ)) +
                (w : ℝ) *
                  ((if RIdx u j = σ j (v (iPerm j)) then (0 : ℝ) else 1) +
                    (if RIdx u' j = σ j (flipR v (iPerm j)) then (0 : ℝ) else 1))) =
            (∑ j : Fin N, ((m : ℝ) + (tVal L (lam.2 j) (permMatching (σ j) (r j)) : ℝ))) +
              (w : ℝ) *
                ((∑ j : Fin N, ∑ u, P v u *
                    (if RIdx u j = σ j (v (iPerm j)) then (0 : ℝ) else 1)) +
                  (∑ j : Fin N, ∑ u', P (flipR v) u' *
                    (if RIdx u' j = σ j (flipR v (iPerm j)) then (0 : ℝ) else 1))) := by
          intro v
          have hPsum : ∑ u, ∑ u', P v u * P (flipR v) u' = 1 := by
            simp_rw [← mul_sum, hP1 (flipR v), mul_one, hP1 v]
          have hsplit : ∀ u u',
              P v u * P (flipR v) u' *
                ∑ j : Fin N, (((m : ℝ) + (tVal L (lam.2 j) (permMatching (σ j) (r j)) : ℝ)) +
                  (w : ℝ) *
                    ((if RIdx u j = σ j (v (iPerm j)) then (0 : ℝ) else 1) +
                      (if RIdx u' j = σ j (flipR v (iPerm j)) then (0 : ℝ) else 1))) =
              P v u * P (flipR v) u' *
                (∑ j : Fin N, ((m : ℝ) + (tVal L (lam.2 j) (permMatching (σ j) (r j)) : ℝ))) +
              (w : ℝ) *
                ((P v u * P (flipR v) u' *
                    ∑ j : Fin N, (if RIdx u j = σ j (v (iPerm j)) then (0 : ℝ) else 1)) +
                  (P v u * P (flipR v) u' *
                    ∑ j : Fin N, (if RIdx u' j = σ j (flipR v (iPerm j)) then (0 : ℝ) else 1))) := by
            intro u u'
            rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_add_distrib]
            ring
          simp_rw [hsplit]
          simp_rw [sum_add_distrib]
          simp_rw [← sum_mul, hPsum, one_mul]
          simp_rw [← mul_sum]
          simp_rw [sum_add_distrib]
          congr 1; congr 1; congr 1
          · have hA : ∑ u, ∑ u', P v u * P (flipR v) u' *
                  ∑ j : Fin N, (if RIdx u j = σ j (v (iPerm j)) then (0 : ℝ) else 1) =
                ∑ u, P v u *
                  ∑ j : Fin N, (if RIdx u j = σ j (v (iPerm j)) then (0 : ℝ) else 1) := by
              refine sum_congr rfl fun u _ => ?_
              let g : ℝ := ∑ j : Fin N, (if RIdx u j = σ j (v (iPerm j)) then (0 : ℝ) else 1)
              calc ∑ u', P v u * P (flipR v) u' * g
                  = (∑ u', P (flipR v) u') * (P v u * g) := by
                      rw [sum_mul]; exact sum_congr rfl fun u' _ => by ring
                _ = P v u * g := by rw [hP1 (flipR v), one_mul]
            rw [hA]
            simp_rw [mul_sum]
            exact sum_comm
          · have hB : ∑ u, ∑ u', P v u * P (flipR v) u' *
                  ∑ j : Fin N, (if RIdx u' j = σ j (flipR v (iPerm j)) then (0 : ℝ) else 1) =
                ∑ u', P (flipR v) u' *
                  ∑ j : Fin N, (if RIdx u' j = σ j (flipR v (iPerm j)) then (0 : ℝ) else 1) := by
              rw [sum_comm]
              refine sum_congr rfl fun u' _ => ?_
              let g : ℝ := ∑ j : Fin N, (if RIdx u' j = σ j (flipR v (iPerm j)) then (0 : ℝ) else 1)
              calc ∑ u, P v u * P (flipR v) u' * g
                  = (∑ u, P v u) * (P (flipR v) u' * g) := by
                      rw [sum_mul]; exact sum_congr rfl fun u _ => by ring
                _ = P (flipR v) u' * g := by rw [hP1 v, one_mul]
            rw [hB]
            simp_rw [mul_sum]
            exact sum_comm
        simp_rw [hinner]
        rw [expect_add_distrib, Fintype.expect_const, ← mul_expect, expect_add_distrib]
        have hinv : (𝔼 v, ∑ j : Fin N, ∑ u', P (flipR v) u' *
              (if RIdx u' j = σ j (flipR v (iPerm j)) then (0 : ℝ) else 1)) =
            𝔼 v, ∑ j : Fin N, ∑ u, P v u *
              (if RIdx u j = σ j (v (iPerm j)) then (0 : ℝ) else 1) :=
          Fintype.expect_equiv hflipR_inv.toPerm _ _ fun _ => rfl
        rw [hinv, expect_sum_comm]
        ring
      rw [heq_rhs] at hstep
      have hw_nn : (0 : ℝ) ≤ 2 * (w : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hiPerm_err hw_nn
      linarith
    have hdiff : (∑ j : Fin N, if lam.1 (iPerm j) ≠ lam.2 j then (1 : ℝ) else 0) ≤
        (∑ j : Fin N, ((m : ℝ) + (tVal L (lam.1 (iPerm j)) (r j) : ℝ))) -
          (∑ j : Fin N, ((m : ℝ) + (tVal L (lam.2 j) (permMatching (σ j) (r j)) : ℝ))) := by
      rw [← sum_sub_distrib]
      refine sum_le_sum fun j _ => ?_
      linarith [hr_real j]
    linarith
  have hR : 12 * (w : ℝ) * τ * (N : ℝ) + ∑ lam, pLam.p lam * eLam lam =
      ∑ lam, pLam.p lam * (12 * (w : ℝ) * τ * (N : ℝ) + eLam lam) := by
    simp_rw [mul_add, sum_add_distrib, ← sum_mul, pLam.sum_eq_one, one_mul]
  rw [hR]
  refine sum_le_sum fun lam _ => ?_
  by_cases hlam : 0 < pLam.p lam
  · exact mul_le_mul_of_nonneg_left (hlam_mismatch lam hlam) hlam.le
  · have h0 : pLam.p lam = 0 := le_antisymm (not_lt.mp hlam) (pLam.nonneg lam)
    simp [h0]

end ModularConverseSteps

section NoConverse

set_option maxHeartbeats 800000 in
/-- **Single-blocklength unweighted failing-root multi-letter NO converse (Sections 5–7)**:
for any finite-action instance `T` with `0 < T.nGen`, any fixed blocklength `n > 0` such that
every size-`n` action `σ` has at least `(1/2) * σ.N` failing roots, and any independent input
distributions `μ1, μ2`, we have `I(X₁ⁿ; Y₁ⁿ) + I(X₂ⁿ; Y₂ⁿ) ≤ n * (B - ε)`. -/
theorem no_sum_MI_le_of_failingRoots (T : SubgroupTestData)
    (hg : 0 < T.nGen)
    {n : ℕ} (hn : 0 < n)
    (hno : ∀ σ : FiniteAction T.nGen, σ.N = n →
      (1 : ℝ) / 2 * (σ.N : ℝ) ≤ ((IC.Registry.failingRoots T σ).card : ℝ))
    (μ1 : FinDist (Fin n → In1 T)) (μ2 : FinDist (Fin n → In2 T)) :
    let μ := μ1.prod μ2
    MI (μ.map (fun p => (p.1, Y1Of p.1 p.2))) +
      MI (μ.map (fun p => (p.2, Y2Of p.1 p.2))) ≤
        (n : ℝ) * ((benchB T : ℝ) - epsReal T) := by
  intro μ
  by_contra hgt
  push Not at hgt
  -- Notation and basic positivity
  let N : ℕ := n * T.nGen
  have hN : 0 < N := Nat.mul_pos hn hg
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hn_le_N : (n : ℝ) ≤ (N : ℝ) := by
    have : n ≤ n * T.nGen := Nat.le_mul_of_pos_right n hg
    exact_mod_cast this
  let L := LParam T
  let m := mParam T
  let w := wParam T
  let J := JParam T
  let α := IC.Registry.alpha T (1 / 2)
  let τ : ℝ := (tauInv T : ℝ)⁻¹
  let ρ : ℝ := (rhoInv T : ℝ)⁻¹
  let ε := epsReal T
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (JParam_pos T)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (mParam_pos T)
  have hα_pos : 0 < α := alpha_pos hg
  have hε_pos : 0 < ε := epsReal_pos T
  have hτ_nonneg : 0 ≤ τ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hw_eq : (w : ℝ) = (4 * L : ℝ) := by
    change ((4 * LParam T : ℕ) : ℝ) = (4 * (LParam T : ℝ))
    push_cast; rfl
  -- Indexed port bijection `port : Fin N ≃ Port T n`
  let port : Fin N ≃ Port T n := finProdFinEquiv.symm
  let pSR := μ2.map (fun x2 => (SOf x2, ROf x2))
  -- Step 0: Extract all three deficits from `info_budget_eq5`
  have hbud := info_budget_eq5 μ1 μ2
  have hSlack : (n * benchB T : ℝ) -
      (MI (μ.map (fun p => (p.1, Y1Of p.1 p.2))) +
        MI (μ.map (fun p => (p.2, Y2Of p.1 p.2)))) < (n : ℝ) * ε := by
    linarith
  have hZX_def_nn : 0 ≤ ((n * bParam T + N * FParam T : ℕ) : ℝ) -
      H (μ1.map (fun x1 => (ZOf x1, XOf x1))) := by
    linarith [H_ZX_le μ1]
  have hS_def_nn : 0 ≤ ((2 * N : ℕ) : ℝ) - H (μ2.map SOf) := by
    linarith [H_S_le μ2]
  have hbBar_nn : 0 ≤ ∑ sr : (Port T n → Fin 4) × (Port T n → Fin 4),
      pSR.p sr * bBar μ1 sr.1 sr.2 :=
    sum_bBar_nonneg μ1 μ2
  have hZX_def : ((n * bParam T + N * FParam T : ℕ) : ℝ) -
      H (μ1.map (fun x1 => (ZOf x1, XOf x1))) ≤ (n : ℝ) * ε := by
    linarith
  have hS_def : ((2 * N : ℕ) : ℝ) - H (μ2.map SOf) ≤ (n : ℝ) * ε := by
    linarith
  have hbBar_def : ∑ sr : (Port T n → Fin 4) × (Port T n → Fin 4),
      pSR.p sr * bBar μ1 sr.1 sr.2 ≤ (n : ℝ) * ε := by
    linarith
  -- Separate `Z` and `X` entropy deficits via `H(Z, X) ≤ H(Z) + H(X)`
  have hZX_subadd : H (μ1.map (fun x1 => (ZOf x1, XOf x1))) ≤
      H (μ1.map ZOf) + H (μ1.map XOf) := by
    have h1 := H_le_H_fst_add_H_snd (μ1.map (fun x1 => (ZOf x1, XOf x1)))
    rw [map_pair_fst, map_pair_snd] at h1
    exact h1
  have hZ_entropy : (n : ℝ) * (bParam T : ℝ) - (n : ℝ) * ε ≤
      IC.Registry.entropy (IC.Registry.law μ1.p ZOf) := by
    rw [← map_entropy]
    have hXle := H_X_le μ1
    have hcast : ((n * bParam T + N * FParam T : ℕ) : ℝ) =
        (n : ℝ) * (bParam T : ℝ) + ((N * FParam T : ℕ) : ℝ) := by push_cast; ring
    linarith
  have hX_def : ((N * FParam T : ℕ) : ℝ) - H (μ1.map XOf) ≤ (N : ℝ) * ε := by
    have hZle := H_Z_le μ1
    have hcast : ((n * bParam T + N * FParam T : ℕ) : ℝ) =
        ((n * bParam T : ℕ) : ℝ) + ((N * FParam T : ℕ) : ℝ) := by push_cast; rfl
    have hnN : (n : ℝ) * ε ≤ (N : ℝ) * ε := mul_le_mul_of_nonneg_right hn_le_N hε_pos.le
    linarith
  -- Indexed observables on `Fin N`
  let SIdx : (Fin n → In2 T) → IC.FourColor.Word N := fun x2 k => SOf x2 (port k)
  let RIdx : (Fin n → In2 T) → IC.FourColor.Word N := fun x2 k => ROf x2 (port k)
  let XIdx : (Fin n → In1 T) → Fin N → Fin (FParam T) → Bool := fun x1 k => XOf x1 (port k)
  let X'Idx : (Fin n → In1 T) → Fin N → Fin (FParam T) → Bool := fun x1 k => X'Of x1 (port k)
  let AIdx : (Fin n → In1 T) → IC.FourColor.Word N → Fin N → Fin (hParam T) → Bool :=
    fun x1 s k => AOf x1 (fun q => s (port.symm q)) (port k)
  let DIdx : (Fin n → In1 T) → IC.FourColor.Word N → Fin N → Fin (hParam T) → Bool :=
    fun x1 r k => DOf x1 (fun q => r (port.symm q)) (port k)
  let LPos : (Fin n → In1 T) → Fin N → Fin L :=
    fun x1 k => IC.Registry.labels (ZOf x1) (RregOf x1) false (port k)
  let LNeg : (Fin n → In1 T) → Fin N → Fin L :=
    fun x1 k => IC.Registry.labels (ZOf x1) (RregOf x1) true (port k)
  let LamOf : (Fin n → In1 T) → (Fin N → Fin L) × (Fin N → Fin L) :=
    fun x1 => (LPos x1, LNeg x1)
  -- Step 1: Sequential coupling kernel `P : Word N → (Fin n → In2 T) → ℝ`
  have hH_SIdx : H (μ2.map SIdx) = H (μ2.map SOf) :=
    H_map_eq_of_factors μ2 SIdx SOf
      (fun f k => f (port k)) (fun f q => f (port.symm q))
      (fun _ => by ext k; simp [SIdx])
      (fun _ => by ext q; simp [SIdx])
  have hSIdx_ent : (N : ℝ) * Real.logb 2 (Fintype.card (Fin 4)) - (N : ℝ) * ε ≤
      IC.Registry.entropy (IC.Registry.law μ2.p SIdx) := by
    rw [← map_entropy, hH_SIdx]
    have hlog4 : Real.logb 2 (Fintype.card (Fin 4)) = 2 := by
      rw [Fintype.card_fin]
      rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num), mul_one]
      norm_num
    rw [hlog4]
    have h2N : ((2 * N : ℕ) : ℝ) = (N : ℝ) * 2 := by push_cast; ring
    have hnN : (n : ℝ) * ε ≤ (N : ℝ) * ε := mul_le_mul_of_nonneg_right hn_le_N hε_pos.le
    linarith
  obtain ⟨P, hP0, hP1, hPm, hPc_raw⟩ :=
    IC.Registry.sequential_kernel μ2.p μ2.nonneg μ2.sum_eq_one SIdx hSIdx_ent
  have hPc : (𝔼 v : IC.FourColor.Word N, ∑ u, P v u * IC.Registry.dH (SIdx u) v) ≤
      (N : ℝ) * Real.sqrt ε := by
    have hsq : Real.sqrt ((N : ℝ) * ((N : ℝ) * ε)) = (N : ℝ) * Real.sqrt ε := by
      rw [← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hN_pos.le]
    exact hPc_raw.trans_eq hsq
  -- Step 2: Condition Sender 1 on `Λ = (LPos, LNeg)` (eqs. (6)–(7))
  let pLam := μ1.map LamOf
  let aLam : (Fin N → Fin L) × (Fin N → Fin L) → ℝ := fun lam =>
    if hlam : 0 < pLam.p lam then
      ((N * FParam T : ℕ) : ℝ) - H ((condGiven μ1 LamOf lam hlam).map XIdx)
    else 0
  let bLam : (Fin N → Fin L) × (Fin N → Fin L) → IC.FourColor.Word N → IC.FourColor.Word N → ℝ :=
    fun lam s r =>
      if hlam : 0 < pLam.p lam then
        Hcond ((condGiven μ1 LamOf lam hlam).map (fun x1 => (AIdx x1 s, DIdx x1 r)))
      else 0
  have haLam_avg : ∑ lam, pLam.p lam * aLam lam ≤
      (N : ℝ) * ε + 2 * (N : ℝ) * Real.logb 2 (L : ℝ) := by
    have hH_XIdx : H (μ1.map XIdx) = H (μ1.map XOf) :=
      H_map_eq_of_factors μ1 XIdx XOf
        (fun f k => f (port k)) (fun f q => f (port.symm q))
        (fun _ => rfl)
        (fun x1 => funext fun q => congrArg (XOf x1) (port.apply_symm_apply q))
    have hHpLam_le : H pLam ≤ 2 * (N : ℝ) * Real.logb 2 (L : ℝ) := by
      have hcard := H_le_logb_card pLam
      have hcard_eq : (Fintype.card ((Fin N → Fin L) × (Fin N → Fin L)) : ℝ) =
          (L : ℝ) ^ (2 * N) := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
          Nat.cast_mul, Nat.cast_pow, ← pow_add, ← two_mul]
      rw [hcard_eq, Real.logb_pow] at hcard
      have h2N : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by push_cast; ring
      rwa [h2N] at hcard
    have hsum_eq : ∑ lam, pLam.p lam * aLam lam =
        ((N * FParam T : ℕ) : ℝ) - Hcond (μ1.map (fun x1 => (XIdx x1, LamOf x1))) := by
      rw [Hcond_map_eq_sum_condGiven μ1 XIdx LamOf]
      have htot : ∑ lam, pLam.p lam * ((N * FParam T : ℕ) : ℝ) = ((N * FParam T : ℕ) : ℝ) := by
        rw [← sum_mul, pLam.sum_eq_one, one_mul]
      rw [← htot, ← sum_sub_distrib]
      refine sum_congr rfl fun lam _ => ?_
      by_cases hlam : 0 < pLam.p lam
      · dsimp only [aLam]; rw [dite_eq_left hlam, dite_eq_left hlam]; ring
      · have h0 : pLam.p lam = 0 := le_antisymm (not_lt.mp hlam) (pLam.nonneg lam)
        dsimp only [aLam]; rw [dite_eq_right hlam, dite_eq_right hlam, h0]; ring
    have hcond_ge : H (μ1.map XIdx) - H pLam ≤ Hcond (μ1.map (fun x1 => (XIdx x1, LamOf x1))) := by
      unfold Hcond
      rw [map_pair_snd]
      have hfst : (μ1.map (fun x1 => (XIdx x1, LamOf x1))).fst = μ1.map XIdx :=
        map_pair_fst μ1 XIdx LamOf
      have hle := H_fst_le_H (μ1.map (fun x1 => (XIdx x1, LamOf x1)))
      rw [hfst] at hle
      linarith
    linarith
  have hbLam_avg_pt : ∀ s r : IC.FourColor.Word N,
      ∑ lam, pLam.p lam * bLam lam s r ≤
        bBar μ1 (fun q => s (port.symm q)) (fun q => r (port.symm q)) := by
    intro s r
    have h1 : ∑ lam, pLam.p lam * bLam lam s r =
        Hcond (μ1.map (fun x1 => (AIdx x1 s, (DIdx x1 r, LamOf x1)))) :=
      (Hcond_map_pair_eq_sum_condGiven μ1 (fun x1 => AIdx x1 s) (fun x1 => DIdx x1 r) LamOf).symm
    have h2 : Hcond (μ1.map (fun x1 => (AIdx x1 s, (DIdx x1 r, LamOf x1)))) ≤
        Hcond (μ1.map (fun x1 => (AIdx x1 s, DIdx x1 r))) := by
      have hswap : Hcond (μ1.map (fun x1 => (AIdx x1 s, (DIdx x1 r, LamOf x1)))) =
          Hcond (μ1.map (fun x1 => (AIdx x1 s, (LamOf x1, DIdx x1 r)))) := by
        unfold Hcond
        have hA := H_map_eq_of_factors μ1
          (fun x1 => (AIdx x1 s, (DIdx x1 r, LamOf x1)))
          (fun x1 => (AIdx x1 s, (LamOf x1, DIdx x1 r)))
          (fun p => (p.1, (p.2.2, p.2.1))) (fun p => (p.1, (p.2.2, p.2.1)))
          (fun _ => rfl) (fun _ => rfl)
        have hB := H_map_eq_of_factors μ1
          (fun x1 => (DIdx x1 r, LamOf x1)) (fun x1 => (LamOf x1, DIdx x1 r))
          Prod.swap Prod.swap (fun _ => rfl) (fun _ => rfl)
        rw [map_pair_snd, map_pair_snd, hA, hB]
      rw [hswap]
      exact Hcond_map_le_of_more_cond μ1 (fun x1 => AIdx x1 s) LamOf (fun x1 => DIdx x1 r)
    have h3 : Hcond (μ1.map (fun x1 => (AIdx x1 s, DIdx x1 r))) =
        bBar μ1 (fun q => s (port.symm q)) (fun q => r (port.symm q)) := by
      unfold bBar Hcond
      rw [map_pair_snd, map_pair_snd]
      have hA := H_map_eq_of_factors μ1
        (fun x1 => (AIdx x1 s, DIdx x1 r))
        (fun x1 => (AOf x1 (fun q => s (port.symm q)), DOf x1 (fun q => r (port.symm q))))
        (fun p => (fun k => p.1 (port k), fun k => p.2 (port k)))
        (fun p => (fun q => p.1 (port.symm q), fun q => p.2 (port.symm q)))
        (fun _ => rfl)
        (fun x1 => Prod.ext
          (funext fun q => congrArg (AOf x1 (fun q' => s (port.symm q'))) (port.apply_symm_apply q))
          (funext fun q => congrArg (DOf x1 (fun q' => r (port.symm q'))) (port.apply_symm_apply q)))
      have hB := H_map_eq_of_factors μ1
        (fun x1 => DIdx x1 r)
        (fun x1 => DOf x1 (fun q => r (port.symm q)))
        (fun f k => f (port k)) (fun f q => f (port.symm q))
        (fun _ => rfl)
        (fun x1 => funext fun q => congrArg (DOf x1 (fun q' => r (port.symm q'))) (port.apply_symm_apply q))
      rw [hA, hB]
    linarith
  have hbLam_avg : ∑ lam, pLam.p lam * ∑ u, μ2.p u * bLam lam (SIdx u) (RIdx u) ≤
      (N : ℝ) * ε := by
    calc ∑ lam, pLam.p lam * ∑ u, μ2.p u * bLam lam (SIdx u) (RIdx u)
        = ∑ u, μ2.p u * ∑ lam, pLam.p lam * bLam lam (SIdx u) (RIdx u) := by
          simp_rw [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun u _ => sum_congr rfl fun lam _ => by ring
      _ ≤ ∑ u, μ2.p u * bBar μ1 (SOf u) (ROf u) := by
          refine sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (μ2.nonneg u)
          have h := hbLam_avg_pt (SIdx u) (RIdx u)
          have hS : (fun q => SIdx u (port.symm q)) = SOf u := by ext q; simp [SIdx]
          have hR : (fun q => RIdx u (port.symm q)) = ROf u := by ext q; simp [RIdx]
          rwa [hS, hR] at h
      _ = ∑ sr : (Port T n → Fin 4) × (Port T n → Fin 4),
            pSR.p sr * bBar μ1 sr.1 sr.2 :=
          (sum_mul_map_eq μ2 (fun x2 => (SOf x2, ROf x2)) (fun sr => bBar μ1 sr.1 sr.2)).symm
      _ ≤ (n : ℝ) * ε := hbBar_def
      _ ≤ (N : ℝ) * ε := mul_le_mul_of_nonneg_right hn_le_N hε_pos.le
  -- Eq. (7): Conditional two-reading inequality for each `lam` with `0 < pLam.p lam`
  have eq7 : ∀ lam, 0 < pLam.p lam → ∀ s s' r r' : IC.FourColor.Word N,
      (J : ℝ) * ∑ k : Fin N, (dDist L m (lam.1 k) (s k) (s' k) : ℝ) ≤
        (J : ℝ) * ∑ j : Fin N, (dDist L m (lam.2 j) (r j) (r' j) : ℝ) +
          aLam lam + bLam lam s r + bLam lam s' r' := by
    intro lam hlam s s' r r'
    let ν := condGiven μ1 LamOf lam hlam
    have hA_map : ν.map (fun x1 => (AIdx x1 s, AIdx x1 s')) =
        (ν.map XIdx).map (fun X => (probeVec L m J lam.1 X s, probeVec L m J lam.1 X s')) := by
      rw [FinDist.map_map]
      refine FinDist.map_congr_support ν fun x1 hx1 => ?_
      have hlam_eq : LamOf x1 = lam := condGiven_support μ1 LamOf lam hlam hx1
      have hL1 : LPos x1 = lam.1 := congrArg Prod.fst hlam_eq
      ext k i <;>
        · dsimp only [Function.comp_apply, AIdx, AOf, XIdx, probeVec]
          rw [Equiv.symm_apply_apply]
          have hlk : IC.Registry.labels (ZOf x1) (RregOf x1) false (port k) = lam.1 k :=
            congrFun hL1 k
          rw [hlk]
    have hD_map : ν.map (fun x1 => (DIdx x1 r, DIdx x1 r')) =
        (ν.map X'Idx).map (fun X' => (probeVec L m J lam.2 X' r, probeVec L m J lam.2 X' r')) := by
      rw [FinDist.map_map]
      refine FinDist.map_congr_support ν fun x1 hx1 => ?_
      have hlam_eq : LamOf x1 = lam := condGiven_support μ1 LamOf lam hlam hx1
      have hL2 : LNeg x1 = lam.2 := congrArg Prod.snd hlam_eq
      ext k i <;>
        · dsimp only [Function.comp_apply, DIdx, DOf, X'Idx, probeVec]
          rw [Equiv.symm_apply_apply]
          have hlk : IC.Registry.labels (ZOf x1) (RregOf x1) true (port k) = lam.2 k :=
            congrFun hL2 k
          rw [hlk]
    have hge := H_probePair_ge L m J lam.1 s s' (ν.map XIdx)
    have hle := H_probePair_le L m J lam.2 r r' (ν.map X'Idx)
    have hsub := H_pair_le_pair_add_Hcond ν
      (fun x1 => AIdx x1 s) (fun x1 => AIdx x1 s')
      (fun x1 => DIdx x1 r) (fun x1 => DIdx x1 r')
    rw [hA_map, hD_map] at hsub
    have ha_eq : aLam lam = ((Fintype.card (Fin N) : ℝ) * (tableBits L m J : ℝ) - H (ν.map XIdx)) := by
      dsimp only [aLam, ν]
      rw [dite_eq_left hlam, Fintype.card_fin]
      change ((N * tableBits L m J : ℕ) : ℝ) - H _ = _
      push_cast; rfl
    have hb1_eq : bLam lam s r = Hcond (ν.map (fun x1 => (AIdx x1 s, DIdx x1 r))) := by
      dsimp only [bLam, ν]; rw [dite_eq_left hlam]
    have hb2_eq : bLam lam s' r' = Hcond (ν.map (fun x1 => (AIdx x1 s', DIdx x1 r'))) := by
      dsimp only [bLam, ν]; rw [dite_eq_left hlam]
    have hge' :
        (Fintype.card (Fin N) : ℝ) * (probeBits L m J : ℝ) +
          (J : ℝ) * ∑ k : Fin N, (dDist L m (lam.1 k) (s k) (s' k) : ℝ) - aLam lam ≤
        H ((ν.map XIdx).map (fun X => (probeVec L m J lam.1 X s, probeVec L m J lam.1 X s'))) := by
      rw [ha_eq]; exact hge
    have hsub' :
        H ((ν.map XIdx).map (fun X => (probeVec L m J lam.1 X s, probeVec L m J lam.1 X s'))) ≤
        H ((ν.map X'Idx).map (fun X' => (probeVec L m J lam.2 X' r, probeVec L m J lam.2 X' r'))) +
          bLam lam s r + bLam lam s' r' := by
      rw [hb1_eq, hb2_eq]; exact hsub
    have hcomb :
        (Fintype.card (Fin N) : ℝ) * (probeBits L m J : ℝ) +
          (J : ℝ) * ∑ k : Fin N, (dDist L m (lam.1 k) (s k) (s' k) : ℝ) - aLam lam ≤
        (Fintype.card (Fin N) : ℝ) * (probeBits L m J : ℝ) +
          (J : ℝ) * ∑ j : Fin N, (dDist L m (lam.2 j) (r j) (r' j) : ℝ) +
          bLam lam s r + bLam lam s' r' := by
      calc _ ≤ H ((ν.map XIdx).map (fun X => (probeVec L m J lam.1 X s, probeVec L m J lam.1 X s'))) := hge'
        _ ≤ H ((ν.map X'Idx).map (fun X' => (probeVec L m J lam.2 X' r, probeVec L m J lam.2 X' r'))) +
              bLam lam s r + bLam lam s' r' := hsub'
        _ ≤ _ := add_le_add (add_le_add hle le_rfl) le_rfl
    linarith
  -- Error term `eLam` and its average bound `≤ 2αN`
  let eLam : (Fin N → Fin L) × (Fin N → Fin L) → ℝ := fun lam =>
    (aLam lam + 2 * ∑ u, μ2.p u * bLam lam (SIdx u) (RIdx u)) / (J : ℝ) +
      2 * ((m : ℝ) + (w : ℝ)) * (𝔼 v : IC.FourColor.Word N, ∑ u, P v u * IC.Registry.dH (SIdx u) v)
  have hlogb_bound : (3 + 2 * Real.logb 2 (L : ℝ)) / (J : ℝ) ≤ α := logb_L_bound hg
  have h2mw_eq : 2 * ((m : ℝ) + (w : ℝ)) * Real.sqrt ε = α / 2 := two_mw_sqrt_eps hg
  have hrho_bound : ((w : ℝ) + 2 * α) / (m : ℝ) ≤ ρ := rho_bound hg
  have h4c_bound : (2 : ℝ) ^ 32 * Real.sqrt ρ ≤ τ := four_color_sqrt_rho_le_tau T
  have h2am_div : 2 * α / (m : ℝ) ≤ τ := two_alpha_div_m_le_tau hg
  have hfg_bound : 2 * α + 12 * (1 + (w : ℝ)) * τ < 16 * α := final_gap_bound hg
  have heLam_avg : ∑ lam, pLam.p lam * eLam lam ≤ 2 * α * (N : ℝ) := by
    have hexpand : ∑ lam, pLam.p lam * eLam lam =
        ((∑ lam, pLam.p lam * aLam lam) +
          2 * ∑ lam, pLam.p lam * ∑ u, μ2.p u * bLam lam (SIdx u) (RIdx u)) / (J : ℝ) +
        2 * ((m : ℝ) + (w : ℝ)) *
          (𝔼 v : IC.FourColor.Word N, ∑ u, P v u * IC.Registry.dH (SIdx u) v) := by
      simp only [eLam, mul_add, sum_add_distrib, ← sum_mul, pLam.sum_eq_one, one_mul]
      congr 1
      simp_rw [← mul_div_assoc]
      rw [← sum_div]
      congr 1
      simp_rw [mul_add, sum_add_distrib]
      congr 1
      rw [mul_sum]
      exact sum_congr rfl fun lam _ => by ring
    rw [hexpand]
    have hnum : (∑ lam, pLam.p lam * aLam lam) +
        2 * ∑ lam, pLam.p lam * ∑ u, μ2.p u * bLam lam (SIdx u) (RIdx u) ≤
        (N : ℝ) * (3 + 2 * Real.logb 2 (L : ℝ)) := by
      have hNε : (N : ℝ) * ε ≤ (N : ℝ) := by
        simpa [mul_one] using mul_le_mul_of_nonneg_left (epsReal_lt_one T).le hN_pos.le
      linarith only [haLam_avg, hbLam_avg, hNε]
    have hdiv : ((∑ lam, pLam.p lam * aLam lam) +
        2 * ∑ lam, pLam.p lam * ∑ u, μ2.p u * bLam lam (SIdx u) (RIdx u)) / (J : ℝ) ≤
        α * (N : ℝ) := by
      calc _ ≤ ((N : ℝ) * (3 + 2 * Real.logb 2 (L : ℝ))) / (J : ℝ) :=
            div_le_div_of_nonneg_right hnum hJ_pos.le
        _ = (N : ℝ) * ((3 + 2 * Real.logb 2 (L : ℝ)) / (J : ℝ)) := by ring
        _ ≤ (N : ℝ) * α := mul_le_mul_of_nonneg_left hlogb_bound hN_pos.le
        _ = α * (N : ℝ) := by ring
    have hmw_term : 2 * ((m : ℝ) + (w : ℝ)) *
        (𝔼 v : IC.FourColor.Word N, ∑ u, P v u * IC.Registry.dH (SIdx u) v) ≤
        (α / 2) * (N : ℝ) := by
      have hmw_nn : (0 : ℝ) ≤ 2 * ((m : ℝ) + (w : ℝ)) :=
        mul_nonneg (by norm_num) (add_nonneg hm_pos.le (Nat.cast_nonneg w))
      calc 2 * ((m : ℝ) + (w : ℝ)) *
            (𝔼 v : IC.FourColor.Word N, ∑ u, P v u * IC.Registry.dH (SIdx u) v)
          ≤ 2 * ((m : ℝ) + (w : ℝ)) * ((N : ℝ) * Real.sqrt ε) :=
            mul_le_mul_of_nonneg_left hPc hmw_nn
        _ = (2 * ((m : ℝ) + (w : ℝ)) * Real.sqrt ε) * (N : ℝ) := by ring
        _ = (α / 2) * (N : ℝ) := by rw [h2mw_eq]
    have hαN_nn : 0 ≤ α * (N : ℝ) := mul_nonneg hα_pos.le hN_pos.le
    linarith only [hdiv, hmw_term, hαN_nn]
  -- Eq. (8): General doubly-stochastic two-reading comparison
  have eq8 : ∀ (Q : IC.FourColor.Word N → IC.FourColor.Word N → ℝ),
      (∀ v v', 0 ≤ Q v v') → (∀ v, ∑ v', Q v v' = 1) → (∀ v', ∑ v, Q v v' = 1) →
      ∀ lam, 0 < pLam.p lam →
        (𝔼 v, ∑ v', Q v v' * ∑ k : Fin N, (dDist L m (lam.1 k) (v k) (v' k) : ℝ)) ≤
          (𝔼 v, ∑ v', Q v v' * ∑ u, ∑ u', P v u * P v' u' *
            ∑ j : Fin N, (dDist L m (lam.2 j) (RIdx u j) (RIdx u' j) : ℝ)) + eLam lam :=
    fun Q hQ0 hQrow hQcol lam hlam =>
      eq8_of_eq7 hw_eq hJ_pos μ2.p SIdx RIdx P hP0 hP1 hPm lam (aLam lam) (bLam lam)
        (eq7 lam hlam) Q hQ0 hQrow hQcol
  have eq8_inv : ∀ (φ : IC.FourColor.Word N → IC.FourColor.Word N), Function.Involutive φ →
      ∀ lam, 0 < pLam.p lam →
        (𝔼 v, ∑ k : Fin N, (dDist L m (lam.1 k) (v k) (φ v k) : ℝ)) ≤
        (𝔼 v, ∑ u, ∑ u', P v u * P (φ v) u' *
          ∑ j : Fin N, (dDist L m (lam.2 j) (RIdx u j) (RIdx u' j) : ℝ)) + eLam lam :=
    fun φ hφ lam hlam =>
      eq8_of_involutive P RIdx lam (eLam lam)
        (fun Q hQ0 hQrow hQcol => eq8 Q hQ0 hQrow hQcol lam hlam) φ hφ
  -- Step 3 (Section 6a): Coincidence bound eq. (9) via `IC.FourColor.transition`
  have hcoinc_le :
      (∑ j : Fin N, 𝔼 v, ∑ v', IC.FourColor.transition v v' *
        ∑ u, ∑ u', P v u * P v' u' * (if RIdx u j = RIdx u' j then (1 : ℝ) else 0)) ≤
      ρ * (N : ℝ) :=
    coincidence_bound_eq9 hN_pos hm_pos hw_eq α ρ hrho_bound pLam eLam heLam_avg P hP0 hP1 RIdx
      (fun lam hlam => eq8 IC.FourColor.transition IC.FourColor.transition_nonneg
        IC.FourColor.transition_sum IC.FourColor.transition_col_sum lam hlam)
  -- Apply `IC.FourColor.four_color_ports`
  obtain ⟨i0, σ, hi0_err_raw⟩ := IC.FourColor.four_color_ports hN P hP0 hP1 RIdx hcoinc_le
  have hi0_err : (∑ j : Fin N, 𝔼 v, ∑ u, P v u *
      (if RIdx u j = σ j (v (i0 j)) then (0 : ℝ) else 1)) ≤ τ * (N : ℝ) :=
    hi0_err_raw.trans (mul_le_mul_of_nonneg_right h4c_bound hN_pos.le)
  -- Step 4 (Section 6b): Missing-coordinate bound `|I| ≤ 5 τ N`
  have hwm : (w : ℝ) ≤ (m : ℝ) := by exact_mod_cast wParam_le_mParam T
  have h2am : 2 * α ≤ (m : ℝ) * τ := by
    have := (div_le_iff₀ hm_pos).mp h2am_div
    linarith only [this]
  have hI_card : ((univ \ univ.image i0).card : ℝ) ≤ 5 * τ * (N : ℝ) :=
    missing_coords_bound hm_pos hw_eq hwm α τ hτ_nonneg h2am pLam eLam heLam_avg
      P hP0 hP1 RIdx i0 σ hi0_err eq8_inv
  -- Step 5 (Section 6c): Fixed bijection extraction `iPerm : Equiv.Perm (Fin N)` with error `≤ 6 τ N`
  obtain ⟨iPerm, hiPerm_err⟩ := bijection_prediction_error τ P hP0 hP1 RIdx i0 σ hi0_err hI_card
  -- Step 6 (Section 7): Label-preserving derangement contradiction
  have hmismatch_upper :
      ∑ x1, μ1.p x1 * IC.Registry.mismatch (port.permCongr iPerm.symm) (ZOf x1) (RregOf x1) ≤
        (2 * α + 12 * (w : ℝ) * τ) * (N : ℝ) := by
    have hrew :
        ∑ x1, μ1.p x1 * IC.Registry.mismatch (port.permCongr iPerm.symm) (ZOf x1) (RregOf x1) =
        ∑ lam, pLam.p lam * ∑ j : Fin N, (if lam.1 (iPerm j) ≠ lam.2 j then (1 : ℝ) else 0) := by
      rw [sum_mul_map_eq μ1 LamOf]
      refine sum_congr rfl fun x1 _ => ?_
      congr 1
      rw [IC.Registry.mismatch_indexed port iPerm]
      refine sum_congr rfl fun j _ => ?_
      change (if (LamOf x1).1 (iPerm j) = (LamOf x1).2 j then (0 : ℝ) else 1) =
        if (LamOf x1).1 (iPerm j) ≠ (LamOf x1).2 j then (1 : ℝ) else 0
      by_cases h : (LamOf x1).1 (iPerm j) = (LamOf x1).2 j <;> simp [h]
    rw [hrew]
    have havg := derangement_label_mismatch_bound hw_eq τ pLam eLam P hP0 hP1 RIdx
      iPerm σ hiPerm_err eq8_inv
    linarith only [havg, heLam_avg]
  have hmismatch_lower :
      16 * α * (N : ℝ) ≤
        ∑ x1, μ1.p x1 * IC.Registry.mismatch (port.permCongr iPerm.symm) (ZOf x1) (RregOf x1) := by
    have hnm := IC.Registry.no_mismatch_of_failingRoots hg hn hno
      (IC.Registry.challengeWidth_bound T) (eps_registry_bound hg)
      μ1.p μ1.nonneg μ1.sum_eq_one ZOf RregOf hZ_entropy (port.permCongr iPerm.symm)
    have hN_eq : (T.nGen : ℝ) * (n : ℝ) = (N : ℝ) := by
      dsimp only [N]; push_cast; ring
    rw [hN_eq] at hnm
    have h16_24 : 16 * α * (N : ℝ) ≤ 24 * α * (N : ℝ) := by nlinarith
    exact h16_24.trans hnm
  have hgap : (2 * α + 12 * (w : ℝ) * τ) * (N : ℝ) < 16 * α * (N : ℝ) := by
    have hle : 2 * α + 12 * (w : ℝ) * τ ≤ 2 * α + 12 * (1 + (w : ℝ)) * τ := by
      linarith only [hτ_nonneg]
    exact mul_lt_mul_of_pos_right (lt_of_le_of_lt hle hfg_bound) hN_pos
  linarith only [hmismatch_upper, hmismatch_lower, hgap]

/-- **Single-blocklength multi-letter NO converse**: requires the value gap `1 - T.value σ ≥ 1/2`
only for finite actions of size `σ.N = n`. -/
theorem no_sum_MI_le_at_size (T : SubgroupTestData)
    (hg : 0 < T.nGen) (hw : 0 < T.totalWeight)
    {n : ℕ} (hn : 0 < n)
    (hno : ∀ σ : FiniteAction T.nGen, σ.N = n → (1 : ℝ) / 2 ≤ 1 - T.value σ)
    (μ1 : FinDist (Fin n → In1 T)) (μ2 : FinDist (Fin n → In2 T)) :
    let μ := μ1.prod μ2
    MI (μ.map (fun p => (p.1, Y1Of p.1 p.2))) +
      MI (μ.map (fun p => (p.2, Y2Of p.1 p.2))) ≤
        (n : ℝ) * ((benchB T : ℝ) - epsReal T) :=
  no_sum_MI_le_of_failingRoots T hg hn
    (fun σ hσ => IC.Registry.failingRoots_gap hw (hno σ hσ)) μ1 μ2

/-- **Main multi-letter mutual-information NO converse (Sections 5–7)**:
for any finite-action instance `T` with `0 < T.nGen`, `0 < T.totalWeight`, and soundness gap
`1 - T.value σ ≥ 1/2` for all `σ`, any blocklength `n > 0` and independent input distributions
`μ1, μ2` satisfy `I(X₁ⁿ; Y₁ⁿ) + I(X₂ⁿ; Y₂ⁿ) ≤ n * (B - ε)`. -/
theorem no_sum_MI_le (T : SubgroupTestData)
    (hg : 0 < T.nGen) (hw : 0 < T.totalWeight)
    (hno : ∀ σ : FiniteAction T.nGen, (1 : ℝ) / 2 ≤ 1 - T.value σ)
    {n : ℕ} (hn : 0 < n)
    (μ1 : FinDist (Fin n → In1 T)) (μ2 : FinDist (Fin n → In2 T)) :
    let μ := μ1.prod μ2
    MI (μ.map (fun p => (p.1, Y1Of p.1 p.2))) +
      MI (μ.map (fun p => (p.2, Y2Of p.1 p.2))) ≤
        (n : ℝ) * ((benchB T : ℝ) - epsReal T) :=
  no_sum_MI_le_at_size T hg hw hn (fun σ _ => hno σ) μ1 μ2

/-- **Unweighted failing-root NO-instance sum-capacity upper bound**:
if every finite action `σ` has at least `(1/2) * σ.N` failing roots, then
`ICSumCapacity (detIC2OfFA T) ≤ benchB T - epsNum T / epsDen T`. -/
theorem no_sum_capacity_le_of_failingRoots (T : SubgroupTestData)
    (hg : 0 < T.nGen)
    (hno : ∀ σ : FiniteAction T.nGen,
      (1 : ℝ) / 2 * (σ.N : ℝ) ≤ ((IC.Registry.failingRoots T σ).card : ℝ)) :
    ICSumCapacity (detIC2OfFA T) ≤ (benchB T : ℝ) - (epsNum T : ℝ) / (epsDen T : ℝ) := by
  change ICSumCapacity (detIC2OfFA T) ≤ (benchB T : ℝ) - epsReal T
  exact icSumCapacity_le_of_MI_bound T ((benchB T : ℝ) - epsReal T)
    (fun n hn μ1 μ2 => no_sum_MI_le_of_failingRoots T hg hn (fun σ _ => hno σ) μ1 μ2)

/-- **NO-instance sum-capacity upper bound (Theorem 1 / Sections 5–7)**:
if `1 - T.value σ ≥ 1/2` for every finite action `σ`, then
`ICSumCapacity (detIC2OfFA T) ≤ benchB T - epsNum T / epsDen T`. -/
theorem no_sum_capacity_le (T : SubgroupTestData)
    (hg : 0 < T.nGen) (hw : 0 < T.totalWeight)
    (hno : ∀ σ : FiniteAction T.nGen, (1 : ℝ) / 2 ≤ 1 - T.value σ) :
    ICSumCapacity (detIC2OfFA T) ≤ (benchB T : ℝ) - (epsNum T : ℝ) / (epsDen T : ℝ) := by
  change ICSumCapacity (detIC2OfFA T) ≤ (benchB T : ℝ) - epsReal T
  exact icSumCapacity_le_of_MI_bound T ((benchB T : ℝ) - epsReal T)
    (fun n hn μ1 μ2 => no_sum_MI_le T hg hw hno hn μ1 μ2)

/-- Convenience wrapper for `no_sum_capacity_le` taking `K2.FA.WellFormed T` directly
(matching `IC.ICFAReduction`). -/
theorem no_sum_capacity_le_of_wellFormed (T : SubgroupTestData)
    (hwf : K2.FA.WellFormed T)
    (hno : ∀ σ : FiniteAction T.nGen, (1 : ℝ) / 2 ≤ 1 - T.value σ) :
    ICSumCapacity (detIC2OfFA T) ≤ (benchB T : ℝ) - (epsNum T : ℝ) / (epsDen T : ℝ) :=
  no_sum_capacity_le T hwf.nGen_pos hwf.weight_pos hno

/-- **Section 8 (El Gamal–Costa non-injectivity witness)**:
whenever `0 < T.nGen`, flipping bit `0` (in symbol `0`'s private chunk) of Sender 1's positive
table yields two Sender 1 inputs indistinguishable to Receiver 2 under selector `S ≡ 1` and
distinguishable under selector `S ≡ 0`. -/
theorem detIC2OfFA_noninjective_witness (T : SubgroupTestData) (hg : 0 < T.nGen) :
    ∃ x1 x1' : Fin (detIC2OfFA T).a1, ∃ x2 x2' : Fin (detIC2OfFA T).a2,
      (detIC2OfFA T).f2 x1 x2 = (detIC2OfFA T).f2 x1' x2 ∧
      (detIC2OfFA T).f2 x1 x2' ≠ (detIC2OfFA T).f2 x1' x2' := by
  let z0 : IC.Registry.Challenge (bParam T) := ⟨0, Nat.two_pow_pos _⟩
  let r0 : IC.Registry.R T (bParam T) := ⟨0, IC.Registry.cardR_pos _ _⟩
  let X0 : Fin T.nGen → Fin (FParam T) → Bool := fun _ _ => false
  let X1 : Fin T.nGen → Fin (FParam T) → Bool := fun _ i => decide (i.val = 0)
  let t0 : Fin T.nGen → Fin 4 := fun _ => 0
  let U0 : Fin T.nGen → Fin (hParam T) → Bool := fun _ _ => false
  let x1 : Fin (detIC2OfFA T).a1 := in1Equiv T (z0, r0, X0, X0, t0)
  let x1' : Fin (detIC2OfFA T).a1 := in1Equiv T (z0, r0, X1, X0, t0)
  let x2 : Fin (detIC2OfFA T).a2 := in2Equiv T (fun _ => 1, fun _ => 0, U0)
  let x2' : Fin (detIC2OfFA T).a2 := in2Equiv T (fun _ => 0, fun _ => 0, U0)
  refine ⟨x1, x1', x2, x2', ?_, ?_⟩
  · -- Indistinguishable under `S ≡ 1`: no probe slot for symbol `1` reads table position `0`.
    simp only [detIC2OfFA, x1, x1', x2, Equiv.symm_apply_apply]
    refine congrArg (out2Equiv T) ?_
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    funext j idx
    dsimp only [chanF2, xorBits, probe, X0, X1]
    have hpos : 0 < (fullProbePos (LParam T) (mParam T) (JParam T)
        (IC.Registry.label z0 r0 j false) 1 idx).val := by
      dsimp only [fullProbePos, fullProbePosNat, probePosNat]
      have hm : 0 < mParam T := mParam_pos T
      split_ifs <;> omega
    simp [Nat.ne_of_gt hpos]
  · -- Distinguishable under `S ≡ 0`: bit `0` of port `0`'s probe reads table position `0`.
    intro heq
    simp only [detIC2OfFA, x1, x1', x2', Equiv.symm_apply_apply] at heq
    have hout := (out2Equiv T).injective heq
    have hbit := congrFun (congrFun (congrArg (fun p => p.2.2.2) hout) ⟨0, hg⟩)
      ⟨0, Nat.mul_pos (JParam_pos T) (Nat.add_pos_left (mParam_pos T) _)⟩
    dsimp only [chanF2, xorBits, U0, probe, X0, X1] at hbit
    have hzero : (fullProbePos (LParam T) (mParam T) (JParam T)
        (IC.Registry.label z0 r0 ⟨0, hg⟩ false) 0
        ⟨0, Nat.mul_pos (JParam_pos T) (Nat.add_pos_left (mParam_pos T) _)⟩).val = 0 := by
      dsimp only [fullProbePos, fullProbePosNat, probePosNat]
      have hm : 0 < mParam T := mParam_pos T
      simp [hm]
    have hfalse : (false ^^ false) = (false ^^ decide (0 = 0)) :=
      hbit.trans (congrArg (fun n => false ^^ decide (n = 0)) hzero)
    exact absurd hfalse (by decide)

end NoConverse

end IC

/-! ## Axiom Checks for Sections 5–7 Converse & Non-Injectivity Witness -/
#print axioms IC.eq8_of_eq7
#print axioms IC.eq8_of_involutive
#print axioms IC.coincidence_bound_eq9
#print axioms IC.missing_coords_bound
#print axioms IC.bijection_prediction_error
#print axioms IC.derangement_label_mismatch_bound
#print axioms IC.no_sum_MI_le_of_failingRoots
#print axioms IC.no_sum_MI_le_at_size
#print axioms IC.no_sum_MI_le
#print axioms IC.no_sum_capacity_le_of_failingRoots
#print axioms IC.no_sum_capacity_le
#print axioms IC.no_sum_capacity_le_of_wellFormed
#print axioms IC.detIC2OfFA_noninjective_witness
