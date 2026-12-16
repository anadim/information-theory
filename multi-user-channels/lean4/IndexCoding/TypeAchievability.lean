module

public import IndexCoding.CircuitGraph

/-!
# Type-class achievability and upper sandwich for the circuit-and-share graph

This module formalizes Section 3's finite joint type-class achievability for
`circuitGraph M` without assuming exact finite representability and without
Stirling's approximation:

1. Pushforward of any finite joint entropy profile onto the finite image `𝒜` of `X`,
   marginal entropy formula, continuity of `q ↦ entropyProfile q Subtype.val`, and
   rational-law approximation preserving strict `ℓ∞` tolerance.
2. Exact multinomial type-class identity and the elementary `ℕ` mode inequality
   `a! * a^b ≤ b! * a^a`, giving `|T_n| ≥ 2^{n H(P)} / (n + 1)^{|𝒜|}`.
3. Exact product-measure upper bounds for marginal type classes (`≤ 2^{n H({e})}`)
   and conditional fibers (`≤ 2^{n (H(C) - H(C \ {e}))} ≤ 2^{2 n ξ}`).
4. Direct Section 3 pigeonhole ordinal fixing across all `a = incidenceCount M` circuit
   incidences (costing at most `2^{2 n a ξ}` in size and making every circuit recovery
   exact), injective bit labeling at blocklength `t = ⌈n (1 + ξ)⌉`, and XOR share
   splitting in `Fin 2` yielding a `StorageSet` of size `|T'_n| * 2^{t (a - m)}`.
5. Pure-`ℕ` element-level balanced random binning (averaging over `Equiv.Perm (Fin K × Fin L)`
   per element, with no measure theory), improving the upper sandwich numerator from
   `r + 1 + 2a` to `r + 1 + 2m` for all `d ≥ 0` (`t = ⌈n (1 + ξ)⌉`) and shrinking the
   blocklength to the minimum admissible slope `t = ⌈n (1 - ξ)⌉` (which maximizes
   `(r - (1 + 2m) ξ) / α` over `α ≥ 1 - ξ` in the nontrivial regime `(1 + 2m) ξ ≤ r`)
   to yield `D - γ ≤ (k + 1) d / (1 - d)` for `d < 1` and `(β - k) / (β + 1) ≤ d`
   unconditionally for all `d ≥ 0`, together with exact slope-regime comparisons and
   piecewise `min`-with-rank envelopes.
6. Passage to limits `L → ∞` and `ξ ↓ d`, proving the seed upper sandwich
   `D - γ ≤ (r + 1 + 2a) d / (1 + d)`, the sharpened sandwiches pairing with
   `IndexCoding.CircuitGraph`'s nullity and independent-cover converses, and the exact
   equivalences `γ = D ↔ β = k ↔ β₀ = k ↔ AlmostEntropic M`.
7. Groupcast–unicast storage bridge (`circuitStorageMax`, `CircuitAsymptoticStorageRate`):
   finite-blocklength two-sided lift bounds pairing XOR share splitting with
   `StorageSet.exists_circuit_mains`, the exact one-bit identity
   `storageMax (circuitGraph M) 1 = 2 ^ (a - m) * circuitStorageMax M 1` via an
   opposite-ends bundle-labeling injection, the exact asymptotic identity
   `γ(I_M) = (a - m) + γ_G(M)` with Fekete convergence of `log₂(circuitStorageMax M t) / t`,
   groupcast quantitative sandwiches, and the exact threshold success-exponent
   (strong-converse exponent) and zero-error achievability corollaries on `circuitGraph M`.
8. General index-coding type-class balanced binning over `entropyCone v`: unified
   multi-rule balanced random binning proving the general entropy-to-storage bound (generalized)
   for arbitrary single-unicast `IndexInstance v` and arbitrary `FiniteMatroid m`, the
   exact attained entropic characterizations of `AsymptoticStorageRate I`, `BroadcastRate I`,
   `ZeroErrorBroadcastRate I`, and `CircuitAsymptoticStorageRate M`, and `minBroadcastBits`
   convergence on `circuitGraph M`.
9. Polymatroid laws on `entropyCone` (monotonicity, nonnegativity, submodularity,
   subadditivity), exact uniqueness of the threshold optimizer in
   `CircuitEntropicFeasible M` (`h univ = r(M) ↔ h = M.rankProfile`), unconditional
   two-sided groupcast sandwiches and `γ_G(M) = r(M) ↔ AlmostEntropic M` for *every*
   `FiniteMatroid m` without requiring `M.Reduced`, finite-blocklength integer witness
   characterizations of `AlmostEntropic M`, and groupcast-to-unicast zero-error code
   amplification via `StorageSet.xor_cover_amplification`.
10. Flat-width sharpening of `CircuitEntropicFeasible M`, groupcast, and unicast
    sandwiches using `FiniteMatroid.flatWidthBound` (`L = choose m (min (r - 1) (m / 2))`):
    `(2L - 1) d ≤ (L - 1)(r - γ_G)` and strict `2 d < r - γ_G` whenever `γ_G < r` for
    every finite matroid `M`.
11. Conditioning and pullback closure of `entropyCone`, convexity and compactness of
    `IndexEntropicFeasible I` and `CircuitEntropicFeasible M`, matroid restriction and
    contraction minors (`restrictSub`, `contractSub`) with `d(M | S) ≤ d(M)` and
    `d(M / A) ≤ 2 d(M)`, and the superadditive minor-deficit law
    `Δ_G(M | A) + Δ_G(M / A) ≤ Δ_G(M)`.
12. Exact almost-entropicity for low-rank (`r ≤ 1`, `r ≤ 2` via `ZMod p` linear codes),
    low-corank (`m ≤ r + 1` via binary fundamental-circuit parity codes), and all small
    matroids (`m ≤ 4`).
13. General single-unicast index-coding structural bounds: finite-blocklength and
    asymptotic MAIS lower bounds (`IsAcyclic`), exact closure-invariance of
    `IndexEntropicFeasible I`, and the polymatroidal outer bound hierarchy
    `MAIS(I) ≤ β_PM(I) ≤ β(I) = β₀(I)`.
-/

@[expose] public section

noncomputable section

namespace IndexCoding

open scoped BigOperators Classical NNReal
open Finset Filter Topology

section Helpers

/-! ## Section 1: Elementary base-2 entropy term and pushforward to a finite image -/

private def hTerm (x : ℝ) : ℝ := -(x * Real.logb 2 x)

private lemma hTerm_eq_negMulLog (x : ℝ) : hTerm x = Real.negMulLog x / Real.log 2 := by
  unfold hTerm Real.negMulLog Real.logb
  ring

private lemma continuous_hTerm : Continuous hTerm := by
  have heq : hTerm = fun x => Real.negMulLog x / Real.log 2 := funext hTerm_eq_negMulLog
  rw [heq]
  exact Real.continuous_negMulLog.div_const _

/-- Marginal mass of a weight function `q : ↥𝒜 → ℝ` on coordinate subset `S`. -/
private def marg {m : ℕ} {A : Type} (𝒜 : Finset (Fin m → A)) (q : ↥𝒜 → ℝ)
    (S : Finset (Fin m)) (z : S → A) : ℝ :=
  ∑ y ∈ Finset.univ.filter (fun y : ↥𝒜 => (fun i : S => y.val i.1) = z), q y

/-- Finite marginal alphabet on coordinate subset `S`. -/
private def margAlphabet {m : ℕ} {A : Type} (𝒜 : Finset (Fin m → A))
    (S : Finset (Fin m)) : Finset (S → A) :=
  𝒜.image (fun x => fun i : S => x i.1)

private lemma entropyProfile_pushforward {m : ℕ} {Ω A : Type} [Fintype Ω]
    (p : Ω → ℝ) (X : Ω → Fin m → A) (S : Finset (Fin m)) :
    let 𝒜 : Finset (Fin m → A) := Finset.univ.image X
    let P : ↥𝒜 → ℝ := fun x => ∑ ω ∈ Finset.univ.filter (fun ω => X ω = x.val), p ω
    entropyProfile P Subtype.val S = entropyProfile p X S := by
  intro 𝒜 P
  have hinner (x : ↥𝒜) :
      ∑ y ∈ Finset.univ.filter (fun y : ↥𝒜 => ∀ i ∈ S, y.val i = x.val i), P y =
        ∑ η ∈ Finset.univ.filter (fun η : Ω => ∀ i ∈ S, X η i = x.val i), p η := by
    have h1 :
        ∑ y ∈ Finset.univ.filter (fun y : ↥𝒜 => ∀ i ∈ S, y.val i = x.val i), P y =
          ∑ y ∈ 𝒜.filter (fun y : Fin m → A => ∀ i ∈ S, y i = x.val i),
            ∑ η ∈ Finset.univ.filter (fun η : Ω => X η = y), p η := by
      refine Finset.sum_bij (fun y _ => y.val) ?_ ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact ⟨y.property, hy⟩
      · intro y₁ _ y₂ _ h
        exact Subtype.ext h
      · intro y hy
        simp only [Finset.mem_filter] at hy
        exact ⟨⟨y, hy.1⟩, by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hy.2, rfl⟩
      · intro y _
        rfl
    rw [h1]
    have hmaps : ∀ η ∈ Finset.univ.filter (fun η : Ω => ∀ i ∈ S, X η i = x.val i),
        X η ∈ 𝒜.filter (fun y : Fin m → A => ∀ i ∈ S, y i = x.val i) := by
      intro η hη
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hη ⊢
      exact ⟨Finset.mem_image_of_mem X (Finset.mem_univ η), hη⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun y hy => ?_
    simp only [Finset.mem_filter] at hy
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext η
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hEq
      exact ⟨fun i hi => by rw [hEq]; exact hy.2 i hi, hEq⟩
    · exact And.right
  unfold entropyProfile
  congr 1
  simp_rw [hinner]
  have houter :
      ∑ x : ↥𝒜, P x * Real.logb 2
          (∑ η ∈ Finset.univ.filter (fun η : Ω => ∀ i ∈ S, X η i = x.val i), p η) =
        ∑ x ∈ 𝒜, (∑ ω ∈ Finset.univ.filter (fun ω : Ω => X ω = x), p ω) *
          Real.logb 2 (∑ η ∈ Finset.univ.filter (fun η : Ω => ∀ i ∈ S, X η i = x i), p η) :=
    Finset.sum_coe_sort 𝒜 (fun x =>
      (∑ ω ∈ Finset.univ.filter (fun ω : Ω => X ω = x), p ω) *
        Real.logb 2 (∑ η ∈ Finset.univ.filter (fun η : Ω => ∀ i ∈ S, X η i = x i), p η))
  rw [houter]
  have hmaps : ∀ ω ∈ (Finset.univ : Finset Ω), X ω ∈ 𝒜 :=
    fun ω _ => Finset.mem_image_of_mem X (Finset.mem_univ ω)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω hω => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
  rw [hω]

private lemma entropyProfile_eq_sum_marg {m : ℕ} {A : Type} (𝒜 : Finset (Fin m → A))
    (q : ↥𝒜 → ℝ) (S : Finset (Fin m)) :
    entropyProfile q Subtype.val S = ∑ z ∈ margAlphabet 𝒜 S, hTerm (marg 𝒜 q S z) := by
  unfold entropyProfile hTerm
  rw [Finset.sum_neg_distrib]
  congr 1
  have hmaps : ∀ x ∈ (Finset.univ : Finset ↥𝒜),
      (fun i : S => x.val i.1) ∈ margAlphabet 𝒜 S := by
    intro x _
    exact Finset.mem_image_of_mem _ x.property
  rw [← Finset.sum_fiberwise_of_maps_to (M := ℝ)
    (g := fun x : ↥𝒜 => fun i : S => x.val i.1) hmaps]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [marg, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  congr 2
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext y
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    funext i
    rw [← hx]
    exact h i.1 i.2
  · intro h i hi
    exact congrFun (h.trans hx.symm) ⟨i, hi⟩

private lemma continuous_entropyProfile_val {m : ℕ} {A : Type} (𝒜 : Finset (Fin m → A)) :
    Continuous (fun q : ↥𝒜 → ℝ => entropyProfile q Subtype.val) := by
  refine continuous_pi fun S => ?_
  have heq : (fun q : ↥𝒜 → ℝ => entropyProfile q Subtype.val S) =
      fun q => ∑ z ∈ margAlphabet 𝒜 S, hTerm (marg 𝒜 q S z) :=
    funext fun q => entropyProfile_eq_sum_marg 𝒜 q S
  rw [heq]
  refine continuous_finsetSum _ fun z _ => continuous_hTerm.comp ?_
  unfold marg
  exact continuous_finsetSum _ fun y _ => continuous_apply y

/-! ## Section 2: Rational probability approximation by integer count vectors -/

private lemma exists_nat_counts_approx {α : Type*} [Fintype α] [Nonempty α]
    (P : α → ℝ) (hP0 : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (D₀ : ℕ) (c₀ : α → ℕ), 0 < D₀ ∧ ∑ x, c₀ x = D₀ ∧
      ∀ x, |(c₀ x : ℝ) / (D₀ : ℝ) - P x| < δ := by
  let x₀ : α := Classical.arbitrary α
  obtain ⟨K, hK⟩ := exists_nat_gt ((Fintype.card α : ℝ) / δ)
  let D₀ : ℕ := K + 1
  have hD₀_pos : 0 < D₀ := Nat.succ_pos K
  have hD₀_rpos : (0 : ℝ) < (D₀ : ℝ) := Nat.cast_pos.mpr hD₀_pos
  have hcard_div : (Fintype.card α : ℝ) / (D₀ : ℝ) < δ := by
    have hlt : (Fintype.card α : ℝ) / δ < (D₀ : ℝ) :=
      hK.trans (by exact_mod_cast Nat.lt_succ_self K)
    rwa [div_lt_iff₀ hD₀_rpos, ← div_lt_iff₀' hδ]
  let f : α → ℕ := fun x => Nat.floor ((D₀ : ℝ) * P x)
  have hf_le (x : α) : (f x : ℝ) ≤ (D₀ : ℝ) * P x :=
    Nat.floor_le (mul_nonneg hD₀_rpos.le (hP0 x))
  have hf_lt (x : α) : (D₀ : ℝ) * P x < (f x : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hsum_le : ∑ x ∈ Finset.univ.erase x₀, f x ≤ D₀ := by
    have hr : (∑ x ∈ Finset.univ.erase x₀, (f x : ℝ)) ≤ (D₀ : ℝ) := by
      calc
        ∑ x ∈ Finset.univ.erase x₀, (f x : ℝ)
            ≤ ∑ x ∈ Finset.univ.erase x₀, (D₀ : ℝ) * P x :=
              Finset.sum_le_sum fun x _ => hf_le x
        _ = (D₀ : ℝ) * ∑ x ∈ Finset.univ.erase x₀, P x := by rw [Finset.mul_sum]
        _ ≤ (D₀ : ℝ) * ∑ x : α, P x := by
              refine mul_le_mul_of_nonneg_left ?_ hD₀_rpos.le
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                fun x _ _ => hP0 x
        _ = (D₀ : ℝ) := by rw [hP1, mul_one]
    exact_mod_cast (by simpa only [Nat.cast_sum] using hr :
      ((∑ x ∈ Finset.univ.erase x₀, f x : ℕ) : ℝ) ≤ (D₀ : ℝ))
  let c₀ : α → ℕ := fun x => if x = x₀ then D₀ - ∑ y ∈ Finset.univ.erase x₀, f y else f x
  have hsum_c : ∑ x, c₀ x = D₀ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]
    have hrest : ∑ x ∈ Finset.univ.erase x₀, c₀ x = ∑ x ∈ Finset.univ.erase x₀, f x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      simp [c₀, (Finset.mem_erase.mp hx).1]
    rw [hrest]
    simp only [c₀, ite_true]
    exact Nat.sub_add_cancel hsum_le
  refine ⟨D₀, c₀, hD₀_pos, hsum_c, ?_⟩
  intro x
  have hcard_ge_one : (1 : ℝ) ≤ (Fintype.card α : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := α)
  by_cases hx : x = x₀
  · subst hx
    have hdiff : (c₀ x₀ : ℝ) - (D₀ : ℝ) * P x₀ =
        ∑ y ∈ Finset.univ.erase x₀, ((D₀ : ℝ) * P y - (f y : ℝ)) := by
      have hP_split : P x₀ + ∑ y ∈ Finset.univ.erase x₀, P y = 1 := by
        rw [Finset.add_sum_erase _ _ (Finset.mem_univ x₀), hP1]
      have hc0 : (c₀ x₀ : ℝ) = (D₀ : ℝ) - ∑ y ∈ Finset.univ.erase x₀, (f y : ℝ) := by
        simp only [c₀, ite_true]
        rw [Nat.cast_sub hsum_le, Nat.cast_sum]
      rw [hc0, Finset.sum_sub_distrib, ← Finset.mul_sum]
      nlinarith
    have hdiff_nonneg : 0 ≤ (c₀ x₀ : ℝ) - (D₀ : ℝ) * P x₀ := by
      rw [hdiff]
      exact Finset.sum_nonneg fun y _ => sub_nonneg.mpr (hf_le y)
    have hdiff_lt : (c₀ x₀ : ℝ) - (D₀ : ℝ) * P x₀ < (Fintype.card α : ℝ) := by
      rw [hdiff]
      calc
        ∑ y ∈ Finset.univ.erase x₀, ((D₀ : ℝ) * P y - (f y : ℝ))
            ≤ ∑ _y ∈ Finset.univ.erase x₀, (1 : ℝ) :=
              Finset.sum_le_sum fun y _ => by linarith [hf_lt y]
        _ = ((Finset.univ.erase x₀).card : ℝ) := by simp
        _ < (Fintype.card α : ℝ) := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ]
              have hpos : 0 < Fintype.card α := Fintype.card_pos
              exact_mod_cast Nat.sub_lt hpos Nat.zero_lt_one
    have habs : |(c₀ x₀ : ℝ) / (D₀ : ℝ) - P x₀| < (Fintype.card α : ℝ) / (D₀ : ℝ) := by
      have hrew : (c₀ x₀ : ℝ) / (D₀ : ℝ) - P x₀ =
          ((c₀ x₀ : ℝ) - (D₀ : ℝ) * P x₀) / (D₀ : ℝ) := by
        field_simp [hD₀_rpos.ne']
      rw [hrew, abs_of_nonneg (div_nonneg hdiff_nonneg hD₀_rpos.le)]
      exact div_lt_div_of_pos_right hdiff_lt hD₀_rpos
    exact habs.trans hcard_div
  · have hc : c₀ x = f x := by simp [c₀, hx]
    rw [hc]
    have habs : |(f x : ℝ) / (D₀ : ℝ) - P x| < (1 : ℝ) / (D₀ : ℝ) := by
      have hrew : (f x : ℝ) / (D₀ : ℝ) - P x = ((f x : ℝ) - (D₀ : ℝ) * P x) / (D₀ : ℝ) := by
        field_simp [hD₀_rpos.ne']
      rw [hrew, abs_div, abs_of_pos hD₀_rpos]
      refine div_lt_div_of_pos_right ?_ hD₀_rpos
      rw [abs_lt]
      constructor <;> linarith [hf_le x, hf_lt x]
    exact habs.trans ((div_le_div_of_nonneg_right hcard_ge_one hD₀_rpos.le).trans_lt hcard_div)

private lemma exists_rational_law_approx {m : ℕ} (M : FiniteMatroid m) {ξ : ℝ}
    (hξ : M.entropyDistance < ξ) :
    ∃ (A : Type) (𝒜 : Finset (Fin m → A)) (_ : Nonempty ↥𝒜)
      (D₀ : ℕ) (c₀ : ↥𝒜 → ℕ),
      0 < D₀ ∧ ∑ x : ↥𝒜, c₀ x = D₀ ∧
      ∀ S : Finset (Fin m),
        |M.rankProfile S -
          entropyProfile (fun x : ↥𝒜 => (c₀ x : ℝ) / (D₀ : ℝ)) Subtype.val S| ≤ ξ := by
  obtain ⟨f, hf, hdist⟩ := M.exists_entropicProfile hξ
  rcases hf with ⟨Ω, A, _, p, X, hp0, hp1, rfl⟩
  let 𝒜 : Finset (Fin m → A) := Finset.univ.image X
  let P : ↥𝒜 → ℝ := fun x => ∑ ω ∈ Finset.univ.filter (fun ω => X ω = x.val), p ω
  have hP0 : ∀ x : ↥𝒜, 0 ≤ P x := fun x => Finset.sum_nonneg fun ω _ => hp0 ω
  have hP1 : ∑ x : ↥𝒜, P x = 1 := by
    rw [Finset.sum_coe_sort 𝒜 (fun x => ∑ ω ∈ Finset.univ.filter (fun ω => X ω = x), p ω)]
    have hmaps : ∀ ω ∈ (Finset.univ : Finset Ω), X ω ∈ 𝒜 :=
      fun ω _ => Finset.mem_image_of_mem X (Finset.mem_univ ω)
    rw [Finset.sum_fiberwise_of_maps_to hmaps, hp1]
  have hne : Nonempty ↥𝒜 := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hP1
  have hpush : ∀ S, entropyProfile P Subtype.val S = entropyProfile p X S :=
    fun S => entropyProfile_pushforward p X S
  have hdistP : ∀ S, |M.rankProfile S - entropyProfile P Subtype.val S| < ξ := by
    intro S
    rw [hpush S]
    exact hdist S
  -- Strict margin across all finitely many subsets `S : Finset (Fin m)`.
  let gaps : Finset ℝ :=
    Finset.univ.image (fun S : Finset (Fin m) =>
      ξ - |M.rankProfile S - entropyProfile P Subtype.val S|)
  have hgaps_ne : gaps.Nonempty := Finset.image_nonempty.mpr Finset.univ_nonempty
  let ε : ℝ := gaps.min' hgaps_ne
  have hε_pos : 0 < ε := by
    obtain ⟨S, _, hS⟩ := Finset.mem_image.mp (Finset.min'_mem gaps hgaps_ne)
    dsimp only [ε]
    rw [← hS]
    linarith [hdistP S]
  have hε_le (S : Finset (Fin m)) :
      ε ≤ ξ - |M.rankProfile S - entropyProfile P Subtype.val S| :=
    Finset.min'_le gaps _ (Finset.mem_image_of_mem _ (Finset.mem_univ S))
  obtain ⟨δ, hδ_pos, hcont⟩ :=
    Metric.continuous_iff.mp (continuous_entropyProfile_val 𝒜) P ε hε_pos
  obtain ⟨D₀, c₀, hD₀, hsum, happrox⟩ := exists_nat_counts_approx P hP0 hP1 hδ_pos
  let Q : ↥𝒜 → ℝ := fun x => (c₀ x : ℝ) / (D₀ : ℝ)
  have hdistQP : dist Q P < δ := by
    rw [dist_pi_lt_iff hδ_pos]
    intro x
    rw [Real.dist_eq]
    exact happrox x
  have hH := hcont Q hdistQP
  refine ⟨A, 𝒜, hne, D₀, c₀, hD₀, hsum, fun S => ?_⟩
  have hHS : |entropyProfile Q Subtype.val S - entropyProfile P Subtype.val S| < ε := by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist _ _ S).trans_lt hH
  have htri :
      |M.rankProfile S - entropyProfile Q Subtype.val S| ≤
        |M.rankProfile S - entropyProfile P Subtype.val S| +
          |entropyProfile Q Subtype.val S - entropyProfile P Subtype.val S| := by
    have h1 := abs_add_le (M.rankProfile S - entropyProfile P Subtype.val S)
      (entropyProfile P Subtype.val S - entropyProfile Q Subtype.val S)
    rw [abs_sub_comm (entropyProfile P Subtype.val S)] at h1
    simpa [sub_add_sub_cancel] using h1
  linarith [hε_le S]

/-! ## Section 3: Stirling-free multinomial type-class lower and upper bounds -/

/-- Exact empirical type class of length-`n` words over `α` with count vector `c`. -/
private def typeClass {α : Type*} [Fintype α] [DecidableEq α]
    (n : ℕ) (c : α → ℕ) : Finset (Fin n → α) :=
  Finset.univ.filter fun w => ∀ a : α, (Finset.univ.filter fun i : Fin n => w i = a).card = c a

private lemma fact_add_le_fact_mul_pow (b d : ℕ) :
    (b + d).factorial ≤ b.factorial * (b + d) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Nat.factorial_succ, pow_succ]
    calc
      (b + d + 1) * (b + d).factorial
          ≤ (b + d + 1) * (b.factorial * (b + d) ^ d) := Nat.mul_le_mul_left _ ih
      _ ≤ (b + d + 1) * (b.factorial * (b + d + 1) ^ d) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) d))
      _ = b.factorial * ((b + d + 1) ^ d * (b + d + 1)) := by ring

private lemma fact_mul_pow_le_fact_add (a d : ℕ) :
    a.factorial * a ^ d ≤ (a + d).factorial := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Nat.factorial_succ, pow_succ]
    calc
      a.factorial * (a ^ d * a)
          = (a.factorial * a ^ d) * a := by ring
      _ ≤ (a + d).factorial * (a + d + 1) := Nat.mul_le_mul ih (by omega)
      _ = (a + d + 1) * (a + d).factorial := by ring

/-- Elementary `ℕ` mode inequality: `a! * a^b ≤ b! * a^a` for all `a, b : ℕ`. -/
private lemma fact_mul_pow_le_fact_mul_self_pow (a b : ℕ) :
    a.factorial * a ^ b ≤ b.factorial * a ^ a := by
  rcases le_total b a with hba | hab
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
    calc
      (b + d).factorial * (b + d) ^ b
          ≤ (b.factorial * (b + d) ^ d) * (b + d) ^ b :=
            Nat.mul_le_mul_right _ (fact_add_le_fact_mul_pow b d)
      _ = b.factorial * (b + d) ^ (b + d) := by rw [mul_assoc, ← pow_add, add_comm d b]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    calc
      a.factorial * a ^ (a + d)
          = (a.factorial * a ^ d) * a ^ a := by rw [pow_add]; ring
      _ ≤ (a + d).factorial * a ^ a := Nat.mul_le_mul_right _ (fact_mul_pow_le_fact_add a d)

/-- Exact multinomial cardinality identity on any finite index set `I` and symbol set `s`. -/
private lemma card_typeClass_finset_mul_prod_fact {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (c : α → ℕ) :
    ∀ {ι : Type*} [DecidableEq ι] (I : Finset ι),
      I.card = ∑ a ∈ s, c a →
      (Finset.univ.filter (fun f : I → α =>
        (∀ i : I, f i ∈ s) ∧
        ∀ a ∈ s, (Finset.univ.filter (fun i : I => f i = a)).card = c a)).card *
        (∏ a ∈ s, (c a).factorial) = I.card.factorial := by
  induction s using Finset.induction_on with
  | empty =>
    intro ι _ I hI
    simp only [Finset.sum_empty] at hI
    have hIemp : I = ∅ := Finset.card_eq_zero.mp hI
    subst hIemp
    have : IsEmpty (∅ : Finset ι) := ⟨fun x => Finset.notMem_empty x.1 x.2⟩
    have hfil : ∀ f : (∅ : Finset ι) → α,
        (∀ i : (∅ : Finset ι), f i ∈ (∅ : Finset α)) ∧
        ∀ a ∈ (∅ : Finset α),
          (Finset.univ.filter (fun i : (∅ : Finset ι) => f i = a)).card = c a := by
      intro f; simp
    rw [Finset.filter_true_of_mem (fun f _ => hfil f), Finset.card_univ, Fintype.card_unique]
    simp
  | @insert a₀ s ha₀ ih =>
    intro ι _ I hI
    rw [Finset.sum_insert ha₀] at hI
    rw [Finset.prod_insert ha₀]
    let ValidF := Finset.univ.filter (fun f : I → α =>
      (∀ i : I, f i ∈ insert a₀ s) ∧
      ∀ a ∈ insert a₀ s, (Finset.univ.filter (fun i : I => f i = a)).card = c a)
    let PreJ : (I → α) → Finset ι := fun f =>
      (Finset.univ.filter (fun i : I => f i = a₀)).map ⟨Subtype.val, Subtype.val_injective⟩
    have hmap_to : ∀ f ∈ ValidF, PreJ f ∈ I.powersetCard (c a₀) := by
      intro f hf
      simp only [ValidF, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [PreJ, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk] at hx
        rcases hx with ⟨i, _, rfl⟩
        exact i.2
      · simp only [PreJ, Finset.card_map]
        exact hf.2 a₀ (Finset.mem_insert_self a₀ s)
    have hfiber_card : ∀ J ∈ I.powersetCard (c a₀),
        (ValidF.filter (fun f => PreJ f = J)).card =
          (Finset.univ.filter (fun g : (I \ J : Finset ι) → α =>
            (∀ i : (I \ J : Finset ι), g i ∈ s) ∧
            ∀ a ∈ s, (Finset.univ.filter (fun i : (I \ J : Finset ι) => g i = a)).card = c a)).card := by
      intro J hJ
      rw [Finset.mem_powersetCard] at hJ
      refine Finset.card_bij
        (fun f _ => fun x => f ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩) ?_ ?_ ?_
      · intro f hf
        simp only [Finset.mem_filter, ValidF, Finset.mem_univ, true_and] at hf
        rcases hf with ⟨⟨hf_in, hf_cnt⟩, hPreJ⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · intro ⟨x, hx⟩
          have hxI : x ∈ I := (Finset.mem_sdiff.mp hx).1
          have hxJ : x ∉ J := (Finset.mem_sdiff.mp hx).2
          have hne : f ⟨x, hxI⟩ ≠ a₀ := by
            intro heq
            apply hxJ
            rw [← hPreJ]
            simp only [PreJ, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Function.Embedding.coeFn_mk]
            exact ⟨⟨x, hxI⟩, heq, rfl⟩
          exact (Finset.mem_insert.mp (hf_in ⟨x, hxI⟩)).resolve_left hne
        · intro a ha
          have ha_ne : a ≠ a₀ := fun h => ha₀ (h ▸ ha)
          rw [← hf_cnt a (Finset.mem_insert_of_mem ha)]
          refine Finset.card_bij
            (fun x _ => ⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩) ?_ ?_ ?_
          · intro x hx
            simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hx
          · intro x₁ _ x₂ _ heq
            exact Subtype.ext (Subtype.mk.inj heq)
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            have hiJ : i.1 ∉ J := by
              intro hmem
              rw [← hPreJ] at hmem
              simp only [PreJ, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                Function.Embedding.coeFn_mk] at hmem
              rcases hmem with ⟨j, hj, hji⟩
              have : i = j := Subtype.ext hji.symm
              rw [this, hj] at hi
              exact ha_ne hi.symm
            exact ⟨⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hiJ⟩⟩, by simp [hi], Subtype.ext rfl⟩
      · intro f₁ hf₁ f₂ hf₂ heq
        simp only [Finset.mem_filter, ValidF, Finset.mem_univ, true_and] at hf₁ hf₂
        funext ⟨x, hxI⟩
        by_cases hxJ : x ∈ J
        · have hget (f : I → α) (hPre : PreJ f = J) : f ⟨x, hxI⟩ = a₀ := by
            have hx' := hxJ
            rw [← hPre] at hx'
            simp only [PreJ, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Function.Embedding.coeFn_mk] at hx'
            rcases hx' with ⟨j, hj, hji⟩
            have : (⟨x, hxI⟩ : I) = j := Subtype.ext hji.symm
            rw [this]
            exact hj
          rw [hget f₁ hf₁.2, hget f₂ hf₂.2]
        · exact congrFun heq ⟨x, Finset.mem_sdiff.mpr ⟨hxI, hxJ⟩⟩
      · intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
        let f : I → α := fun i =>
          if hi : i.1 ∈ J then a₀ else g ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, hi⟩⟩
        have hf_PreJ : PreJ f = J := by
          ext x
          simp only [PreJ, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨i, hi, rfl⟩
            dsimp only [f] at hi
            by_cases hxJ : i.1 ∈ J
            · exact hxJ
            · simp only [hxJ, ↓reduceDIte] at hi
              exact (ha₀ (hi ▸ hg.1 _)).elim
          · intro hxJ
            exact ⟨⟨x, hJ.1 hxJ⟩, by simp [f, hxJ], rfl⟩
        have hf_Valid : f ∈ ValidF := by
          simp only [ValidF, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨?_, ?_⟩
          · intro i
            dsimp only [f]
            by_cases hi : i.1 ∈ J
            · simp only [hi, ↓reduceDIte]; exact Finset.mem_insert_self _ _
            · simp only [hi, ↓reduceDIte]; exact Finset.mem_insert_of_mem (hg.1 _)
          · intro a ha
            rcases Finset.mem_insert.mp ha with rfl | has
            · have hcard := congrArg Finset.card hf_PreJ
              simp only [PreJ, Finset.card_map, hJ.2] at hcard
              exact hcard
            · rw [← hg.2 a has]
              refine Finset.card_bij
                (fun i hi => ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, by
                  intro hmem
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, hmem, ↓reduceDIte] at hi
                  exact ha₀ (hi ▸ has)⟩⟩) ?_ ?_ ?_
              · intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                have hnotJ : i.1 ∉ J := by
                  intro hmem
                  simp only [f, hmem, ↓reduceDIte] at hi
                  exact ha₀ (hi ▸ has)
                simpa [f, hnotJ] using hi
              · intro i₁ _ i₂ _ heq
                exact Subtype.ext (Subtype.mk.inj heq)
              · intro x hx
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
                have hxI := (Finset.mem_sdiff.mp x.2).1
                have hxJ := (Finset.mem_sdiff.mp x.2).2
                exact ⟨⟨x.1, hxI⟩, by simp [f, hxJ, hx], Subtype.ext rfl⟩
        refine ⟨f, Finset.mem_filter.mpr ⟨hf_Valid, hf_PreJ⟩, ?_⟩
        funext x
        simp [f, (Finset.mem_sdiff.mp x.2).2]
    have hcard_part : ValidF.card =
        ∑ J ∈ I.powersetCard (c a₀), (ValidF.filter (fun f => PreJ f = J)).card := by
      have := Finset.sum_card_fiberwise_eq_card_filter (s := ValidF)
        (t := I.powersetCard (c a₀)) (g := PreJ)
      have hfil : ValidF.filter (fun f => PreJ f ∈ I.powersetCard (c a₀)) = ValidF :=
        Finset.filter_true_of_mem hmap_to
      rw [hfil] at this
      exact this.symm
    have hca_le : c a₀ ≤ I.card := by omega
    calc
      ValidF.card * ((c a₀).factorial * ∏ a ∈ s, (c a).factorial)
          = (∑ J ∈ I.powersetCard (c a₀),
              (ValidF.filter (fun f => PreJ f = J)).card * ∏ a ∈ s, (c a).factorial) *
            (c a₀).factorial := by
              rw [hcard_part, Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun J _ => by ring
      _ = (∑ J ∈ I.powersetCard (c a₀), (I.card - c a₀).factorial) * (c a₀).factorial := by
            congr 1
            refine Finset.sum_congr rfl fun J hJ => ?_
            rw [hfiber_card J hJ]
            have hJ' := Finset.mem_powersetCard.mp hJ
            have hdiff : (I \ J).card = ∑ a ∈ s, c a := by
              rw [Finset.card_sdiff_of_subset hJ'.1, hJ'.2, hI]
              omega
            have hih := ih (I \ J) hdiff
            rw [hih, hdiff, hI]
            congr 1
            omega
      _ = I.card.choose (c a₀) * (c a₀).factorial * (I.card - c a₀).factorial := by
            rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
            ring
      _ = I.card.factorial := Nat.choose_mul_factorial_mul_factorial hca_le

private lemma card_typeClass_mul_prod_fact {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} {c : α → ℕ} (hsum : ∑ a : α, c a = n) :
    (typeClass n c).card * (∏ a : α, (c a).factorial) = n.factorial := by
  let U : Finset (Fin n) := Finset.univ
  have hI : U.card = ∑ a ∈ (Finset.univ : Finset α), c a := by
    simpa [U, Finset.card_univ] using hsum.symm
  have hgen := card_typeClass_finset_mul_prod_fact (Finset.univ : Finset α) c U hI
  rw [Finset.card_univ, Fintype.card_fin] at hgen
  have hbij : (typeClass n c).card =
      (Finset.univ.filter (fun f : U → α =>
        (∀ i : U, f i ∈ (Finset.univ : Finset α)) ∧
        ∀ a ∈ (Finset.univ : Finset α),
          (Finset.univ.filter (fun i : U => f i = a)).card = c a)).card := by
    refine Finset.card_bij (fun w _ => fun i : U => w i.1) ?_ ?_ ?_
    · intro w hw
      simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      refine ⟨fun _ => trivial, fun a _ => ?_⟩
      rw [← hw a]
      refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
      · intro i hi; simpa using hi
      · intro i₁ _ i₂ _ h; exact Subtype.ext h
      · intro i hi; exact ⟨⟨i, Finset.mem_univ i⟩, by simpa using hi, rfl⟩
    · intro w₁ _ w₂ _ h
      funext i
      exact congrFun h ⟨i, Finset.mem_univ i⟩
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      refine ⟨fun i => f ⟨i, Finset.mem_univ i⟩, ?_, by funext ⟨i, _⟩; rfl⟩
      simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and]
      intro a
      rw [← hf.2 a trivial]
      refine Finset.card_bij (fun i _ => ⟨i, Finset.mem_univ i⟩) ?_ ?_ ?_
      · intro i hi; simpa using hi
      · intro i₁ _ i₂ _ h; exact congrArg Subtype.val h
      · intro i hi; exact ⟨i.1, by simpa using hi, Subtype.ext rfl⟩
  rw [hbij]
  exact hgen

private lemma prod_weight_on_typeClass {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} {c : α → ℕ} (q : α → ℝ) {w : Fin n → α} (hw : w ∈ typeClass n c) :
    ∏ i : Fin n, q (w i) = ∏ a : α, q a ^ c a := by
  simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := w)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun a _ => ?_
  calc
    ∏ i ∈ Finset.univ.filter (fun i : Fin n => w i = a), q (w i)
        = ∏ _i ∈ Finset.univ.filter (fun i : Fin n => w i = a), q a :=
          Finset.prod_congr rfl fun i hi => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            rw [hi]
    _ = q a ^ (Finset.univ.filter (fun i : Fin n => w i = a)).card := Finset.prod_const _
    _ = q a ^ c a := by rw [hw a]

private lemma rpow_neg_mul_hTerm {n k : ℕ} (hn : 0 < n) :
    ((k : ℝ) / (n : ℝ)) ^ k = (2 : ℝ) ^ (-(n : ℝ) * hTerm ((k : ℝ) / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  by_cases hk : k = 0
  · subst hk
    simp [hTerm]
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hq_pos : 0 < (k : ℝ) / (n : ℝ) := div_pos hk_pos hn_pos
    have hexp : -(n : ℝ) * hTerm ((k : ℝ) / (n : ℝ)) =
        (k : ℝ) * Real.logb 2 ((k : ℝ) / (n : ℝ)) := by
      unfold hTerm
      field_simp [hn_pos.ne']
    rw [hexp, mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hq_pos,
      Real.rpow_natCast]

private lemma prod_pow_eq_rpow_neg_entropy {α : Type*} [Fintype α]
    {n : ℕ} (hn : 0 < n) (c : α → ℕ) :
    ∏ a : α, ((c a : ℝ) / (n : ℝ)) ^ c a =
      (2 : ℝ) ^ (-(n : ℝ) * ∑ a : α, hTerm ((c a : ℝ) / (n : ℝ))) := by
  calc
    ∏ a : α, ((c a : ℝ) / (n : ℝ)) ^ c a
        = ∏ a : α, (2 : ℝ) ^ (-(n : ℝ) * hTerm ((c a : ℝ) / (n : ℝ))) :=
          Finset.prod_congr rfl fun a _ => rpow_neg_mul_hTerm hn
    _ = (2 : ℝ) ^ (∑ a : α, -(n : ℝ) * hTerm ((c a : ℝ) / (n : ℝ))) :=
          (Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2) _ _).symm
    _ = (2 : ℝ) ^ (-(n : ℝ) * ∑ a : α, hTerm ((c a : ℝ) / (n : ℝ))) := by
          rw [← Finset.mul_sum]

/-- Stirling-free multinomial lower bound:
`2^{n H(c/n)} ≤ (n + 1)^{|α|} * |typeClass n c|`. -/
private lemma rpow_entropy_le_card_typeClass {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (hn : 0 < n) {c : α → ℕ} (hsum : ∑ a : α, c a = n) :
    (2 : ℝ) ^ ((n : ℝ) * ∑ a : α, hTerm ((c a : ℝ) / (n : ℝ))) ≤
      ((n + 1 : ℝ) ^ Fintype.card α) * ((typeClass n c).card : ℝ) := by
  let q : α → ℝ := fun a => (c a : ℝ) / (n : ℝ)
  let H : ℝ := ∑ a : α, hTerm (q a)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum_q : ∑ a : α, q a = 1 := by
    simp only [q, ← Finset.sum_div, ← Nat.cast_sum, hsum]
    exact div_self hn_pos.ne'
  -- Total product probability over all length-`n` words is `1`.
  have htot : ∑ w : Fin n → α, ∏ i : Fin n, q (w i) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) (a : α) => q a)]
    simp [hsum_q]
  -- Mode comparison: every other type class `b` has smaller total probability mass than `c`.
  have hmode : ∀ b : α → ℕ, ∑ a : α, b a = n →
      ((typeClass n b).card : ℝ) * ∏ a : α, q a ^ b a ≤
        ((typeClass n c).card : ℝ) * ∏ a : α, q a ^ c a := by
    intro b hb
    have hfac_b : ((typeClass n b).card : ℝ) * ∏ a : α, ((b a).factorial : ℝ) =
        (n.factorial : ℝ) := by
      exact_mod_cast card_typeClass_mul_prod_fact hb
    have hfac_c : ((typeClass n c).card : ℝ) * ∏ a : α, ((c a).factorial : ℝ) =
        (n.factorial : ℝ) := by
      exact_mod_cast card_typeClass_mul_prod_fact hsum
    have hprod_b_pos : (0 : ℝ) < ∏ a : α, ((b a).factorial : ℝ) :=
      Finset.prod_pos fun a _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hprod_c_pos : (0 : ℝ) < ∏ a : α, ((c a).factorial : ℝ) :=
      Finset.prod_pos fun a _ => Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hnn_pos : (0 : ℝ) < (n : ℝ) ^ n := pow_pos hn_pos n
    have hscale (d : α → ℕ) (hd : ∑ a : α, d a = n) :
        (n : ℝ) ^ n * ∏ a : α, q a ^ d a = ∏ a : α, (c a : ℝ) ^ d a := by
      have hden : ∏ a : α, (n : ℝ) ^ d a = (n : ℝ) ^ n := by
        rw [Finset.prod_pow_eq_pow_sum, hd]
      simp only [q, div_pow, Finset.prod_div_distrib, hden]
      field_simp [hnn_pos.ne']
    have hden_pos : (0 : ℝ) < (n : ℝ) ^ n * (∏ a : α, ((b a).factorial : ℝ)) *
        (∏ a : α, ((c a).factorial : ℝ)) := by positivity
    refine le_of_mul_le_mul_left ?_ hden_pos
    have hL :
        (n : ℝ) ^ n * (∏ a : α, ((b a).factorial : ℝ)) * (∏ a : α, ((c a).factorial : ℝ)) *
            (((typeClass n b).card : ℝ) * ∏ a : α, q a ^ b a) =
          (n.factorial : ℝ) * ∏ a : α, (((c a).factorial : ℝ) * (c a : ℝ) ^ b a) := by
      rw [Finset.prod_mul_distrib]
      calc
        (n : ℝ) ^ n * (∏ a : α, ((b a).factorial : ℝ)) * (∏ a : α, ((c a).factorial : ℝ)) *
            (((typeClass n b).card : ℝ) * ∏ a : α, q a ^ b a)
            = (((typeClass n b).card : ℝ) * ∏ a : α, ((b a).factorial : ℝ)) *
                ((∏ a : α, ((c a).factorial : ℝ)) * ((n : ℝ) ^ n * ∏ a : α, q a ^ b a)) := by
              ring
        _ = (n.factorial : ℝ) * ((∏ a : α, ((c a).factorial : ℝ)) * ∏ a : α, (c a : ℝ) ^ b a) := by
              rw [hfac_b, hscale b hb]
    have hR :
        (n : ℝ) ^ n * (∏ a : α, ((b a).factorial : ℝ)) * (∏ a : α, ((c a).factorial : ℝ)) *
            (((typeClass n c).card : ℝ) * ∏ a : α, q a ^ c a) =
          (n.factorial : ℝ) * ∏ a : α, (((b a).factorial : ℝ) * (c a : ℝ) ^ c a) := by
      rw [Finset.prod_mul_distrib]
      calc
        (n : ℝ) ^ n * (∏ a : α, ((b a).factorial : ℝ)) * (∏ a : α, ((c a).factorial : ℝ)) *
            (((typeClass n c).card : ℝ) * ∏ a : α, q a ^ c a)
            = (((typeClass n c).card : ℝ) * ∏ a : α, ((c a).factorial : ℝ)) *
                ((∏ a : α, ((b a).factorial : ℝ)) * ((n : ℝ) ^ n * ∏ a : α, q a ^ c a)) := by
              ring
        _ = (n.factorial : ℝ) * ((∏ a : α, ((b a).factorial : ℝ)) * ∏ a : α, (c a : ℝ) ^ c a) := by
              rw [hfac_c, hscale c hsum]
    rw [hL, hR]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hnat : ∏ a : α, ((c a).factorial * (c a) ^ b a) ≤
        ∏ a : α, ((b a).factorial * (c a) ^ c a) :=
      Finset.prod_le_prod fun a _ => fact_mul_pow_le_fact_mul_self_pow (c a) (b a)
    exact_mod_cast hnat
  -- Partition `Fin n → α` by empirical type vector `emp w : α → Fin (n + 1)`.
  let TypeVecs : Finset (α → Fin (n + 1)) :=
    Finset.univ.filter fun b => ∑ a : α, (b a).val = n
  let emp : (Fin n → α) → (α → Fin (n + 1)) := fun w a =>
    ⟨(Finset.univ.filter fun i : Fin n => w i = a).card,
      Nat.lt_succ_of_le (by simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin n => w i = a))⟩
  have hemp_mem (w : Fin n → α) : emp w ∈ TypeVecs := by
    simp only [TypeVecs, emp, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    simp
  have hpart :
      (1 : ℝ) ≤ ((TypeVecs.card : ℝ) * (((typeClass n c).card : ℝ) * ∏ a : α, q a ^ c a)) := by
    rw [← htot, ← Finset.sum_fiberwise_of_maps_to (g := emp) (fun w _ => hemp_mem w)]
    calc
      ∑ b ∈ TypeVecs, ∑ w ∈ Finset.univ.filter (fun w : Fin n → α => emp w = b),
            ∏ i : Fin n, q (w i)
          = ∑ b ∈ TypeVecs,
              ((typeClass n (fun a => (b a).val)).card : ℝ) * ∏ a : α, q a ^ (b a).val := by
            refine Finset.sum_congr rfl fun b _ => ?_
            have hfil : Finset.univ.filter (fun w : Fin n → α => emp w = b) =
                typeClass n (fun a => (b a).val) := by
              ext w
              simp only [typeClass, emp, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · intro h a
                exact congrArg Fin.val (congrFun h a)
              · intro h
                funext a
                exact Fin.ext (h a)
            rw [hfil]
            calc
              ∑ w ∈ typeClass n (fun a => (b a).val), ∏ i : Fin n, q (w i)
                  = ∑ _w ∈ typeClass n (fun a => (b a).val), ∏ a : α, q a ^ (b a).val :=
                    Finset.sum_congr rfl fun w hw => prod_weight_on_typeClass q hw
              _ = ((typeClass n (fun a => (b a).val)).card : ℝ) * ∏ a : α, q a ^ (b a).val := by
                    rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ _b ∈ TypeVecs, (((typeClass n c).card : ℝ) * ∏ a : α, q a ^ c a) :=
            Finset.sum_le_sum fun b hb =>
              hmode (fun a => (b a).val) (Finset.mem_filter.mp hb).2
      _ = (TypeVecs.card : ℝ) * (((typeClass n c).card : ℝ) * ∏ a : α, q a ^ c a) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_vecs : (TypeVecs.card : ℝ) ≤ (n + 1 : ℝ) ^ Fintype.card α := by
    have hnat : TypeVecs.card ≤ (n + 1) ^ Fintype.card α := by
      calc
        TypeVecs.card ≤ Fintype.card (α → Fin (n + 1)) := TypeVecs.card_le_univ
        _ = (n + 1) ^ Fintype.card α := by simp
    exact_mod_cast hnat
  have hprod_eq : ∏ a : α, q a ^ c a = (2 : ℝ) ^ (-(n : ℝ) * H) :=
    prod_pow_eq_rpow_neg_entropy hn c
  have hpos_rpow : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * H) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hle1 : (1 : ℝ) ≤
      ((n + 1 : ℝ) ^ Fintype.card α) * ((typeClass n c).card : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * H) := by
    calc
      (1 : ℝ) ≤ (TypeVecs.card : ℝ) * (((typeClass n c).card : ℝ) * ∏ a : α, q a ^ c a) := hpart
      _ = (TypeVecs.card : ℝ) * (((typeClass n c).card : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * H)) := by
            rw [hprod_eq]
      _ ≤ ((n + 1 : ℝ) ^ Fintype.card α) *
            (((typeClass n c).card : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * H)) := by
            refine mul_le_mul_of_nonneg_right hcard_vecs ?_
            exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_pos_of_pos (by norm_num) _).le
      _ = ((n + 1 : ℝ) ^ Fintype.card α) * ((typeClass n c).card : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * H) := by
            ring
  have hmul := mul_le_mul_of_nonneg_right hle1 hpos_rpow.le
  rw [one_mul, mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hmul
  simpa [neg_mul, neg_add_cancel] using hmul

/-! ## Section 4: Unified marginal weight identity, marginal and conditional upper bounds -/

/-- Projection of a joint word `w : Fin n → ↥𝒜` onto a subset `U` of coordinates. -/
private def projSet {m n : ℕ} {A : Type} {𝒜 : Finset (Fin m → A)}
    (U : Finset (Fin m)) (w : Fin n → ↥𝒜) : Fin n → (U → A) :=
  fun i j => (w i).val j.1

/-- Projection of a joint word `w : Fin n → ↥𝒜` onto a single coordinate `e`. -/
private def projElem {m n : ℕ} {A : Type} {𝒜 : Finset (Fin m → A)}
    (e : Fin m) (w : Fin n → ↥𝒜) : Fin n → A :=
  fun i => (w i).val e

/-- Marginal count of `z : U → A` under joint count vector `c : ↥𝒜 → ℕ`. -/
private def margCount {m : ℕ} {A : Type} (𝒜 : Finset (Fin m → A)) (c : ↥𝒜 → ℕ)
    (U : Finset (Fin m)) (z : U → A) : ℕ :=
  ∑ x ∈ Finset.univ.filter (fun x : ↥𝒜 => (fun j : U => x.val j.1) = z), c x

private lemma marg_eq_margCount_div {m n : ℕ} {A : Type} (𝒜 : Finset (Fin m → A))
    (c : ↥𝒜 → ℕ) (U : Finset (Fin m)) (z : U → A) :
    marg 𝒜 (fun x => (c x : ℝ) / (n : ℝ)) U z = (margCount 𝒜 c U z : ℝ) / (n : ℝ) := by
  unfold marg margCount
  rw [Nat.cast_sum, Finset.sum_div]

/-- Unified product-measure identity on any subset `U`:
for every `w ∈ typeClass n c`, `∏ i, marg Q U (projSet U w i) = 2^{-n H_Q(U)}`. -/
private lemma prod_marg_on_typeClass {m n : ℕ} {A : Type} (𝒜 : Finset (Fin m → A))
    (hn : 0 < n) (c : ↥𝒜 → ℕ) (U : Finset (Fin m)) {w : Fin n → ↥𝒜}
    (hw : w ∈ typeClass n c) :
    let Q : ↥𝒜 → ℝ := fun x => (c x : ℝ) / (n : ℝ)
    ∏ i : Fin n, marg 𝒜 Q U (projSet U w i) =
      (2 : ℝ) ^ (-(n : ℝ) * entropyProfile Q Subtype.val U) := by
  intro Q
  simp only [typeClass, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin n)), projSet U w i ∈ margAlphabet 𝒜 U := by
    intro i _
    exact Finset.mem_image_of_mem _ (w i).property
  rw [← Finset.prod_fiberwise_of_maps_to (g := projSet U w) hmaps]
  have hfiber (z : U → A) :
      (Finset.univ.filter (fun i : Fin n => projSet U w i = z)).card = margCount 𝒜 c U z := by
    have hmaps_w : ∀ i ∈ Finset.univ.filter (fun i : Fin n => projSet U w i = z),
        w i ∈ Finset.univ.filter (fun x : ↥𝒜 => (fun j : U => x.val j.1) = z) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi
    have hpart := Finset.sum_card_fiberwise_eq_card_filter
      (s := Finset.univ.filter (fun i : Fin n => projSet U w i = z))
      (t := Finset.univ.filter (fun x : ↥𝒜 => (fun j : U => x.val j.1) = z))
      (g := w)
    rw [Finset.filter_true_of_mem hmaps_w] at hpart
    rw [← hpart]
    unfold margCount
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [← hw x]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact And.right
    · intro hwi
      exact ⟨by unfold projSet; rw [hwi]; exact hx, hwi⟩
  calc
    ∏ z ∈ margAlphabet 𝒜 U,
        ∏ i ∈ Finset.univ.filter (fun i : Fin n => projSet U w i = z),
          marg 𝒜 Q U (projSet U w i)
        = ∏ z ∈ margAlphabet 𝒜 U, (marg 𝒜 Q U z) ^ (margCount 𝒜 c U z) := by
          refine Finset.prod_congr rfl fun z _ => ?_
          calc
            ∏ i ∈ Finset.univ.filter (fun i : Fin n => projSet U w i = z),
                marg 𝒜 Q U (projSet U w i)
                = ∏ _i ∈ Finset.univ.filter (fun i : Fin n => projSet U w i = z),
                    marg 𝒜 Q U z :=
                  Finset.prod_congr rfl fun i hi => by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                    rw [hi]
            _ = (marg 𝒜 Q U z) ^ (Finset.univ.filter (fun i : Fin n => projSet U w i = z)).card :=
                  Finset.prod_const _
            _ = (marg 𝒜 Q U z) ^ (margCount 𝒜 c U z) := by rw [hfiber z]
    _ = ∏ z ∈ margAlphabet 𝒜 U, (2 : ℝ) ^ (-(n : ℝ) * hTerm (marg 𝒜 Q U z)) := by
          refine Finset.prod_congr rfl fun z _ => ?_
          rw [marg_eq_margCount_div 𝒜 c U z]
          exact rpow_neg_mul_hTerm hn
    _ = (2 : ℝ) ^ (∑ z ∈ margAlphabet 𝒜 U, -(n : ℝ) * hTerm (marg 𝒜 Q U z)) :=
          (Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2) _ _).symm
    _ = (2 : ℝ) ^ (-(n : ℝ) * entropyProfile Q Subtype.val U) := by
          rw [← Finset.mul_sum, ← entropyProfile_eq_sum_marg 𝒜 Q U]

/-- Marginal upper bound on any subset `U`:
`|T.image (projSet U)| ≤ 2^{n H_Q(U)}`. -/
private lemma card_image_projSet_le {m n : ℕ} {A : Type} (𝒜 : Finset (Fin m → A))
    (hn : 0 < n) {c : ↥𝒜 → ℕ} (hsum : ∑ x : ↥𝒜, c x = n) (U : Finset (Fin m)) :
    let Q : ↥𝒜 → ℝ := fun x => (c x : ℝ) / (n : ℝ)
    (((typeClass n c).image (projSet U)).card : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * entropyProfile Q Subtype.val U) := by
  intro Q
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsum_Q : ∑ x : ↥𝒜, Q x = 1 := by
    simp only [Q, ← Finset.sum_div, ← Nat.cast_sum, hsum]
    exact div_self hn_pos.ne'
  have hsum_marg : ∑ z : ↥(margAlphabet 𝒜 U), marg 𝒜 Q U z.val = 1 := by
    rw [Finset.sum_coe_sort (margAlphabet 𝒜 U) (marg 𝒜 Q U)]
    unfold marg
    have hmaps : ∀ x ∈ (Finset.univ : Finset ↥𝒜),
        (fun i : U => x.val i.1) ∈ margAlphabet 𝒜 U :=
      fun x _ => Finset.mem_image_of_mem _ x.property
    rw [Finset.sum_fiberwise_of_maps_to (g := fun x : ↥𝒜 => fun i : U => x.val i.1) hmaps, hsum_Q]
  let liftSet : Finset (Fin n → ↥(margAlphabet 𝒜 U)) :=
    (typeClass n c).image fun w i => ⟨projSet U w i, Finset.mem_image_of_mem _ (w i).property⟩
  have hcard_eq : ((typeClass n c).image (projSet U)).card = liftSet.card := by
    refine Finset.card_bij (fun u hu => fun i =>
        ⟨u i, by
          obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hu
          exact Finset.mem_image_of_mem _ (w i).property⟩) ?_ ?_ ?_
    · intro u hu
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_image.mpr ⟨w, hw, rfl⟩
    · intro u₁ _ u₂ _ h
      funext i
      exact congrArg Subtype.val (congrFun h i)
    · intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      exact ⟨projSet U w, Finset.mem_image.mpr ⟨w, hw, rfl⟩, rfl⟩
  have htot : ∑ v : Fin n → ↥(margAlphabet 𝒜 U), ∏ i : Fin n, marg 𝒜 Q U (v i).val = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) (z : ↥(margAlphabet 𝒜 U)) => marg 𝒜 Q U z.val)]
    simp_rw [hsum_marg]
    simp
  have hle : (liftSet.card : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * entropyProfile Q Subtype.val U) ≤ 1 := by
    calc
      (liftSet.card : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * entropyProfile Q Subtype.val U)
          = ∑ _v ∈ liftSet, (2 : ℝ) ^ (-(n : ℝ) * entropyProfile Q Subtype.val U) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ v ∈ liftSet, ∏ i : Fin n, marg 𝒜 Q U (v i).val := by
            refine Finset.sum_congr rfl fun v hv => ?_
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
            exact (prod_marg_on_typeClass 𝒜 hn c U hw).symm
      _ ≤ ∑ v : Fin n → ↥(margAlphabet 𝒜 U), ∏ i : Fin n, marg 𝒜 Q U (v i).val := by
            refine Finset.sum_le_univ_sum_of_nonneg fun v => Finset.prod_nonneg fun i _ => ?_
            exact Finset.sum_nonneg fun x _ => div_nonneg (Nat.cast_nonneg _) hn_pos.le
      _ = 1 := htot
  rw [hcard_eq]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * entropyProfile Q Subtype.val U) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hmul := mul_le_mul_of_nonneg_right hle hpos.le
  rw [one_mul, mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hmul
  simpa [neg_mul, neg_add_cancel] using hmul

/-- Single-element marginal upper bound:
`|T.image (projElem e)| ≤ 2^{n H_Q({e})}`. -/
private lemma card_image_projElem_le {m n : ℕ} {A : Type} (𝒜 : Finset (Fin m → A))
    (hn : 0 < n) {c : ↥𝒜 → ℕ} (hsum : ∑ x : ↥𝒜, c x = n) (e : Fin m) :
    let Q : ↥𝒜 → ℝ := fun x => (c x : ℝ) / (n : ℝ)
    (((typeClass n c).image (projElem e)).card : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * entropyProfile Q Subtype.val {e}) := by
  intro Q
  have hcard : ((typeClass n c).image (projElem e)).card =
      ((typeClass n c).image (projSet {e})).card := by
    refine Finset.card_bij (fun u _ => fun i (_ : ({e} : Finset (Fin m))) => u i) ?_ ?_ ?_
    · intro u hu
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
      refine Finset.mem_image.mpr ⟨w, hw, ?_⟩
      funext i j
      have hj : j.1 = e := Finset.mem_singleton.mp j.2
      simp [projSet, projElem, hj]
    · intro u₁ _ u₂ _ h
      funext i
      exact congrFun (congrFun h i) ⟨e, Finset.mem_singleton_self e⟩
    · intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      refine ⟨projElem e w, Finset.mem_image.mpr ⟨w, hw, rfl⟩, ?_⟩
      funext i j
      have hj : j.1 = e := Finset.mem_singleton.mp j.2
      simp [projSet, projElem, hj]
  rw [hcard]
  exact card_image_projSet_le 𝒜 hn hsum {e}

/-- Conditional type-class fiber upper bound: for `e ∈ C`, `S = C.erase e`, and any `w₀ ∈ T`,
the set of `e`-words compatible with `uS = projSet S w₀` has cardinality at most
`2^{n (H_Q(C) - H_Q(S))}`. -/
private lemma card_condFiber_le {m n : ℕ} {A : Type} (𝒜 : Finset (Fin m → A))
    (hn : 0 < n) (c : ↥𝒜 → ℕ) {C : Finset (Fin m)} {e : Fin m} (he : e ∈ C)
    {w₀ : Fin n → ↥𝒜} (hw₀ : w₀ ∈ typeClass n c) :
    let Q : ↥𝒜 → ℝ := fun x => (c x : ℝ) / (n : ℝ)
    let S : Finset (Fin m) := C.erase e
    let uS := projSet S w₀
    let F := ((typeClass n c).filter (fun w => projSet S w = uS)).image (projElem e)
    (F.card : ℝ) ≤
      (2 : ℝ) ^ ((n : ℝ) * (entropyProfile Q Subtype.val C - entropyProfile Q Subtype.val S)) := by
  intro Q S uS F
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let 𝒜e : Finset A := 𝒜.image (fun x => x e)
  let margSe (z : S → A) (a : A) : ℝ :=
    ∑ x ∈ Finset.univ.filter (fun x : ↥𝒜 => (fun j : S => x.val j.1) = z ∧ x.val e = a), Q x
  have hsum_margSe (z : S → A) : ∑ a : ↥𝒜e, margSe z a.val = marg 𝒜 Q S z := by
    rw [Finset.sum_coe_sort 𝒜e (margSe z)]
    unfold margSe marg
    have hmaps : ∀ x ∈ Finset.univ.filter (fun x : ↥𝒜 => (fun j : S => x.val j.1) = z),
        x.val e ∈ 𝒜e := fun x _ => Finset.mem_image_of_mem _ x.property
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ↥𝒜 => x.val e) hmaps]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  -- Every coordinate `i : Fin n` of `uS = projSet S w₀` has strictly positive marginal mass.
  have hmargS_pos (i : Fin n) : 0 < marg 𝒜 Q S (uS i) := by
    have hw₀' := (Finset.mem_filter.mp hw₀).2
    have hci_pos : 0 < c (w₀ i) := by
      rw [← hw₀' (w₀ i)]
      exact Finset.card_pos.mpr ⟨i, by simp⟩
    have hQ_pos : 0 < Q (w₀ i) := div_pos (Nat.cast_pos.mpr hci_pos) hn_pos
    have hmem : w₀ i ∈ Finset.univ.filter (fun x : ↥𝒜 => (fun j : S => x.val j.1) = uS i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    exact lt_of_lt_of_le hQ_pos
      (Finset.single_le_sum (fun x _ => div_nonneg (Nat.cast_nonneg _) hn_pos.le) hmem)
  -- Conditional product probability on `Fin n → ↥𝒜e` given `uS`.
  let condP (i : Fin n) (a : ↥𝒜e) : ℝ := margSe (uS i) a.val / marg 𝒜 Q S (uS i)
  have hcondP_nonneg (i : Fin n) (a : ↥𝒜e) : 0 ≤ condP i a :=
    div_nonneg (Finset.sum_nonneg fun x _ => div_nonneg (Nat.cast_nonneg _) hn_pos.le)
      (hmargS_pos i).le
  have hcondP_sum (i : Fin n) : ∑ a : ↥𝒜e, condP i a = 1 := by
    simp only [condP, ← Finset.sum_div, hsum_margSe]
    exact div_self (hmargS_pos i).ne'
  have htot : ∑ v : Fin n → ↥𝒜e, ∏ i : Fin n, condP i (v i) = 1 := by
    rw [← Fintype.prod_sum condP]
    simp_rw [hcondP_sum]
    simp
  -- Lift `F` injectively into `Fin n → ↥𝒜e`.
  let Flift : Finset (Fin n → ↥𝒜e) :=
    ((typeClass n c).filter (fun w => projSet S w = uS)).image
      (fun w i => ⟨(w i).val e, Finset.mem_image_of_mem _ (w i).property⟩)
  have hcard_eq : F.card = Flift.card := by
    refine Finset.card_bij (fun u hu => fun i =>
        ⟨u i, by
          obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hu
          exact Finset.mem_image_of_mem _ (w i).property⟩) ?_ ?_ ?_
    · intro u hu
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hu
      exact Finset.mem_image.mpr ⟨w, hw, rfl⟩
    · intro u₁ _ u₂ _ h
      funext i
      exact congrArg Subtype.val (congrFun h i)
    · intro v hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
      exact ⟨projElem e w, Finset.mem_image.mpr ⟨w, hw, rfl⟩, rfl⟩
  -- For every `w ∈ typeClass n c` with `projSet S w = uS`, `margSe (uS i) ((w i).val e) = marg Q C (projSet C w i)`.
  have hmargSe_eq_C (w : Fin n → ↥𝒜) (hSw : projSet S w = uS) (i : Fin n) :
      margSe (uS i) ((w i).val e) = marg 𝒜 Q C (projSet C w i) := by
    unfold margSe marg
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hSw]
    constructor
    · rintro ⟨hS, hxe⟩
      funext j
      by_cases hje : j.1 = e
      · simpa [projSet, hje] using hxe
      · have hjS : j.1 ∈ S := Finset.mem_erase.mpr ⟨hje, j.2⟩
        exact congrFun hS ⟨j.1, hjS⟩
    · intro hC
      refine ⟨?_, ?_⟩
      · funext j
        have hjC : j.1 ∈ C := (Finset.mem_erase.mp j.2).2
        exact congrFun hC ⟨j.1, hjC⟩
      · exact congrFun hC ⟨e, he⟩
  have hle : (Flift.card : ℝ) *
      (2 : ℝ) ^ (-(n : ℝ) * (entropyProfile Q Subtype.val C - entropyProfile Q Subtype.val S)) ≤ 1 := by
    calc
      (Flift.card : ℝ) *
          (2 : ℝ) ^ (-(n : ℝ) * (entropyProfile Q Subtype.val C - entropyProfile Q Subtype.val S))
          = ∑ _v ∈ Flift,
              (2 : ℝ) ^ (-(n : ℝ) * (entropyProfile Q Subtype.val C - entropyProfile Q Subtype.val S)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ v ∈ Flift, ∏ i : Fin n, condP i (v i) := by
            refine Finset.sum_congr rfl fun v hv => ?_
            obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
            obtain ⟨hwT, hwS⟩ := Finset.mem_filter.mp hw
            have hnum : ∏ i : Fin n, margSe (uS i) ((w i).val e) =
                (2 : ℝ) ^ (-(n : ℝ) * entropyProfile Q Subtype.val C) := by
              calc
                ∏ i : Fin n, margSe (uS i) ((w i).val e)
                    = ∏ i : Fin n, marg 𝒜 Q C (projSet C w i) :=
                      Finset.prod_congr rfl fun i _ => hmargSe_eq_C w hwS i
                _ = (2 : ℝ) ^ (-(n : ℝ) * entropyProfile Q Subtype.val C) :=
                      prod_marg_on_typeClass 𝒜 hn c C hwT
            have hden : ∏ i : Fin n, marg 𝒜 Q S (uS i) =
                (2 : ℝ) ^ (-(n : ℝ) * entropyProfile Q Subtype.val S) := by
              rw [← hwS]
              exact prod_marg_on_typeClass 𝒜 hn c S hwT
            calc
              (2 : ℝ) ^ (-(n : ℝ) * (entropyProfile Q Subtype.val C - entropyProfile Q Subtype.val S))
                  = (2 : ℝ) ^ (-(n : ℝ) * entropyProfile Q Subtype.val C) /
                      (2 : ℝ) ^ (-(n : ℝ) * entropyProfile Q Subtype.val S) := by
                    rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
                    congr 1; ring
              _ = (∏ i : Fin n, margSe (uS i) ((w i).val e)) /
                    (∏ i : Fin n, marg 𝒜 Q S (uS i)) := by rw [hnum, hden]
              _ = ∏ i : Fin n, condP i ⟨(w i).val e, Finset.mem_image_of_mem _ (w i).property⟩ := by
                    rw [Finset.prod_div_distrib]
      _ ≤ ∑ v : Fin n → ↥𝒜e, ∏ i : Fin n, condP i (v i) :=
            Finset.sum_le_univ_sum_of_nonneg fun v =>
              Finset.prod_nonneg fun i _ => hcondP_nonneg i (v i)
      _ = 1 := htot
  rw [hcard_eq]
  have hpos : (0 : ℝ) <
      (2 : ℝ) ^ ((n : ℝ) * (entropyProfile Q Subtype.val C - entropyProfile Q Subtype.val S)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hmul := mul_le_mul_of_nonneg_right hle hpos.le
  rw [one_mul, mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hmul
  simpa [neg_mul, neg_add_cancel] using hmul

/-! ## Section 5: XOR share splitting, ordinal fixing, and balanced random binning -/

/-- XOR share splitting (`Fin 2` addition) on `circuitGraph M`: any set `𝒵` of main tuples
with exact circuit recovery lifts to a `StorageSet (circuitGraph M)` of cardinality
`𝒵.card * 2 ^ (t * (incidenceCount M - m))`. -/
private lemma exists_storageSet_of_exact_mains {m t : ℕ} (M : FiniteMatroid m) (hM : M.Reduced)
    (𝒵 : Finset (Fin m → Bits t))
    (h𝒵_exact : ∀ z₁ ∈ 𝒵, ∀ z₂ ∈ 𝒵, ∀ p : Incidence M,
      (∀ j ∈ p.val.2.erase p.val.1, z₁ j = z₂ j) → z₁ p.val.1 = z₂ p.val.1) :
    ∃ S : Finset (Tuples (m + incidenceCount M) t),
      StorageSet (circuitGraph M) S ∧
      S.card = 𝒵.card * 2 ^ (t * (incidenceCount M - m)) := by
  let incOf (e : Fin m) : Finset (Incidence M) :=
    Finset.univ.filter fun p : Incidence M => p.val.1 = e
  have hincOf_ne (e : Fin m) : (incOf e).Nonempty := by
    obtain ⟨C, hC, heC⟩ := hM.incident e
    exact ⟨⟨(e, C), (mem_incidences M).mpr ⟨hC, heC⟩⟩, by simp [incOf]⟩
  choose p₀ hp₀ using hincOf_ne
  have hp₀_fst (e : Fin m) : (p₀ e).val.1 = e := (Finset.mem_filter.mp (hp₀ e)).2
  let freeSet (e : Fin m) : Finset (Incidence M) := (incOf e).erase (p₀ e)
  have hsum_free : ∑ e : Fin m, (freeSet e).card = incidenceCount M - m := by
    have hsum_inc : ∑ e : Fin m, (incOf e).card = incidenceCount M := by
      have hb := sum_card_bundle M
      simpa only [bundle, card_image_of_injective _ (share_injective M)] using hb
    have hadd : ∑ e : Fin m, (freeSet e).card + m = ∑ e : Fin m, (incOf e).card := by
      calc
        ∑ e : Fin m, (freeSet e).card + m
            = ∑ e : Fin m, (freeSet e).card + ∑ _e : Fin m, 1 := by simp
        _ = ∑ e : Fin m, ((freeSet e).card + 1) := (Finset.sum_add_distrib).symm
        _ = ∑ e : Fin m, (incOf e).card :=
              Finset.sum_congr rfl fun e _ => Finset.card_erase_add_one (hp₀ e)
    omega
  let mkTuple : ↥𝒵 × ((e : Fin m) → ↥(freeSet e) → Bits t) → Tuples (m + incidenceCount M) t :=
    fun ⟨z, s⟩ i =>
      match (vertexEquiv M).symm i with
      | .inl e => z.val e
      | .inr p =>
          if hp : p = p₀ p.val.1 then
            z.val p.val.1 - ∑ q : ↥(freeSet p.val.1), s p.val.1 q
          else
            s p.val.1 ⟨p, Finset.mem_erase.mpr ⟨hp, by simp [incOf]⟩⟩
  have hmk_main (z : ↥𝒵) (s : (e : Fin m) → ↥(freeSet e) → Bits t) (e : Fin m) :
      mkTuple (z, s) (main M e) = z.val e := by
    simp [mkTuple, main]
  have hmk_share_free (z : ↥𝒵) (s : (e : Fin m) → ↥(freeSet e) → Bits t) (e : Fin m)
      (q : ↥(freeSet e)) :
      mkTuple (z, s) (share M q.val) = s e q := by
    rcases q with ⟨p, hp⟩
    have hq_ne : p ≠ p₀ e := (Finset.mem_erase.mp hp).1
    have hq_e : p.val.1 = e := (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2
    revert hp hq_ne
    subst hq_e
    intro hp hq_ne
    simp only [mkTuple, share, Equiv.symm_apply_apply, hq_ne, ↓reduceDIte]
  have hmk_bundle_sum (z : ↥𝒵) (s : (e : Fin m) → ↥(freeSet e) → Bits t) (e : Fin m) :
      ∑ p ∈ incOf e, mkTuple (z, s) (share M p) = mkTuple (z, s) (main M e) := by
    rw [← Finset.add_sum_erase _ _ (hp₀ e)]
    have hp0_val : mkTuple (z, s) (share M (p₀ e)) =
        z.val e - ∑ q : ↥(freeSet e), s e q := by
      simp only [mkTuple, share, Equiv.symm_apply_apply]
      have hfst := hp₀_fst e
      split_ifs with h
      · rw [hfst]
      · exact absurd (by rw [hfst]) h
    have hrest : ∑ q ∈ freeSet e, mkTuple (z, s) (share M q) =
        ∑ q : ↥(freeSet e), s e q := by
      rw [← Finset.sum_coe_sort (freeSet e) (fun q => mkTuple (z, s) (share M q))]
      exact Finset.sum_congr rfl fun q _ => hmk_share_free z s e q
    rw [hp0_val, hrest, hmk_main, sub_add_cancel]
  have hmk_inj : Function.Injective mkTuple := by
    rintro ⟨z₁, s₁⟩ ⟨z₂, s₂⟩ h
    have hz : z₁ = z₂ := by
      apply Subtype.ext
      funext e
      have := congrFun h (main M e)
      simpa only [hmk_main] using this
    have hs : s₁ = s₂ := by
      funext e q
      have := congrFun h (share M q.val)
      simpa only [hmk_share_free] using this
    exact Prod.ext hz hs
  let S : Finset (Tuples (m + incidenceCount M) t) := Finset.univ.image mkTuple
  have hS_storage : StorageSet (circuitGraph M) S := by
    intro x hx y hy i hside
    obtain ⟨⟨z₁, s₁⟩, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨z₂, s₂⟩, _, rfl⟩ := Finset.mem_image.mp hy
    rcases vertex_cases M i with ⟨e, rfl⟩ | ⟨p, rfl⟩
    · rw [← hmk_bundle_sum z₁ s₁ e, ← hmk_bundle_sum z₂ s₂ e]
      refine Finset.sum_congr rfl fun p hp => ?_
      apply hside (share M p)
      rw [side_main, mem_bundle]
      exact (Finset.mem_filter.mp hp).2
    · have hmain_eq : mkTuple (z₁, s₁) (main M p.val.1) = mkTuple (z₂, s₂) (main M p.val.1) := by
        rw [hmk_main, hmk_main]
        refine h𝒵_exact z₁.val z₁.property z₂.val z₂.property p fun j hj => ?_
        have hjm := hside (main M j) (by
          rw [side_share]
          exact Finset.mem_union_right _ ((mem_mains M).mpr hj))
        simpa only [hmk_main] using hjm
      have hpin : p ∈ incOf p.val.1 := by simp [incOf]
      have hsum1 := hmk_bundle_sum z₁ s₁ p.val.1
      have hsum2 := hmk_bundle_sum z₂ s₂ p.val.1
      rw [← Finset.add_sum_erase _ _ hpin] at hsum1 hsum2
      have hrest_eq :
          ∑ q ∈ (incOf p.val.1).erase p, mkTuple (z₁, s₁) (share M q) =
            ∑ q ∈ (incOf p.val.1).erase p, mkTuple (z₂, s₂) (share M q) := by
        refine Finset.sum_congr rfl fun q hq => ?_
        obtain ⟨hqne, hqmem⟩ := Finset.mem_erase.mp hq
        apply hside (share M q)
        rw [side_share]
        exact Finset.mem_union_left _
          ((mem_siblings M).mpr ⟨hqne, (Finset.mem_filter.mp hqmem).2⟩)
      rw [hmain_eq, ← hsum2, hrest_eq] at hsum1
      exact add_right_cancel hsum1
  have hS_card : S.card = 𝒵.card * 2 ^ (t * (incidenceCount M - m)) := by
    rw [Finset.card_image_of_injective _ hmk_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_coe, Fintype.card_pi]
    simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, ← pow_mul,
      Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, hsum_free]
  exact ⟨S, hS_storage, hS_card⟩

/-- Lower bound on `|typeClass n c|` from `ξ`-approximation of `M.rank Finset.univ`. -/
private lemma typeClass_card_lb_of_approx {m : ℕ} (M : FiniteMatroid m)
    {A : Type} (𝒜 : Finset (Fin m → A)) {n : ℕ} (hn : 0 < n)
    (c : ↥𝒜 → ℕ) (hsum : ∑ x : ↥𝒜, c x = n) {ξ : ℝ}
    (happrox : ∀ S : Finset (Fin m),
      |M.rankProfile S -
        entropyProfile (fun x : ↥𝒜 => (c x : ℝ) / (n : ℝ)) Subtype.val S| ≤ ξ) :
    (2 : ℝ) ^ ((n : ℝ) * ((M.rank Finset.univ : ℝ) - ξ)) ≤
      ((n + 1 : ℝ) ^ 𝒜.card) * ((typeClass n c).card : ℝ) := by
  let Q : ↥𝒜 → ℝ := fun x => (c x : ℝ) / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hH_univ : entropyProfile Q Subtype.val Finset.univ = ∑ x : ↥𝒜, hTerm (Q x) := by
    rw [entropyProfile_eq_sum_marg 𝒜 Q Finset.univ]
    refine Finset.sum_bij (fun z _ =>
        ⟨fun i => z ⟨i, Finset.mem_univ i⟩, by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ‹_›
          exact hx⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro z₁ _ z₂ _ h
      funext i
      exact congrFun (congrArg Subtype.val h) i.1
    · intro x _
      refine ⟨fun i => x.val i.1, Finset.mem_image_of_mem _ x.property, Subtype.ext rfl⟩
    · intro z hz
      congr 1
      unfold marg
      have huniq : Finset.univ.filter (fun y : ↥𝒜 =>
          (fun i : (Finset.univ : Finset (Fin m)) => y.val i.1) = z) =
          {⟨fun i => z ⟨i, Finset.mem_univ i⟩, by
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
            exact hx⟩} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hy
          apply Subtype.ext
          funext i
          exact congrFun hy ⟨i, Finset.mem_univ i⟩
        · intro hy
          subst hy
          funext i
          rfl
      rw [huniq, Finset.sum_singleton]
  have hH_ge : (M.rank Finset.univ : ℝ) - ξ ≤ ∑ x : ↥𝒜, hTerm (Q x) := by
    rw [← hH_univ]
    have h := (abs_le.mp (happrox Finset.univ)).2
    unfold FiniteMatroid.rankProfile at h
    linarith
  calc
    (2 : ℝ) ^ ((n : ℝ) * ((M.rank Finset.univ : ℝ) - ξ))
        ≤ (2 : ℝ) ^ ((n : ℝ) * ∑ x : ↥𝒜, hTerm (Q x)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hH_ge hn_pos.le)
    _ ≤ ((n + 1 : ℝ) ^ Fintype.card ↥𝒜) * ((typeClass n c).card : ℝ) :=
          rpow_entropy_le_card_typeClass hn hsum
    _ = ((n + 1 : ℝ) ^ 𝒜.card) * ((typeClass n c).card : ℝ) := by rw [Fintype.card_coe]

/-- Single-element marginal word bound `|(typeClass n c).image (projElem e)| ≤ 2^{n(1+ξ)}`. -/
private lemma card_image_projElem_le_rpow {m : ℕ} (M : FiniteMatroid m)
    {A : Type} (𝒜 : Finset (Fin m → A)) {n : ℕ} (hn : 0 < n)
    (c : ↥𝒜 → ℕ) (hsum : ∑ x : ↥𝒜, c x = n) {ξ : ℝ}
    (happrox : ∀ S : Finset (Fin m),
      |M.rankProfile S -
        entropyProfile (fun x : ↥𝒜 => (c x : ℝ) / (n : ℝ)) Subtype.val S| ≤ ξ)
    (e : Fin m) :
    (((typeClass n c).image (projElem e)).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (1 + ξ)) := by
  let Q : ↥𝒜 → ℝ := fun x => (c x : ℝ) / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hrank_le : (M.rank {e} : ℝ) ≤ 1 := by
    exact_mod_cast (by simpa using M.rank_le_card {e} : M.rank {e} ≤ 1)
  have hHe : entropyProfile Q Subtype.val {e} ≤ 1 + ξ := by
    have h := (abs_le.mp (happrox {e})).1
    unfold FiniteMatroid.rankProfile at h
    linarith
  calc
    (((typeClass n c).image (projElem e)).card : ℝ)
        ≤ (2 : ℝ) ^ ((n : ℝ) * entropyProfile Q Subtype.val {e}) :=
          card_image_projElem_le 𝒜 hn hsum e
    _ ≤ (2 : ℝ) ^ ((n : ℝ) * (1 + ξ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mul_le_mul_of_nonneg_left hHe hn_pos.le)

/-- Conditional fiber bound `≤ 2^{2nξ}` for any circuit incidence `p = (e, C)`. -/
private lemma card_condFiber_le_rpow {m : ℕ} (M : FiniteMatroid m)
    {A : Type} (𝒜 : Finset (Fin m → A)) {n : ℕ} (hn : 0 < n)
    (c : ↥𝒜 → ℕ) {ξ : ℝ}
    (happrox : ∀ S : Finset (Fin m),
      |M.rankProfile S -
        entropyProfile (fun x : ↥𝒜 => (c x : ℝ) / (n : ℝ)) Subtype.val S| ≤ ξ)
    (p : Incidence M) {w : Fin n → ↥𝒜} (hw : w ∈ typeClass n c) :
    ((((typeClass n c).filter (fun w' => projSet (p.val.2.erase p.val.1) w' =
        projSet (p.val.2.erase p.val.1) w)).image (projElem p.val.1)).card : ℝ) ≤
      (2 : ℝ) ^ (2 * (n : ℝ) * ξ) := by
  let Q : ↥𝒜 → ℝ := fun x => (c x : ℝ) / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨hC_mem, heC⟩ := (mem_incidences M).mp p.property
  have hC : M.IsCircuit p.val.2 := (M.mem_circuits).mp hC_mem
  have hrank_eq : M.rank (p.val.2.erase p.val.1) = M.rank p.val.2 := hC.rank_erase heC
  have hH_diff :
      entropyProfile Q Subtype.val p.val.2 - entropyProfile Q Subtype.val (p.val.2.erase p.val.1) ≤
        2 * ξ := by
    have h1 := (abs_le.mp (happrox p.val.2)).1
    have h2 := (abs_le.mp (happrox (p.val.2.erase p.val.1))).2
    unfold FiniteMatroid.rankProfile at h1 h2
    rw [hrank_eq] at h2
    linarith
  calc
    ((((typeClass n c).filter (fun w' => projSet (p.val.2.erase p.val.1) w' =
        projSet (p.val.2.erase p.val.1) w)).image (projElem p.val.1)).card : ℝ)
        ≤ (2 : ℝ) ^ ((n : ℝ) *
            (entropyProfile Q Subtype.val p.val.2 -
              entropyProfile Q Subtype.val (p.val.2.erase p.val.1))) :=
          card_condFiber_le 𝒜 hn c heC hw
    _ ≤ (2 : ℝ) ^ ((n : ℝ) * (2 * ξ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mul_le_mul_of_nonneg_left hH_diff hn_pos.le)
    _ = (2 : ℝ) ^ (2 * (n : ℝ) * ξ) := by congr 1; ring

/-- Exact finite construction at blocklength `t = ⌈n (1 + ξ)⌉`: given a count vector `c`
of total `n > 0` whose entropy profile approximates `M.rank` within `ξ > 0`, constructs
a `StorageSet` on `circuitGraph M` at blocklength `t` of size at least
`2^{t (a - m) + n (r - (1 + 2a) ξ)} / (n + 1)^{|𝒜|}` via direct ordinal fixing. -/
private lemma exists_storageSet_of_typeClass {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced)
    {A : Type} (𝒜 : Finset (Fin m → A)) {n : ℕ} (hn : 0 < n)
    (c : ↥𝒜 → ℕ) (hsum : ∑ x : ↥𝒜, c x = n) {ξ : ℝ} (hξ : 0 < ξ)
    (happrox : ∀ S : Finset (Fin m),
      |M.rankProfile S -
        entropyProfile (fun x : ↥𝒜 => (c x : ℝ) / (n : ℝ)) Subtype.val S| ≤ ξ) :
    let t := Nat.ceil ((n : ℝ) * (1 + ξ))
    0 < t ∧ ∃ S : Finset (Tuples (m + incidenceCount M) t),
      StorageSet (circuitGraph M) S ∧
      (2 : ℝ) ^ ((n : ℝ) * ((M.rank Finset.univ : ℝ) - (1 + 2 * (incidenceCount M : ℝ)) * ξ)) *
        (2 : ℝ) ^ (t * (incidenceCount M - m)) ≤
        ((n + 1 : ℝ) ^ 𝒜.card) * (S.card : ℝ) := by
  intro t
  let T : Finset (Fin n → ↥𝒜) := typeClass n c
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have ht_pos : 0 < t := Nat.ceil_pos.mpr (by positivity)
  have ht_ge : (n : ℝ) * (1 + ξ) ≤ (t : ℝ) := Nat.le_ceil _
  -- Step 1: Lower bound on `|T|`.
  have hT_lb : (2 : ℝ) ^ ((n : ℝ) * ((M.rank Finset.univ : ℝ) - ξ)) ≤
      ((n + 1 : ℝ) ^ 𝒜.card) * (T.card : ℝ) :=
    typeClass_card_lb_of_approx M 𝒜 hn c hsum happrox
  -- Step 2: Ordinal fixing across all `a = incidenceCount M` circuit incidences.
  let B : ℕ := Nat.floor ((2 : ℝ) ^ (2 * (n : ℝ) * ξ))
  have hB_le : (B : ℝ) ≤ (2 : ℝ) ^ (2 * (n : ℝ) * ξ) :=
    Nat.floor_le (Real.rpow_pos_of_pos (by norm_num) _).le
  have hB_pos : 0 < B := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * (n : ℝ) * ξ) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    exact Nat.floor_pos.mpr h1
  let fiber (p : Incidence M) (uS : Fin n → (p.val.2.erase p.val.1 → A)) : Finset (Fin n → A) :=
    (T.filter (fun w => projSet (p.val.2.erase p.val.1) w = uS)).image (projElem p.val.1)
  have hfiber_le (p : Incidence M) (w : Fin n → ↥𝒜) (hw : w ∈ T) :
      (fiber p (projSet (p.val.2.erase p.val.1) w)).card ≤ B :=
    Nat.le_floor (card_condFiber_le_rpow M 𝒜 hn c happrox p hw)
  let ordVec : ↥T → (Incidence M → Fin B) := fun w p =>
    Fin.castLE (hfiber_le p w.val w.property)
      ((fiber p (projSet (p.val.2.erase p.val.1) w.val)).equivFin
        ⟨projElem p.val.1 w.val, Finset.mem_image.mpr ⟨w.val, Finset.mem_filter.mpr ⟨w.property, rfl⟩, rfl⟩⟩)
  -- Pigeonhole over `Incidence M → Fin B` (cardinality `B ^ incidenceCount M`).
  have : Nonempty (Incidence M → Fin B) := ⟨fun _ => ⟨0, hB_pos⟩⟩
  obtain ⟨φ₀, _, hφ₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Incidence M → Fin B))
    (fun φ => (Finset.univ.filter (fun w : ↥T => ordVec w = φ)).card) Finset.univ_nonempty
  let T' : Finset (Fin n → ↥𝒜) :=
    (Finset.univ.filter (fun w : ↥T => ordVec w = φ₀)).map ⟨Subtype.val, Subtype.val_injective⟩
  have hT'_sub : T' ⊆ T := by
    intro w hw
    obtain ⟨⟨w', hw'⟩, _, rfl⟩ := Finset.mem_map.mp hw
    exact hw'
  have hT'_card_lb : T.card ≤ B ^ incidenceCount M * T'.card := by
    have hsum_part : ∑ φ : Incidence M → Fin B,
        (Finset.univ.filter (fun w : ↥T => ordVec w = φ)).card = T.card := by
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      simp
    have hT'_eq : T'.card = (Finset.univ.filter (fun w : ↥T => ordVec w = φ₀)).card :=
      Finset.card_map _
    calc
      T.card = ∑ φ : Incidence M → Fin B,
          (Finset.univ.filter (fun w : ↥T => ordVec w = φ)).card := hsum_part.symm
      _ ≤ ∑ _φ : Incidence M → Fin B, T'.card :=
            Finset.sum_le_sum fun φ _ => hT'_eq ▸ hφ₀_max φ (Finset.mem_univ φ)
      _ = Fintype.card (Incidence M → Fin B) * T'.card := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = B ^ incidenceCount M * T'.card := by
            rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]; rfl
  have hT'_exact (w₁ : Fin n → ↥𝒜) (hw₁ : w₁ ∈ T') (w₂ : Fin n → ↥𝒜) (hw₂ : w₂ ∈ T')
      (p : Incidence M)
      (hagree : ∀ j ∈ p.val.2.erase p.val.1, projElem j w₁ = projElem j w₂) :
      projElem p.val.1 w₁ = projElem p.val.1 w₂ := by
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_map.mp hw₁
    obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_map.mp hw₂
    have hφ₁ : ordVec u₁ p = φ₀ p := congrFun (Finset.mem_filter.mp hu₁).2 p
    have hφ₂ : ordVec u₂ p = φ₀ p := congrFun (Finset.mem_filter.mp hu₂).2 p
    have hproj : projSet (p.val.2.erase p.val.1) u₁.val = projSet (p.val.2.erase p.val.1) u₂.val := by
      funext i j
      exact congrFun (hagree j.1 j.2) i
    have heq : ordVec u₁ p = ordVec u₂ p := hφ₁.trans hφ₂.symm
    dsimp only [ordVec] at heq
    have hval : ((fiber p (projSet (p.val.2.erase p.val.1) u₁.val)).equivFin
        ⟨projElem p.val.1 u₁.val, Finset.mem_image.mpr ⟨u₁.val, Finset.mem_filter.mpr ⟨u₁.property, rfl⟩, rfl⟩⟩).val =
        ((fiber p (projSet (p.val.2.erase p.val.1) u₂.val)).equivFin
        ⟨projElem p.val.1 u₂.val, Finset.mem_image.mpr ⟨u₂.val, Finset.mem_filter.mpr ⟨u₂.property, rfl⟩, rfl⟩⟩).val :=
      congrArg Fin.val heq
    have hmem₂ : projElem p.val.1 u₂.val ∈ fiber p (projSet (p.val.2.erase p.val.1) u₁.val) :=
      Finset.mem_image.mpr ⟨u₂.val, Finset.mem_filter.mpr ⟨u₂.property, hproj.symm⟩, rfl⟩
    have htransport : ∀ (uS₁ uS₂ : Fin n → (p.val.2.erase p.val.1 → A)) (_ : uS₁ = uS₂)
        (a : Fin n → A) (ha₁ : a ∈ fiber p uS₁) (ha₂ : a ∈ fiber p uS₂),
        ((fiber p uS₁).equivFin ⟨a, ha₁⟩).val = ((fiber p uS₂).equivFin ⟨a, ha₂⟩).val := by
      rintro uS _ rfl a ha₁ ha₂
      rfl
    have hval' : ((fiber p (projSet (p.val.2.erase p.val.1) u₁.val)).equivFin
        ⟨projElem p.val.1 u₁.val, Finset.mem_image.mpr ⟨u₁.val, Finset.mem_filter.mpr ⟨u₁.property, rfl⟩, rfl⟩⟩) =
        ((fiber p (projSet (p.val.2.erase p.val.1) u₁.val)).equivFin
        ⟨projElem p.val.1 u₂.val, hmem₂⟩) :=
      Fin.ext (hval.trans (htransport _ _ hproj.symm _ _ _))
    exact congrArg Subtype.val ((fiber p (projSet (p.val.2.erase p.val.1) u₁.val)).equivFin.injective hval')
  -- Step 3: Injective bit labeling of each element's marginal words into `Bits t`.
  have hmarg_le_bits (e : Fin m) : (T.image (projElem e)).card ≤ Fintype.card (Bits t) := by
    rw [card_bits]
    have hcard_r : ((T.image (projElem e)).card : ℝ) ≤ ((2 ^ t : ℕ) : ℝ) := by
      calc
        ((T.image (projElem e)).card : ℝ)
            ≤ (2 : ℝ) ^ ((n : ℝ) * (1 + ξ)) := card_image_projElem_le_rpow M 𝒜 hn c hsum happrox e
        _ ≤ (2 : ℝ) ^ (t : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) ht_ge
        _ = ((2 ^ t : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
    exact_mod_cast hcard_r
  let encElem (e : Fin m) : ↥(T.image (projElem e)) → Bits t := fun u =>
    (Fintype.equivFin (Bits t)).symm (Fin.castLE (hmarg_le_bits e) ((T.image (projElem e)).equivFin u))
  have hencElem_inj (e : Fin m) : Function.Injective (encElem e) := by
    intro u₁ u₂ h
    have h1 := (Fintype.equivFin (Bits t)).symm.injective h
    have h1val : ((T.image (projElem e)).equivFin u₁).val =
        ((T.image (projElem e)).equivFin u₂).val := by
      simpa using congrArg Fin.val h1
    exact (T.image (projElem e)).equivFin.injective (Fin.ext h1val)
  let encodeMain : ↥T' → (Fin m → Bits t) := fun w e =>
    encElem e ⟨projElem e w.val, Finset.mem_image_of_mem _ (hT'_sub w.property)⟩
  have hencodeMain_inj : Function.Injective encodeMain := by
    intro w₁ w₂ h
    apply Subtype.ext
    funext i
    apply Subtype.ext
    funext e
    have he := congrArg Subtype.val (hencElem_inj e (congrFun h e))
    exact congrFun he i
  let 𝒵 : Finset (Fin m → Bits t) := Finset.univ.image encodeMain
  have h𝒵_card : 𝒵.card = T'.card := by
    rw [Finset.card_image_of_injective _ hencodeMain_inj, Finset.card_univ, Fintype.card_coe]
  have h𝒵_exact (z₁ : Fin m → Bits t) (hz₁ : z₁ ∈ 𝒵) (z₂ : Fin m → Bits t) (hz₂ : z₂ ∈ 𝒵)
      (p : Incidence M) (hagree : ∀ j ∈ p.val.2.erase p.val.1, z₁ j = z₂ j) :
      z₁ p.val.1 = z₂ p.val.1 := by
    obtain ⟨w₁, _, rfl⟩ := Finset.mem_image.mp hz₁
    obtain ⟨w₂, _, rfl⟩ := Finset.mem_image.mp hz₂
    have hwords : ∀ j ∈ p.val.2.erase p.val.1, projElem j w₁.val = projElem j w₂.val :=
      fun j hj => congrArg Subtype.val (hencElem_inj j (hagree j hj))
    have heq := hT'_exact w₁.val w₁.property w₂.val w₂.property p hwords
    dsimp only [encodeMain]
    congr 1
    exact Subtype.ext heq
  -- Step 4: XOR share splitting on `circuitGraph M`.
  obtain ⟨S, hS_storage, hS_card'⟩ := exists_storageSet_of_exact_mains M hM 𝒵 h𝒵_exact
  have hS_card : S.card = T'.card * 2 ^ (t * (incidenceCount M - m)) := by
    rwa [h𝒵_card] at hS_card'
  refine ⟨ht_pos, S, hS_storage, ?_⟩
  -- Combine `hT_lb`, `hT'_card_lb`, `hB_le`, and `hS_card`.
  have hB_pow : ((B ^ incidenceCount M : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (2 * (n : ℝ) * (incidenceCount M : ℝ) * ξ) := by
    calc
      ((B ^ incidenceCount M : ℕ) : ℝ) = (B : ℝ) ^ incidenceCount M := by push_cast; rfl
      _ ≤ ((2 : ℝ) ^ (2 * (n : ℝ) * ξ)) ^ incidenceCount M :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hB_le _
      _ = (2 : ℝ) ^ ((2 * (n : ℝ) * ξ) * (incidenceCount M : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      _ = (2 : ℝ) ^ (2 * (n : ℝ) * (incidenceCount M : ℝ) * ξ) := by congr 1; ring
  have hT'_r : (2 : ℝ) ^ ((n : ℝ) * ((M.rank Finset.univ : ℝ) - (1 + 2 * (incidenceCount M : ℝ)) * ξ)) ≤
      ((n + 1 : ℝ) ^ 𝒜.card) * (T'.card : ℝ) := by
    have hstep : (2 : ℝ) ^ ((n : ℝ) * ((M.rank Finset.univ : ℝ) - ξ)) ≤
        ((n + 1 : ℝ) ^ 𝒜.card) * (T'.card : ℝ) *
          (2 : ℝ) ^ (2 * (n : ℝ) * (incidenceCount M : ℝ) * ξ) := by
      calc
        (2 : ℝ) ^ ((n : ℝ) * ((M.rank Finset.univ : ℝ) - ξ))
            ≤ ((n + 1 : ℝ) ^ 𝒜.card) * (T.card : ℝ) := hT_lb
        _ ≤ ((n + 1 : ℝ) ^ 𝒜.card) * (((B ^ incidenceCount M : ℕ) : ℝ) * (T'.card : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact_mod_cast hT'_card_lb
        _ ≤ ((n + 1 : ℝ) ^ 𝒜.card) *
              ((2 : ℝ) ^ (2 * (n : ℝ) * (incidenceCount M : ℝ) * ξ) * (T'.card : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact mul_le_mul_of_nonneg_right hB_pow (Nat.cast_nonneg _)
        _ = ((n + 1 : ℝ) ^ 𝒜.card) * (T'.card : ℝ) *
              (2 : ℝ) ^ (2 * (n : ℝ) * (incidenceCount M : ℝ) * ξ) := by ring
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * (n : ℝ) * (incidenceCount M : ℝ) * ξ) :=
      Real.rpow_pos_of_pos (by norm_num) _
    refine le_of_mul_le_mul_right ?_ hpos
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have hexp :
        (n : ℝ) * ((M.rank Finset.univ : ℝ) - (1 + 2 * (incidenceCount M : ℝ)) * ξ) +
          2 * (n : ℝ) * (incidenceCount M : ℝ) * ξ =
        (n : ℝ) * ((M.rank Finset.univ : ℝ) - ξ) := by ring
    rw [hexp]
    exact hstep
  calc
    (2 : ℝ) ^ ((n : ℝ) * ((M.rank Finset.univ : ℝ) - (1 + 2 * (incidenceCount M : ℝ)) * ξ)) *
        (2 : ℝ) ^ (t * (incidenceCount M - m))
        ≤ (((n + 1 : ℝ) ^ 𝒜.card) * (T'.card : ℝ)) * (2 : ℝ) ^ (t * (incidenceCount M - m)) :=
          mul_le_mul_of_nonneg_right hT'_r (by positivity)
    _ = ((n + 1 : ℝ) ^ 𝒜.card) * (S.card : ℝ) := by
          rw [hS_card, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          ring

/-- Pure-`ℕ` balanced-bin collision bound: among all permutations of `Fin K × Fin L`,
two distinct elements land in the same `Fin K`-bin with fraction `(L - 1) / (K L - 1) ≤ 1 / K`. -/
private lemma card_perm_same_fst_le {K L : ℕ} (hK : 0 < K)
    {x y : Fin K × Fin L} (hxy : x ≠ y) :
    K * (Finset.univ.filter (fun σ : Equiv.Perm (Fin K × Fin L) =>
      (σ x).1 = (σ y).1)).card ≤ Fintype.card (Equiv.Perm (Fin K × Fin L)) := by
  let P := Fin K × Fin L
  let OffDiag : Finset (P × P) := Finset.univ.filter fun p => p.1 ≠ p.2
  let SameBin : Finset (P × P) := OffDiag.filter fun p => p.1.1 = p.2.1
  let F (p : P × P) : Finset (Equiv.Perm P) :=
    Finset.univ.filter fun σ => σ x = p.1 ∧ σ y = p.2
  -- 2-transitivity of `Equiv.Perm P` via two swaps gives identical fiber sizes on `OffDiag`.
  have hF_const : ∀ p ∈ OffDiag, ∀ q ∈ OffDiag, (F p).card = (F q).card := by
    intro p hp q hq
    have hpne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    have hqne : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2
    let τ₁ : Equiv.Perm P := Equiv.swap p.1 q.1
    have hτ₁_1 : τ₁ p.1 = q.1 := Equiv.swap_apply_left p.1 q.1
    have hτ₁_ne : τ₁ p.2 ≠ q.1 := by
      intro h
      exact hpne (τ₁.injective (hτ₁_1.trans h.symm))
    let τ₂ : Equiv.Perm P := Equiv.swap (τ₁ p.2) q.2
    let τ : Equiv.Perm P := τ₁.trans τ₂
    have hτ_1 : τ p.1 = q.1 := by
      show τ₂ (τ₁ p.1) = q.1
      rw [hτ₁_1]
      exact Equiv.swap_apply_of_ne_of_ne hτ₁_ne.symm hqne
    have hτ_2 : τ p.2 = q.2 := by
      show τ₂ (τ₁ p.2) = q.2
      exact Equiv.swap_apply_left (τ₁ p.2) q.2
    refine Finset.card_bij (fun σ _ => σ.trans τ) ?_ ?_ ?_
    · intro σ hσ
      obtain ⟨hσx, hσy⟩ := (Finset.mem_filter.mp hσ).2
      simp only [F, Finset.mem_filter, Finset.mem_univ, Equiv.trans_apply, hσx, hσy,
        hτ_1, hτ_2, and_self]
    · intro σ₁ _ σ₂ _ h
      apply Equiv.ext
      intro z
      exact τ.injective (Equiv.congr_fun h z)
    · intro σ' hσ'
      obtain ⟨hσ'x, hσ'y⟩ := (Finset.mem_filter.mp hσ').2
      refine ⟨σ'.trans τ.symm, ?_, by apply Equiv.ext; intro z; simp⟩
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply, hσ'x, hσ'y]
      exact ⟨by rw [← hτ_1, Equiv.symm_apply_apply], by rw [← hτ_2, Equiv.symm_apply_apply]⟩
  let p₀ : P × P := (x, y)
  have hp₀ : p₀ ∈ OffDiag := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
  let c : ℕ := (F p₀).card
  -- Total permutation count = `OffDiag.card * c`.
  have htot : Fintype.card (Equiv.Perm P) = OffDiag.card * c := by
    have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm P)), (σ x, σ y) ∈ OffDiag := by
      intro σ _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hxy (σ.injective h)⟩
    have hpart := Finset.sum_card_fiberwise_eq_card_filter
      (s := (Finset.univ : Finset (Equiv.Perm P))) (t := OffDiag) (g := fun σ => (σ x, σ y))
    rw [Finset.filter_true_of_mem hmaps, Finset.card_univ] at hpart
    rw [← hpart]
    calc
      ∑ p ∈ OffDiag, (Finset.univ.filter (fun σ : Equiv.Perm P => (σ x, σ y) = p)).card
          = ∑ p ∈ OffDiag, (F p).card := by
            refine Finset.sum_congr rfl fun p _ => ?_
            apply congrArg Finset.card
            ext σ
            simp [F, Prod.ext_iff]
      _ = ∑ _p ∈ OffDiag, c := Finset.sum_congr rfl fun p hp => hF_const p hp p₀ hp₀
      _ = OffDiag.card * c := by rw [Finset.sum_const, smul_eq_mul]
  -- Colliding permutation count = `SameBin.card * c`.
  have hcol : (Finset.univ.filter (fun σ : Equiv.Perm P => (σ x).1 = (σ y).1)).card =
      SameBin.card * c := by
    let Bad := Finset.univ.filter (fun σ : Equiv.Perm P => (σ x).1 = (σ y).1)
    have hmaps : ∀ σ ∈ Bad, (σ x, σ y) ∈ SameBin := by
      intro σ hσ
      have hfst : (σ x).1 = (σ y).1 := (Finset.mem_filter.mp hσ).2
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hxy (σ.injective h)⟩, hfst⟩
    have hpart := Finset.sum_card_fiberwise_eq_card_filter
      (s := Bad) (t := SameBin) (g := fun σ => (σ x, σ y))
    rw [Finset.filter_true_of_mem hmaps] at hpart
    rw [← hpart]
    calc
      ∑ p ∈ SameBin, (Bad.filter (fun σ : Equiv.Perm P => (σ x, σ y) = p)).card
          = ∑ p ∈ SameBin, (F p).card := by
            refine Finset.sum_congr rfl fun p hp => ?_
            have hpfst : p.1.1 = p.2.1 := (Finset.mem_filter.mp hp).2
            congr 1; ext σ
            simp only [Bad, F, Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
            constructor
            · exact And.right
            · rintro ⟨h1, h2⟩
              exact ⟨by rw [h1, h2, hpfst], h1, h2⟩
      _ = ∑ _p ∈ SameBin, c :=
            Finset.sum_congr rfl fun p hp => hF_const p (Finset.mem_filter.mp hp).1 p₀ hp₀
      _ = SameBin.card * c := by rw [Finset.sum_const, smul_eq_mul]
  -- Exact cardinalities: `OffDiag.card = (K * L) * (K * L) - K * L` and `SameBin.card = K * (L * (L - 1))`.
  have hOff_card : OffDiag.card = (K * L) * (K * L) - K * L := by
    let Diag : Finset (P × P) := Finset.univ.filter fun p => p.1 = p.2
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (P × P)))
      (p := fun p => p.1 = p.2)
    have hDiag : Diag.card = K * L := by
      have hbij : Diag.card = (Finset.univ : Finset P).card := by
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ hp₁ p₂ hp₂ h
          exact Prod.ext h (((Finset.mem_filter.mp hp₁).2.symm.trans h).trans
            (Finset.mem_filter.mp hp₂).2)
        · intro z _
          exact ⟨(z, z), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
      rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have htotP : (Finset.univ : Finset (P × P)).card = (K * L) * (K * L) := by
      simp [P, Fintype.card_prod]
    change Diag.card + OffDiag.card = (Finset.univ : Finset (P × P)).card at hsum
    omega
  have hSame_card : SameBin.card = K * (L * (L - 1)) := by
    let T := (Finset.univ : Finset (Fin K)).sigma fun _ =>
      (Finset.univ : Finset (Fin L)).sigma fun l₁ => (Finset.univ : Finset (Fin L)).erase l₁
    have hbij : SameBin.card = T.card := by
      refine Finset.card_bij (fun p hp =>
        ⟨p.1.1, ⟨p.1.2, p.2.2⟩⟩) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hpOff, hfst⟩ := Finset.mem_filter.mp hp
        have hpne : p.1 ≠ p.2 := (Finset.mem_filter.mp hpOff).2
        have hlne : p.2.2 ≠ p.1.2 := fun h => hpne (Prod.ext hfst h.symm)
        exact Finset.mem_sigma.mpr
          ⟨Finset.mem_univ _, Finset.mem_sigma.mpr
            ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨hlne, Finset.mem_univ _⟩⟩⟩
      · intro p₁ hp₁ p₂ hp₂ h
        obtain ⟨_, hfst₁⟩ := Finset.mem_filter.mp hp₁
        obtain ⟨_, hfst₂⟩ := Finset.mem_filter.mp hp₂
        have hk : p₁.1.1 = p₂.1.1 := congrArg Sigma.fst h
        have h2 := eq_of_heq (Sigma.mk.inj_iff.mp h).2
        have hl₁ : p₁.1.2 = p₂.1.2 := congrArg Sigma.fst h2
        have hl₂ : p₁.2.2 = p₂.2.2 := eq_of_heq (Sigma.mk.inj_iff.mp h2).2
        exact Prod.ext (Prod.ext hk hl₁) (Prod.ext (hfst₁.symm.trans (hk.trans hfst₂)) hl₂)
      · rintro ⟨k, ⟨l₁, l₂⟩⟩ hmem
        simp only [T, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_erase] at hmem
        refine ⟨((k, l₁), (k, l₂)), ?_, rfl⟩
        simp only [SameBin, OffDiag, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        exact fun h => hmem.1 (congrArg Prod.snd h).symm
    rw [hbij]
    simp only [T, Finset.card_sigma, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, Finset.sum_const, smul_eq_mul]
  have hK_le : K * SameBin.card ≤ OffDiag.card := by
    rw [hSame_card, hOff_card]
    cases L with
    | zero => simp
    | succ L' =>
      simp only [Nat.add_sub_cancel]
      have h1 : K * L' ≤ K * (L' + 1) - 1 := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      calc
        K * (K * ((L' + 1) * L')) = (K * (L' + 1)) * (K * L') := by ring
        _ ≤ (K * (L' + 1)) * (K * (L' + 1) - 1) := Nat.mul_le_mul_left _ h1
        _ = (K * (L' + 1)) * (K * (L' + 1)) - K * (L' + 1) := by
              rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [hcol, htot, ← mul_assoc]
  exact Nat.mul_le_mul_right c hK_le

/-- Element-level balanced random binning: for any blocklength `t > 0` satisfying
`2^{n (1 + ξ)} ≤ K * 2^t` with `B = ⌈2^{2 n ξ}⌉` and `K = 2 a B`, averages over
`Equiv.Perm (Fin K × Fin (2^t))` independently for each element `e : Fin m` to obtain
a `StorageSet (circuitGraph M)` of size at least
`2^{t (a - m) + n (r - (1 + 2 m) ξ)} / (2 * (4 a)^m * (n + 1)^{|𝒜|})`. -/
private lemma exists_storageSet_of_balanced_binning {m : ℕ} (M : FiniteMatroid m)
    (hM : M.Reduced) {A : Type} (𝒜 : Finset (Fin m → A)) {n t : ℕ}
    (hn : 0 < n) (c : ↥𝒜 → ℕ) (hsum : ∑ x : ↥𝒜, c x = n)
    {ξ : ℝ} (hξ : 0 < ξ)
    (happrox : ∀ S : Finset (Fin m),
      |M.rankProfile S -
        entropyProfile (fun x : ↥𝒜 => (c x : ℝ) / (n : ℝ)) Subtype.val S| ≤ ξ)
    (hfit : (2 : ℝ) ^ ((n : ℝ) * (1 + ξ)) ≤
      ((2 * incidenceCount M * Nat.ceil ((2 : ℝ) ^ (2 * (n : ℝ) * ξ)) : ℕ) : ℝ) *
        (2 : ℝ) ^ (t : ℝ)) :
    ∃ S : Finset (Tuples (m + incidenceCount M) t),
      StorageSet (circuitGraph M) S ∧
      (2 : ℝ) ^ ((n : ℝ) * ((M.rank Finset.univ : ℝ) - (1 + 2 * (m : ℝ)) * ξ)) *
        (2 : ℝ) ^ (t * (incidenceCount M - m)) ≤
        (2 : ℝ) * (4 * (incidenceCount M : ℝ)) ^ m * ((n + 1 : ℝ) ^ 𝒜.card) * (S.card : ℝ) := by
  let T : Finset (Fin n → ↥𝒜) := typeClass n c
  let L : ℕ := 2 ^ t
  let B : ℕ := Nat.ceil ((2 : ℝ) ^ (2 * (n : ℝ) * ξ))
  let a : ℕ := incidenceCount M
  let K : ℕ := 2 * a * B
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have ha_pos : 0 < a := lt_of_lt_of_le hM.pos (le_incidenceCount M hM)
  have hB_pos : 0 < B := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)
  have hK_pos : 0 < K := by positivity
  have hB_le : (B : ℝ) ≤ 2 * (2 : ℝ) ^ (2 * (n : ℝ) * ξ) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * (n : ℝ) * ξ) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have hlt : (B : ℝ) < (2 : ℝ) ^ (2 * (n : ℝ) * ξ) + 1 :=
      Nat.ceil_lt_add_one (Real.rpow_pos_of_pos (by norm_num) _).le
    linarith
  have hK_le : (K : ℝ) ≤ 4 * (a : ℝ) * (2 : ℝ) ^ (2 * (n : ℝ) * ξ) := by
    have hK_cast : (K : ℝ) = 2 * (a : ℝ) * (B : ℝ) := by simp [K]
    rw [hK_cast]
    nlinarith [Nat.cast_nonneg (α := ℝ) a]
  -- Step 1: Lower bound on `|T|`.
  have hT_lb : (2 : ℝ) ^ ((n : ℝ) * ((M.rank Finset.univ : ℝ) - ξ)) ≤
      ((n + 1 : ℝ) ^ 𝒜.card) * (T.card : ℝ) :=
    typeClass_card_lb_of_approx M 𝒜 hn c hsum happrox
  -- Step 2: Fiber and marginal cardinality bounds.
  let fiber (p : Incidence M) (uS : Fin n → (p.val.2.erase p.val.1 → A)) : Finset (Fin n → A) :=
    (T.filter (fun w => projSet (p.val.2.erase p.val.1) w = uS)).image (projElem p.val.1)
  have hfiber_le (p : Incidence M) (w : Fin n → ↥𝒜) (hw : w ∈ T) :
      (fiber p (projSet (p.val.2.erase p.val.1) w)).card ≤ B :=
    Nat.cast_le (α := ℝ).mp ((card_condFiber_le_rpow M 𝒜 hn c happrox p hw).trans (Nat.le_ceil _))
  have hmarg_le (e : Fin m) : (T.image (projElem e)).card ≤ K * L := by
    have hr : ((T.image (projElem e)).card : ℝ) ≤ ((K * L : ℕ) : ℝ) := by
      calc
        ((T.image (projElem e)).card : ℝ)
            ≤ (2 : ℝ) ^ ((n : ℝ) * (1 + ξ)) := card_image_projElem_le_rpow M 𝒜 hn c hsum happrox e
        _ ≤ (K : ℝ) * (2 : ℝ) ^ (t : ℝ) := hfit
        _ = ((K * L : ℕ) : ℝ) := by
              rw [Real.rpow_natCast]
              simp only [L, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact_mod_cast hr
  -- Fix an initial injection `ι e : ↥(T.image (projElem e)) → Fin K × Fin L` per element `e`.
  let ι (e : Fin m) : ↥(T.image (projElem e)) → Fin K × Fin L := fun u =>
    (finProdFinEquiv (m := K) (n := L)).symm
      (Fin.castLE (hmarg_le e) ((T.image (projElem e)).equivFin u))
  have hι_inj (e : Fin m) : Function.Injective (ι e) := by
    intro u₁ u₂ h
    have h1 := (finProdFinEquiv (m := K) (n := L)).symm.injective h
    have hval : ((T.image (projElem e)).equivFin u₁).val =
        ((T.image (projElem e)).equivFin u₂).val := by
      simpa using congrArg Fin.val h1
    exact (T.image (projElem e)).equivFin.injective (Fin.ext hval)
  let incOf (e : Fin m) : Finset (Incidence M) :=
    Finset.univ.filter fun p : Incidence M => p.val.1 = e
  have hsum_inc : ∑ e : Fin m, (incOf e).card = a := by
    have hb := sum_card_bundle M
    simpa only [a, incOf, bundle, card_image_of_injective _ (share_injective M)] using hb
  -- Step 3: For each element `e`, find a permutation `σ_e` minimizing the collision sum.
  let otherWords (p : Incidence M) (w : Fin n → ↥𝒜) : Finset (Fin n → A) :=
    (fiber p (projSet (p.val.2.erase p.val.1) w)).erase (projElem p.val.1 w)
  have hother_sub (e : Fin m) (p : Incidence M) (hp : p ∈ incOf e) (w : Fin n → ↥𝒜)
      (u : Fin n → A) (hu : u ∈ otherWords p w) : u ∈ T.image (projElem e) := by
    have hpe : p.val.1 = e := (Finset.mem_filter.mp hp).2
    have huf : u ∈ fiber p (projSet (p.val.2.erase p.val.1) w) := (Finset.mem_erase.mp hu).2
    obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp huf
    rw [hpe]
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp hw').1
  let badCount (e : Fin m) (σ : Equiv.Perm (Fin K × Fin L)) : ℕ :=
    ∑ w : ↥T, ∑ p ∈ incOf e, ∑ u ∈ otherWords p w.val,
      if hu : u ∈ T.image (projElem e) then
        if (σ (ι e ⟨u, hu⟩)).1 =
            (σ (ι e ⟨projElem e w.val, Finset.mem_image_of_mem _ w.property⟩)).1
        then 1 else 0
      else 0
  have hexists_perm (e : Fin m) :
      ∃ σ : Equiv.Perm (Fin K × Fin L), K * badCount e σ ≤ T.card * (incOf e).card * B := by
    have hperm_ne : (Finset.univ : Finset (Equiv.Perm (Fin K × Fin L))).Nonempty :=
      ⟨1, Finset.mem_univ _⟩
    obtain ⟨σ₀, _, hσ₀_min⟩ := Finset.exists_min_image
      (Finset.univ : Finset (Equiv.Perm (Fin K × Fin L))) (fun σ => K * badCount e σ) hperm_ne
    refine ⟨σ₀, ?_⟩
    have hN_pos : 0 < Fintype.card (Equiv.Perm (Fin K × Fin L)) :=
      Fintype.card_pos_iff.mpr ⟨1⟩
    refine Nat.le_of_mul_le_mul_right ?_ hN_pos
    have hmin_le : (K * badCount e σ₀) * Fintype.card (Equiv.Perm (Fin K × Fin L)) ≤
        ∑ σ : Equiv.Perm (Fin K × Fin L), K * badCount e σ := by
      calc
        (K * badCount e σ₀) * Fintype.card (Equiv.Perm (Fin K × Fin L))
            = ∑ _σ : Equiv.Perm (Fin K × Fin L), K * badCount e σ₀ := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
        _ ≤ ∑ σ : Equiv.Perm (Fin K × Fin L), K * badCount e σ :=
              Finset.sum_le_sum fun σ _ => hσ₀_min σ (Finset.mem_univ σ)
    refine hmin_le.trans ?_
    simp only [badCount, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      ∑ w : ↥T, ∑ σ : Equiv.Perm (Fin K × Fin L), ∑ p ∈ incOf e, ∑ u ∈ otherWords p w.val,
            K * (if hu : u ∈ T.image (projElem e) then
              if (σ (ι e ⟨u, hu⟩)).1 =
                  (σ (ι e ⟨projElem e w.val, Finset.mem_image_of_mem _ w.property⟩)).1
              then 1 else 0
            else 0)
          = ∑ w : ↥T, ∑ p ∈ incOf e, ∑ u ∈ otherWords p w.val,
              ∑ σ : Equiv.Perm (Fin K × Fin L),
                K * (if hu : u ∈ T.image (projElem e) then
                  if (σ (ι e ⟨u, hu⟩)).1 =
                      (σ (ι e ⟨projElem e w.val, Finset.mem_image_of_mem _ w.property⟩)).1
                  then 1 else 0
                else 0) := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ ≤ ∑ _w : ↥T, ∑ _p ∈ incOf e, (B * Fintype.card (Equiv.Perm (Fin K × Fin L))) := by
            refine Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun p hp => ?_
            have hpe : p.val.1 = e := (Finset.mem_filter.mp hp).2
            have hterm (u : Fin n → A) (hu : u ∈ otherWords p w.val) :
                ∑ σ : Equiv.Perm (Fin K × Fin L),
                  K * (if hu' : u ∈ T.image (projElem e) then
                    if (σ (ι e ⟨u, hu'⟩)).1 =
                        (σ (ι e ⟨projElem e w.val, Finset.mem_image_of_mem _ w.property⟩)).1
                    then 1 else 0
                  else 0) ≤ Fintype.card (Equiv.Perm (Fin K × Fin L)) := by
              have hu_mem : u ∈ T.image (projElem e) := hother_sub e p hp w.val u hu
              have hu_ne : u ≠ projElem e w.val := by
                simpa [otherWords, hpe] using (Finset.mem_erase.mp hu).1
              have hι_ne : ι e ⟨u, hu_mem⟩ ≠
                  ι e ⟨projElem e w.val, Finset.mem_image_of_mem _ w.property⟩ := fun h =>
                hu_ne (congrArg Subtype.val (hι_inj e h))
              simp only [hu_mem, ↓reduceDIte, ← Finset.mul_sum, Finset.sum_boole, Nat.cast_id]
              exact card_perm_same_fst_le hK_pos hι_ne
            calc
              ∑ u ∈ otherWords p w.val,
                  ∑ σ : Equiv.Perm (Fin K × Fin L),
                    K * (if hu' : u ∈ T.image (projElem e) then
                      if (σ (ι e ⟨u, hu'⟩)).1 =
                          (σ (ι e ⟨projElem e w.val, Finset.mem_image_of_mem _ w.property⟩)).1
                      then 1 else 0
                    else 0)
                  ≤ ∑ _u ∈ otherWords p w.val, Fintype.card (Equiv.Perm (Fin K × Fin L)) :=
                    Finset.sum_le_sum hterm
              _ = (otherWords p w.val).card * Fintype.card (Equiv.Perm (Fin K × Fin L)) := by
                    rw [Finset.sum_const, smul_eq_mul]
              _ ≤ B * Fintype.card (Equiv.Perm (Fin K × Fin L)) :=
                    Nat.mul_le_mul_right _
                      ((Finset.card_erase_le).trans (hfiber_le p w.val w.property))
      _ = T.card * (incOf e).card * B * Fintype.card (Equiv.Perm (Fin K × Fin L)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
            ring
  choose σ hσ using hexists_perm
  let f (e : Fin m) : ↥(T.image (projElem e)) → Fin K × Fin L := fun u => σ e (ι e u)
  have hf_inj (e : Fin m) : Function.Injective (f e) := (σ e).injective.comp (hι_inj e)
  -- Step 4: Retain all collision-free words `T_good`, proving `T.card ≤ 2 * T_good.card`.
  let Good (w : ↥T) : Prop :=
    ∀ (p : Incidence M) (u : Fin n → A) (_ : u ∈ otherWords p w.val)
      (hu : u ∈ T.image (projElem p.val.1)),
      (f p.val.1 ⟨u, hu⟩).1 ≠
        (f p.val.1 ⟨projElem p.val.1 w.val, Finset.mem_image_of_mem _ w.property⟩).1
  let T_good : Finset ↥T := Finset.univ.filter Good
  let T_bad : Finset ↥T := Finset.univ.filter fun w => ¬ Good w
  have hbad_le_sum : T_bad.card ≤ ∑ e : Fin m, badCount e (σ e) := by
    have hswap : ∑ e : Fin m, badCount e (σ e) =
        ∑ w : ↥T, ∑ e : Fin m, ∑ p ∈ incOf e, ∑ u ∈ otherWords p w.val,
          if hu : u ∈ T.image (projElem e) then
            if (f e ⟨u, hu⟩).1 =
                (f e ⟨projElem e w.val, Finset.mem_image_of_mem _ w.property⟩).1
            then 1 else 0
          else 0 := Finset.sum_comm
    rw [hswap]
    have hsub_le := Finset.sum_le_sum_of_subset (s := T_bad) (t := Finset.univ)
      (f := fun w : ↥T => ∑ e : Fin m, ∑ p ∈ incOf e, ∑ u ∈ otherWords p w.val,
        if hu : u ∈ T.image (projElem e) then
          if (f e ⟨u, hu⟩).1 =
              (f e ⟨projElem e w.val, Finset.mem_image_of_mem _ w.property⟩).1
          then 1 else 0
        else 0) (Finset.subset_univ _)
    refine le_trans ?_ hsub_le
    calc
      T_bad.card = ∑ _w ∈ T_bad, 1 := by simp
      _ ≤ ∑ w ∈ T_bad, ∑ e : Fin m, ∑ p ∈ incOf e, ∑ u ∈ otherWords p w.val,
            if hu : u ∈ T.image (projElem e) then
              if (f e ⟨u, hu⟩).1 =
                  (f e ⟨projElem e w.val, Finset.mem_image_of_mem _ w.property⟩).1
              then 1 else 0
            else 0 := by
          refine Finset.sum_le_sum fun w hw => ?_
          have hnot : ¬ Good w := (Finset.mem_filter.mp hw).2
          simp only [Good, not_forall, not_not] at hnot
          rcases hnot with ⟨p, u, hu_other, hu_mem, heq⟩
          let e := p.val.1
          have hp_inc : p ∈ incOf e := by simp [incOf, e]
          have h1 : 1 ≤ ∑ u' ∈ otherWords p w.val,
              if hu' : u' ∈ T.image (projElem e) then
                if (f e ⟨u', hu'⟩).1 =
                    (f e ⟨projElem e w.val, Finset.mem_image_of_mem _ w.property⟩).1
                then 1 else 0
              else 0 := by
            have hle := Finset.single_le_sum (f := fun u' =>
              if hu' : u' ∈ T.image (projElem e) then
                if (f e ⟨u', hu'⟩).1 =
                    (f e ⟨projElem e w.val, Finset.mem_image_of_mem _ w.property⟩).1
                then 1 else 0
              else 0) (fun _ _ => Nat.zero_le _) hu_other
            have h1eq : (if hu' : u ∈ T.image (projElem e) then
                if (f e ⟨u, hu'⟩).1 =
                    (f e ⟨projElem e w.val, Finset.mem_image_of_mem _ w.property⟩).1
                then 1 else 0
              else 0) = 1 := by
              have hu_e : u ∈ T.image (projElem e) := hu_mem
              have heq_e : (f e ⟨u, hu_e⟩).1 =
                  (f e ⟨projElem e w.val, Finset.mem_image_of_mem _ w.property⟩).1 := heq
              simp [hu_e, heq_e]
            rwa [h1eq] at hle
          have h2 : (∑ u' ∈ otherWords p w.val,
              if hu' : u' ∈ T.image (projElem e) then
                if (f e ⟨u', hu'⟩).1 =
                    (f e ⟨projElem e w.val, Finset.mem_image_of_mem _ w.property⟩).1
                then 1 else 0
              else 0) ≤
              ∑ p' ∈ incOf e, ∑ u' ∈ otherWords p' w.val,
                if hu' : u' ∈ T.image (projElem e) then
                  if (f e ⟨u', hu'⟩).1 =
                      (f e ⟨projElem e w.val, Finset.mem_image_of_mem _ w.property⟩).1
                  then 1 else 0
                else 0 :=
            Finset.single_le_sum (f := fun p' => ∑ u' ∈ otherWords p' w.val,
              if hu' : u' ∈ T.image (projElem e) then
                if (f e ⟨u', hu'⟩).1 =
                    (f e ⟨projElem e w.val, Finset.mem_image_of_mem _ w.property⟩).1
                then 1 else 0
              else 0) (fun _ _ => Nat.zero_le _) hp_inc
          have h3 := Finset.single_le_sum (f := fun e' : Fin m =>
            ∑ p' ∈ incOf e', ∑ u' ∈ otherWords p' w.val,
              if hu' : u' ∈ T.image (projElem e') then
                if (f e' ⟨u', hu'⟩).1 =
                    (f e' ⟨projElem e' w.val, Finset.mem_image_of_mem _ w.property⟩).1
                then 1 else 0
              else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
          exact h1.trans (h2.trans h3)
  have hT_le_two_good : T.card ≤ 2 * T_good.card := by
    have hK_bad : K * T_bad.card ≤ T.card * a * B := by
      calc
        K * T_bad.card ≤ K * ∑ e : Fin m, badCount e (σ e) := Nat.mul_le_mul_left K hbad_le_sum
        _ = ∑ e : Fin m, K * badCount e (σ e) := Finset.mul_sum _ _ _
        _ ≤ ∑ e : Fin m, T.card * (incOf e).card * B := Finset.sum_le_sum fun e _ => hσ e
        _ = T.card * (∑ e : Fin m, (incOf e).card) * B := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ = T.card * a * B := by rw [hsum_inc]
    have h2bad : 2 * T_bad.card ≤ T.card := by
      have haB_pos : 0 < a * B := Nat.mul_pos ha_pos hB_pos
      refine Nat.le_of_mul_le_mul_right ?_ haB_pos
      calc
        (2 * T_bad.card) * (a * B) = K * T_bad.card := by simp [K]; ring
        _ ≤ T.card * a * B := hK_bad
        _ = T.card * (a * B) := by ring
    have hsplit : T_good.card + T_bad.card = T.card := by
      simpa [T_good, T_bad] using
        Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ↥T)) (p := Good)
    omega
  -- Step 5: Pigeonhole over element bin-index vectors `Fin m → Fin K` (size `K^m`).
  let binVec (w : ↥T) : Fin m → Fin K := fun e =>
    (f e ⟨projElem e w.val, Finset.mem_image_of_mem _ w.property⟩).1
  have : Nonempty (Fin m → Fin K) := ⟨fun _ => ⟨0, hK_pos⟩⟩
  obtain ⟨c₀, _, hc₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m → Fin K))
    (fun b => (T_good.filter fun w => binVec w = b).card) Finset.univ_nonempty
  let T' : Finset (Fin n → ↥𝒜) :=
    (T_good.filter fun w => binVec w = c₀).map ⟨Subtype.val, Subtype.val_injective⟩
  have hT'_sub : T' ⊆ T := by
    intro w hw
    obtain ⟨⟨w', hw'⟩, _, rfl⟩ := Finset.mem_map.mp hw
    exact hw'
  have hT'_card_lb : T.card ≤ 2 * K ^ m * T'.card := by
    have hsum_part : ∑ b : Fin m → Fin K,
        (T_good.filter fun w => binVec w = b).card = T_good.card := by
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      simp
    have hT'_eq : T'.card = (T_good.filter fun w => binVec w = c₀).card := Finset.card_map _
    have hgood_le : T_good.card ≤ K ^ m * T'.card := by
      calc
        T_good.card = ∑ b : Fin m → Fin K, (T_good.filter fun w => binVec w = b).card :=
              hsum_part.symm
        _ ≤ ∑ _b : Fin m → Fin K, T'.card :=
              Finset.sum_le_sum fun b _ => hT'_eq ▸ hc₀_max b (Finset.mem_univ b)
        _ = Fintype.card (Fin m → Fin K) * T'.card := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ = K ^ m * T'.card := by simp
    calc
      T.card ≤ 2 * T_good.card := hT_le_two_good
      _ ≤ 2 * (K ^ m * T'.card) := Nat.mul_le_mul_left 2 hgood_le
      _ = 2 * K ^ m * T'.card := by ring
  -- Exact circuit recovery on `T'`.
  have hT'_exact (w₁ : Fin n → ↥𝒜) (hw₁ : w₁ ∈ T') (w₂ : Fin n → ↥𝒜) (hw₂ : w₂ ∈ T')
      (p : Incidence M)
      (hagree : ∀ j ∈ p.val.2.erase p.val.1, projElem j w₁ = projElem j w₂) :
      projElem p.val.1 w₁ = projElem p.val.1 w₂ := by
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_map.mp hw₁
    obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_map.mp hw₂
    obtain ⟨hu₁_good, hu₁_bin⟩ := Finset.mem_filter.mp hu₁
    obtain ⟨_, hu₂_bin⟩ := Finset.mem_filter.mp hu₂
    have hGood₁ : Good u₁ := (Finset.mem_filter.mp hu₁_good).2
    by_contra hne
    have hproj : projSet (p.val.2.erase p.val.1) u₂.val =
        projSet (p.val.2.erase p.val.1) u₁.val := by
      funext i j
      exact (congrFun (hagree j.1 j.2) i).symm
    have hmem_fiber : projElem p.val.1 u₂.val ∈
        fiber p (projSet (p.val.2.erase p.val.1) u₁.val) :=
      Finset.mem_image.mpr ⟨u₂.val, Finset.mem_filter.mpr ⟨u₂.property, hproj⟩, rfl⟩
    have hmem_other : projElem p.val.1 u₂.val ∈ otherWords p u₁.val :=
      Finset.mem_erase.mpr ⟨Ne.symm hne, hmem_fiber⟩
    have hcol_ne := hGood₁ p (projElem p.val.1 u₂.val) hmem_other
      (Finset.mem_image_of_mem _ u₂.property)
    have hcol_eq :
        (f p.val.1 ⟨projElem p.val.1 u₂.val, Finset.mem_image_of_mem _ u₂.property⟩).1 =
          (f p.val.1 ⟨projElem p.val.1 u₁.val, Finset.mem_image_of_mem _ u₁.property⟩).1 :=
      (congrFun hu₂_bin p.val.1).trans (congrFun hu₁_bin p.val.1).symm
    exact hcol_ne hcol_eq
  -- Step 6: Second coordinate of `f e` injects each element's words on `T'` directly into `Bits t`!
  have hL_card : L = Fintype.card (Bits t) := by rw [card_bits]
  let encodeMain : ↥T' → (Fin m → Bits t) := fun w e =>
    (Fintype.equivFin (Bits t)).symm
      (Fin.cast hL_card
        (f e ⟨projElem e w.val, Finset.mem_image_of_mem _ (hT'_sub w.property)⟩).2)
  have hencode_coord_inj (w₁ w₂ : ↥T') (e : Fin m)
      (he : encodeMain w₁ e = encodeMain w₂ e) : projElem e w₁.val = projElem e w₂.val := by
    obtain ⟨u₁, hu₁, hu₁_eq⟩ := Finset.mem_map.mp w₁.property
    obtain ⟨u₂, hu₂, hu₂_eq⟩ := Finset.mem_map.mp w₂.property
    have hbin₁ : binVec u₁ e = c₀ e := congrFun (Finset.mem_filter.mp hu₁).2 e
    have hbin₂ : binVec u₂ e = c₀ e := congrFun (Finset.mem_filter.mp hu₂).2 e
    have hfst :
        (f e ⟨projElem e w₁.val, Finset.mem_image_of_mem _ (hT'_sub w₁.property)⟩).1 =
          (f e ⟨projElem e w₂.val, Finset.mem_image_of_mem _ (hT'_sub w₂.property)⟩).1 := by
      have h1 : u₁.val = w₁.val := hu₁_eq
      have h2 : u₂.val = w₂.val := hu₂_eq
      have hbin₁' : (f e ⟨projElem e w₁.val, Finset.mem_image_of_mem _ (hT'_sub w₁.property)⟩).1 =
          c₀ e := by
        simpa only [binVec, h1] using hbin₁
      have hbin₂' : (f e ⟨projElem e w₂.val, Finset.mem_image_of_mem _ (hT'_sub w₂.property)⟩).1 =
          c₀ e := by
        simpa only [binVec, h2] using hbin₂
      exact hbin₁'.trans hbin₂'.symm
    have hsnd :
        (f e ⟨projElem e w₁.val, Finset.mem_image_of_mem _ (hT'_sub w₁.property)⟩).2 =
          (f e ⟨projElem e w₂.val, Finset.mem_image_of_mem _ (hT'_sub w₂.property)⟩).2 := by
      have h1 := (Fintype.equivFin (Bits t)).symm.injective he
      exact Fin.ext (by simpa using congrArg Fin.val h1)
    exact congrArg Subtype.val (hf_inj e (Prod.ext hfst hsnd))
  have hencodeMain_inj : Function.Injective encodeMain := by
    intro w₁ w₂ h
    apply Subtype.ext
    funext i
    apply Subtype.ext
    funext e
    exact congrFun (hencode_coord_inj w₁ w₂ e (congrFun h e)) i
  let 𝒵 : Finset (Fin m → Bits t) := Finset.univ.image encodeMain
  have h𝒵_card : 𝒵.card = T'.card := by
    rw [Finset.card_image_of_injective _ hencodeMain_inj, Finset.card_univ, Fintype.card_coe]
  have h𝒵_exact (z₁ : Fin m → Bits t) (hz₁ : z₁ ∈ 𝒵) (z₂ : Fin m → Bits t) (hz₂ : z₂ ∈ 𝒵)
      (p : Incidence M) (hagree : ∀ j ∈ p.val.2.erase p.val.1, z₁ j = z₂ j) :
      z₁ p.val.1 = z₂ p.val.1 := by
    obtain ⟨w₁, _, rfl⟩ := Finset.mem_image.mp hz₁
    obtain ⟨w₂, _, rfl⟩ := Finset.mem_image.mp hz₂
    have hwords : ∀ j ∈ p.val.2.erase p.val.1, projElem j w₁.val = projElem j w₂.val :=
      fun j hj => hencode_coord_inj w₁ w₂ j (hagree j hj)
    have heq := hT'_exact w₁.val w₁.property w₂.val w₂.property p hwords
    dsimp only [encodeMain]
    congr 2
    exact congrArg Prod.snd (congrArg (f p.val.1) (Subtype.ext heq))
  -- Step 7: XOR share splitting on `circuitGraph M`.
  obtain ⟨S, hS_storage, hS_card'⟩ := exists_storageSet_of_exact_mains M hM 𝒵 h𝒵_exact
  have hS_card : S.card = T'.card * 2 ^ (t * (a - m)) := by
    rwa [h𝒵_card] at hS_card'
  refine ⟨S, hS_storage, ?_⟩
  have hK_pow : ((K ^ m : ℕ) : ℝ) ≤
      (4 * (a : ℝ)) ^ m * (2 : ℝ) ^ (2 * (n : ℝ) * (m : ℝ) * ξ) := by
    calc
      ((K ^ m : ℕ) : ℝ) = (K : ℝ) ^ m := by push_cast; rfl
      _ ≤ (4 * (a : ℝ) * (2 : ℝ) ^ (2 * (n : ℝ) * ξ)) ^ m :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hK_le m
      _ = (4 * (a : ℝ)) ^ m * ((2 : ℝ) ^ (2 * (n : ℝ) * ξ)) ^ m := mul_pow _ _ _
      _ = (4 * (a : ℝ)) ^ m * (2 : ℝ) ^ ((2 * (n : ℝ) * ξ) * (m : ℝ)) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ (2 * (n : ℝ) * ξ)),
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      _ = (4 * (a : ℝ)) ^ m * (2 : ℝ) ^ (2 * (n : ℝ) * (m : ℝ) * ξ) := by congr 2; ring
  have hT'_r : (2 : ℝ) ^ ((n : ℝ) * ((M.rank Finset.univ : ℝ) - (1 + 2 * (m : ℝ)) * ξ)) ≤
      (2 : ℝ) * (4 * (a : ℝ)) ^ m * ((n + 1 : ℝ) ^ 𝒜.card) * (T'.card : ℝ) := by
    have hstep : (2 : ℝ) ^ ((n : ℝ) * ((M.rank Finset.univ : ℝ) - ξ)) ≤
        (2 : ℝ) * (4 * (a : ℝ)) ^ m * ((n + 1 : ℝ) ^ 𝒜.card) * (T'.card : ℝ) *
          (2 : ℝ) ^ (2 * (n : ℝ) * (m : ℝ) * ξ) := by
      calc
        (2 : ℝ) ^ ((n : ℝ) * ((M.rank Finset.univ : ℝ) - ξ))
            ≤ ((n + 1 : ℝ) ^ 𝒜.card) * (T.card : ℝ) := hT_lb
        _ ≤ ((n + 1 : ℝ) ^ 𝒜.card) * ((2 : ℝ) * ((K ^ m : ℕ) : ℝ) * (T'.card : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hcast : (T.card : ℝ) ≤ ((2 * K ^ m * T'.card : ℕ) : ℝ) := by
                exact_mod_cast hT'_card_lb
              simpa [Nat.cast_mul] using hcast
        _ ≤ ((n + 1 : ℝ) ^ 𝒜.card) *
              ((2 : ℝ) * ((4 * (a : ℝ)) ^ m * (2 : ℝ) ^ (2 * (n : ℝ) * (m : ℝ) * ξ)) *
                (T'.card : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
              exact mul_le_mul_of_nonneg_left hK_pow (by norm_num)
        _ = (2 : ℝ) * (4 * (a : ℝ)) ^ m * ((n + 1 : ℝ) ^ 𝒜.card) * (T'.card : ℝ) *
              (2 : ℝ) ^ (2 * (n : ℝ) * (m : ℝ) * ξ) := by ring
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * (n : ℝ) * (m : ℝ) * ξ) :=
      Real.rpow_pos_of_pos (by norm_num) _
    refine le_of_mul_le_mul_right ?_ hpos
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have hexp :
        (n : ℝ) * ((M.rank Finset.univ : ℝ) - (1 + 2 * (m : ℝ)) * ξ) +
          2 * (n : ℝ) * (m : ℝ) * ξ =
        (n : ℝ) * ((M.rank Finset.univ : ℝ) - ξ) := by ring
    rw [hexp]
    exact hstep
  calc
    (2 : ℝ) ^ ((n : ℝ) * ((M.rank Finset.univ : ℝ) - (1 + 2 * (m : ℝ)) * ξ)) *
        (2 : ℝ) ^ (t * (a - m))
        ≤ ((2 : ℝ) * (4 * (a : ℝ)) ^ m * ((n + 1 : ℝ) ^ 𝒜.card) * (T'.card : ℝ)) *
            (2 : ℝ) ^ (t * (a - m)) :=
          mul_le_mul_of_nonneg_right hT'_r (by positivity)
    _ = (2 : ℝ) * (4 * (a : ℝ)) ^ m * ((n + 1 : ℝ) ^ 𝒜.card) * (S.card : ℝ) := by
          rw [hS_card, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          ring

/-- Unified asymptotic limit for balanced random binning at blocklength slope `α > 0`
satisfying `1 - ξ ≤ α`: proves `γ ≥ (a - m) + (r - (1 + 2m) ξ) / α`. -/
private lemma storageRate_ge_of_balanced_slope {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced)
    {ξ α : ℝ} (hξ : M.entropyDistance < ξ) (hα_pos : 0 < α) (hα_ge : 1 - ξ ≤ α) :
    ((incidenceCount M - m : ℕ) : ℝ) +
        ((M.rank Finset.univ : ℝ) - (1 + 2 * (m : ℝ)) * ξ) / α ≤
      AsymptoticStorageRate (circuitGraph M) := by
  have hξ_pos : 0 < ξ := lt_of_le_of_lt M.entropyDistance_nonneg hξ
  have ha_pos : 0 < incidenceCount M := lt_of_lt_of_le hM.pos (le_incidenceCount M hM)
  obtain ⟨A, 𝒜, _, D₀, c₀, hD₀, hsum₀, happrox₀⟩ := exists_rational_law_approx M hξ
  let nSeq (L : ℕ) : ℕ := (L + 1) * D₀
  let tSeq (L : ℕ) : ℕ := Nat.ceil ((nSeq L : ℝ) * α)
  let rVal : ℝ := (M.rank Finset.univ : ℝ) - (1 + 2 * (m : ℝ)) * ξ
  let Cconst : ℝ := (2 : ℝ) * (4 * (incidenceCount M : ℝ)) ^ m
  have hC_pos : 0 < Cconst := by positivity
  let f (L : ℕ) : ℝ :=
    ((incidenceCount M - m : ℕ) : ℝ) +
      ((nSeq L : ℝ) / (tSeq L : ℝ)) * rVal -
      (Real.logb 2 Cconst + (𝒜.card : ℝ) * Real.logb 2 ((nSeq L : ℝ) + 1)) / (tSeq L : ℝ)
  have hf_le (L : ℕ) : f L ≤ AsymptoticStorageRate (circuitGraph M) := by
    have hn : 0 < nSeq L := Nat.mul_pos (Nat.succ_pos L) hD₀
    have hn_rpos : (0 : ℝ) < (nSeq L : ℝ) := Nat.cast_pos.mpr hn
    have ht_pos : 0 < tSeq L := Nat.ceil_pos.mpr (by positivity)
    have ht_rpos : (0 : ℝ) < (tSeq L : ℝ) := Nat.cast_pos.mpr ht_pos
    let cL : ↥𝒜 → ℕ := fun x => (L + 1) * c₀ x
    have hsumL : ∑ x : ↥𝒜, cL x = nSeq L := by
      simp only [cL, nSeq, ← Finset.mul_sum, hsum₀]
    have hQeq (x : ↥𝒜) : (cL x : ℝ) / (nSeq L : ℝ) = (c₀ x : ℝ) / (D₀ : ℝ) := by
      have hLpos : ((L + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero L)
      simp only [cL, nSeq, Nat.cast_mul]
      field_simp [hLpos]
    have happroxL : ∀ S : Finset (Fin m),
        |M.rankProfile S -
          entropyProfile (fun x : ↥𝒜 => (cL x : ℝ) / (nSeq L : ℝ)) Subtype.val S| ≤ ξ := by
      intro S
      have hfn : (fun x : ↥𝒜 => (cL x : ℝ) / (nSeq L : ℝ)) =
          (fun x : ↥𝒜 => (c₀ x : ℝ) / (D₀ : ℝ)) := funext hQeq
      rw [hfn]
      exact happrox₀ S
    have hfit : (2 : ℝ) ^ ((nSeq L : ℝ) * (1 + ξ)) ≤
        ((2 * incidenceCount M * Nat.ceil ((2 : ℝ) ^ (2 * (nSeq L : ℝ) * ξ)) : ℕ) : ℝ) *
          (2 : ℝ) ^ (tSeq L : ℝ) := by
      have h2a_ge : (1 : ℝ) ≤ (2 * incidenceCount M : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ 2 * incidenceCount M)
      have hK_ge : (2 : ℝ) ^ (2 * (nSeq L : ℝ) * ξ) ≤
          ((2 * incidenceCount M * Nat.ceil ((2 : ℝ) ^ (2 * (nSeq L : ℝ) * ξ)) : ℕ) : ℝ) := by
        calc
          (2 : ℝ) ^ (2 * (nSeq L : ℝ) * ξ)
              ≤ (Nat.ceil ((2 : ℝ) ^ (2 * (nSeq L : ℝ) * ξ)) : ℝ) := Nat.le_ceil _
          _ = 1 * (Nat.ceil ((2 : ℝ) ^ (2 * (nSeq L : ℝ) * ξ)) : ℝ) := (one_mul _).symm
          _ ≤ (2 * incidenceCount M : ℝ) * (Nat.ceil ((2 : ℝ) ^ (2 * (nSeq L : ℝ) * ξ)) : ℝ) :=
                mul_le_mul_of_nonneg_right h2a_ge (Nat.cast_nonneg _)
          _ = ((2 * incidenceCount M * Nat.ceil ((2 : ℝ) ^ (2 * (nSeq L : ℝ) * ξ)) : ℕ) : ℝ) := by
                push_cast; ring
      have ht_ge : (2 : ℝ) ^ ((nSeq L : ℝ) * α) ≤ (2 : ℝ) ^ (tSeq L : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      have hexp : (nSeq L : ℝ) * (1 + ξ) ≤ 2 * (nSeq L : ℝ) * ξ + (nSeq L : ℝ) * α := by
        nlinarith
      calc
        (2 : ℝ) ^ ((nSeq L : ℝ) * (1 + ξ))
            ≤ (2 : ℝ) ^ (2 * (nSeq L : ℝ) * ξ + (nSeq L : ℝ) * α) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ = (2 : ℝ) ^ (2 * (nSeq L : ℝ) * ξ) * (2 : ℝ) ^ ((nSeq L : ℝ) * α) :=
              Real.rpow_add (by norm_num) _ _
        _ ≤ ((2 * incidenceCount M * Nat.ceil ((2 : ℝ) ^ (2 * (nSeq L : ℝ) * ξ)) : ℕ) : ℝ) *
              (2 : ℝ) ^ (tSeq L : ℝ) :=
              mul_le_mul hK_ge ht_ge (Real.rpow_pos_of_pos (by norm_num) _).le (Nat.cast_nonneg _)
    obtain ⟨S, hS_st, hS_lb⟩ :=
      exists_storageSet_of_balanced_binning M hM 𝒜 hn cL hsumL hξ_pos happroxL hfit
    have hmax_ge : (S.card : ℝ) ≤ (storageMax (circuitGraph M) (tSeq L) : ℝ) := by
      exact_mod_cast hS_st.card_le
    have hlog_ineq :
        (nSeq L : ℝ) * rVal + ((tSeq L * (incidenceCount M - m) : ℕ) : ℝ) ≤
          Real.logb 2 Cconst + (𝒜.card : ℝ) * Real.logb 2 ((nSeq L : ℝ) + 1) +
            Real.logb 2 (storageMax (circuitGraph M) (tSeq L)) := by
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (by positivity : (0 : ℝ) <
          (2 : ℝ) ^ ((nSeq L : ℝ) * rVal) * (2 : ℝ) ^ (tSeq L * (incidenceCount M - m)))
        (hS_lb.trans (mul_le_mul_of_nonneg_left hmax_ge (by positivity)))
      rw [Real.logb_mul (by positivity) (by positivity),
        Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1),
        Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
        show Cconst * ((nSeq L + 1 : ℝ) ^ 𝒜.card) * (storageMax (circuitGraph M) (tSeq L) : ℝ) =
            (Cconst * ((nSeq L + 1 : ℝ) ^ 𝒜.card)) * (storageMax (circuitGraph M) (tSeq L) : ℝ)
          from rfl,
        Real.logb_mul (by positivity) (Nat.cast_pos.mpr (storageMax_pos _ _)).ne',
        Real.logb_mul hC_pos.ne' (by positivity),
        Real.logb_pow] at h1
      exact h1
    have hdiv : f L ≤ Real.logb 2 (storageMax (circuitGraph M) (tSeq L)) / (tSeq L : ℝ) := by
      rw [le_div_iff₀ ht_rpos]
      dsimp only [f]
      rw [sub_mul, add_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ ht_rpos.ne',
        div_mul_cancel₀ _ ht_rpos.ne']
      have hmul_cast : ((tSeq L * (incidenceCount M - m) : ℕ) : ℝ) =
          (tSeq L : ℝ) * ((incidenceCount M - m : ℕ) : ℝ) := Nat.cast_mul _ _
      linarith [hlog_ineq, hmul_cast]
    exact hdiv.trans (storageRate_le (circuitGraph M) ht_pos)
  -- Pass to the limit `L → ∞`.
  have hn_tendsto : Tendsto (fun L : ℕ => (nSeq L : ℝ)) atTop atTop := by
    have hD₀_pos : (0 : ℝ) < (D₀ : ℝ) := Nat.cast_pos.mpr hD₀
    have h1 : Tendsto (fun L : ℕ => ((L : ℝ) + 1) * (D₀ : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hD₀_pos
    simpa [nSeq, Nat.cast_mul, Nat.cast_add] using h1
  have ht_tendsto : Tendsto (fun L : ℕ => (tSeq L : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun L => Nat.le_ceil ((nSeq L : ℝ) * α)) ?_
    exact hn_tendsto.atTop_mul_const hα_pos
  have ht_div_n : Tendsto (fun L : ℕ => (tSeq L : ℝ) / (nSeq L : ℝ)) atTop (𝓝 α) := by
    have hinv : Tendsto (fun L : ℕ => (1 : ℝ) / (nSeq L : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hn_tendsto
    have hupper : Tendsto (fun L : ℕ => α + (1 : ℝ) / (nSeq L : ℝ)) atTop (𝓝 α) := by
      simpa using tendsto_const_nhds.add hinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper ?_ ?_
    · intro L
      have hn_pos : (0 : ℝ) < (nSeq L : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos L) hD₀)
      rw [le_div_iff₀ hn_pos, mul_comm]
      exact Nat.le_ceil _
    · intro L
      have hn_pos : (0 : ℝ) < (nSeq L : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos L) hD₀)
      have hceil_lt : (tSeq L : ℝ) < (nSeq L : ℝ) * α + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      rw [div_le_iff₀ hn_pos]
      have : (α + 1 / (nSeq L : ℝ)) * (nSeq L : ℝ) = (nSeq L : ℝ) * α + 1 := by
        field_simp [hn_pos.ne']
      linarith
  have hn_div_t : Tendsto (fun L : ℕ => (nSeq L : ℝ) / (tSeq L : ℝ)) atTop (𝓝 (1 / α)) := by
    have h1 : Tendsto (fun L : ℕ => ((tSeq L : ℝ) / (nSeq L : ℝ))⁻¹) atTop (𝓝 α⁻¹) :=
      ht_div_n.inv₀ hα_pos.ne'
    simpa [inv_div, one_div] using h1
  have hconst_zero : Tendsto (fun L : ℕ => Real.logb 2 Cconst / (tSeq L : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht_tendsto
  have hlog_zero :
      Tendsto (fun L : ℕ => (𝒜.card : ℝ) * Real.logb 2 ((nSeq L : ℝ) + 1) / (tSeq L : ℝ))
        atTop (𝓝 0) := by
    have hlog_id : Tendsto (fun x : ℝ => Real.logb 2 x / x) atTop (𝓝 0) :=
      (Real.isLittleO_logb_id_atTop (b := 2)).tendsto_div_nhds_zero
    have hlog_n : Tendsto (fun L : ℕ => Real.logb 2 ((nSeq L : ℝ) + 1) / ((nSeq L : ℝ) + 1))
        atTop (𝓝 0) :=
      hlog_id.comp (hn_tendsto.atTop_add tendsto_const_nhds)
    have hbound : Tendsto (fun L : ℕ =>
        (𝒜.card : ℝ) * ((2 / α) * (Real.logb 2 ((nSeq L : ℝ) + 1) / ((nSeq L : ℝ) + 1))))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul (tendsto_const_nhds.mul hlog_n))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound ?_ ?_
    · intro L
      have ht_pos : (0 : ℝ) < (tSeq L : ℝ) :=
        Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity))
      have hlog_nn : 0 ≤ Real.logb 2 ((nSeq L : ℝ) + 1) :=
        Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (nSeq L)])
      positivity
    · intro L
      have hn_ge1 : (1 : ℝ) ≤ (nSeq L : ℝ) := by
        exact_mod_cast Nat.mul_pos (Nat.succ_pos L) hD₀
      have ht_ge : (nSeq L : ℝ) * α ≤ (tSeq L : ℝ) := Nat.le_ceil _
      have ht_pos : (0 : ℝ) < (tSeq L : ℝ) := lt_of_lt_of_le (by positivity) ht_ge
      have hlog_nn : 0 ≤ Real.logb 2 ((nSeq L : ℝ) + 1) :=
        Real.logb_nonneg (by norm_num) (by linarith)
      have hinv_le : (1 : ℝ) / (tSeq L : ℝ) ≤ (2 / α) / ((nSeq L : ℝ) + 1) := by
        rw [div_le_div_iff₀ ht_pos (by positivity)]
        have h2 : ((nSeq L : ℝ) + 1) * α ≤ 2 * (tSeq L : ℝ) := by nlinarith
        have : (2 / α) * (tSeq L : ℝ) = (2 * (tSeq L : ℝ)) / α := by ring
        rw [one_mul, this, le_div_iff₀ hα_pos]
        exact h2
      calc
        (𝒜.card : ℝ) * Real.logb 2 ((nSeq L : ℝ) + 1) / (tSeq L : ℝ)
            = ((𝒜.card : ℝ) * Real.logb 2 ((nSeq L : ℝ) + 1)) * (1 / (tSeq L : ℝ)) := by ring
        _ ≤ ((𝒜.card : ℝ) * Real.logb 2 ((nSeq L : ℝ) + 1)) *
              ((2 / α) / ((nSeq L : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hinv_le (by positivity)
        _ = (𝒜.card : ℝ) * ((2 / α) * (Real.logb 2 ((nSeq L : ℝ) + 1) / ((nSeq L : ℝ) + 1))) := by
              ring
  have htail_zero :
      Tendsto (fun L : ℕ =>
          (Real.logb 2 Cconst + (𝒜.card : ℝ) * Real.logb 2 ((nSeq L : ℝ) + 1)) / (tSeq L : ℝ))
        atTop (𝓝 0) := by
    have hsum := hconst_zero.add hlog_zero
    simp only [add_zero] at hsum
    have heq : (fun L : ℕ =>
        (Real.logb 2 Cconst + (𝒜.card : ℝ) * Real.logb 2 ((nSeq L : ℝ) + 1)) / (tSeq L : ℝ)) =
        fun L : ℕ => Real.logb 2 Cconst / (tSeq L : ℝ) +
          (𝒜.card : ℝ) * Real.logb 2 ((nSeq L : ℝ) + 1) / (tSeq L : ℝ) :=
      funext fun L => add_div _ _ _
    rwa [heq]
  have hf_tendsto : Tendsto f atTop
      (𝓝 (((incidenceCount M - m : ℕ) : ℝ) + rVal / α)) := by
    have h1 : Tendsto (fun L => ((incidenceCount M - m : ℕ) : ℝ) +
        ((nSeq L : ℝ) / (tSeq L : ℝ)) * rVal) atTop
        (𝓝 (((incidenceCount M - m : ℕ) : ℝ) + (1 / α) * rVal)) :=
      tendsto_const_nhds.add (hn_div_t.mul tendsto_const_nhds)
    have h2 := h1.sub htail_zero
    simpa only [f, one_div_mul_eq_div, sub_zero] using h2
  exact le_of_tendsto hf_tendsto (Eventually.of_forall hf_le)

end Helpers

/-! ## Section 6: Asymptotic achievability and the upper sandwich -/

/-- For every `ξ > M.entropyDistance`, type-class achievability gives
`γ ≥ (a - m) + (r - (1 + 2a) ξ) / (1 + ξ)`. -/
theorem storageRate_ge_of_gt_entropyDistance {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced)
    {ξ : ℝ} (hξ : M.entropyDistance < ξ) :
    ((incidenceCount M - m : ℕ) : ℝ) +
        ((M.rank Finset.univ : ℝ) - (1 + 2 * (incidenceCount M : ℝ)) * ξ) / (1 + ξ) ≤
      AsymptoticStorageRate (circuitGraph M) := by
  have hξ_pos : 0 < ξ := lt_of_le_of_lt M.entropyDistance_nonneg hξ
  obtain ⟨A, 𝒜, _, D₀, c₀, hD₀, hsum₀, happrox₀⟩ := exists_rational_law_approx M hξ
  let nSeq (L : ℕ) : ℕ := (L + 1) * D₀
  let tSeq (L : ℕ) : ℕ := Nat.ceil ((nSeq L : ℝ) * (1 + ξ))
  let rVal : ℝ := (M.rank Finset.univ : ℝ) - (1 + 2 * (incidenceCount M : ℝ)) * ξ
  let f (L : ℕ) : ℝ :=
    ((incidenceCount M - m : ℕ) : ℝ) +
      ((nSeq L : ℝ) / (tSeq L : ℝ)) * rVal -
      (𝒜.card : ℝ) * Real.logb 2 ((nSeq L : ℝ) + 1) / (tSeq L : ℝ)
  have hf_le (L : ℕ) : f L ≤ AsymptoticStorageRate (circuitGraph M) := by
    have hn : 0 < nSeq L := Nat.mul_pos (Nat.succ_pos L) hD₀
    let cL : ↥𝒜 → ℕ := fun x => (L + 1) * c₀ x
    have hsumL : ∑ x : ↥𝒜, cL x = nSeq L := by
      simp only [cL, nSeq, ← Finset.mul_sum, hsum₀]
    have hQeq (x : ↥𝒜) : (cL x : ℝ) / (nSeq L : ℝ) = (c₀ x : ℝ) / (D₀ : ℝ) := by
      have hLpos : ((L + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero L)
      simp only [cL, nSeq, Nat.cast_mul]
      field_simp [hLpos]
    have happroxL : ∀ S : Finset (Fin m),
        |M.rankProfile S -
          entropyProfile (fun x : ↥𝒜 => (cL x : ℝ) / (nSeq L : ℝ)) Subtype.val S| ≤ ξ := by
      intro S
      have hfn : (fun x : ↥𝒜 => (cL x : ℝ) / (nSeq L : ℝ)) =
          (fun x : ↥𝒜 => (c₀ x : ℝ) / (D₀ : ℝ)) := funext hQeq
      rw [hfn]
      exact happrox₀ S
    obtain ⟨ht_pos, S, hS_st, hS_lb⟩ :=
      exists_storageSet_of_typeClass M hM 𝒜 hn cL hsumL hξ_pos happroxL
    have ht_rpos : (0 : ℝ) < (tSeq L : ℝ) := Nat.cast_pos.mpr ht_pos
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := by
      have hLHS_pos : (0 : ℝ) <
          (2 : ℝ) ^ ((nSeq L : ℝ) * rVal) * (2 : ℝ) ^ (tSeq L * (incidenceCount M - m)) := by
        positivity
      have hmul_pos := lt_of_lt_of_le hLHS_pos hS_lb
      have hden_pos : (0 : ℝ) < ((nSeq L + 1 : ℝ) ^ 𝒜.card) := by positivity
      exact pos_of_mul_pos_right hmul_pos hden_pos.le
    have hmax_ge : (S.card : ℝ) ≤ (storageMax (circuitGraph M) (tSeq L) : ℝ) := by
      exact_mod_cast hS_st.card_le
    have hlog_ineq :
        (nSeq L : ℝ) * rVal + ((tSeq L * (incidenceCount M - m) : ℕ) : ℝ) ≤
          (𝒜.card : ℝ) * Real.logb 2 ((nSeq L : ℝ) + 1) +
            Real.logb 2 (storageMax (circuitGraph M) (tSeq L)) := by
      have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
        (by positivity : (0 : ℝ) <
          (2 : ℝ) ^ ((nSeq L : ℝ) * rVal) * (2 : ℝ) ^ (tSeq L * (incidenceCount M - m)))
        (hS_lb.trans (mul_le_mul_of_nonneg_left hmax_ge (by positivity)))
      rw [Real.logb_mul (by positivity) (by positivity),
        Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1),
        Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
        Real.logb_mul (by positivity) (Nat.cast_pos.mpr (storageMax_pos _ _)).ne',
        Real.logb_pow] at h1
      exact h1
    have hdiv : f L ≤ Real.logb 2 (storageMax (circuitGraph M) (tSeq L)) / (tSeq L : ℝ) := by
      rw [le_div_iff₀ ht_rpos]
      dsimp only [f]
      rw [sub_mul, add_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ ht_rpos.ne',
        div_mul_cancel₀ _ ht_rpos.ne']
      have hmul_cast : ((tSeq L * (incidenceCount M - m) : ℕ) : ℝ) =
          (tSeq L : ℝ) * ((incidenceCount M - m : ℕ) : ℝ) := Nat.cast_mul _ _
      linarith [hlog_ineq, hmul_cast]
    exact hdiv.trans (storageRate_le (circuitGraph M) ht_pos)
  -- Pass to the limit `L → ∞`.
  have hn_tendsto : Tendsto (fun L : ℕ => (nSeq L : ℝ)) atTop atTop := by
    have hD₀_pos : (0 : ℝ) < (D₀ : ℝ) := Nat.cast_pos.mpr hD₀
    have h1 : Tendsto (fun L : ℕ => ((L : ℝ) + 1) * (D₀ : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hD₀_pos
    simpa [nSeq, Nat.cast_mul, Nat.cast_add] using h1
  have ht_div_n : Tendsto (fun L : ℕ => (tSeq L : ℝ) / (nSeq L : ℝ)) atTop (𝓝 (1 + ξ)) := by
    have hinv : Tendsto (fun L : ℕ => (1 : ℝ) / (nSeq L : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hn_tendsto
    have hupper : Tendsto (fun L : ℕ => (1 + ξ) + (1 : ℝ) / (nSeq L : ℝ)) atTop (𝓝 (1 + ξ)) := by
      simpa using tendsto_const_nhds.add hinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper ?_ ?_
    · intro L
      have hn_pos : (0 : ℝ) < (nSeq L : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos L) hD₀)
      rw [le_div_iff₀ hn_pos, mul_comm]
      exact Nat.le_ceil _
    · intro L
      have hn_pos : (0 : ℝ) < (nSeq L : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos L) hD₀)
      have hceil_lt : (tSeq L : ℝ) < (nSeq L : ℝ) * (1 + ξ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      rw [div_le_iff₀ hn_pos]
      have : ((1 + ξ) + 1 / (nSeq L : ℝ)) * (nSeq L : ℝ) = (nSeq L : ℝ) * (1 + ξ) + 1 := by
        field_simp [hn_pos.ne']
      linarith
  have hn_div_t : Tendsto (fun L : ℕ => (nSeq L : ℝ) / (tSeq L : ℝ)) atTop (𝓝 (1 / (1 + ξ))) := by
    have h1 : Tendsto (fun L : ℕ => ((tSeq L : ℝ) / (nSeq L : ℝ))⁻¹) atTop (𝓝 (1 + ξ)⁻¹) :=
      ht_div_n.inv₀ (by linarith)
    simpa [inv_div, one_div] using h1
  have hlog_zero :
      Tendsto (fun L : ℕ => (𝒜.card : ℝ) * Real.logb 2 ((nSeq L : ℝ) + 1) / (tSeq L : ℝ))
        atTop (𝓝 0) := by
    have hlog_id : Tendsto (fun x : ℝ => Real.logb 2 x / x) atTop (𝓝 0) :=
      (Real.isLittleO_logb_id_atTop (b := 2)).tendsto_div_nhds_zero
    have hlog_n : Tendsto (fun L : ℕ => Real.logb 2 ((nSeq L : ℝ) + 1) / ((nSeq L : ℝ) + 1))
        atTop (𝓝 0) :=
      hlog_id.comp (hn_tendsto.atTop_add tendsto_const_nhds)
    have hbound : Tendsto (fun L : ℕ =>
        (𝒜.card : ℝ) * (2 * (Real.logb 2 ((nSeq L : ℝ) + 1) / ((nSeq L : ℝ) + 1)))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul (tendsto_const_nhds.mul hlog_n))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound ?_ ?_
    · intro L
      have ht_pos : (0 : ℝ) < (tSeq L : ℝ) :=
        Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity))
      have hlog_nn : 0 ≤ Real.logb 2 ((nSeq L : ℝ) + 1) :=
        Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (nSeq L)])
      positivity
    · intro L
      have hn_ge1 : (1 : ℝ) ≤ (nSeq L : ℝ) := by
        exact_mod_cast Nat.mul_pos (Nat.succ_pos L) hD₀
      have hn_pos : (0 : ℝ) < (nSeq L : ℝ) := by linarith
      have ht_ge_n : (nSeq L : ℝ) ≤ (tSeq L : ℝ) := by
        calc
          (nSeq L : ℝ) ≤ (nSeq L : ℝ) * (1 + ξ) := by nlinarith
          _ ≤ (tSeq L : ℝ) := Nat.le_ceil _
      have ht_pos : (0 : ℝ) < (tSeq L : ℝ) := lt_of_lt_of_le hn_pos ht_ge_n
      have hlog_nn : 0 ≤ Real.logb 2 ((nSeq L : ℝ) + 1) :=
        Real.logb_nonneg (by norm_num) (by linarith)
      have hinv_le : (1 : ℝ) / (tSeq L : ℝ) ≤ 2 / ((nSeq L : ℝ) + 1) := by
        rw [div_le_div_iff₀ ht_pos (by positivity)]
        linarith
      calc
        (𝒜.card : ℝ) * Real.logb 2 ((nSeq L : ℝ) + 1) / (tSeq L : ℝ)
            = ((𝒜.card : ℝ) * Real.logb 2 ((nSeq L : ℝ) + 1)) * (1 / (tSeq L : ℝ)) := by ring
        _ ≤ ((𝒜.card : ℝ) * Real.logb 2 ((nSeq L : ℝ) + 1)) * (2 / ((nSeq L : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hinv_le (by positivity)
        _ = (𝒜.card : ℝ) * (2 * (Real.logb 2 ((nSeq L : ℝ) + 1) / ((nSeq L : ℝ) + 1))) := by ring
  have hf_tendsto : Tendsto f atTop
      (𝓝 (((incidenceCount M - m : ℕ) : ℝ) + rVal / (1 + ξ))) := by
    have h1 : Tendsto (fun L => ((incidenceCount M - m : ℕ) : ℝ) +
        ((nSeq L : ℝ) / (tSeq L : ℝ)) * rVal) atTop
        (𝓝 (((incidenceCount M - m : ℕ) : ℝ) + (1 / (1 + ξ)) * rVal)) :=
      tendsto_const_nhds.add (hn_div_t.mul tendsto_const_nhds)
    have h2 := h1.sub hlog_zero
    simpa only [f, one_div_mul_eq_div, sub_zero] using h2
  exact le_of_tendsto hf_tendsto (Eventually.of_forall hf_le)

/-- **Upper half of the quantitative sandwich (Section 3, eq. (4))**:
`D - γ ≤ (r + 1 + 2a) d / (1 + d)` for every reduced finite matroid `M`. -/
theorem circuitD_sub_gamma_le {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced) :
    (circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M) ≤
      ((M.rank Finset.univ : ℝ) + 1 + 2 * (incidenceCount M : ℝ)) * M.entropyDistance /
        (1 + M.entropyDistance) := by
  let d : ℝ := M.entropyDistance
  have hd : 0 ≤ d := M.entropyDistance_nonneg
  have h1d : (0 : ℝ) < 1 + d := by linarith
  -- Take `ξ_k = d + 1 / (k + 1) ↓ d`.
  let ξSeq (k : ℕ) : ℝ := d + 1 / ((k : ℝ) + 1)
  have hξ_gt (k : ℕ) : d < ξSeq k := by
    dsimp only [ξSeq]
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  have hξ_tendsto : Tendsto ξSeq atTop (𝓝 d) := by
    have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [ξSeq] using tendsto_const_nhds.add h0
  let g (ξ : ℝ) : ℝ :=
    ((incidenceCount M - m : ℕ) : ℝ) +
      ((M.rank Finset.univ : ℝ) - (1 + 2 * (incidenceCount M : ℝ)) * ξ) / (1 + ξ)
  have hg_cont : ContinuousAt g d := by
    refine continuousAt_const.add ?_
    refine ContinuousAt.div ?_ ?_ h1d.ne'
    · exact continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
    · exact continuousAt_const.add continuousAt_id
  have hg_le : g d ≤ AsymptoticStorageRate (circuitGraph M) :=
    le_of_tendsto (hg_cont.tendsto.comp hξ_tendsto)
      (Eventually.of_forall fun k => storageRate_ge_of_gt_entropyDistance M hM (hξ_gt k))
  have hD_eq : (circuitD M : ℝ) = ((incidenceCount M - m : ℕ) : ℝ) + (M.rank Finset.univ : ℝ) := by
    unfold circuitD
    push_cast
    rfl
  have halg : (circuitD M : ℝ) - g d =
      ((M.rank Finset.univ : ℝ) + 1 + 2 * (incidenceCount M : ℝ)) * d / (1 + d) := by
    rw [hD_eq]
    dsimp only [g]
    field_simp [h1d.ne']
    ring
  linarith

/-- Alias matching `IndexCoding.MainTheorem` coordination interface. -/
alias deficit_le_upper_sandwich := circuitD_sub_gamma_le

/-! ## Section 7: Full quantitative sandwich and exact threshold equivalence -/

/-- Parameterized full quantitative sandwich for any rate `β = (m + a) - γ`
satisfying the converse `d ≤ m (D - γ)`. -/
theorem quantitative_sandwich_of_converse {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced)
    {β : ℝ}
    (hβ : β = ((m + incidenceCount M : ℕ) : ℝ) - AsymptoticStorageRate (circuitGraph M))
    (hconv : M.entropyDistance ≤
      (m : ℝ) * ((circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M))) :
    M.entropyDistance / (m : ℝ) ≤ β - (circuitK M : ℝ) ∧
      β - (circuitK M : ℝ) = (circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M) ∧
      (circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M) ≤
        ((M.rank Finset.univ : ℝ) + 1 + 2 * (incidenceCount M : ℝ)) * M.entropyDistance /
          (1 + M.entropyDistance) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hM.pos
  have hkd : (circuitK M : ℝ) + (circuitD M : ℝ) = ((m + incidenceCount M : ℕ) : ℝ) := by
    exact_mod_cast circuitK_add_circuitD M hM
  have hdiff : β - (circuitK M : ℝ) = (circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M) := by
    linarith
  refine ⟨?_, hdiff, circuitD_sub_gamma_le M hM⟩
  rw [hdiff, div_le_iff₀ hm_pos, mul_comm]
  exact hconv

/-- Parameterized exact equivalence `β = k ↔ AlmostEntropic M`. -/
theorem beta_eq_circuitK_iff_almostEntropic_of_converse {m : ℕ} (M : FiniteMatroid m)
    (hM : M.Reduced) {β : ℝ}
    (hβ : β = ((m + incidenceCount M : ℕ) : ℝ) - AsymptoticStorageRate (circuitGraph M))
    (hγ_le : AsymptoticStorageRate (circuitGraph M) ≤ (circuitD M : ℝ))
    (hconv : M.entropyDistance ≤
      (m : ℝ) * ((circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M))) :
    β = (circuitK M : ℝ) ↔ AlmostEntropic M := by
  obtain ⟨hlo, hdiff, hhi⟩ := quantitative_sandwich_of_converse M hM hβ hconv
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hM.pos
  have hd_nn : 0 ≤ M.entropyDistance := M.entropyDistance_nonneg
  constructor
  · intro heq
    have h0 : M.entropyDistance / (m : ℝ) ≤ 0 := by linarith
    have hd_le : M.entropyDistance ≤ 0 := by
      rwa [div_le_iff₀ hm_pos, zero_mul] at h0
    exact le_antisymm hd_le hd_nn
  · intro hAE
    unfold AlmostEntropic at hAE
    rw [hAE, mul_zero, zero_div] at hhi
    linarith

/-- Unconditional lower bound `k ≤ β(I_M)` for every reduced finite matroid `M`. -/
theorem circuitK_le_broadcastRate {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced) :
    (circuitK M : ℝ) ≤ BroadcastRate (circuitGraph M) := by
  have hkd : (circuitK M : ℝ) + (circuitD M : ℝ) = ((m + incidenceCount M : ℕ) : ℝ) := by
    exact_mod_cast circuitK_add_circuitD M hM
  have hβ := broadcastRate_eq_sub_storageRate (circuitGraph M)
  have hγ := gamma_le_circuitD M hM
  linarith

/-- Unconditional lower bound `k ≤ β₀(I_M)` for every reduced finite matroid `M`. -/
theorem circuitK_le_zeroErrorBroadcastRate {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced) :
    (circuitK M : ℝ) ≤ ZeroErrorBroadcastRate (circuitGraph M) := by
  rw [zeroErrorBroadcastRate_eq_broadcastRate]
  exact circuitK_le_broadcastRate M hM

/-- **Full quantitative sandwich (Theorem 1 / eq. (4))**:
`d / m ≤ β(I_M) - k = D - γ(I_M) ≤ (r + 1 + 2a) d / (1 + d)`. -/
theorem quantitative_sandwich {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced) :
    M.entropyDistance / (m : ℝ) ≤ BroadcastRate (circuitGraph M) - (circuitK M : ℝ) ∧
      BroadcastRate (circuitGraph M) - (circuitK M : ℝ) =
        (circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M) ∧
      (circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M) ≤
        ((M.rank Finset.univ : ℝ) + 1 + 2 * (incidenceCount M : ℝ)) * M.entropyDistance /
          (1 + M.entropyDistance) :=
  quantitative_sandwich_of_converse M hM
    (broadcastRate_eq_sub_storageRate (circuitGraph M))
    (distance_le_mul_deficit M hM)

/-- Sharper quantitative sandwich with ground-nullity denominator `m - r`:
`d / (m - r) ≤ β(I_M) - k = D - γ(I_M) ≤ (r + 1 + 2a) d / (1 + d)`. -/
theorem quantitative_sandwich_nullity {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced) :
    M.entropyDistance / ((m : ℝ) - (M.rank Finset.univ : ℝ)) ≤
        BroadcastRate (circuitGraph M) - (circuitK M : ℝ) ∧
      BroadcastRate (circuitGraph M) - (circuitK M : ℝ) =
        (circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M) ∧
      (circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M) ≤
        ((M.rank Finset.univ : ℝ) + 1 + 2 * (incidenceCount M : ℝ)) * M.entropyDistance /
          (1 + M.entropyDistance) :=
  ⟨broadcastRate_nullity_lower_bound M hM,
    (broadcastRate_lower_sandwich M hM).2,
    circuitD_sub_gamma_le M hM⟩

/-- Full quantitative sandwich for the zero-error broadcast rate `β₀(I_M)`. -/
theorem zeroError_quantitative_sandwich {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced) :
    M.entropyDistance / (m : ℝ) ≤ ZeroErrorBroadcastRate (circuitGraph M) - (circuitK M : ℝ) ∧
      ZeroErrorBroadcastRate (circuitGraph M) - (circuitK M : ℝ) =
        (circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M) ∧
      (circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M) ≤
        ((M.rank Finset.univ : ℝ) + 1 + 2 * (incidenceCount M : ℝ)) * M.entropyDistance /
          (1 + M.entropyDistance) :=
  quantitative_sandwich_of_converse M hM
    (zeroErrorBroadcastRate_eq_sub_storageRate (circuitGraph M))
    (distance_le_mul_deficit M hM)

/-- **Exact storage-rate equivalence**: `γ(I_M) = D ↔ M` is almost entropic. -/
theorem gamma_eq_circuitD_iff_almostEntropic {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced) :
    AsymptoticStorageRate (circuitGraph M) = (circuitD M : ℝ) ↔ AlmostEntropic M := by
  have hβ := beta_eq_circuitK_iff_almostEntropic_of_converse M hM
    (broadcastRate_eq_sub_storageRate (circuitGraph M))
    (gamma_le_circuitD M hM)
    (distance_le_mul_deficit M hM)
  have hdiff := (broadcastRate_lower_sandwich M hM).2
  constructor
  · intro hγ
    exact hβ.mp (by linarith)
  · intro hAE
    have hBk := hβ.mpr hAE
    linarith

/-- **Exact broadcast-rate equivalence**: `β(I_M) = k ↔ M` is almost entropic. -/
theorem beta_eq_circuitK_iff_almostEntropic {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced) :
    BroadcastRate (circuitGraph M) = (circuitK M : ℝ) ↔ AlmostEntropic M :=
  beta_eq_circuitK_iff_almostEntropic_of_converse M hM
    (broadcastRate_eq_sub_storageRate (circuitGraph M))
    (gamma_le_circuitD M hM)
    (distance_le_mul_deficit M hM)

/-- **Exact zero-error broadcast-rate equivalence**: `β₀(I_M) = k ↔ M` is almost entropic. -/
theorem zeroErrorBeta_eq_circuitK_iff_almostEntropic {m : ℕ} (M : FiniteMatroid m)
    (hM : M.Reduced) :
    ZeroErrorBroadcastRate (circuitGraph M) = (circuitK M : ℝ) ↔ AlmostEntropic M := by
  rw [zeroErrorBroadcastRate_eq_broadcastRate]
  exact beta_eq_circuitK_iff_almostEntropic M hM

/-! ## Section 8: Trivial storage floor and sharpened balanced-binning sandwiches -/

/-- Setting all main symbols to zero and letting the `a - m` free XOR shares vary freely
always yields a storage set of size `2^{t(a - m)}`, hence `γ(I_M) ≥ a - m`. -/
theorem sub_le_gamma {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced) :
    ((incidenceCount M - m : ℕ) : ℝ) ≤ AsymptoticStorageRate (circuitGraph M) := by
  let 𝒵 : Finset (Fin m → Bits 1) := {fun _ _ => 0}
  have h𝒵_exact : ∀ z₁ ∈ 𝒵, ∀ z₂ ∈ 𝒵, ∀ p : Incidence M,
      (∀ j ∈ p.val.2.erase p.val.1, z₁ j = z₂ j) → z₁ p.val.1 = z₂ p.val.1 := by
    intro z₁ hz₁ z₂ hz₂ _ _
    rw [Finset.mem_singleton.mp hz₁, Finset.mem_singleton.mp hz₂]
  obtain ⟨S, hS_st, hS_card⟩ := exists_storageSet_of_exact_mains M hM 𝒵 h𝒵_exact
  have hcard : S.card = 2 ^ (incidenceCount M - m) := by
    simpa [𝒵] using hS_card
  have hmax : (2 : ℝ) ^ (incidenceCount M - m) ≤ (storageMax (circuitGraph M) 1 : ℝ) := by
    have hle : 2 ^ (incidenceCount M - m) ≤ storageMax (circuitGraph M) 1 :=
      hcard ▸ hS_st.card_le
    exact_mod_cast hle
  have hlog : ((incidenceCount M - m : ℕ) : ℝ) ≤
      Real.logb 2 (storageMax (circuitGraph M) 1) / (1 : ℕ) := by
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity : (0 : ℝ) < (2 : ℝ) ^ (incidenceCount M - m)) hmax
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
    simpa using h1
  exact hlog.trans (storageRate_le (circuitGraph M) Nat.one_pos)

/-- Unconditional upper bound `D - γ(I_M) ≤ r(E)` on the storage deficit. -/
theorem circuitD_sub_gamma_le_rank {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced) :
    (circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M) ≤ (M.rank Finset.univ : ℝ) := by
  have hD : (circuitD M : ℝ) = ((incidenceCount M - m : ℕ) : ℝ) + (M.rank Finset.univ : ℝ) := by
    unfold circuitD
    push_cast
    rfl
  linarith [sub_le_gamma M hM]

/-- Unconditional upper bound `β(I_M) ≤ 2 m`. -/
theorem broadcastRate_le_two_mul_groundSize {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced) :
    BroadcastRate (circuitGraph M) ≤ 2 * (m : ℝ) := by
  have hβ := broadcastRate_eq_sub_storageRate (circuitGraph M)
  have hle : m ≤ incidenceCount M := le_incidenceCount M hM
  have hsub : ((incidenceCount M - m : ℕ) : ℝ) = (incidenceCount M : ℝ) - (m : ℝ) :=
    Nat.cast_sub hle
  have hγ := sub_le_gamma M hM
  push_cast at hβ
  linarith

/-- Unconditional upper bound `β₀(I_M) ≤ 2 m`. -/
theorem zeroErrorBroadcastRate_le_two_mul_groundSize {m : ℕ} (M : FiniteMatroid m)
    (hM : M.Reduced) :
    ZeroErrorBroadcastRate (circuitGraph M) ≤ 2 * (m : ℝ) := by
  rw [zeroErrorBroadcastRate_eq_broadcastRate]
  exact broadcastRate_le_two_mul_groundSize M hM

/-- Element-level balanced random binning at blocklength `t = ⌈n (1 + ξ)⌉`:
for every `ξ > d`, `γ ≥ (a - m) + (r - (1 + 2 m) ξ) / (1 + ξ)`, replacing the
incidence count `a` by the ground size `m`. -/
theorem storageRate_ge_of_gt_entropyDistance_linear {m : ℕ} (M : FiniteMatroid m)
    (hM : M.Reduced) {ξ : ℝ} (hξ : M.entropyDistance < ξ) :
    ((incidenceCount M - m : ℕ) : ℝ) +
        ((M.rank Finset.univ : ℝ) - (1 + 2 * (m : ℝ)) * ξ) / (1 + ξ) ≤
      AsymptoticStorageRate (circuitGraph M) := by
  have hξ_pos : 0 < ξ := lt_of_le_of_lt M.entropyDistance_nonneg hξ
  exact storageRate_ge_of_balanced_slope M hM hξ (by linarith) (by linarith)

/-- **Linear-in-`m` upper sandwich (for all `d ≥ 0`)**:
`D - γ ≤ (r + 1 + 2 m) d / (1 + d)`, eliminating the potentially exponential circuit
incidence count `a = incidenceCount M` from the numerator. -/
theorem circuitD_sub_gamma_le_linear {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced) :
    (circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M) ≤
      ((M.rank Finset.univ : ℝ) + 1 + 2 * (m : ℝ)) * M.entropyDistance /
        (1 + M.entropyDistance) := by
  let d : ℝ := M.entropyDistance
  have hd : 0 ≤ d := M.entropyDistance_nonneg
  have h1d : (0 : ℝ) < 1 + d := by linarith
  let ξSeq (k : ℕ) : ℝ := d + 1 / ((k : ℝ) + 1)
  have hξ_gt (k : ℕ) : d < ξSeq k := by
    dsimp only [ξSeq]
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  have hξ_tendsto : Tendsto ξSeq atTop (𝓝 d) := by
    have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [ξSeq] using tendsto_const_nhds.add h0
  let g (ξ : ℝ) : ℝ :=
    ((incidenceCount M - m : ℕ) : ℝ) +
      ((M.rank Finset.univ : ℝ) - (1 + 2 * (m : ℝ)) * ξ) / (1 + ξ)
  have hg_cont : ContinuousAt g d := by
    refine continuousAt_const.add ?_
    refine ContinuousAt.div ?_ ?_ h1d.ne'
    · exact continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
    · exact continuousAt_const.add continuousAt_id
  have hg_le : g d ≤ AsymptoticStorageRate (circuitGraph M) :=
    le_of_tendsto (hg_cont.tendsto.comp hξ_tendsto)
      (Eventually.of_forall fun k => storageRate_ge_of_gt_entropyDistance_linear M hM (hξ_gt k))
  have hD_eq : (circuitD M : ℝ) = ((incidenceCount M - m : ℕ) : ℝ) + (M.rank Finset.univ : ℝ) := by
    unfold circuitD
    push_cast
    rfl
  have halg : (circuitD M : ℝ) - g d =
      ((M.rank Finset.univ : ℝ) + 1 + 2 * (m : ℝ)) * d / (1 + d) := by
    rw [hD_eq]
    dsimp only [g]
    field_simp [h1d.ne']
    ring
  linarith

/-- Minimum-slope balanced-bin achievability at blocklength `t = ⌈n (1 - ξ)⌉`:
for every `ξ` with `M.entropyDistance < ξ < 1`,
`γ ≥ (a - m) + (r - (1 + 2 m) ξ) / (1 - ξ)`.
The minimum admissible slope `α = 1 - ξ` maximizes `(r - (1 + 2 m) ξ) / α` over `α ≥ 1 - ξ`
in the nontrivial regime `(1 + 2 m) ξ ≤ r` (whereas for `(1 + 2 m) ξ ≥ r`, the rank floor
`γ ≥ a - m` dominates every admissible slope). -/
theorem storageRate_ge_of_gt_entropyDistance_balanced {m : ℕ} (M : FiniteMatroid m)
    (hM : M.Reduced) {ξ : ℝ} (hξ : M.entropyDistance < ξ) (hξ1 : ξ < 1) :
    ((incidenceCount M - m : ℕ) : ℝ) +
        ((M.rank Finset.univ : ℝ) - (1 + 2 * (m : ℝ)) * ξ) / (1 - ξ) ≤
      AsymptoticStorageRate (circuitGraph M) :=
  storageRate_ge_of_balanced_slope M hM hξ (by linarith) le_rfl

/-- **Minimum-slope balanced-bin upper sandwich (for `d < 1`)**:
`D - γ ≤ (k + 1) d / (1 - d)` where `k = circuitK M = 2 m - r`.
This improves on `circuitD_sub_gamma_le_linear` precisely in the nontrivial regime
`(1 + 2 m) d ≤ r`, where both bounds beat the trivial rank upper bound `D - γ ≤ r`. -/
theorem circuitD_sub_gamma_le_balanced {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced)
    (hd1 : M.entropyDistance < 1) :
    (circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M) ≤
      ((circuitK M : ℝ) + 1) * M.entropyDistance / (1 - M.entropyDistance) := by
  let d : ℝ := M.entropyDistance
  have h1d : (0 : ℝ) < 1 - d := sub_pos.mpr hd1
  let ξSeq (k : ℕ) : ℝ := d + (1 - d) / ((k : ℝ) + 2)
  have hξ_gt (k : ℕ) : d < ξSeq k := by
    dsimp only [ξSeq]
    have : (0 : ℝ) < (1 - d) / ((k : ℝ) + 2) := by positivity
    linarith
  have hξ_lt1 (k : ℕ) : ξSeq k < 1 := by
    dsimp only [ξSeq]
    have hden : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hdiv : (1 - d) / ((k : ℝ) + 2) < 1 - d := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  have hξ_tendsto : Tendsto ξSeq atTop (𝓝 d) := by
    have hden : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h0 : Tendsto (fun k : ℕ => (1 - d) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    simpa [ξSeq] using tendsto_const_nhds.add h0
  let g (ξ : ℝ) : ℝ :=
    ((incidenceCount M - m : ℕ) : ℝ) +
      ((M.rank Finset.univ : ℝ) - (1 + 2 * (m : ℝ)) * ξ) / (1 - ξ)
  have hg_cont : ContinuousAt g d := by
    refine continuousAt_const.add ?_
    refine ContinuousAt.div ?_ ?_ h1d.ne'
    · exact continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
    · exact continuousAt_const.sub continuousAt_id
  have hg_le : g d ≤ AsymptoticStorageRate (circuitGraph M) :=
    le_of_tendsto (hg_cont.tendsto.comp hξ_tendsto)
      (Eventually.of_forall fun k =>
        storageRate_ge_of_gt_entropyDistance_balanced M hM (hξ_gt k) (hξ_lt1 k))
  have hD_eq : (circuitD M : ℝ) = ((incidenceCount M - m : ℕ) : ℝ) + (M.rank Finset.univ : ℝ) := by
    unfold circuitD
    push_cast
    rfl
  have hK_eq : (circuitK M : ℝ) = 2 * (m : ℝ) - (M.rank Finset.univ : ℝ) := by
    have hr := rank_lt_groundSize M hM
    unfold circuitK
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have halg : (circuitD M : ℝ) - g d = ((circuitK M : ℝ) + 1) * d / (1 - d) := by
    rw [hD_eq, hK_eq]
    dsimp only [g]
    field_simp [h1d.ne']
    ring
  linarith

/-- **Unconditional balanced-bin distance lower bound (for all `d ≥ 0`)**:
`(β(I_M) - k) / (β(I_M) + 1) ≤ M.entropyDistance`. -/
theorem deficit_div_le_entropyDistance {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced) :
    (BroadcastRate (circuitGraph M) - (circuitK M : ℝ)) /
        (BroadcastRate (circuitGraph M) + 1) ≤
      M.entropyDistance := by
  have hk_pos : (0 : ℝ) < (circuitK M : ℝ) := Nat.cast_pos.mpr (circuitK_pos M hM)
  have hk_le : (circuitK M : ℝ) ≤ BroadcastRate (circuitGraph M) :=
    circuitK_le_broadcastRate M hM
  have hden_pos : (0 : ℝ) < BroadcastRate (circuitGraph M) + 1 := by linarith
  rw [div_le_iff₀ hden_pos]
  by_cases hd1 : M.entropyDistance < 1
  · have hbal := circuitD_sub_gamma_le_balanced M hM hd1
    rw [← (broadcastRate_lower_sandwich M hM).2] at hbal
    have h1d : (0 : ℝ) < 1 - M.entropyDistance := sub_pos.mpr hd1
    have hmul := (le_div_iff₀ h1d).mp hbal
    nlinarith
  · push Not at hd1
    nlinarith

/-- **Unconditional balanced-bin distance lower bound for zero-error rate `β₀(I_M)`**:
`(β₀(I_M) - k) / (β₀(I_M) + 1) ≤ M.entropyDistance`. -/
theorem zeroError_deficit_div_le_entropyDistance {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced) :
    (ZeroErrorBroadcastRate (circuitGraph M) - (circuitK M : ℝ)) /
        (ZeroErrorBroadcastRate (circuitGraph M) + 1) ≤
      M.entropyDistance := by
  rw [zeroErrorBroadcastRate_eq_broadcastRate]
  exact deficit_div_le_entropyDistance M hM

/-- Sharpened quantitative sandwich with ground-nullity lower bound and linear-in-`m` upper bound:
`d / (m - r) ≤ β(I_M) - k = D - γ(I_M) ≤ (r + 1 + 2 m) d / (1 + d)`. -/
theorem quantitative_sandwich_linear {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced) :
    M.entropyDistance / ((m : ℝ) - (M.rank Finset.univ : ℝ)) ≤
        BroadcastRate (circuitGraph M) - (circuitK M : ℝ) ∧
      BroadcastRate (circuitGraph M) - (circuitK M : ℝ) =
        (circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M) ∧
      (circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M) ≤
        ((M.rank Finset.univ : ℝ) + 1 + 2 * (m : ℝ)) * M.entropyDistance /
          (1 + M.entropyDistance) :=
  ⟨broadcastRate_nullity_lower_bound M hM,
    (broadcastRate_lower_sandwich M hM).2,
    circuitD_sub_gamma_le_linear M hM⟩

/-- Sharpened linear-in-`m` quantitative sandwich for the zero-error broadcast rate `β₀(I_M)`. -/
theorem zeroError_quantitative_sandwich_linear {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced) :
    M.entropyDistance / ((m : ℝ) - (M.rank Finset.univ : ℝ)) ≤
        ZeroErrorBroadcastRate (circuitGraph M) - (circuitK M : ℝ) ∧
      ZeroErrorBroadcastRate (circuitGraph M) - (circuitK M : ℝ) =
        (circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M) ∧
      (circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M) ≤
        ((M.rank Finset.univ : ℝ) + 1 + 2 * (m : ℝ)) * M.entropyDistance /
          (1 + M.entropyDistance) := by
  rw [zeroErrorBroadcastRate_eq_broadcastRate]
  exact quantitative_sandwich_linear M hM

/-- **Sharp two-sided quantitative sandwich (for all `d ≥ 0`)**:
`(β - k) / (β + 1) ≤ d ≤ (m - r) (β - k)`. -/
theorem sharp_quantitative_sandwich {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced) :
    (BroadcastRate (circuitGraph M) - (circuitK M : ℝ)) /
        (BroadcastRate (circuitGraph M) + 1) ≤ M.entropyDistance ∧
      M.entropyDistance ≤
        ((m : ℝ) - (M.rank Finset.univ : ℝ)) *
          (BroadcastRate (circuitGraph M) - (circuitK M : ℝ)) := by
  refine ⟨deficit_div_le_entropyDistance M hM, ?_⟩
  rw [(broadcastRate_lower_sandwich M hM).2]
  exact distance_le_nullity_mul_deficit M hM

/-- Sharp two-sided quantitative sandwich for the zero-error broadcast rate `β₀(I_M)`. -/
theorem zeroError_sharp_quantitative_sandwich {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced) :
    (ZeroErrorBroadcastRate (circuitGraph M) - (circuitK M : ℝ)) /
        (ZeroErrorBroadcastRate (circuitGraph M) + 1) ≤ M.entropyDistance ∧
      M.entropyDistance ≤
        ((m : ℝ) - (M.rank Finset.univ : ℝ)) *
          (ZeroErrorBroadcastRate (circuitGraph M) - (circuitK M : ℝ)) := by
  rw [zeroErrorBroadcastRate_eq_broadcastRate]
  exact sharp_quantitative_sandwich M hM

/-- **Independent-cover sharpened quantitative sandwich**: if `M` is covered by `q + 1`
independent sets, then `(β - k) / (β + 1) ≤ d ≤ q (β - k)`. -/
theorem quantitative_sandwich_cover {m q : ℕ} (M : FiniteMatroid m) (hM : M.Reduced)
    (F : Fin (q + 1) → Finset (Fin m)) (hF : ∀ i, M.Indep (F i))
    (hcover : ∀ e, ∃ i, e ∈ F i) :
    (BroadcastRate (circuitGraph M) - (circuitK M : ℝ)) /
        (BroadcastRate (circuitGraph M) + 1) ≤ M.entropyDistance ∧
      M.entropyDistance ≤
        (q : ℝ) * (BroadcastRate (circuitGraph M) - (circuitK M : ℝ)) := by
  refine ⟨deficit_div_le_entropyDistance M hM, ?_⟩
  rw [(broadcastRate_lower_sandwich M hM).2]
  exact distance_le_cover_mul_deficit M hM F hF hcover

/-- Independent-cover sharpened quantitative sandwich for the zero-error broadcast rate `β₀(I_M)`. -/
theorem zeroError_quantitative_sandwich_cover {m q : ℕ} (M : FiniteMatroid m) (hM : M.Reduced)
    (F : Fin (q + 1) → Finset (Fin m)) (hF : ∀ i, M.Indep (F i))
    (hcover : ∀ e, ∃ i, e ∈ F i) :
    (ZeroErrorBroadcastRate (circuitGraph M) - (circuitK M : ℝ)) /
        (ZeroErrorBroadcastRate (circuitGraph M) + 1) ≤ M.entropyDistance ∧
      M.entropyDistance ≤
        (q : ℝ) * (ZeroErrorBroadcastRate (circuitGraph M) - (circuitK M : ℝ)) := by
  rw [zeroErrorBroadcastRate_eq_broadcastRate]
  exact quantitative_sandwich_cover M hM F hF hcover

/-- In the nontrivial positive-numerator regime `(1 + 2 m) ξ ≤ r`, the minimum admissible
slope `α = 1 - ξ` maximizes the balanced-binning rate `(r - (1 + 2 m) ξ) / α` over all
`α ≥ 1 - ξ`. -/
theorem balanced_slope_le_min_slope {m : ℕ} (M : FiniteMatroid m) {ξ α : ℝ}
    (hξ1 : ξ < 1) (hα : 1 - ξ ≤ α)
    (hnum : (1 + 2 * (m : ℝ)) * ξ ≤ (M.rank Finset.univ : ℝ)) :
    ((M.rank Finset.univ : ℝ) - (1 + 2 * (m : ℝ)) * ξ) / α ≤
      ((M.rank Finset.univ : ℝ) - (1 + 2 * (m : ℝ)) * ξ) / (1 - ξ) :=
  div_le_div_of_nonneg_left (sub_nonneg.mpr hnum) (sub_pos.mpr hξ1) hα

/-- Exact regime comparison between the minimum-slope balanced bound `(k + 1) d / (1 - d)` and
the linear-in-`m` bound `(r + 1 + 2 m) d / (1 + d)` for `0 ≤ d < 1`: they cross at the exact
rank threshold `(1 + 2 m) d = r`. -/
theorem balanced_upper_le_linear_iff {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced)
    {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) :
    ((circuitK M : ℝ) + 1) * d / (1 - d) ≤
        ((M.rank Finset.univ : ℝ) + 1 + 2 * (m : ℝ)) * d / (1 + d) ↔
      (1 + 2 * (m : ℝ)) * d ≤ (M.rank Finset.univ : ℝ) := by
  have hk_eq : (circuitK M : ℝ) = 2 * (m : ℝ) - (M.rank Finset.univ : ℝ) := by
    have hrm : M.rank Finset.univ ≤ 2 * m := by
      have := rank_lt_groundSize M hM; omega
    unfold circuitK
    rw [Nat.cast_sub hrm, Nat.cast_mul, Nat.cast_ofNat]
  have h1m : (0 : ℝ) < 1 - d := sub_pos.mpr hd1
  have h1p : (0 : ℝ) < 1 + d := by linarith
  rw [div_le_div_iff₀ h1m h1p, hk_eq]
  have hdiff :
      (2 * (m : ℝ) - (M.rank Finset.univ : ℝ) + 1) * d * (1 + d) -
        ((M.rank Finset.univ : ℝ) + 1 + 2 * (m : ℝ)) * d * (1 - d) =
      2 * d * ((1 + 2 * (m : ℝ)) * d - (M.rank Finset.univ : ℝ)) := by ring
  constructor
  · intro h
    rcases eq_or_lt_of_le hd0 with rfl | hdpos
    · have : (0 : ℝ) ≤ (M.rank Finset.univ : ℝ) := Nat.cast_nonneg _
      linarith
    · have hle : 2 * d * ((1 + 2 * (m : ℝ)) * d - (M.rank Finset.univ : ℝ)) ≤ 0 := by linarith
      nlinarith
  · intro h
    have hle : 2 * d * ((1 + 2 * (m : ℝ)) * d - (M.rank Finset.univ : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr h)
    linarith

/-- Exact comparison of the minimum-slope balanced bound `(k + 1) d / (1 - d)` against the
trivial rank upper bound `r` for `0 ≤ d < 1`. -/
theorem balanced_upper_le_rank_iff {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced)
    {d : ℝ} (hd1 : d < 1) :
    ((circuitK M : ℝ) + 1) * d / (1 - d) ≤ (M.rank Finset.univ : ℝ) ↔
      (1 + 2 * (m : ℝ)) * d ≤ (M.rank Finset.univ : ℝ) := by
  have hk_eq : (circuitK M : ℝ) = 2 * (m : ℝ) - (M.rank Finset.univ : ℝ) := by
    have hrm : M.rank Finset.univ ≤ 2 * m := by
      have := rank_lt_groundSize M hM; omega
    unfold circuitK
    rw [Nat.cast_sub hrm, Nat.cast_mul, Nat.cast_ofNat]
  rw [div_le_iff₀ (sub_pos.mpr hd1), hk_eq]
  constructor <;> intro h <;> linarith

/-- Exact comparison of the linear-in-`m` bound `(r + 1 + 2 m) d / (1 + d)` against the
trivial rank upper bound `r` for `0 ≤ d`. -/
theorem linear_upper_le_rank_iff {m : ℕ} (M : FiniteMatroid m) {d : ℝ} (hd0 : 0 ≤ d) :
    ((M.rank Finset.univ : ℝ) + 1 + 2 * (m : ℝ)) * d / (1 + d) ≤ (M.rank Finset.univ : ℝ) ↔
      (1 + 2 * (m : ℝ)) * d ≤ (M.rank Finset.univ : ℝ) := by
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 + d)]
  constructor <;> intro h <;> linarith

/-- Piecewise `min`-with-rank linear upper envelope (unconditional for all `d ≥ 0`). -/
theorem circuitD_sub_gamma_le_min_rank_linear {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced) :
    (circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M) ≤
      min (M.rank Finset.univ : ℝ)
        (((M.rank Finset.univ : ℝ) + 1 + 2 * (m : ℝ)) * M.entropyDistance /
          (1 + M.entropyDistance)) :=
  le_min (circuitD_sub_gamma_le_rank M hM) (circuitD_sub_gamma_le_linear M hM)

/-- Piecewise `min`-with-rank minimum-slope balanced upper envelope (for `d < 1`), dominating
`circuitD_sub_gamma_le_min_rank_linear` across all `d < 1`. -/
theorem circuitD_sub_gamma_le_min_rank_balanced {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced)
    (hd1 : M.entropyDistance < 1) :
    (circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M) ≤
      min (M.rank Finset.univ : ℝ)
        (((circuitK M : ℝ) + 1) * M.entropyDistance / (1 - M.entropyDistance)) :=
  le_min (circuitD_sub_gamma_le_rank M hM) (circuitD_sub_gamma_le_balanced M hM hd1)

/-! ## Section 9: Groupcast–unicast storage equivalence, exact 1-bit lift, and success exponent -/

/-- **XOR share-splitting lift**: every main-only `CircuitStorageSet` lifts via `Fin 2`
share splitting to a `StorageSet (circuitGraph M)` of exact cardinality
`Z.card * 2 ^ (t * (incidenceCount M - m))`. -/
theorem CircuitStorageSet.exists_storageSet_xor {m t : ℕ} {M : FiniteMatroid m}
    (hM : M.Reduced) {Z : Finset (Tuples m t)} (hZ : CircuitStorageSet M Z) :
    ∃ S : Finset (Tuples (m + incidenceCount M) t),
      StorageSet (circuitGraph M) S ∧
        S.card = Z.card * 2 ^ (t * (incidenceCount M - m)) :=
  exists_storageSet_of_exact_mains M hM Z hZ

/-- Largest cardinality of a main-only (groupcast) `CircuitStorageSet M` at blocklength `t`. -/
def circuitStorageMax {m : ℕ} (M : FiniteMatroid m) (t : ℕ) : ℕ :=
  (Finset.univ.filter (CircuitStorageSet M (t := t))).sup Finset.card

theorem CircuitStorageSet.card_le {m t : ℕ} {M : FiniteMatroid m} {Z : Finset (Tuples m t)}
    (h : CircuitStorageSet M Z) : Z.card ≤ circuitStorageMax M t :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

theorem exists_circuitStorageMax {m : ℕ} (M : FiniteMatroid m) (t : ℕ) :
    ∃ Z : Finset (Tuples m t), CircuitStorageSet M Z ∧ Z.card = circuitStorageMax M t := by
  let F := Finset.univ.filter (CircuitStorageSet M (t := t))
  have hF : F.Nonempty := ⟨∅, by simp [F, CircuitStorageSet]⟩
  obtain ⟨Z, hZ, h⟩ := F.exists_mem_eq_sup hF Finset.card
  exact ⟨Z, (Finset.mem_filter.mp hZ).2, h.symm⟩

theorem circuitStorageMax_pos {m : ℕ} (M : FiniteMatroid m) (t : ℕ) :
    0 < circuitStorageMax M t := by
  have h : CircuitStorageSet M ({0} : Finset (Tuples m t)) := by
    intro x hx y hy _ _
    rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
  exact lt_of_lt_of_le (by simp) h.card_le

/-- Every main-only circuit storage set has size at most `2 ^ (t * r(M))`, since any basis
of `M` determines all coordinates. -/
theorem circuitStorageMax_le_pow_rank {m : ℕ} (M : FiniteMatroid m) (t : ℕ) :
    circuitStorageMax M t ≤ 2 ^ (t * M.rank Finset.univ) := by
  obtain ⟨Z, hZ, hcard⟩ := exists_circuitStorageMax M t
  obtain ⟨B, -, hBind, hBcard⟩ := M.exists_basis_subset Finset.univ
  have hdet := hZ.basis_determines hBind (Finset.subset_univ B) hBcard
  have hinj : Set.InjOn (fun x : Tuples m t => B.restrict x) (Z : Set (Tuples m t)) := by
    intro x hx y hy hxy
    funext e
    exact hdet x hx y hy (fun j hj => congrFun hxy ⟨j, hj⟩) e (Finset.mem_univ e)
  have hc := (Finset.card_image_of_injOn hinj).symm.trans_le
    (Z.image (fun x : Tuples m t => B.restrict x)).card_le_univ
  rw [Fintype.card_fun, card_bits, Fintype.card_coe, hBcard, ← pow_mul, hcard] at hc
  exact hc

/-- Cartesian product of two `CircuitStorageSet`s across blocklengths `t` and `u`. -/
theorem CircuitStorageSet.cartesian_product {m t u : ℕ} {M : FiniteMatroid m}
    {Z₁ : Finset (Tuples m t)} {Z₂ : Finset (Tuples m u)}
    (h₁ : CircuitStorageSet M Z₁) (h₂ : CircuitStorageSet M Z₂) :
    ∃ Z : Finset (Tuples m (t + u)),
      CircuitStorageSet M Z ∧ Z.card = Z₁.card * Z₂.card := by
  let cat (xy : Tuples m t × Tuples m u) : Tuples m (t + u) :=
    fun e k => Fin.addCases (xy.1 e) (xy.2 e) k
  have hinj : Function.Injective cat := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
    refine Prod.ext (funext fun e => funext fun k => ?_) (funext fun e => funext fun k => ?_)
    · simpa [cat] using congrFun (congrFun h e) (Fin.castAdd u k)
    · simpa [cat] using congrFun (congrFun h e) (Fin.natAdd t k)
  refine ⟨(Z₁ ×ˢ Z₂).image cat, ?_, ?_⟩
  · intro x hx y hy p hxy
    obtain ⟨⟨x₁, x₂⟩, hx', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨y₁, y₂⟩, hy', rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hx₁, hx₂⟩ := Finset.mem_product.mp hx'
    obtain ⟨hy₁, hy₂⟩ := Finset.mem_product.mp hy'
    have hagree₁ : Agrees x₁ y₁ (p.val.2.erase p.val.1) := fun j hj => by
      funext k
      simpa [cat] using congrFun (hxy j hj) (Fin.castAdd u k)
    have hagree₂ : Agrees x₂ y₂ (p.val.2.erase p.val.1) := fun j hj => by
      funext k
      simpa [cat] using congrFun (hxy j hj) (Fin.natAdd t k)
    have heq₁ := h₁ x₁ hx₁ y₁ hy₁ p hagree₁
    have heq₂ := h₂ x₂ hx₂ y₂ hy₂ p hagree₂
    funext k
    exact Fin.addCases (fun i => by simpa [cat] using congrFun heq₁ i)
      (fun i => by simpa [cat] using congrFun heq₂ i) k
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_product]

theorem circuitStorageMax_mul_le {m : ℕ} (M : FiniteMatroid m) (t u : ℕ) :
    circuitStorageMax M t * circuitStorageMax M u ≤ circuitStorageMax M (t + u) := by
  obtain ⟨Z₁, h₁, hc₁⟩ := exists_circuitStorageMax M t
  obtain ⟨Z₂, h₂, hc₂⟩ := exists_circuitStorageMax M u
  obtain ⟨Z, hZ, hcZ⟩ := h₁.cartesian_product h₂
  rw [← hc₁, ← hc₂, ← hcZ]
  exact hZ.card_le

/-- Asymptotic groupcast (main-only) storage rate `γ_G(M)`, in bits per message bit. -/
def CircuitAsymptoticStorageRate {m : ℕ} (M : FiniteMatroid m) : ℝ :=
  sSup {r : ℝ | ∃ t : ℕ, 0 < t ∧ r = Real.logb 2 (circuitStorageMax M t) / t}

theorem circuitStorageRate_le {m : ℕ} (M : FiniteMatroid m) {t : ℕ} (ht : 0 < t) :
    Real.logb 2 (circuitStorageMax M t) / t ≤ CircuitAsymptoticStorageRate M := by
  refine le_csSup ?_ ⟨t, ht, rfl⟩
  refine ⟨(M.rank Finset.univ : ℝ), ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  apply (div_le_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n)).mpr
  have h : (circuitStorageMax M n : ℝ) ≤ 2 ^ (n * M.rank Finset.univ) := by
    exact_mod_cast circuitStorageMax_le_pow_rank M n
  refine (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (Nat.cast_pos.mpr (circuitStorageMax_pos M n)) h).trans ?_
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_mul, mul_comm]

theorem circuitAsymptoticStorageRate_le {m : ℕ} (M : FiniteMatroid m) {r : ℝ}
    (h : ∀ t : ℕ, 0 < t → Real.logb 2 (circuitStorageMax M t) / t ≤ r) :
    CircuitAsymptoticStorageRate M ≤ r := by
  refine csSup_le ⟨_, 1, Nat.one_pos, rfl⟩ ?_
  rintro _ ⟨n, hn, rfl⟩
  exact h n hn

theorem circuitAsymptoticStorageRate_le_rank {m : ℕ} (M : FiniteMatroid m) :
    CircuitAsymptoticStorageRate M ≤ (M.rank Finset.univ : ℝ) := by
  refine circuitAsymptoticStorageRate_le M fun t ht => ?_
  apply (div_le_iff₀ (Nat.cast_pos.mpr ht : (0 : ℝ) < t)).mpr
  have h : (circuitStorageMax M t : ℝ) ≤ 2 ^ (t * M.rank Finset.univ) := by
    exact_mod_cast circuitStorageMax_le_pow_rank M t
  refine (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (Nat.cast_pos.mpr (circuitStorageMax_pos M t)) h).trans ?_
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_mul, mul_comm]

/-- Finite-blocklength lower lift bound: XOR share splitting gives
`2 ^ (t * (a - m)) * A_t(G_M) ≤ A_t(U_M)`. -/
theorem mul_circuitStorageMax_le_storageMax {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced)
    (t : ℕ) :
    2 ^ (t * (incidenceCount M - m)) * circuitStorageMax M t ≤
      storageMax (circuitGraph M) t := by
  obtain ⟨Z, hZ, hZcard⟩ := exists_circuitStorageMax M t
  obtain ⟨S, hS, hScard⟩ := hZ.exists_storageSet_xor hM
  rw [← hZcard, mul_comm, ← hScard]
  exact hS.card_le

/-- Finite-blocklength upper lift bound: exact bundle thinning (`StorageSet.exists_circuit_mains`)
gives `A_t(U_M) ≤ (∏ e, d_e) * 2 ^ (t * (a - m)) * A_t(G_M)`. -/
theorem storageMax_le_prod_bundle_mul_circuitStorageMax {m : ℕ} (M : FiniteMatroid m)
    (hM : M.Reduced) (t : ℕ) :
    storageMax (circuitGraph M) t ≤
      (∏ e, (bundle M e).card) * 2 ^ (t * (incidenceCount M - m)) * circuitStorageMax M t := by
  obtain ⟨S, hS, hScard⟩ := exists_storageMax (circuitGraph M) t
  obtain ⟨Z, -, hZ, hle⟩ := hS.exists_circuit_mains hM
  rw [← hScard]
  exact hle.trans (Nat.mul_le_mul_left _ hZ.card_le)

/-- **Exact one-bit converse (opposite-ends bundle labeling)**: at blocklength `t = 1`,
every single-unicast `StorageSet (circuitGraph M)` has cardinality at most
`2 ^ (a - m) * circuitStorageMax M 1` with NO bundle-degree overhead factor. -/
theorem StorageSet.card_le_one_bit {m : ℕ} {M : FiniteMatroid m}
    {S : Finset (Tuples (m + incidenceCount M) 1)}
    (hS : StorageSet (circuitGraph M) S) (hM : M.Reduced) :
    S.card ≤ 2 ^ (incidenceCount M - m) * circuitStorageMax M 1 := by
  let K (e : Fin m) : ℕ := 2 ^ ((bundle M e).card - 1)
  have hK_pos (e : Fin m) : 0 < K e := Nat.pos_of_ne_zero (by positivity)
  have hprod_K : ∏ e : Fin m, K e = 2 ^ (incidenceCount M - m) := by
    simp only [K, Finset.prod_pow_eq_pow_sum, sum_card_bundle_sub_one M hM]
  let mainVec (x : Tuples (m + incidenceCount M) 1) : Tuples m 1 := fun j => x (main M j)
  let restVec (e : Fin m) (x : Tuples (m + incidenceCount M) 1) :
      ↥((Finset.univ : Finset (Fin m)).erase e) → Bits 1 :=
    fun j => x (main M j.val)
  let bundleVec (e : Fin m) (x : Tuples (m + incidenceCount M) 1) :
      ↥(bundle M e) → Bits 1 :=
    (bundle M e).restrict x
  let W (e : Fin m) (r : ↥((Finset.univ : Finset (Fin m)).erase e) → Bits 1) (b : Fin 2) :
      Finset (↥(bundle M e) → Bits 1) :=
    (S.filter (fun x => restVec e x = r ∧ x (main M e) 0 = b)).image (bundleVec e)
  -- Opposite main-bit slices of bundle words are disjoint because `bundle M e` determines `main M e`.
  have hW_disj (e : Fin m) (r₀ r₁ : ↥((Finset.univ : Finset (Fin m)).erase e) → Bits 1) :
      Disjoint (W e r₀ 0) (W e r₁ 1) := by
    rw [Finset.disjoint_left]
    intro w hw₀ hw₁
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw₀
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hw₁
    obtain ⟨hxS, -, hx0⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyS, -, hy1⟩ := Finset.mem_filter.mp hy
    have hmain : x (main M e) = y (main M e) := by
      apply hS x hxS y hyS (main M e)
      rw [side_main]
      intro s hs
      exact (congrFun hxy ⟨s, hs⟩).symm
    have : (0 : Fin 2) = 1 := by
      rw [← hx0, ← hy1, hmain]
    exact absurd this (by decide)
  -- Compatible slices across any circuit incidence `p = (e, C)` satisfy `|W₀| + |W₁| ≤ K e`.
  have hW_sum_le (p : Incidence M)
      (r₀ r₁ : ↥((Finset.univ : Finset (Fin m)).erase p.val.1) → Bits 1)
      (hcompat : ∀ j (hj : j ∈ p.val.2.erase p.val.1),
        r₀ ⟨j, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ j⟩⟩ =
          r₁ ⟨j, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ j⟩⟩) :
      (W p.val.1 r₀ 0).card + (W p.val.1 r₁ 1).card ≤ K p.val.1 := by
    rw [← Finset.card_union_of_disjoint (hW_disj p.val.1 r₀ r₁)]
    let e := p.val.1
    let drop : (↥(bundle M e) → Bits 1) → (↥(siblings M p) → Bits 1) :=
      fun w s => w ⟨s.val, (Finset.mem_erase.mp s.property).2⟩
    have hinj : Set.InjOn drop ↑(W e r₀ 0 ∪ W e r₁ 1) := by
      intro w₁ hw₁ w₂ hw₂ hdrop
      have hsrc (w : ↥(bundle M e) → Bits 1) (hw : w ∈ W e r₀ 0 ∪ W e r₁ 1) :
          ∃ x ∈ S, bundleVec e x = w ∧
            ∀ j (hj : j ∈ p.val.2.erase e),
              x (main M j) =
                r₀ ⟨j, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ j⟩⟩ := by
        rcases Finset.mem_union.mp hw with h0 | h1
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h0
          obtain ⟨hxS, hxr, -⟩ := Finset.mem_filter.mp hx
          exact ⟨x, hxS, rfl, fun j hj => by
            simpa [restVec] using congrFun hxr
              ⟨j, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ j⟩⟩⟩
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨hxS, hxr, -⟩ := Finset.mem_filter.mp hx
          refine ⟨x, hxS, rfl, fun j hj => ?_⟩
          have hx1 : x (main M j) =
              r₁ ⟨j, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ j⟩⟩ := by
            simpa [restVec] using congrFun hxr
              ⟨j, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ j⟩⟩
          exact hx1.trans (hcompat j hj).symm
      obtain ⟨x₁, hx₁S, rfl, hx₁C⟩ := hsrc w₁ hw₁
      obtain ⟨x₂, hx₂S, rfl, hx₂C⟩ := hsrc w₂ hw₂
      funext s
      change x₁ s.val = x₂ s.val
      by_cases hs : s.val = share M p
      · rw [hs]
        apply hS x₁ hx₁S x₂ hx₂S (share M p)
        rw [side_share]
        intro v hv
        rcases Finset.mem_union.mp hv with hsib | hmain
        · exact congrFun hdrop ⟨v, hsib⟩
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hmain
          exact (hx₁C j hj).trans (hx₂C j hj).symm
      · exact congrFun hdrop ⟨s.val, Finset.mem_erase.mpr ⟨hs, s.property⟩⟩
    have hc := (Finset.card_image_of_injOn hinj).symm.trans_le
      ((W e r₀ 0 ∪ W e r₁ 1).image drop).card_le_univ
    have hsp : share M p ∈ bundle M e := (mem_bundle M).mpr rfl
    rw [Fintype.card_fun, card_bits, Fintype.card_coe, siblings,
      Finset.card_erase_of_mem hsp, pow_one] at hc
    exact hc
  -- Every single slice has cardinality at most `K e`.
  have hW_le_K (e : Fin m) (r : ↥((Finset.univ : Finset (Fin m)).erase e) → Bits 1) (b : Fin 2) :
      (W e r b).card ≤ K e := by
    obtain ⟨C, hC, heC⟩ := hM.incident e
    let p : Incidence M := ⟨(e, C), (mem_incidences M).mpr ⟨hC, heC⟩⟩
    have hsum := hW_sum_le p r r (fun _ _ => rfl)
    fin_cases b
    · exact le_trans (Nat.le_add_right _ _) hsum
    · exact le_trans (Nat.le_add_left _ _) hsum
  -- Position of `bundleVec e x` inside its slice `W e (restVec e x) (x (main M e) 0)`.
  have hmem_W (x : ↥S) (e : Fin m) :
      bundleVec e x.val ∈ W e (restVec e x.val) (x.val (main M e) 0) :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨x.property, rfl, rfl⟩)
  let pos (x : ↥S) (e : Fin m) : ℕ :=
    ((W e (restVec e x.val) (x.val (main M e) 0)).equivFin
      ⟨bundleVec e x.val, hmem_W x e⟩).val
  have hpos_lt_card (x : ↥S) (e : Fin m) :
      pos x e < (W e (restVec e x.val) (x.val (main M e) 0)).card :=
    ((W e (restVec e x.val) (x.val (main M e) 0)).equivFin
      ⟨bundleVec e x.val, hmem_W x e⟩).isLt
  have hpos_lt_K (x : ↥S) (e : Fin m) : pos x e < K e :=
    lt_of_lt_of_le (hpos_lt_card x e) (hW_le_K e _ _)
  -- Opposite-ends label: increasing from `0` when bit = `0`, decreasing from `K e - 1` when bit = `1`.
  let label (x : ↥S) (e : Fin m) : Fin (K e) :=
    if x.val (main M e) 0 = 0 then
      ⟨pos x e, hpos_lt_K x e⟩
    else
      ⟨K e - 1 - pos x e, by have := hK_pos e; omega⟩
  -- `(mainVec x, label x)` is injective on `S`.
  have hpair_inj : Function.Injective (fun x : ↥S => (mainVec x.val, label x)) := by
    intro x y hxy
    have hmain : mainVec x.val = mainVec y.val := congrArg Prod.fst hxy
    have hlab : label x = label y := congrArg Prod.snd hxy
    have hbundle (e : Fin m) : bundleVec e x.val = bundleVec e y.val := by
      have hrest : restVec e x.val = restVec e y.val := by
        funext j; exact congrFun hmain j.val
      have hbit : x.val (main M e) 0 = y.val (main M e) 0 := by
        simpa [mainVec] using congrFun (congrFun hmain e) 0
      have hlval : (label x e).val = (label y e).val := congrArg Fin.val (congrFun hlab e)
      have hposeq : pos x e = pos y e := by
        dsimp [label] at hlval
        rw [hbit] at hlval
        split_ifs at hlval with hb
        · exact hlval
        · dsimp only at hlval
          have hxK := hpos_lt_K x e
          have hyK := hpos_lt_K y e
          omega
      have heqW : ∀ {r₁ r₂} {b₁ b₂} (_ : r₁ = r₂) (_ : b₁ = b₂)
          {w₁ : ↥(W e r₁ b₁)} {w₂ : ↥(W e r₂ b₂)},
          ((W e r₁ b₁).equivFin w₁).val = ((W e r₂ b₂).equivFin w₂).val → w₁.val = w₂.val := by
        rintro r _ b _ rfl rfl w₁ w₂ h
        exact congrArg Subtype.val ((W e r b).equivFin.injective (Fin.ext h))
      exact heqW hrest hbit hposeq
    apply Subtype.ext
    funext i
    rcases vertex_cases M i with ⟨e, rfl⟩ | ⟨p, rfl⟩
    · exact congrFun hmain e
    · exact congrFun (hbundle p.val.1) ⟨share M p, (mem_bundle M).mpr rfl⟩
  -- Every label fiber projects to a main-only `CircuitStorageSet M`.
  have hfiber_circuit (ℓ : (e : Fin m) → Fin (K e)) :
      CircuitStorageSet M
        ((Finset.univ.filter (fun x : ↥S => label x = ℓ)).image (fun x => mainVec x.val)) := by
    intro z₁ hz₁ z₂ hz₂ p hagree
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz₁
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz₂
    have hxl : label x = ℓ := (Finset.mem_filter.mp hx).2
    have hyl : label y = ℓ := (Finset.mem_filter.mp hy).2
    let e := p.val.1
    funext k
    fin_cases k
    change x.val (main M e) 0 = y.val (main M e) 0
    have hconflict (u v : ↥S) (hul : label u = ℓ) (hvl : label v = ℓ)
        (hu0 : u.val (main M e) 0 = 0) (hv1 : v.val (main M e) 0 = 1)
        (hag : Agrees (mainVec u.val) (mainVec v.val) (p.val.2.erase e)) : False := by
      have hcompat : ∀ j (hj : j ∈ p.val.2.erase e),
          restVec e u.val
              ⟨j, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ j⟩⟩ =
            restVec e v.val
              ⟨j, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ j⟩⟩ :=
        fun j hj => hag j hj
      have hsum : (W e (restVec e u.val) 0).card + (W e (restVec e v.val) 1).card ≤ K e :=
        hW_sum_le p (restVec e u.val) (restVec e v.val) hcompat
      have hlu : (ℓ e).val = pos u e := by
        have := congrArg Fin.val (congrFun hul e)
        simpa [label, hu0] using this.symm
      have hlv : (ℓ e).val = K e - 1 - pos v e := by
        have hv0 : v.val (main M e) 0 ≠ 0 := by rw [hv1]; decide
        have := congrArg Fin.val (congrFun hvl e)
        simpa [label, hv0] using this.symm
      have hu_lt : pos u e < (W e (restVec e u.val) 0).card := by
        simpa [hu0] using hpos_lt_card u e
      have hv_lt : pos v e < (W e (restVec e v.val) 1).card := by
        simpa [hv1] using hpos_lt_card v e
      have hv_K : pos v e < K e := hpos_lt_K v e
      omega
    have hfin2 : ∀ b : Fin 2, b = 0 ∨ b = 1 := fun b => by fin_cases b <;> simp
    rcases hfin2 (x.val (main M e) 0) with hx0 | hx1 <;>
      rcases hfin2 (y.val (main M e) 0) with hy0 | hy1
    · rw [hx0, hy0]
    · exact False.elim (hconflict x y hxl hyl hx0 hy1 hagree)
    · exact False.elim (hconflict y x hyl hxl hy0 hx1 (fun j hj => (hagree j hj).symm))
    · rw [hx1, hy1]
  -- Sum the cardinalities of the label fibers.
  calc
    S.card = (Finset.univ : Finset ↥S).card := by simp
    _ = ∑ ℓ : ((e : Fin m) → Fin (K e)),
          (Finset.univ.filter (fun x : ↥S => label x = ℓ)).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := label) (fun _ _ => Finset.mem_univ _)]
    _ ≤ ∑ _ℓ : ((e : Fin m) → Fin (K e)), circuitStorageMax M 1 := by
        refine Finset.sum_le_sum fun ℓ _ => ?_
        have hinjℓ : Set.InjOn (fun x : ↥S => mainVec x.val)
            ↑(Finset.univ.filter (fun x : ↥S => label x = ℓ)) := by
          intro x hx y hy hxy
          exact hpair_inj (Prod.ext hxy
            ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm))
        rw [← Finset.card_image_of_injOn hinjℓ]
        exact (hfiber_circuit ℓ).card_le
    _ = 2 ^ (incidenceCount M - m) * circuitStorageMax M 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, smul_eq_mul]
        simp only [Fintype.card_fin, hprod_K]

/-- **Exact one-bit unicast–groupcast storage identity**:
`storageMax (circuitGraph M) 1 = 2 ^ (a - m) * circuitStorageMax M 1`. -/
theorem storageMax_one_eq_mul_circuitStorageMax_one {m : ℕ} (M : FiniteMatroid m)
    (hM : M.Reduced) :
    storageMax (circuitGraph M) 1 = 2 ^ (incidenceCount M - m) * circuitStorageMax M 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS, hcard⟩ := exists_storageMax (circuitGraph M) 1
    rw [← hcard]
    exact hS.card_le_one_bit hM
  · simpa only [one_mul] using mul_circuitStorageMax_le_storageMax M hM 1

/-- **Exact asymptotic unicast–groupcast storage equivalence**:
`γ(I_M) = (a - m) + γ_G(M)`. -/
theorem asymptoticStorageRate_eq_add_circuitAsymptoticStorageRate {m : ℕ}
    (M : FiniteMatroid m) (hM : M.Reduced) :
    AsymptoticStorageRate (circuitGraph M) =
      ((incidenceCount M - m : ℕ) : ℝ) + CircuitAsymptoticStorageRate M := by
  let aSubM : ℕ := incidenceCount M - m
  let K : ℕ := ∏ e, (bundle M e).card
  have hK_pos : 0 < K :=
    Finset.prod_pos fun e _ => Finset.card_pos.mpr (bundle_nonempty M hM e)
  have hK_pos_r : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
  -- Upper bound: `γ_G(M) ≤ γ(I_M) - (a - m)`.
  have hle : ((aSubM : ℕ) : ℝ) + CircuitAsymptoticStorageRate M ≤
      AsymptoticStorageRate (circuitGraph M) := by
    rw [add_comm, ← le_sub_iff_add_le]
    refine circuitAsymptoticStorageRate_le M fun t ht => ?_
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    have hA_pos : (0 : ℝ) < circuitStorageMax M t := Nat.cast_pos.mpr (circuitStorageMax_pos M t)
    have hmul : ((2 ^ (t * aSubM) * circuitStorageMax M t : ℕ) : ℝ) ≤
        (storageMax (circuitGraph M) t : ℝ) :=
      Nat.cast_le.mpr (mul_circuitStorageMax_le_storageMax M hM t)
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (Nat.cast_pos.mpr (Nat.mul_pos (by positivity) (circuitStorageMax_pos M t))) hmul
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Real.logb_mul (by positivity) hA_pos.ne', Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_mul] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog ht_pos.le
    rw [add_div, mul_div_cancel_left₀ _ ht_pos.ne'] at hdiv
    linarith [storageRate_le (circuitGraph M) ht]
  -- Lower bound: `γ(I_M) ≤ (a - m) + γ_G(M)` via `tendsto_storageRate`.
  have hge : AsymptoticStorageRate (circuitGraph M) ≤
      ((aSubM : ℕ) : ℝ) + CircuitAsymptoticStorageRate M := by
    have hlim := (tendsto_storageRate (circuitGraph M)).sub
      (tendsto_const_div_atTop_nhds_zero_nat (Real.logb 2 K))
    rw [sub_zero] at hlim
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    have hU_pos : (0 : ℝ) < storageMax (circuitGraph M) t :=
      Nat.cast_pos.mpr (storageMax_pos (circuitGraph M) t)
    have hG_pos : (0 : ℝ) < circuitStorageMax M t :=
      Nat.cast_pos.mpr (circuitStorageMax_pos M t)
    have hle' : (storageMax (circuitGraph M) t : ℝ) ≤
        ((K * 2 ^ (t * aSubM) * circuitStorageMax M t : ℕ) : ℝ) :=
      Nat.cast_le.mpr (storageMax_le_prod_bundle_mul_circuitStorageMax M hM t)
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hU_pos hle'
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Real.logb_mul (mul_pos hK_pos_r (by positivity)).ne' hG_pos.ne',
      Real.logb_mul hK_pos_r.ne' (by positivity),
      Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_mul] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog ht_pos.le
    rw [add_div, add_div, mul_div_cancel_left₀ _ ht_pos.ne'] at hdiv
    linarith [circuitStorageRate_le M ht]
  exact le_antisymm hge hle

/-- **Fekete convergence for groupcast storage**:
`log₂(circuitStorageMax M t) / t → CircuitAsymptoticStorageRate M`. -/
theorem tendsto_circuitStorageRate {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced) :
    Tendsto (fun t : ℕ => Real.logb 2 (circuitStorageMax M t) / t)
      atTop (𝓝 (CircuitAsymptoticStorageRate M)) := by
  let aSubM : ℕ := incidenceCount M - m
  let K : ℕ := ∏ e, (bundle M e).card
  have hK_pos : 0 < K :=
    Finset.prod_pos fun e _ => Finset.card_pos.mpr (bundle_nonempty M hM e)
  have hK_pos_r : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
  have heq := asymptoticStorageRate_eq_add_circuitAsymptoticStorageRate M hM
  have hlow : Tendsto
      (fun t : ℕ =>
        Real.logb 2 (storageMax (circuitGraph M) t) / t - Real.logb 2 K / t - (aSubM : ℝ))
      atTop (𝓝 (CircuitAsymptoticStorageRate M)) := by
    have h1 := ((tendsto_storageRate (circuitGraph M)).sub
      (tendsto_const_div_atTop_nhds_zero_nat (Real.logb 2 K))).sub
      (tendsto_const_nhds (x := (aSubM : ℝ)))
    rwa [sub_zero, heq, add_sub_cancel_left] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    have hU_pos : (0 : ℝ) < storageMax (circuitGraph M) t :=
      Nat.cast_pos.mpr (storageMax_pos (circuitGraph M) t)
    have hG_pos : (0 : ℝ) < circuitStorageMax M t :=
      Nat.cast_pos.mpr (circuitStorageMax_pos M t)
    have hle' : (storageMax (circuitGraph M) t : ℝ) ≤
        ((K * 2 ^ (t * aSubM) * circuitStorageMax M t : ℕ) : ℝ) :=
      Nat.cast_le.mpr (storageMax_le_prod_bundle_mul_circuitStorageMax M hM t)
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hU_pos hle'
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Real.logb_mul (mul_pos hK_pos_r (by positivity)).ne' hG_pos.ne',
      Real.logb_mul hK_pos_r.ne' (by positivity),
      Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_mul] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog ht_pos.le
    rw [add_div, add_div, mul_div_cancel_left₀ _ ht_pos.ne'] at hdiv
    linarith
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact circuitStorageRate_le M ht

/-- Exact deficit identity between single-unicast `circuitGraph M` and main-only groupcast
storage: `β(I_M) - k = D - γ(I_M) = r(M) - γ_G(M)`. -/
theorem deficit_eq_rank_sub_circuitAsymptoticStorageRate {m : ℕ}
    (M : FiniteMatroid m) (hM : M.Reduced) :
    BroadcastRate (circuitGraph M) - (circuitK M : ℝ) =
      (M.rank Finset.univ : ℝ) - CircuitAsymptoticStorageRate M := by
  rw [(broadcastRate_lower_sandwich M hM).2,
    asymptoticStorageRate_eq_add_circuitAsymptoticStorageRate M hM, circuitD, Nat.cast_add]
  ring

/-- Exact equivalence for main-only groupcast storage:
`γ_G(M) = r(M) ↔ AlmostEntropic M`. -/
theorem circuitAsymptoticStorageRate_eq_rank_iff_almostEntropic {m : ℕ}
    (M : FiniteMatroid m) (hM : M.Reduced) :
    CircuitAsymptoticStorageRate M = (M.rank Finset.univ : ℝ) ↔ AlmostEntropic M := by
  rw [← beta_eq_circuitK_iff_almostEntropic M hM]
  have h := deficit_eq_rank_sub_circuitAsymptoticStorageRate M hM
  constructor <;> intro heq <;> linarith

/-- Groupcast quantitative sandwich:
`2 d ≤ r(M) - γ_G(M) ≤ (r(M) + 1 + 2 m) d / (1 + d)`. -/
theorem groupcast_quantitative_sandwich {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced) :
    2 * M.entropyDistance ≤ (M.rank Finset.univ : ℝ) - CircuitAsymptoticStorageRate M ∧
      (M.rank Finset.univ : ℝ) - CircuitAsymptoticStorageRate M ≤
        ((M.rank Finset.univ : ℝ) + 1 + 2 * (m : ℝ)) * M.entropyDistance /
          (1 + M.entropyDistance) := by
  rw [← deficit_eq_rank_sub_circuitAsymptoticStorageRate M hM]
  refine ⟨broadcastRate_two_mul_distance_lower_bound M hM, ?_⟩
  rw [(broadcastRate_lower_sandwich M hM).2]
  exact circuitD_sub_gamma_le_linear M hM

/-- Incidence-free two-sided groupcast sandwich (universal upper comparison `1/2`,
ground-size-dependent lower comparison, unconditional for all `d ≥ 0`):
`(r - γ_G) / (k + 1 + (r - γ_G)) ≤ d ≤ (r - γ_G) / 2`. -/
theorem groupcast_optimal_two_sided_sandwich {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced) :
    ((M.rank Finset.univ : ℝ) - CircuitAsymptoticStorageRate M) /
        ((circuitK M : ℝ) + 1 + ((M.rank Finset.univ : ℝ) - CircuitAsymptoticStorageRate M)) ≤
        M.entropyDistance ∧
      M.entropyDistance ≤
        ((M.rank Finset.univ : ℝ) - CircuitAsymptoticStorageRate M) / 2 := by
  rw [← deficit_eq_rank_sub_circuitAsymptoticStorageRate M hM]
  refine ⟨?_, by linarith [broadcastRate_two_mul_distance_lower_bound M hM]⟩
  have hden : (circuitK M : ℝ) + 1 + (BroadcastRate (circuitGraph M) - (circuitK M : ℝ)) =
      BroadcastRate (circuitGraph M) + 1 := by ring
  rw [hden]
  exact deficit_div_le_entropyDistance M hM

/-- **Exact threshold success exponent (strong-converse exponent)** for `circuitGraph M` at
budget `k * t`: `-log₂(optimalSuccess (circuitGraph M) t (k * t)) / t → β(I_M) - k`.
A strictly positive limit forces optimal average error to `1` exponentially fast. -/
theorem circuitGraph_tendsto_successExponent {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced) :
    Tendsto
      (fun t : ℕ => -Real.logb 2 (optimalSuccess (circuitGraph M) t (circuitK M * t)) / t)
      atTop (𝓝 (BroadcastRate (circuitGraph M) - (circuitK M : ℝ))) :=
  tendsto_successExponent_of_le (circuitGraph M) (circuitK M) (circuitK_le_broadcastRate M hM)

/-- Zero success exponent (strong-converse exponent) at budget `k * t` characterizes
almost-entropic matroids exactly. -/
theorem circuitGraph_successExponent_tendsto_zero_iff_almostEntropic {m : ℕ}
    (M : FiniteMatroid m) (hM : M.Reduced) :
    Tendsto
      (fun t : ℕ => -Real.logb 2 (optimalSuccess (circuitGraph M) t (circuitK M * t)) / t)
      atTop (𝓝 0) ↔ AlmostEntropic M := by
  rw [← beta_eq_circuitK_iff_almostEntropic M hM]
  have hlim := circuitGraph_tendsto_successExponent M hM
  constructor
  · intro h0
    have heq := tendsto_nhds_unique hlim h0
    linarith
  · intro hbk
    rw [hbk, sub_self] at hlim
    exact hlim

/-- For any almost-entropic reduced matroid and any `ε > 0`, every sufficiently large
blocklength `t` admits a zero-error index code of rate `≤ k + ε` (no divisibility restriction). -/
theorem eventually_exists_zeroError_of_almostEntropic {m : ℕ} (M : FiniteMatroid m)
    (hM : M.Reduced) (hAE : AlmostEntropic M) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∃ (b : ℕ) (C : IndexCode (circuitGraph M) t b),
      (∀ x, C.Success x) ∧ (b : ℝ) / t ≤ (circuitK M : ℝ) + ε := by
  have hbeta := (beta_eq_circuitK_iff_almostEntropic M hM).mpr hAE
  have hsub : ((m + incidenceCount M : ℕ) : ℝ) - AsymptoticStorageRate (circuitGraph M) =
      (circuitK M : ℝ) := by
    rw [← broadcastRate_eq_sub_storageRate, hbeta]
  filter_upwards [eventually_exists_zeroError (circuitGraph M) hε] with t ⟨b, C, hC, hb⟩
  exact ⟨b, C, hC, by linarith⟩

/-- For any reduced matroid and any `ε > 0`, every sufficiently large blocklength `t` admits a
zero-error index code of rate at most `k + (r + 1 + 2 m) d / (1 + d) + ε`. -/
theorem eventually_exists_zeroError_of_upper_sandwich {m : ℕ} (M : FiniteMatroid m)
    (hM : M.Reduced) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∃ (b : ℕ) (C : IndexCode (circuitGraph M) t b),
      (∀ x, C.Success x) ∧
        (b : ℝ) / t ≤ (circuitK M : ℝ) +
          ((M.rank Finset.univ : ℝ) + 1 + 2 * (m : ℝ)) * M.entropyDistance /
            (1 + M.entropyDistance) + ε := by
  have hup := (quantitative_sandwich_linear M hM).2.2
  have hdef := (quantitative_sandwich_linear M hM).2.1
  filter_upwards [eventually_exists_zeroError (circuitGraph M) hε] with t ⟨b, C, hC, hb⟩
  rw [← broadcastRate_eq_sub_storageRate] at hb
  exact ⟨b, C, hC, by linarith⟩

/-- For any reduced matroid with `d < 1` and any `ε > 0`, every sufficiently large blocklength `t`
admits a zero-error index code of rate at most `k + (k + 1) d / (1 - d) + ε`. -/
theorem eventually_exists_zeroError_of_balanced_sandwich {m : ℕ} (M : FiniteMatroid m)
    (hM : M.Reduced) (hd : M.entropyDistance < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∃ (b : ℕ) (C : IndexCode (circuitGraph M) t b),
      (∀ x, C.Success x) ∧
        (b : ℝ) / t ≤ (circuitK M : ℝ) +
          ((circuitK M : ℝ) + 1) * M.entropyDistance / (1 - M.entropyDistance) + ε := by
  have hup := circuitD_sub_gamma_le_balanced M hM hd
  have hdef := (broadcastRate_lower_sandwich M hM).2
  filter_upwards [eventually_exists_zeroError (circuitGraph M) hε] with t ⟨b, C, hC, hb⟩
  rw [← broadcastRate_eq_sub_storageRate] at hb
  exact ⟨b, C, hC, by linarith⟩

/-- Minimum broadcast bits per message bit on `circuitGraph M` converge to `β(I_M)` for any
sequence of error tolerances `p t → δ < 1` (covering zero error, vanishing error, and every
fixed error strictly below `1`). -/
theorem circuitGraph_tendsto_minBroadcastBits {m : ℕ} (M : FiniteMatroid m)
    {p : ℕ → ℝ≥0} {δ : ℝ≥0} (hp : Tendsto p atTop (𝓝 δ)) (hδ : δ < 1) :
    Tendsto (fun t : ℕ => (minBroadcastBits (circuitGraph M) t (p t) : ℝ) / t)
      atTop (𝓝 (BroadcastRate (circuitGraph M))) := by
  rw [broadcastRate_eq_sub_storageRate]
  exact tendsto_minBroadcastBits (circuitGraph M) hp hδ

/-- For any error-tolerance schedule `p t → δ < 1`, convergence of the normalized minimum
broadcast length `minBroadcastBits (circuitGraph M) t (p t) / t` to `circuitK M` characterizes
almost-entropic reduced matroids exactly. -/
theorem circuitGraph_minBroadcastBits_tendsto_circuitK_iff_almostEntropic {m : ℕ}
    (M : FiniteMatroid m) (hM : M.Reduced) {p : ℕ → ℝ≥0} {δ : ℝ≥0}
    (hp : Tendsto p atTop (𝓝 δ)) (hδ : δ < 1) :
    Tendsto (fun t : ℕ => (minBroadcastBits (circuitGraph M) t (p t) : ℝ) / t)
      atTop (𝓝 (circuitK M : ℝ)) ↔ AlmostEntropic M := by
  rw [← beta_eq_circuitK_iff_almostEntropic M hM]
  have hlim := circuitGraph_tendsto_minBroadcastBits M hp hδ
  exact ⟨fun hk => tendsto_nhds_unique hlim hk, fun hbk => hbk ▸ hlim⟩

/-! ## Section 10: General index-coding type-class achievability and exact entropic characterization -/

/-- Any profile `h ∈ entropyCone v` can be approximated within any `ξ > 0` in `ℓ∞` by the
joint entropy profile of a rational probability law `c₀ / D₀` on a finite image `𝒜 ⊆ Fin v → A`. -/
private lemma exists_rational_law_approx_of_mem_entropyCone {v : ℕ} {h : Profile v}
    (hh : h ∈ entropyCone v) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ (A : Type) (𝒜 : Finset (Fin v → A)) (_ : Nonempty ↥𝒜)
      (D₀ : ℕ) (c₀ : ↥𝒜 → ℕ),
      0 < D₀ ∧ ∑ x : ↥𝒜, c₀ x = D₀ ∧
      ∀ S : Finset (Fin v),
        |h S - entropyProfile (fun x : ↥𝒜 => (c₀ x : ℝ) / (D₀ : ℝ)) Subtype.val S| ≤ ξ := by
  obtain ⟨f, hf, hdist_pi⟩ := Metric.mem_closure_iff.mp hh ξ hξ
  rcases hf with ⟨Ω, A, _, p, X, hp0, hp1, rfl⟩
  let 𝒜 : Finset (Fin v → A) := Finset.univ.image X
  let P : ↥𝒜 → ℝ := fun x => ∑ ω ∈ Finset.univ.filter (fun ω => X ω = x.val), p ω
  have hP0 : ∀ x : ↥𝒜, 0 ≤ P x := fun x => Finset.sum_nonneg fun ω _ => hp0 ω
  have hP1 : ∑ x : ↥𝒜, P x = 1 := by
    rw [Finset.sum_coe_sort 𝒜 (fun x => ∑ ω ∈ Finset.univ.filter (fun ω => X ω = x), p ω)]
    have hmaps : ∀ ω ∈ (Finset.univ : Finset Ω), X ω ∈ 𝒜 :=
      fun ω _ => Finset.mem_image_of_mem X (Finset.mem_univ ω)
    rw [Finset.sum_fiberwise_of_maps_to hmaps, hp1]
  have hne : Nonempty ↥𝒜 := by
    by_contra h'
    rw [not_nonempty_iff] at h'
    simp at hP1
  have hpush : ∀ S, entropyProfile P Subtype.val S = entropyProfile p X S :=
    fun S => entropyProfile_pushforward p X S
  have hdistP : ∀ S, |h S - entropyProfile P Subtype.val S| < ξ := by
    intro S
    rw [hpush S, ← Real.dist_eq]
    exact (dist_le_pi_dist h (entropyProfile p X) S).trans_lt hdist_pi
  let gaps : Finset ℝ :=
    Finset.univ.image (fun S : Finset (Fin v) =>
      ξ - |h S - entropyProfile P Subtype.val S|)
  have hgaps_ne : gaps.Nonempty := Finset.image_nonempty.mpr Finset.univ_nonempty
  let ε : ℝ := gaps.min' hgaps_ne
  have hε_pos : 0 < ε := by
    obtain ⟨S, _, hS⟩ := Finset.mem_image.mp (Finset.min'_mem gaps hgaps_ne)
    dsimp only [ε]
    rw [← hS]
    linarith [hdistP S]
  have hε_le (S : Finset (Fin v)) :
      ε ≤ ξ - |h S - entropyProfile P Subtype.val S| :=
    Finset.min'_le gaps _ (Finset.mem_image_of_mem _ (Finset.mem_univ S))
  obtain ⟨δ, hδ_pos, hcont⟩ :=
    Metric.continuous_iff.mp (continuous_entropyProfile_val 𝒜) P ε hε_pos
  obtain ⟨D₀, c₀, hD₀, hsum, happrox⟩ := exists_nat_counts_approx P hP0 hP1 hδ_pos
  let Q : ↥𝒜 → ℝ := fun x => (c₀ x : ℝ) / (D₀ : ℝ)
  have hdistQP : dist Q P < δ := by
    rw [dist_pi_lt_iff hδ_pos]
    intro x
    rw [Real.dist_eq]
    exact happrox x
  have hH := hcont Q hdistQP
  refine ⟨A, 𝒜, hne, D₀, c₀, hD₀, hsum, fun S => ?_⟩
  have hHS : |entropyProfile Q Subtype.val S - entropyProfile P Subtype.val S| < ε := by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist _ _ S).trans_lt hH
  have htri :
      |h S - entropyProfile Q Subtype.val S| ≤
        |h S - entropyProfile P Subtype.val S| +
          |entropyProfile Q Subtype.val S - entropyProfile P Subtype.val S| := by
    have h1 := abs_add_le (h S - entropyProfile P Subtype.val S)
      (entropyProfile P Subtype.val S - entropyProfile Q Subtype.val S)
    rw [abs_sub_comm (entropyProfile P Subtype.val S)] at h1
    simpa [sub_add_sub_cancel] using h1
  linarith [hε_le S]

/-- Exact Stirling-free type-class lower bound for any rational joint law `c / n` on `𝒜`. -/
private lemma typeClass_card_lb_exact {v : ℕ} {A : Type} (𝒜 : Finset (Fin v → A))
    {n : ℕ} (hn : 0 < n) (c : ↥𝒜 → ℕ) (hsum : ∑ x : ↥𝒜, c x = n) :
    (2 : ℝ) ^ ((n : ℝ) *
        entropyProfile (fun x : ↥𝒜 => (c x : ℝ) / (n : ℝ)) Subtype.val Finset.univ) ≤
      ((n + 1 : ℝ) ^ 𝒜.card) * ((typeClass n c).card : ℝ) := by
  let Q : ↥𝒜 → ℝ := fun x => (c x : ℝ) / (n : ℝ)
  have hH_univ : entropyProfile Q Subtype.val Finset.univ = ∑ x : ↥𝒜, hTerm (Q x) := by
    rw [entropyProfile_eq_sum_marg 𝒜 Q Finset.univ]
    refine Finset.sum_bij (fun z _ =>
        ⟨fun i => z ⟨i, Finset.mem_univ i⟩, by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ‹_›
          exact hx⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro z₁ _ z₂ _ h
      funext i
      exact congrFun (congrArg Subtype.val h) i.1
    · intro x _
      refine ⟨fun i => x.val i.1, Finset.mem_image_of_mem _ x.property, Subtype.ext rfl⟩
    · intro z hz
      congr 1
      unfold marg
      have huniq : Finset.univ.filter (fun y : ↥𝒜 =>
          (fun i : (Finset.univ : Finset (Fin v)) => y.val i.1) = z) =
          {⟨fun i => z ⟨i, Finset.mem_univ i⟩, by
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
            exact hx⟩} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hy
          apply Subtype.ext
          funext i
          exact congrFun hy ⟨i, Finset.mem_univ i⟩
        · intro hy
          subst hy
          rfl
      rw [huniq, Finset.sum_singleton]
  have hlb := rpow_entropy_le_card_typeClass hn hsum
  rw [Fintype.card_coe] at hlb
  simpa only [Q, hH_univ] using hlb

/-- Nonnegativity of conditional entropy `H(insert i S) - H(S) ≥ 0` for any rational law `c / n`. -/
private lemma condEntropy_nonneg_of_rational {v : ℕ} {A : Type} (𝒜 : Finset (Fin v → A))
    {n : ℕ} (hn : 0 < n) (c : ↥𝒜 → ℕ) (hsum : ∑ x : ↥𝒜, c x = n)
    (S : Finset (Fin v)) (i : Fin v) :
    0 ≤ entropyProfile (fun x : ↥𝒜 => (c x : ℝ) / (n : ℝ)) Subtype.val (insert i S) -
      entropyProfile (fun x : ↥𝒜 => (c x : ℝ) / (n : ℝ)) Subtype.val S := by
  by_cases hi : i ∈ S
  · simp [Finset.insert_eq_of_mem hi]
  · have hT_pos : (0 : ℝ) < ((typeClass n c).card : ℝ) := by
      have hlb := typeClass_card_lb_exact 𝒜 hn c hsum
      have hpow : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) *
          entropyProfile (fun x : ↥𝒜 => (c x : ℝ) / (n : ℝ)) Subtype.val Finset.univ) :=
        Real.rpow_pos_of_pos (by norm_num) _
      by_contra h0
      push Not at h0
      have hle0 : ((n + 1 : ℝ) ^ 𝒜.card) * ((typeClass n c).card : ℝ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) h0
      linarith
    have hT_ne : (typeClass n c).Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hT_pos)
    obtain ⟨w₀, hw₀⟩ := hT_ne
    have hfib := card_condFiber_le 𝒜 hn c (Finset.mem_insert_self i S) hw₀
    rw [Finset.erase_insert hi] at hfib
    have h1_le_F : (1 : ℝ) ≤
        ((((typeClass n c).filter (fun w => projSet S w = projSet S w₀)).image
          (projElem i)).card : ℝ) :=
      Nat.one_le_cast.mpr (Finset.card_pos.mpr
        ⟨projElem i w₀, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hw₀, rfl⟩)⟩)
    have hrpow : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) *
        (entropyProfile (fun x : ↥𝒜 => (c x : ℝ) / (n : ℝ)) Subtype.val (insert i S) -
          entropyProfile (fun x : ↥𝒜 => (c x : ℝ) / (n : ℝ)) Subtype.val S)) :=
      h1_le_F.trans hfib
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) zero_lt_one hrpow
    rw [Real.logb_one, Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at hlog
    exact nonneg_of_mul_nonneg_right hlog (Nat.cast_pos.mpr hn)

/-- Monotonicity of every profile in the closure of the entropic region:
`h S ≤ h (insert i S)` for all `h ∈ entropyCone v`. -/
theorem entropyCone_le_insert {v : ℕ} {h : Profile v} (hh : h ∈ entropyCone v)
    (S : Finset (Fin v)) (i : Fin v) : h S ≤ h (insert i S) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨A, 𝒜, _, D₀, c₀, hD₀, hsum₀, happrox⟩ :=
    exists_rational_law_approx_of_mem_entropyCone hh (half_pos hε)
  have hcond := condEntropy_nonneg_of_rational 𝒜 hD₀ c₀ hsum₀ S i
  have h1 := (abs_le.mp (happrox S)).2
  have h2 := (abs_le.mp (happrox (insert i S))).1
  linarith

/-- Multi-rule exact recovery predicate: coordinate `i` is uniquely determined by every side-info
set `S ∈ rules i`. This unifies single-unicast `StorageSet I` (`rules i = {I.side i}`) and
groupcast `CircuitStorageSet M` (`rules e = {C.erase e | C ∈ M.circuits, e ∈ C}`). -/
private def RuleStorageSet {v t : ℕ} (rules : Fin v → Finset (Finset (Fin v)))
    (Z : Finset (Tuples v t)) : Prop :=
  ∀ x ∈ Z, ∀ y ∈ Z, ∀ i : Fin v, ∀ S ∈ rules i, (∀ j ∈ S, x j = y j) → x i = y i

/-- Unified per-coordinate balanced random binning for any finite collection of side-information
rules `rules : Fin v → Finset (Finset (Fin v))` (with `i ∉ S` for `S ∈ rules i`), any rational
joint law `c / n`, any slope `α > 0`, and any nonnegative per-coordinate rate bounds `μ i`
dominating `H({i}) - α` and all conditional entropies `H(insert i S) - H(S)` for `S ∈ rules i`. -/
private lemma exists_ruleStorageSet_of_balanced_binning {v : ℕ}
    (rules : Fin v → Finset (Finset (Fin v)))
    (hrules : ∀ i : Fin v, ∀ S ∈ rules i, i ∉ S)
    {A : Type} (𝒜 : Finset (Fin v → A)) {n : ℕ} (hn : 0 < n)
    (c : ↥𝒜 → ℕ) (hsum : ∑ x : ↥𝒜, c x = n)
    {α : ℝ} (μ : Fin v → ℝ)
    (hμ0 : ∀ i : Fin v, 0 ≤ μ i)
    (hμm : ∀ i : Fin v,
      entropyProfile (fun x : ↥𝒜 => (c x : ℝ) / (n : ℝ)) Subtype.val {i} - α ≤ μ i)
    (hμc : ∀ i : Fin v, ∀ S ∈ rules i,
      entropyProfile (fun x : ↥𝒜 => (c x : ℝ) / (n : ℝ)) Subtype.val (insert i S) -
        entropyProfile (fun x : ↥𝒜 => (c x : ℝ) / (n : ℝ)) Subtype.val S ≤ μ i) :
    let t : ℕ := Nat.ceil ((n : ℝ) * α)
    let Q : ↥𝒜 → ℝ := fun x => (c x : ℝ) / (n : ℝ)
    let R : ℕ := ∑ i : Fin v, (rules i).card
    ∃ Z : Finset (Tuples v t),
      RuleStorageSet rules Z ∧
      (2 : ℝ) ^ ((n : ℝ) * (entropyProfile Q Subtype.val Finset.univ - ∑ i : Fin v, μ i)) ≤
        (2 : ℝ) * (4 * ((R : ℝ) + 1)) ^ v * ((n + 1 : ℝ) ^ 𝒜.card) * (Z.card : ℝ) := by
  intro t Q R
  let H : Finset (Fin v) → ℝ := entropyProfile Q Subtype.val
  let T : Finset (Fin n → ↥𝒜) := typeClass n c
  let L : ℕ := 2 ^ t
  let A_tot : ℕ := 2 * (R + 1)
  let B : Fin v → ℕ := fun i =>
    max 1 ((rules i).sup fun S =>
      Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * (H (insert i S) - H S))))
  let K : Fin v → ℕ := fun i =>
    max (A_tot * B i) (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * H {i}) / (L : ℝ)))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hL_pos : 0 < L := by positivity
  have hL_rpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
  have hA_pos : 0 < A_tot := by positivity
  have hB_pos : ∀ i : Fin v, 0 < B i := fun i => lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have hK_pos : ∀ i : Fin v, 0 < K i := fun i =>
    lt_of_lt_of_le (Nat.mul_pos hA_pos (hB_pos i)) (le_max_left _ _)
  -- Marginal type classes `T_i i` fit inside `Fin (K i) × Fin L`.
  let T_i (i : Fin v) : Finset (Fin n → A) := T.image (projElem i)
  have hcard_Ti (i : Fin v) : (T_i i).card ≤ K i * L := by
    have h1 : ((T_i i).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * H {i}) :=
      card_image_projElem_le 𝒜 hn hsum i
    have h2 : (2 : ℝ) ^ ((n : ℝ) * H {i}) / (L : ℝ) ≤ (K i : ℝ) := by
      refine (Nat.le_ceil _).trans ?_
      exact_mod_cast le_max_right (A_tot * B i) _
    have h3 : ((T_i i).card : ℝ) ≤ ((K i * L : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      exact h1.trans ((div_le_iff₀ hL_rpos).mp h2)
    exact_mod_cast h3
  have hι_ex (i : Fin v) :
      ∃ ι : ↥(T_i i) → Fin (K i) × Fin L, Function.Injective ι := by
    have hcard : Fintype.card ↥(T_i i) ≤ Fintype.card (Fin (K i) × Fin L) := by
      simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using hcard_Ti i
    exact Function.Embedding.nonempty_of_card_le hcard |>.elim fun e => ⟨e, e.injective⟩
  choose ι hι_inj using hι_ex
  let projSub (i : Fin v) (w : ↥T) : ↥(T_i i) :=
    ⟨projElem i w.val, Finset.mem_image_of_mem _ w.property⟩
  let otherWords (i : Fin v) (S : Finset (Fin v)) (w : ↥T) : Finset ↥(T_i i) :=
    (((T.filter fun w' => projSet S w' = projSet S w.val).attach).image
      (fun w' => ⟨projElem i w'.val,
        Finset.mem_image_of_mem _ (Finset.mem_filter.mp w'.property).1⟩)).erase (projSub i w)
  have hother_card (i : Fin v) (S : Finset (Fin v)) (hS : S ∈ rules i) (w : ↥T) :
      (otherWords i S w).card ≤ B i := by
    have h1 : (otherWords i S w).card ≤
        ((T.filter fun w' => projSet S w' = projSet S w.val).image (projElem i)).card := by
      refine (Finset.card_erase_le).trans ?_
      have hsub :
          ((((T.filter fun w' => projSet S w' = projSet S w.val).attach).image
              (fun w' => (⟨projElem i w'.val,
                Finset.mem_image_of_mem _ (Finset.mem_filter.mp w'.property).1⟩ : ↥(T_i i)))).image
            Subtype.val) =
          (T.filter fun w' => projSet S w' = projSet S w.val).image (projElem i) := by
        ext u
        simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨_, _, ⟨w', hw', he⟩, hu⟩
          exact ⟨w', hw', (congrArg Subtype.val he).trans hu⟩
        · rintro ⟨w', hw', rfl⟩
          exact ⟨projElem i w', Finset.mem_image_of_mem _ (Finset.mem_filter.mp hw').1,
            ⟨w', hw', rfl⟩, rfl⟩
      rw [← hsub, Finset.card_image_of_injective _ Subtype.val_injective]
    have h2 : (((T.filter fun w' => projSet S w' = projSet S w.val).image (projElem i)).card : ℝ) ≤
        (2 : ℝ) ^ ((n : ℝ) * (H (insert i S) - H S)) := by
      have hfib := card_condFiber_le 𝒜 hn c (Finset.mem_insert_self i S) w.property
      rwa [Finset.erase_insert (hrules i S hS)] at hfib
    have h3 : ((T.filter fun w' => projSet S w' = projSet S w.val).image (projElem i)).card ≤
        Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * (H (insert i S) - H S))) :=
      Nat.le_ceil _ |> fun h => by exact_mod_cast h2.trans h
    exact (h1.trans h3).trans ((Finset.le_sup (f := fun S' =>
      Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * (H (insert i S') - H S')))) hS).trans (le_max_right _ _))
  -- For each coordinate `i`, pick a balanced permutation `σ i` with low collision count.
  let badCount (i : Fin v) (σ : Equiv.Perm (Fin (K i) × Fin L)) : ℕ :=
    ∑ w : ↥T, ∑ S ∈ rules i,
      ((otherWords i S w).filter fun u => (σ (ι i u)).1 = (σ (ι i (projSub i w))).1).card
  have hσ_ex (i : Fin v) :
      ∃ σ : Equiv.Perm (Fin (K i) × Fin L),
        A_tot * badCount i σ ≤ T.card * (rules i).card := by
    let P_i := Equiv.Perm (Fin (K i) × Fin L)
    have hP_pos : 0 < Fintype.card P_i := Fintype.card_pos_iff.mpr ⟨Equiv.refl _⟩
    have hsum_le :
        K i * ∑ σ : P_i, badCount i σ ≤
          T.card * (rules i).card * B i * Fintype.card P_i := by
      have hswap :
          ∑ σ : P_i, badCount i σ =
            ∑ w : ↥T, ∑ S ∈ rules i, ∑ u ∈ otherWords i S w,
              (Finset.univ.filter fun σ : P_i =>
                (σ (ι i u)).1 = (σ (ι i (projSub i w))).1).card := by
        dsimp only [badCount]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ => ?_
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm
      rw [hswap, Finset.mul_sum]
      calc
        ∑ w : ↥T, K i * ∑ S ∈ rules i, ∑ u ∈ otherWords i S w,
            (Finset.univ.filter fun σ : P_i =>
              (σ (ι i u)).1 = (σ (ι i (projSub i w))).1).card
            ≤ ∑ _w : ↥T, ∑ _S ∈ rules i, B i * Fintype.card P_i := by
              refine Finset.sum_le_sum fun w _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun S hS => ?_
              rw [Finset.mul_sum]
              calc
                ∑ u ∈ otherWords i S w,
                    K i * (Finset.univ.filter fun σ : P_i =>
                      (σ (ι i u)).1 = (σ (ι i (projSub i w))).1).card
                    ≤ ∑ _u ∈ otherWords i S w, Fintype.card P_i := by
                      refine Finset.sum_le_sum fun u hu => ?_
                      have hne : ι i u ≠ ι i (projSub i w) :=
                        fun heq => (Finset.mem_erase.mp hu).1 (hι_inj i heq)
                      exact card_perm_same_fst_le (hK_pos i) hne
                _ = (otherWords i S w).card * Fintype.card P_i := by
                      rw [Finset.sum_const, smul_eq_mul]
                _ ≤ B i * Fintype.card P_i :=
                      Nat.mul_le_mul_right _ (hother_card i S hS w)
        _ = T.card * (rules i).card * B i * Fintype.card P_i := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
              ring
    obtain ⟨σ, -, hσ_min⟩ :=
      Finset.exists_min_image (Finset.univ : Finset P_i) (badCount i) Finset.univ_nonempty
    have hmin_sum : Fintype.card P_i * badCount i σ ≤ ∑ τ : P_i, badCount i τ := by
      calc
        Fintype.card P_i * badCount i σ = ∑ _τ : P_i, badCount i σ := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ ≤ ∑ τ : P_i, badCount i τ := Finset.sum_le_sum fun τ _ => hσ_min τ (Finset.mem_univ τ)
    have hK_bad : K i * badCount i σ ≤ T.card * (rules i).card * B i := by
      have h1 : K i * badCount i σ * Fintype.card P_i ≤
          T.card * (rules i).card * B i * Fintype.card P_i := by
        calc
          K i * badCount i σ * Fintype.card P_i = K i * (Fintype.card P_i * badCount i σ) := by
            ring
          _ ≤ K i * ∑ τ : P_i, badCount i τ := Nat.mul_le_mul_left _ hmin_sum
          _ ≤ T.card * (rules i).card * B i * Fintype.card P_i := hsum_le
      exact Nat.le_of_mul_le_mul_right h1 hP_pos
    have hAB : A_tot * badCount i σ * B i ≤ T.card * (rules i).card * B i := by
      calc
        A_tot * badCount i σ * B i = (A_tot * B i) * badCount i σ := by ring
        _ ≤ K i * badCount i σ := Nat.mul_le_mul_right _ (le_max_left _ _)
        _ ≤ T.card * (rules i).card * B i := hK_bad
    exact ⟨σ, Nat.le_of_mul_le_mul_right hAB (hB_pos i)⟩
  choose σ hσ using hσ_ex
  let f (i : Fin v) (u : ↥(T_i i)) : Fin (K i) × Fin L := σ i (ι i u)
  have hf_inj (i : Fin v) : Function.Injective (f i) := (σ i).injective.comp (hι_inj i)
  -- Separate good and bad words in `T`.
  let BadAt (i : Fin v) : Finset ↥T :=
    Finset.univ.filter fun w : ↥T =>
      ∃ S ∈ rules i, ∃ u ∈ otherWords i S w, (f i u).1 = (f i (projSub i w)).1
  have hBadAt_le (i : Fin v) : (BadAt i).card ≤ badCount i (σ i) := by
    calc
      (BadAt i).card = ∑ _w ∈ BadAt i, 1 := by simp
      _ ≤ ∑ w ∈ BadAt i, ∑ S ∈ rules i,
            ((otherWords i S w).filter fun u =>
              (σ i (ι i u)).1 = (σ i (ι i (projSub i w))).1).card := by
            refine Finset.sum_le_sum fun w hw => ?_
            obtain ⟨S, hS, u, hu, hcol⟩ := (Finset.mem_filter.mp hw).2
            have h1 : 1 ≤ ((otherWords i S w).filter fun u' =>
                (σ i (ι i u')).1 = (σ i (ι i (projSub i w))).1).card :=
              Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hcol⟩⟩
            exact h1.trans (Finset.single_le_sum
              (f := fun S' => ((otherWords i S' w).filter fun u' =>
                (σ i (ι i u')).1 = (σ i (ι i (projSub i w))).1).card)
              (fun _ _ => Nat.zero_le _) hS)
      _ ≤ badCount i (σ i) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  let T_bad : Finset ↥T := Finset.univ.biUnion BadAt
  let T_good : Finset ↥T := Finset.univ.filter fun w : ↥T => w ∉ T_bad
  have hT_bad_le : 2 * T_bad.card ≤ T.card := by
    have h1 : A_tot * T_bad.card ≤ T.card * (R + 1) := by
      calc
        A_tot * T_bad.card ≤ A_tot * ∑ i : Fin v, (BadAt i).card :=
          Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ i : Fin v, A_tot * (BadAt i).card := Finset.mul_sum _ _ _
        _ ≤ ∑ i : Fin v, A_tot * badCount i (σ i) :=
          Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hBadAt_le i)
        _ ≤ ∑ i : Fin v, T.card * (rules i).card :=
          Finset.sum_le_sum fun i _ => hσ i
        _ = T.card * R := (Finset.mul_sum _ _ _).symm
        _ ≤ T.card * (R + 1) := Nat.mul_le_mul_left _ (Nat.le_succ R)
    have h2 : (2 * T_bad.card) * (R + 1) ≤ T.card * (R + 1) := by
      simpa only [A_tot, mul_assoc, mul_left_comm, mul_comm] using h1
    exact Nat.le_of_mul_le_mul_right h2 (Nat.succ_pos R)
  have hT_good_ge : T.card ≤ 2 * T_good.card := by
    have hpart : T_good.card + T_bad.card = T.card := by
      have hsdiff : T_good = (Finset.univ : Finset ↥T) \ T_bad := by
        ext w; simp [T_good]
      rw [hsdiff, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T_bad),
        Finset.card_univ, Fintype.card_coe]
    omega
  -- Pigeonhole over bin vectors `(i : Fin v) → Fin (K i)`.
  let BinSpace := (i : Fin v) → Fin (K i)
  let binVec (w : ↥T) : BinSpace := fun i => (f i (projSub i w)).1
  have hBinSpace_ne : (Finset.univ : Finset BinSpace).Nonempty :=
    ⟨fun i => ⟨0, hK_pos i⟩, Finset.mem_univ _⟩
  obtain ⟨c₀, -, hc₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset BinSpace)
    (fun b => (T_good.filter fun w => binVec w = b).card) hBinSpace_ne
  let T' : Finset ↥T := T_good.filter fun w => binVec w = c₀
  have hT'_ge : T_good.card ≤ (∏ i : Fin v, K i) * T'.card := by
    have hfib : T_good.card = ∑ b : BinSpace, (T_good.filter fun w => binVec w = b).card := by
      simpa using (Finset.sum_card_fiberwise_eq_card_filter (s := T_good)
        (t := (Finset.univ : Finset BinSpace)) (g := binVec)).symm
    calc
      T_good.card = ∑ b : BinSpace, (T_good.filter fun w => binVec w = b).card := hfib
      _ ≤ ∑ _b : BinSpace, T'.card :=
          Finset.sum_le_sum fun b _ => hc₀_max b (Finset.mem_univ b)
      _ = Fintype.card BinSpace * T'.card := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = (∏ i : Fin v, K i) * T'.card := by
          simp [BinSpace, Fintype.card_pi, Fintype.card_fin]
  -- Encode second coordinates `(f i (projSub i w)).2 : Fin L` into `Bits t`.
  have hL_card : L = Fintype.card (Bits t) := by
    simp [L]
  let equivBits : Fin L ≃ Bits t := (finCongr hL_card).trans (Fintype.equivFin (Bits t)).symm
  let encode (w : ↥T') : Tuples v t := fun i => equivBits (f i (projSub i w.val)).2
  have hencode_coord_inj (w₁ w₂ : ↥T') (i : Fin v) (heq : encode w₁ i = encode w₂ i) :
      projElem i w₁.val.val = projElem i w₂.val.val := by
    have h2 : (f i (projSub i w₁.val)).2 = (f i (projSub i w₂.val)).2 :=
      equivBits.injective heq
    have h1 : (f i (projSub i w₁.val)).1 = (f i (projSub i w₂.val)).1 := by
      have hb1 := (Finset.mem_filter.mp w₁.property).2
      have hb2 := (Finset.mem_filter.mp w₂.property).2
      exact (congrFun hb1 i).trans (congrFun hb2 i).symm
    exact congrArg Subtype.val (hf_inj i (Prod.ext h1 h2))
  have hencode_inj : Function.Injective encode := by
    intro w₁ w₂ h
    apply Subtype.ext
    apply Subtype.ext
    funext k
    apply Subtype.ext
    funext i
    exact congrFun (hencode_coord_inj w₁ w₂ i (congrFun h i)) k
  let Z : Finset (Tuples v t) := Finset.univ.image encode
  have hZ_card : Z.card = T'.card := by
    rw [Finset.card_image_of_injective _ hencode_inj, Finset.card_univ, Fintype.card_coe]
  have hZ_rules : RuleStorageSet rules Z := by
    intro x hx y hy i S hS hagree
    obtain ⟨w₁, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w₂, -, rfl⟩ := Finset.mem_image.mp hy
    have hprojS : projSet S w₂.val.val = projSet S w₁.val.val := by
      funext k j
      exact (congrFun (hencode_coord_inj w₁ w₂ j.val (hagree j.val j.property)) k).symm
    have hpe : projElem i w₁.val.val = projElem i w₂.val.val := by
      by_contra hne
      have hw1_good : w₁.val ∉ T_bad :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp w₁.property).1).2
      have hw1_bad : w₁.val ∈ T_bad := by
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        refine ⟨S, hS, projSub i w₂.val, ?_, ?_⟩
        · refine Finset.mem_erase.mpr ⟨fun hsub => hne (congrArg Subtype.val hsub).symm, ?_⟩
          refine Finset.mem_image.mpr ⟨⟨w₂.val.val,
            Finset.mem_filter.mpr ⟨w₂.val.property, hprojS⟩⟩, Finset.mem_attach _ _, rfl⟩
        · have hb1 := (Finset.mem_filter.mp w₁.property).2
          have hb2 := (Finset.mem_filter.mp w₂.property).2
          exact (congrFun hb2 i).trans (congrFun hb1 i).symm
      exact hw1_good hw1_bad
    have hsub_eq : projSub i w₁.val = projSub i w₂.val := Subtype.ext hpe
    simp only [encode, hsub_eq]
  -- Upper bound `∏ i, K i` using `μ`.
  have hK_ub (i : Fin v) :
      (K i : ℝ) ≤ (4 * ((R : ℝ) + 1)) * (2 : ℝ) ^ ((n : ℝ) * μ i) := by
    have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * μ i) :=
      Real.one_le_rpow (by norm_num) (mul_nonneg hn_pos.le (hμ0 i))
    have hsup_le :
        ((((rules i).sup fun S =>
            Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * (H (insert i S) - H S)))) : ℕ) : ℝ) ≤
          2 * (2 : ℝ) ^ ((n : ℝ) * μ i) := by
      by_cases hne_r : (rules i).Nonempty
      · obtain ⟨S, hS, hEq⟩ := Finset.exists_mem_eq_sup (rules i) hne_r
          (fun S => Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * (H (insert i S) - H S))))
        rw [hEq]
        have hceil_lt : (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * (H (insert i S) - H S))) : ℝ) <
            (2 : ℝ) ^ ((n : ℝ) * (H (insert i S) - H S)) + 1 :=
          Nat.ceil_lt_add_one (Real.rpow_pos_of_pos (by norm_num) _).le
        have hmono : (2 : ℝ) ^ ((n : ℝ) * (H (insert i S) - H S)) ≤
            (2 : ℝ) ^ ((n : ℝ) * μ i) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mul_le_mul_of_nonneg_left (hμc i S hS) hn_pos.le)
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne_r]
        simp only [Finset.sup_empty, bot_eq_zero, Nat.cast_zero]
        positivity
    have hB_ub : (B i : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * μ i) := by
      dsimp only [B]
      rw [Nat.cast_max, Nat.cast_one]
      exact max_le (by linarith) hsup_le
    have hbranch1 : ((A_tot * B i : ℕ) : ℝ) ≤ (4 * ((R : ℝ) + 1)) * (2 : ℝ) ^ ((n : ℝ) * μ i) := by
      have hA_eq : (A_tot : ℝ) = 2 * ((R : ℝ) + 1) := by
        dsimp only [A_tot]; push_cast; ring
      rw [Nat.cast_mul, hA_eq]
      nlinarith
    have hbranch2 :
        (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * H {i}) / (L : ℝ)) : ℝ) ≤
          (4 * ((R : ℝ) + 1)) * (2 : ℝ) ^ ((n : ℝ) * μ i) := by
      have hL_ge : (2 : ℝ) ^ ((n : ℝ) * α) ≤ (L : ℝ) := by
        have hcast : (L : ℝ) = (2 : ℝ) ^ (t : ℝ) := by
          dsimp only [L]; rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
        rw [hcast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
      have hdiv_le : (2 : ℝ) ^ ((n : ℝ) * H {i}) / (L : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * μ i) := by
        calc
          (2 : ℝ) ^ ((n : ℝ) * H {i}) / (L : ℝ)
              ≤ (2 : ℝ) ^ ((n : ℝ) * H {i}) / (2 : ℝ) ^ ((n : ℝ) * α) :=
                div_le_div_of_nonneg_left (Real.rpow_pos_of_pos (by norm_num) _).le
                  (Real.rpow_pos_of_pos (by norm_num) _) hL_ge
          _ = (2 : ℝ) ^ ((n : ℝ) * (H {i} - α)) := by
                rw [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2), mul_sub]
          _ ≤ (2 : ℝ) ^ ((n : ℝ) * μ i) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num)
                  (mul_le_mul_of_nonneg_left (hμm i) hn_pos.le)
      have hceil_lt : (Nat.ceil ((2 : ℝ) ^ ((n : ℝ) * H {i}) / (L : ℝ)) : ℝ) <
          (2 : ℝ) ^ ((n : ℝ) * H {i}) / (L : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hR0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg _
      nlinarith
    dsimp only [K]
    rw [Nat.cast_max]
    exact max_le hbranch1 hbranch2
  have hprod_K :
      ((∏ i : Fin v, K i : ℕ) : ℝ) ≤
        (4 * ((R : ℝ) + 1)) ^ v * (2 : ℝ) ^ ((n : ℝ) * ∑ i : Fin v, μ i) := by
    rw [Nat.cast_prod]
    calc
      ∏ i : Fin v, (K i : ℝ)
          ≤ ∏ i : Fin v, ((4 * ((R : ℝ) + 1)) * (2 : ℝ) ^ ((n : ℝ) * μ i)) :=
            Finset.prod_le_prod₀ (s := Finset.univ)
              (f := fun i => (K i : ℝ))
              (g := fun i => (4 * ((R : ℝ) + 1)) * (2 : ℝ) ^ ((n : ℝ) * μ i))
              (fun i _ => Nat.cast_nonneg _) (fun i _ => hK_ub i)
      _ = (∏ _i : Fin v, (4 * ((R : ℝ) + 1))) * ∏ i : Fin v, (2 : ℝ) ^ ((n : ℝ) * μ i) :=
            Finset.prod_mul_distrib
      _ = (4 * ((R : ℝ) + 1)) ^ v * (2 : ℝ) ^ (∑ i : Fin v, (n : ℝ) * μ i) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ = (4 * ((R : ℝ) + 1)) ^ v * (2 : ℝ) ^ ((n : ℝ) * ∑ i : Fin v, μ i) := by
            rw [← Finset.mul_sum]
  -- Combine type-class lower bound with `T.card ≤ 2 * (∏ i, K i) * Z.card`.
  have hT_Z : (T.card : ℝ) ≤ 2 * ((∏ i : Fin v, K i : ℕ) : ℝ) * (Z.card : ℝ) := by
    have hnat : T.card ≤ 2 * ((∏ i : Fin v, K i) * Z.card) := by
      rw [hZ_card]
      exact hT_good_ge.trans (Nat.mul_le_mul_left 2 hT'_ge)
    have hr : (T.card : ℝ) ≤ ((2 * ((∏ i : Fin v, K i) * Z.card) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    simpa [Nat.cast_mul, mul_assoc] using hr
  have hlb := typeClass_card_lb_exact 𝒜 hn c hsum
  have hcomb :
      (2 : ℝ) ^ ((n : ℝ) * H Finset.univ) ≤
        ((2 : ℝ) * (4 * ((R : ℝ) + 1)) ^ v * ((n + 1 : ℝ) ^ 𝒜.card) * (Z.card : ℝ)) *
          (2 : ℝ) ^ ((n : ℝ) * ∑ i : Fin v, μ i) := by
    calc
      (2 : ℝ) ^ ((n : ℝ) * H Finset.univ)
          ≤ ((n + 1 : ℝ) ^ 𝒜.card) * (T.card : ℝ) := hlb
      _ ≤ ((n + 1 : ℝ) ^ 𝒜.card) * (2 * ((∏ i : Fin v, K i : ℕ) : ℝ) * (Z.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hT_Z (by positivity)
      _ ≤ ((n + 1 : ℝ) ^ 𝒜.card) *
            (2 * ((4 * ((R : ℝ) + 1)) ^ v * (2 : ℝ) ^ ((n : ℝ) * ∑ i : Fin v, μ i)) *
              (Z.card : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_K (by positivity))
                (Nat.cast_nonneg _))
              (by positivity)
      _ = ((2 : ℝ) * (4 * ((R : ℝ) + 1)) ^ v * ((n + 1 : ℝ) ^ 𝒜.card) * (Z.card : ℝ)) *
            (2 : ℝ) ^ ((n : ℝ) * ∑ i : Fin v, μ i) := by ring
  refine ⟨Z, hZ_rules, ?_⟩
  have hpos_sum : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * ∑ i : Fin v, μ i) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hdiv := (div_le_iff₀ hpos_sum).mpr hcomb
  rwa [← Real.rpow_sub (by norm_num : (0 : ℝ) < 2), ← mul_sub] at hdiv

/-- Convergence of the balanced-binning rate lower bound sequence along `n_L = (L + 1) * D₀`,
`t_L = ⌈n_L * α⌉`. -/
private lemma tendsto_balanced_rate_seq {D₀ : ℕ} (hD₀ : 0 < D₀) {α : ℝ} (hα : 0 < α)
    (rVal Cconst : ℝ) (aCard : ℕ) :
    let nSeq (L : ℕ) : ℕ := (L + 1) * D₀
    let tSeq (L : ℕ) : ℕ := Nat.ceil ((nSeq L : ℝ) * α)
    Tendsto
      (fun L : ℕ =>
        ((nSeq L : ℝ) / (tSeq L : ℝ)) * rVal -
          (Real.logb 2 Cconst + (aCard : ℝ) * Real.logb 2 ((nSeq L : ℝ) + 1)) / (tSeq L : ℝ))
      atTop (𝓝 (rVal / α)) := by
  intro nSeq tSeq
  have hn_tendsto : Tendsto (fun L : ℕ => (nSeq L : ℝ)) atTop atTop := by
    have hD₀_pos : (0 : ℝ) < (D₀ : ℝ) := Nat.cast_pos.mpr hD₀
    have h1 : Tendsto (fun L : ℕ => ((L : ℝ) + 1) * (D₀ : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hD₀_pos
    simpa [nSeq, Nat.cast_mul, Nat.cast_add] using h1
  have ht_tendsto : Tendsto (fun L : ℕ => (tSeq L : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun L => Nat.le_ceil ((nSeq L : ℝ) * α)) ?_
    exact hn_tendsto.atTop_mul_const hα
  have ht_div_n : Tendsto (fun L : ℕ => (tSeq L : ℝ) / (nSeq L : ℝ)) atTop (𝓝 α) := by
    have hinv : Tendsto (fun L : ℕ => (1 : ℝ) / (nSeq L : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hn_tendsto
    have hupper : Tendsto (fun L : ℕ => α + (1 : ℝ) / (nSeq L : ℝ)) atTop (𝓝 α) := by
      simpa using tendsto_const_nhds.add hinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper ?_ ?_
    · intro L
      have hn_pos : (0 : ℝ) < (nSeq L : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos L) hD₀)
      rw [le_div_iff₀ hn_pos, mul_comm]
      exact Nat.le_ceil _
    · intro L
      have hn_pos : (0 : ℝ) < (nSeq L : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos (Nat.succ_pos L) hD₀)
      have hceil_lt : (tSeq L : ℝ) < (nSeq L : ℝ) * α + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      rw [div_le_iff₀ hn_pos]
      have : (α + 1 / (nSeq L : ℝ)) * (nSeq L : ℝ) = (nSeq L : ℝ) * α + 1 := by
        field_simp [hn_pos.ne']
      linarith
  have hn_div_t : Tendsto (fun L : ℕ => (nSeq L : ℝ) / (tSeq L : ℝ)) atTop (𝓝 (1 / α)) := by
    have h1 : Tendsto (fun L : ℕ => ((tSeq L : ℝ) / (nSeq L : ℝ))⁻¹) atTop (𝓝 α⁻¹) :=
      ht_div_n.inv₀ hα.ne'
    simpa [inv_div, one_div] using h1
  have hconst_zero : Tendsto (fun L : ℕ => Real.logb 2 Cconst / (tSeq L : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht_tendsto
  have hlog_zero :
      Tendsto (fun L : ℕ => (aCard : ℝ) * Real.logb 2 ((nSeq L : ℝ) + 1) / (tSeq L : ℝ))
        atTop (𝓝 0) := by
    have hlog_id : Tendsto (fun x : ℝ => Real.logb 2 x / x) atTop (𝓝 0) := by
      have hnat := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have hnat' : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
        simpa using hnat
      have hdiv : Tendsto (fun x : ℝ => (Real.log x / x) / Real.log 2) atTop (𝓝 (0 / Real.log 2)) :=
        hnat'.div_const (Real.log 2)
      simpa [Real.logb, div_div, mul_comm] using hdiv
    have hn1_tendsto : Tendsto (fun L : ℕ => (nSeq L : ℝ) + 1) atTop atTop :=
      hn_tendsto.atTop_add tendsto_const_nhds
    have hratio_le : Tendsto (fun L : ℕ => ((nSeq L : ℝ) + 1) / (tSeq L : ℝ)) atTop (𝓝 (1 / α)) := by
      have h1 : Tendsto (fun L : ℕ => (nSeq L : ℝ) / (tSeq L : ℝ) + 1 / (tSeq L : ℝ))
          atTop (𝓝 (1 / α + 0)) :=
        hn_div_t.add (tendsto_const_nhds.div_atTop ht_tendsto)
      simpa [add_div] using h1
    have hprod := (hlog_id.comp hn1_tendsto).mul hratio_le
    have hmul := hprod.const_mul (aCard : ℝ)
    simp only [zero_mul, mul_zero] at hmul
    refine hmul.congr fun L => ?_
    have hn1_ne : (nSeq L : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [Function.comp_def]
    field_simp [hn1_ne]
  have hmain : Tendsto (fun L : ℕ => ((nSeq L : ℝ) / (tSeq L : ℝ)) * rVal)
      atTop (𝓝 (rVal / α)) := by
    simpa [one_div, inv_mul_eq_div] using hn_div_t.mul_const rVal
  have herr : Tendsto (fun L : ℕ =>
      (Real.logb 2 Cconst + (aCard : ℝ) * Real.logb 2 ((nSeq L : ℝ) + 1)) / (tSeq L : ℝ))
      atTop (𝓝 0) := by
    simpa [add_div] using hconst_zero.add hlog_zero
  simpa using hmain.sub herr

set_option maxHeartbeats 600000 in
/-- Asymptotic balanced-binning achievability for any multi-rule recovery system and any
profile `h ∈ entropyCone v`. -/
private lemma ruleStorageRate_ge_of_mem_entropyCone {v : ℕ}
    (rules : Fin v → Finset (Finset (Fin v)))
    (hrules : ∀ i : Fin v, ∀ S ∈ rules i, i ∉ S)
    (maxCard : ℕ → ℕ) (hmax_pos : ∀ t : ℕ, 0 < maxCard t)
    (hmax_ge : ∀ t : ℕ, ∀ Z : Finset (Tuples v t), RuleStorageSet rules Z → Z.card ≤ maxCard t)
    {R_asymp : ℝ} (hrate_le : ∀ t : ℕ, 0 < t → Real.logb 2 (maxCard t) / t ≤ R_asymp)
    {h : Profile v} (hh : h ∈ entropyCone v) {α : ℝ} (hα : 0 < α) (μ : Fin v → ℝ)
    (hμ0 : ∀ i : Fin v, 0 ≤ μ i)
    (hμm : ∀ i : Fin v, h {i} - α ≤ μ i)
    (hμc : ∀ i : Fin v, ∀ S ∈ rules i, h (insert i S) - h S ≤ μ i) :
    (h Finset.univ - ∑ i : Fin v, μ i) / α ≤ R_asymp := by
  let R : ℕ := ∑ i : Fin v, (rules i).card
  let Cconst : ℝ := (2 : ℝ) * (4 * ((R : ℝ) + 1)) ^ v
  have hC_pos : 0 < Cconst := by positivity
  -- Prove for every `ξ > 0` that `(h univ - ∑ μ - (1 + 2v) ξ) / α ≤ R_asymp`.
  have hfor_xi : ∀ ξ : ℝ, 0 < ξ →
      (h Finset.univ - ∑ i : Fin v, μ i - (1 + 2 * (v : ℝ)) * ξ) / α ≤ R_asymp := by
    intro ξ hξ
    obtain ⟨A, 𝒜, _, D₀, c₀, hD₀, hsum₀, happrox₀⟩ :=
      exists_rational_law_approx_of_mem_entropyCone hh hξ
    let Q₀ : ↥𝒜 → ℝ := fun x => (c₀ x : ℝ) / (D₀ : ℝ)
    let H : Finset (Fin v) → ℝ := entropyProfile Q₀ Subtype.val
    let μ_ξ (i : Fin v) : ℝ := μ i + 2 * ξ
    have hμξ0 : ∀ i : Fin v, 0 ≤ μ_ξ i := fun i => by dsimp only [μ_ξ]; linarith [hμ0 i]
    have hμξm : ∀ i : Fin v, H {i} - α ≤ μ_ξ i := fun i => by
      have habs := (abs_le.mp (happrox₀ {i})).1
      dsimp only [μ_ξ, H, Q₀] at habs ⊢
      linarith [hμm i]
    have hμξc : ∀ i : Fin v, ∀ S ∈ rules i, H (insert i S) - H S ≤ μ_ξ i := fun i S hS => by
      have h1 := (abs_le.mp (happrox₀ (insert i S))).1
      have h2 := (abs_le.mp (happrox₀ S)).2
      dsimp only [μ_ξ, H, Q₀] at h1 h2 ⊢
      linarith [hμc i S hS]
    let nSeq (L : ℕ) : ℕ := (L + 1) * D₀
    let tSeq (L : ℕ) : ℕ := Nat.ceil ((nSeq L : ℝ) * α)
    let rVal : ℝ := H Finset.univ - ∑ i : Fin v, μ_ξ i
    let f (L : ℕ) : ℝ :=
      ((nSeq L : ℝ) / (tSeq L : ℝ)) * rVal -
        (Real.logb 2 Cconst + (𝒜.card : ℝ) * Real.logb 2 ((nSeq L : ℝ) + 1)) / (tSeq L : ℝ)
    have hf_le (L : ℕ) : f L ≤ R_asymp := by
      have hn : 0 < nSeq L := Nat.mul_pos (Nat.succ_pos L) hD₀
      have hn_rpos : (0 : ℝ) < (nSeq L : ℝ) := Nat.cast_pos.mpr hn
      have ht_pos : 0 < tSeq L := Nat.ceil_pos.mpr (mul_pos hn_rpos hα)
      have ht_rpos : (0 : ℝ) < (tSeq L : ℝ) := Nat.cast_pos.mpr ht_pos
      let cL : ↥𝒜 → ℕ := fun x => (L + 1) * c₀ x
      have hsumL : ∑ x : ↥𝒜, cL x = nSeq L := by
        dsimp only [cL, nSeq]
        rw [← Finset.mul_sum, hsum₀]
      have hQL : (fun x : ↥𝒜 => (cL x : ℝ) / (nSeq L : ℝ)) = Q₀ := by
        funext x
        dsimp only [cL, nSeq, Q₀]
        rw [Nat.cast_mul, Nat.cast_mul]
        have hL1 : ((L + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        exact mul_div_mul_left _ _ hL1
      have hμL_m : ∀ i : Fin v,
          entropyProfile (fun x : ↥𝒜 => (cL x : ℝ) / (nSeq L : ℝ)) Subtype.val {i} - α ≤ μ_ξ i := by
        rw [hQL]; exact hμξm
      have hμL_c : ∀ i : Fin v, ∀ S ∈ rules i,
          entropyProfile (fun x : ↥𝒜 => (cL x : ℝ) / (nSeq L : ℝ)) Subtype.val (insert i S) -
            entropyProfile (fun x : ↥𝒜 => (cL x : ℝ) / (nSeq L : ℝ)) Subtype.val S ≤ μ_ξ i := by
        rw [hQL]; exact hμξc
      obtain ⟨Z, hZ_rules, hZ_lb⟩ :=
        exists_ruleStorageSet_of_balanced_binning rules hrules 𝒜 hn cL hsumL μ_ξ hμξ0 hμL_m hμL_c
      rw [hQL] at hZ_lb
      have hmax_r : (Z.card : ℝ) ≤ (maxCard (tSeq L) : ℝ) := by
        exact_mod_cast hmax_ge (tSeq L) Z hZ_rules
      have hZ_lb_max :
          (2 : ℝ) ^ ((nSeq L : ℝ) * rVal) ≤
            (Cconst * ((nSeq L + 1 : ℝ) ^ 𝒜.card)) * (maxCard (tSeq L) : ℝ) := by
        have hZ_lb' : (2 : ℝ) ^ ((nSeq L : ℝ) * rVal) ≤
            (Cconst * ((nSeq L + 1 : ℝ) ^ 𝒜.card)) * (Z.card : ℝ) := hZ_lb
        exact hZ_lb'.trans (mul_le_mul_of_nonneg_left hmax_r (by positivity))
      have hlog_ineq :
          (nSeq L : ℝ) * rVal ≤
            Real.logb 2 Cconst + (𝒜.card : ℝ) * Real.logb 2 ((nSeq L : ℝ) + 1) +
              Real.logb 2 (maxCard (tSeq L)) := by
        have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
          (Real.rpow_pos_of_pos (by norm_num) _) hZ_lb_max
        rw [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1),
          Real.logb_mul (by positivity) (Nat.cast_pos.mpr (hmax_pos _)).ne',
          Real.logb_mul hC_pos.ne' (by positivity),
          Real.logb_pow] at h1
        exact h1
      have hdiv : f L ≤ Real.logb 2 (maxCard (tSeq L)) / (tSeq L : ℝ) := by
        rw [le_div_iff₀ ht_rpos]
        dsimp only [f]
        rw [sub_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ ht_rpos.ne',
          div_mul_cancel₀ _ ht_rpos.ne']
        linarith [hlog_ineq]
      exact hdiv.trans (hrate_le (tSeq L) ht_pos)
    have hf_lim : Tendsto f atTop (𝓝 (rVal / α)) :=
      tendsto_balanced_rate_seq hD₀ hα rVal Cconst 𝒜.card
    have hrVal_le : rVal / α ≤ R_asymp :=
      le_of_tendsto hf_lim (Eventually.of_forall hf_le)
    have hH_univ_ge : h Finset.univ - ξ ≤ H Finset.univ := by
      have := (abs_le.mp (happrox₀ Finset.univ)).2
      dsimp only [H, Q₀] at this ⊢
      linarith
    have hsum_μξ : ∑ i : Fin v, μ_ξ i = (∑ i : Fin v, μ i) + 2 * (v : ℝ) * ξ := by
      simp only [μ_ξ, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    have hcmp :
        (h Finset.univ - ∑ i : Fin v, μ i - (1 + 2 * (v : ℝ)) * ξ) / α ≤ rVal / α := by
      refine div_le_div_of_nonneg_right ?_ hα.le
      dsimp only [rVal]
      linarith
    exact hcmp.trans hrVal_le
  -- Pass `ξ ↓ 0`.
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hden_pos : (0 : ℝ) < (1 + 2 * (v : ℝ)) / α := by positivity
  let ξ : ℝ := ε / ((1 + 2 * (v : ℝ)) / α)
  have hξ_pos : 0 < ξ := div_pos hε hden_pos
  have hstep := hfor_xi ξ hξ_pos
  have herr_eq : ((1 + 2 * (v : ℝ)) * ξ) / α = ε := by
    dsimp only [ξ]
    field_simp [hα.ne', hden_pos.ne']
  rw [sub_div, herr_eq] at hstep
  linarith

/-- **General single-unicast type-class achievability**: for every index instance
`I : IndexInstance v`, every profile `h ∈ entropyCone v`, and every slope `α > 0`,
`(h univ - ∑ i, max (h (insert i (I.side i)) - h (I.side i)) (h {i} - α)) / α ≤ γ(I)`. -/
theorem asymptoticStorageRate_ge_of_mem_entropyCone {v : ℕ} (I : IndexInstance v)
    {h : Profile v} (hh : h ∈ entropyCone v) {α : ℝ} (hα : 0 < α) :
    (h Finset.univ -
        ∑ i : Fin v, max (h (insert i (I.side i)) - h (I.side i)) (h {i} - α)) / α ≤
      AsymptoticStorageRate I := by
  let rules (i : Fin v) : Finset (Finset (Fin v)) := {I.side i}
  have hrules : ∀ i : Fin v, ∀ S ∈ rules i, i ∉ S := by
    intro i S hS
    rw [Finset.mem_singleton.mp hS]
    exact I.no_self i
  refine ruleStorageRate_ge_of_mem_entropyCone rules hrules (storageMax I)
    (storageMax_pos I) (fun t Z hZ => ?_) (fun t ht => storageRate_le I ht) hh hα
    (fun i => max (h (insert i (I.side i)) - h (I.side i)) (h {i} - α))
    (fun i => le_trans (sub_nonneg.mpr (entropyCone_le_insert hh (I.side i) i)) (le_max_left _ _))
    (fun i => le_max_right _ _)
    (fun i S hS => by rw [Finset.mem_singleton.mp hS]; exact le_max_left _ _)
  have hSt : StorageSet I Z := fun x hx y hy i hside =>
    hZ x hx y hy i (I.side i) (Finset.mem_singleton_self _) hside
  exact hSt.card_le

/-- **General entropy-to-storage inequality (generalized)**: for every single-unicast
`I : IndexInstance v`, every `h ∈ entropyCone v`, and any `u < b` with `∀ i, h {i} ≤ b`,
`h univ ≤ v * u + (b - u) * γ(I) + ∑ i, max 0 (h (insert i (I.side i)) - h (I.side i) - u)`. -/
theorem entropy_le_um08_of_mem_entropyCone {v : ℕ} (I : IndexInstance v)
    {h : Profile v} (hh : h ∈ entropyCone v) {b u : ℝ} (hub : u < b)
    (hb : ∀ i : Fin v, h {i} ≤ b) :
    h Finset.univ ≤
      (v : ℝ) * u + (b - u) * AsymptoticStorageRate I +
        ∑ i : Fin v, max 0 (h (insert i (I.side i)) - h (I.side i) - u) := by
  have hα : 0 < b - u := sub_pos.mpr hub
  have hgen := asymptoticStorageRate_ge_of_mem_entropyCone I hh hα
  have hmul : h Finset.univ -
      ∑ i : Fin v, max (h (insert i (I.side i)) - h (I.side i)) (h {i} - (b - u)) ≤
      (b - u) * AsymptoticStorageRate I := by
    have := (div_le_iff₀ hα).mp hgen
    linarith
  have hsum_le :
      ∑ i : Fin v, max (h (insert i (I.side i)) - h (I.side i)) (h {i} - (b - u)) ≤
        (v : ℝ) * u + ∑ i : Fin v, max 0 (h (insert i (I.side i)) - h (I.side i) - u) := by
    have hvu : (v : ℝ) * u = ∑ _i : Fin v, u := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hvu, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hhi : h {i} - (b - u) ≤ u := by linarith [hb i]
    have hmax : max (h (insert i (I.side i)) - h (I.side i)) (h {i} - (b - u)) ≤
        max (h (insert i (I.side i)) - h (I.side i)) u :=
      max_le_max le_rfl hhi
    have heq : max (h (insert i (I.side i)) - h (I.side i)) u =
        u + max 0 (h (insert i (I.side i)) - h (I.side i) - u) := by
      rcases le_total (h (insert i (I.side i)) - h (I.side i)) u with hle | hge
      · rw [max_eq_right hle, max_eq_left (by linarith)]; ring
      · rw [max_eq_left hge, max_eq_right (by linarith)]; ring
    linarith
  linarith

/-- Exact entropic inner bound for any single-unicast index instance `I`:
any `h ∈ entropyCone v` with `h {i} ≤ 1` and `h (insert i (I.side i)) = h (I.side i)`
satisfies `h univ ≤ AsymptoticStorageRate I`. -/
theorem asymptoticStorageRate_ge_of_exact_entropyCone {v : ℕ} (I : IndexInstance v)
    {h : Profile v} (hh : h ∈ entropyCone v)
    (h1 : ∀ i : Fin v, h {i} ≤ 1)
    (hdet : ∀ i : Fin v, h (insert i (I.side i)) = h (I.side i)) :
    h Finset.univ ≤ AsymptoticStorageRate I := by
  have hgen := asymptoticStorageRate_ge_of_mem_entropyCone I hh one_pos
  have hzero : ∀ i : Fin v,
      max (h (insert i (I.side i)) - h (I.side i)) (h {i} - 1) = 0 := fun i => by
    rw [hdet i, sub_self, max_eq_left (by linarith [h1 i])]
  simpa [hzero] using hgen

/-- Exact entropic upper bound on `BroadcastRate I` for any single-unicast index instance `I`. -/
theorem broadcastRate_le_of_exact_entropyCone {v : ℕ} (I : IndexInstance v)
    {h : Profile v} (hh : h ∈ entropyCone v)
    (h1 : ∀ i : Fin v, h {i} ≤ 1)
    (hdet : ∀ i : Fin v, h (insert i (I.side i)) = h (I.side i)) :
    BroadcastRate I ≤ (v : ℝ) - h Finset.univ := by
  rw [broadcastRate_eq_sub_storageRate]
  linarith [asymptoticStorageRate_ge_of_exact_entropyCone I hh h1 hdet]

/-- Exact entropic upper bound on `ZeroErrorBroadcastRate I` for any single-unicast `I`. -/
theorem zeroErrorBroadcastRate_le_of_exact_entropyCone {v : ℕ} (I : IndexInstance v)
    {h : Profile v} (hh : h ∈ entropyCone v)
    (h1 : ∀ i : Fin v, h {i} ≤ 1)
    (hdet : ∀ i : Fin v, h (insert i (I.side i)) = h (I.side i)) :
    ZeroErrorBroadcastRate I ≤ (v : ℝ) - h Finset.univ := by
  rw [zeroErrorBroadcastRate_eq_broadcastRate]
  exact broadcastRate_le_of_exact_entropyCone I hh h1 hdet

/-- Entropic feasible region for a single-unicast index instance `I`: profiles in
`entropyCone v` with unit-bounded single-symbol entropies `h {i} ≤ 1` and exact side-information
determinism `h (insert i (I.side i)) = h (I.side i)`. -/
def IndexEntropicFeasible {v : ℕ} (I : IndexInstance v) : Set (Profile v) :=
  {h ∈ entropyCone v | (∀ i : Fin v, h {i} ≤ 1) ∧
    ∀ i : Fin v, h (insert i (I.side i)) = h (I.side i)}

/-- Every nonempty `StorageSet I` at blocklength `t > 0` induces a profile in
`IndexEntropicFeasible I` whose total entropy equals `log₂ |S| / t`. -/
theorem StorageSet.storageEntropy_mem_entropicFeasible {v t : ℕ} {I : IndexInstance v}
    {S : Finset (Tuples v t)} (hS : StorageSet I S) (hne : S.Nonempty) (ht : 0 < t) :
    storageEntropy S ∈ IndexEntropicFeasible I ∧
      storageEntropy S Finset.univ = Real.logb 2 S.card / (t : ℝ) := by
  have : Nonempty ↥S := hne.to_subtype
  refine ⟨⟨normalized_uniform_mem (fun x : ↥S => x.val) ht, fun i => ?_, fun i => ?_⟩, ?_⟩
  · simpa using storageEntropy_le_card hne ht {i}
  · refine le_antisymm ?_ (storageEntropy_mono S (Finset.subset_insert i (I.side i)))
    refine storageEntropy_le_of_determines fun x hx y hy hxy j hj => ?_
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact hS x hx y hy j hxy
    · exact hxy j hj'
  · exact storageEntropy_of_determines hne fun _ _ _ _ h => h

/-- **Attainment of the entropic characterization**: for every single-unicast `I`, there exists
an optimal profile `h ∈ IndexEntropicFeasible I` with `h univ = AsymptoticStorageRate I`. -/
theorem exists_entropicFeasible_eq_asymptoticStorageRate {v : ℕ} (I : IndexInstance v) :
    ∃ h ∈ IndexEntropicFeasible I, h Finset.univ = AsymptoticStorageRate I := by
  have hex (k : ℕ) : ∃ S : Finset (Tuples v (k + 1)),
      StorageSet I S ∧ S.card = storageMax I (k + 1) := exists_storageMax I (k + 1)
  choose S hS hScard using hex
  let seq (k : ℕ) : Profile v := storageEntropy (S k)
  let Kbox : Set (Profile v) :=
    Set.pi Set.univ fun (_ : Finset (Fin v)) => Set.Icc (0 : ℝ) (v : ℝ)
  have hKbox : IsCompact Kbox := isCompact_univ_pi fun _ => isCompact_Icc
  have hne (k : ℕ) : (S k).Nonempty :=
    Finset.card_pos.mp (hScard k ▸ storageMax_pos I (k + 1))
  have hmem_feas (k : ℕ) : seq k ∈ IndexEntropicFeasible I :=
    ((hS k).storageEntropy_mem_entropicFeasible (hne k) (Nat.succ_pos k)).1
  have hmem_box (k : ℕ) : seq k ∈ Kbox := by
    intro W _
    refine ⟨?_, ?_⟩
    · rw [← storageEntropy_empty (hne k)]
      exact storageEntropy_mono (S k) (Finset.empty_subset W)
    · refine (storageEntropy_le_card (hne k) (Nat.succ_pos k) W).trans ?_
      exact_mod_cast (Finset.card_le_univ W).trans (by simp)
  have hclosed : IsClosed (IndexEntropicFeasible I) := by
    have h1 : IsClosed (entropyCone v) := isClosed_closure
    have h2 : IsClosed {h : Profile v | ∀ i : Fin v, h {i} ≤ 1} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le (continuous_apply {i}) continuous_const
    have h3 : IsClosed {h : Profile v | ∀ i : Fin v, h (insert i (I.side i)) = h (I.side i)} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i =>
        isClosed_eq (continuous_apply (insert i (I.side i))) (continuous_apply (I.side i))
    exact h1.inter (h2.inter h3)
  obtain ⟨hstar, -, φ, hφ_mono, hφ_lim⟩ := hKbox.tendsto_subseq hmem_box
  have hstar_mem : hstar ∈ IndexEntropicFeasible I :=
    hclosed.mem_of_tendsto hφ_lim (Eventually.of_forall fun k => hmem_feas (φ k))
  have hlim_seq : Tendsto (fun k : ℕ => seq k Finset.univ) atTop (𝓝 (AsymptoticStorageRate I)) := by
    have h1 := (tendsto_storageRate I).comp (tendsto_add_atTop_nat 1)
    refine h1.congr fun k => ?_
    dsimp only [Function.comp_def, seq]
    rw [((hS k).storageEntropy_mem_entropicFeasible (hne k) (Nat.succ_pos k)).2, hScard k]
  have hstar_univ : hstar Finset.univ = AsymptoticStorageRate I :=
    tendsto_nhds_unique
      ((continuous_apply Finset.univ).continuousAt.tendsto.comp hφ_lim)
      (hlim_seq.comp hφ_mono.tendsto_atTop)
  exact ⟨hstar, hstar_mem, hstar_univ⟩

/-- `AsymptoticStorageRate I` is the exact maximum of `h univ` over `IndexEntropicFeasible I`. -/
theorem isGreatest_entropicFeasible {v : ℕ} (I : IndexInstance v) :
    IsGreatest ((fun h : Profile v => h Finset.univ) '' IndexEntropicFeasible I)
      (AsymptoticStorageRate I) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨h, hh, heq⟩ := exists_entropicFeasible_eq_asymptoticStorageRate I
    exact ⟨h, hh, heq⟩
  · rintro _ ⟨h, ⟨hh, h1, hdet⟩, rfl⟩
    exact asymptoticStorageRate_ge_of_exact_entropyCone I hh h1 hdet

/-- **Exact entropic characterization of `AsymptoticStorageRate I`** for every single-unicast `I`. -/
theorem asymptoticStorageRate_eq_sSup_entropicFeasible {v : ℕ} (I : IndexInstance v) :
    AsymptoticStorageRate I =
      sSup ((fun h : Profile v => h Finset.univ) '' IndexEntropicFeasible I) :=
  (isGreatest_entropicFeasible I).csSup_eq.symm

/-- `BroadcastRate I` is the exact minimum of `v - h univ` over `IndexEntropicFeasible I`. -/
theorem isLeast_broadcastRate_entropicFeasible {v : ℕ} (I : IndexInstance v) :
    IsLeast ((fun h : Profile v => (v : ℝ) - h Finset.univ) '' IndexEntropicFeasible I)
      (BroadcastRate I) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨h, hh, heq⟩ := exists_entropicFeasible_eq_asymptoticStorageRate I
    refine ⟨h, hh, ?_⟩
    dsimp only
    rw [heq, broadcastRate_eq_sub_storageRate]
  · rintro _ ⟨h, ⟨hh, h1, hdet⟩, rfl⟩
    exact broadcastRate_le_of_exact_entropyCone I hh h1 hdet

/-- **Exact entropic characterization of `BroadcastRate I`** for every single-unicast `I`. -/
theorem broadcastRate_eq_sInf_entropicFeasible {v : ℕ} (I : IndexInstance v) :
    BroadcastRate I =
      sInf ((fun h : Profile v => (v : ℝ) - h Finset.univ) '' IndexEntropicFeasible I) :=
  (isLeast_broadcastRate_entropicFeasible I).csInf_eq.symm

/-- **Exact entropic characterization of `ZeroErrorBroadcastRate I`** for every single-unicast `I`. -/
theorem zeroErrorBroadcastRate_eq_sInf_entropicFeasible {v : ℕ} (I : IndexInstance v) :
    ZeroErrorBroadcastRate I =
      sInf ((fun h : Profile v => (v : ℝ) - h Finset.univ) '' IndexEntropicFeasible I) := by
  rw [zeroErrorBroadcastRate_eq_broadcastRate]
  exact broadcastRate_eq_sInf_entropicFeasible I

/-- **General groupcast type-class achievability** for any finite matroid `M` (no `M.Reduced`
assumption needed), any `h ∈ entropyCone m`, any `α > 0`, and any nonnegative per-element bounds
`μ e` dominating `h {e} - α` and every circuit conditional entropy `h C - h (C.erase e)`. -/
theorem circuitAsymptoticStorageRate_ge_of_mem_entropyCone {m : ℕ} (M : FiniteMatroid m)
    {h : Profile m} (hh : h ∈ entropyCone m) {α : ℝ} (hα : 0 < α) (μ : Fin m → ℝ)
    (hμ0 : ∀ e : Fin m, 0 ≤ μ e)
    (hμm : ∀ e : Fin m, h {e} - α ≤ μ e)
    (hμc : ∀ p : Incidence M, h p.val.2 - h (p.val.2.erase p.val.1) ≤ μ p.val.1) :
    (h Finset.univ - ∑ e : Fin m, μ e) / α ≤ CircuitAsymptoticStorageRate M := by
  let rules (e : Fin m) : Finset (Finset (Fin m)) :=
    (M.circuits.filter fun C => e ∈ C).image (fun C => C.erase e)
  have hrules : ∀ e : Fin m, ∀ S ∈ rules e, e ∉ S := by
    intro e S hS
    obtain ⟨C, -, rfl⟩ := Finset.mem_image.mp hS
    exact Finset.notMem_erase e C
  refine ruleStorageRate_ge_of_mem_entropyCone rules hrules (circuitStorageMax M)
    (circuitStorageMax_pos M) (fun t Z hZ => ?_) (fun t ht => circuitStorageRate_le M ht)
    hh hα μ hμ0 hμm ?_
  · have hCZ : CircuitStorageSet M Z := by
      intro x hx y hy p hagree
      obtain ⟨hC, heC⟩ := (mem_incidences M).mp p.property
      have hS_mem : p.val.2.erase p.val.1 ∈ rules p.val.1 :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hC, heC⟩)
      exact hZ x hx y hy p.val.1 _ hS_mem hagree
    exact hCZ.card_le
  · intro e S hS
    obtain ⟨C, hCf, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨hC, heC⟩ := Finset.mem_filter.mp hCf
    let p : Incidence M := ⟨(e, C), (mem_incidences M).mpr ⟨hC, heC⟩⟩
    simpa only [Finset.insert_erase heC] using hμc p

/-- Entropic feasible region for main-only (groupcast) circuit storage of any finite matroid `M`:
profiles in `entropyCone m` with `h {e} ≤ 1` and exact circuit determinism `h C = h (C.erase e)`
for every circuit incidence `(e, C)`. -/
def CircuitEntropicFeasible {m : ℕ} (M : FiniteMatroid m) : Set (Profile m) :=
  {h ∈ entropyCone m | (∀ e : Fin m, h {e} ≤ 1) ∧
    ∀ p : Incidence M, h p.val.2 = h (p.val.2.erase p.val.1)}

/-- Exact entropic inner bound for `CircuitAsymptoticStorageRate M` (any finite matroid `M`). -/
theorem circuitAsymptoticStorageRate_ge_of_exact_entropyCone {m : ℕ} (M : FiniteMatroid m)
    {h : Profile m} (hh : h ∈ CircuitEntropicFeasible M) :
    h Finset.univ ≤ CircuitAsymptoticStorageRate M := by
  rcases hh with ⟨hcone, h1, hdet⟩
  have hgen := circuitAsymptoticStorageRate_ge_of_mem_entropyCone M hcone one_pos
    (fun _ => 0) (fun _ => le_rfl) (fun e => by linarith [h1 e])
    (fun p => by rw [hdet p, sub_self])
  simpa using hgen

/-- Every nonempty `CircuitStorageSet M` at blocklength `t > 0` induces a profile in
`CircuitEntropicFeasible M` with total entropy `log₂ |Z| / t`. -/
theorem CircuitStorageSet.storageEntropy_mem_entropicFeasible {m t : ℕ} {M : FiniteMatroid m}
    {Z : Finset (Tuples m t)} (hZ : CircuitStorageSet M Z) (hne : Z.Nonempty) (ht : 0 < t) :
    storageEntropy Z ∈ CircuitEntropicFeasible M ∧
      storageEntropy Z Finset.univ = Real.logb 2 Z.card / (t : ℝ) := by
  have : Nonempty ↥Z := hne.to_subtype
  refine ⟨⟨normalized_uniform_mem (fun x : ↥Z => x.val) ht, fun e => ?_, fun p => ?_⟩, ?_⟩
  · simpa using storageEntropy_le_card hne ht {e}
  · refine le_antisymm ?_ (storageEntropy_mono Z (Finset.erase_subset _ _))
    refine storageEntropy_le_of_determines fun x hx y hy hxy j hj => ?_
    by_cases hje : j = p.val.1
    · subst hje; exact hZ x hx y hy p hxy
    · exact hxy j (Finset.mem_erase.mpr ⟨hje, hj⟩)
  · exact storageEntropy_of_determines hne fun _ _ _ _ h => h

/-- **Attainment of the groupcast entropic characterization**: for every finite matroid `M`,
there exists an optimal profile `h ∈ CircuitEntropicFeasible M` with
`h univ = CircuitAsymptoticStorageRate M`. -/
theorem exists_circuitEntropicFeasible_eq_circuitAsymptoticStorageRate {m : ℕ}
    (M : FiniteMatroid m) :
    ∃ h ∈ CircuitEntropicFeasible M, h Finset.univ = CircuitAsymptoticStorageRate M := by
  let Sset : Set ℝ :=
    {r : ℝ | ∃ t : ℕ, 0 < t ∧ r = Real.logb 2 (circuitStorageMax M t) / t}
  have hSset_ne : Sset.Nonempty := ⟨_, 1, Nat.one_pos, rfl⟩
  have hSset_bdd : BddAbove Sset := by
    refine ⟨(M.rank Finset.univ : ℝ), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (circuitStorageRate_le M ht).trans (circuitAsymptoticStorageRate_le_rank M)
  have hex (k : ℕ) : ∃ t : ℕ, 0 < t ∧
      CircuitAsymptoticStorageRate M - 1 / ((k : ℝ) + 1) <
        Real.logb 2 (circuitStorageMax M t) / t := by
    have hlt : CircuitAsymptoticStorageRate M - 1 / ((k : ℝ) + 1) < sSup Sset := by
      change CircuitAsymptoticStorageRate M - 1 / ((k : ℝ) + 1) < CircuitAsymptoticStorageRate M
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    obtain ⟨_, ⟨t, ht, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup hSset_ne hlt
    exact ⟨t, ht, hgt⟩
  choose tSeq ht_pos ht_gt using hex
  have hZex (k : ℕ) : ∃ Z : Finset (Tuples m (tSeq k)),
      CircuitStorageSet M Z ∧ Z.card = circuitStorageMax M (tSeq k) :=
    exists_circuitStorageMax M (tSeq k)
  choose Z hZ hZcard using hZex
  let seq (k : ℕ) : Profile m := storageEntropy (Z k)
  let Kbox : Set (Profile m) :=
    Set.pi Set.univ fun (_ : Finset (Fin m)) => Set.Icc (0 : ℝ) (m : ℝ)
  have hKbox : IsCompact Kbox := isCompact_univ_pi fun _ => isCompact_Icc
  have hne (k : ℕ) : (Z k).Nonempty :=
    Finset.card_pos.mp (hZcard k ▸ circuitStorageMax_pos M (tSeq k))
  have hmem_feas (k : ℕ) : seq k ∈ CircuitEntropicFeasible M :=
    ((hZ k).storageEntropy_mem_entropicFeasible (hne k) (ht_pos k)).1
  have hmem_box (k : ℕ) : seq k ∈ Kbox := by
    intro W _
    refine ⟨?_, ?_⟩
    · rw [← storageEntropy_empty (hne k)]
      exact storageEntropy_mono (Z k) (Finset.empty_subset W)
    · refine (storageEntropy_le_card (hne k) (ht_pos k) W).trans ?_
      exact_mod_cast (Finset.card_le_univ W).trans (by simp)
  have hclosed : IsClosed (CircuitEntropicFeasible M) := by
    have h1 : IsClosed (entropyCone m) := isClosed_closure
    have h2 : IsClosed {h : Profile m | ∀ e : Fin m, h {e} ≤ 1} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun e => isClosed_le (continuous_apply {e}) continuous_const
    have h3 : IsClosed {h : Profile m | ∀ p : Incidence M, h p.val.2 = h (p.val.2.erase p.val.1)} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun p =>
        isClosed_eq (continuous_apply p.val.2) (continuous_apply (p.val.2.erase p.val.1))
    exact h1.inter (h2.inter h3)
  obtain ⟨hstar, -, φ, hφ_mono, hφ_lim⟩ := hKbox.tendsto_subseq hmem_box
  have hstar_mem : hstar ∈ CircuitEntropicFeasible M :=
    hclosed.mem_of_tendsto hφ_lim (Eventually.of_forall fun k => hmem_feas (φ k))
  have hlim_seq : Tendsto (fun k : ℕ => seq k Finset.univ)
      atTop (𝓝 (CircuitAsymptoticStorageRate M)) := by
    have hlow : Tendsto (fun k : ℕ => CircuitAsymptoticStorageRate M - 1 / ((k : ℝ) + 1))
        atTop (𝓝 (CircuitAsymptoticStorageRate M)) := by
      have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds ?_ ?_
    · intro k
      dsimp only [seq]
      rw [((hZ k).storageEntropy_mem_entropicFeasible (hne k) (ht_pos k)).2, hZcard k]
      exact (ht_gt k).le
    · intro k
      dsimp only [seq]
      rw [((hZ k).storageEntropy_mem_entropicFeasible (hne k) (ht_pos k)).2, hZcard k]
      exact circuitStorageRate_le M (ht_pos k)
  have hstar_univ : hstar Finset.univ = CircuitAsymptoticStorageRate M :=
    tendsto_nhds_unique
      ((continuous_apply Finset.univ).continuousAt.tendsto.comp hφ_lim)
      (hlim_seq.comp hφ_mono.tendsto_atTop)
  exact ⟨hstar, hstar_mem, hstar_univ⟩

/-- `CircuitAsymptoticStorageRate M` is the exact maximum of `h univ` over
`CircuitEntropicFeasible M` (for every finite matroid `M`). -/
theorem isGreatest_circuitEntropicFeasible {m : ℕ} (M : FiniteMatroid m) :
    IsGreatest ((fun h : Profile m => h Finset.univ) '' CircuitEntropicFeasible M)
      (CircuitAsymptoticStorageRate M) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨h, hh, heq⟩ := exists_circuitEntropicFeasible_eq_circuitAsymptoticStorageRate M
    exact ⟨h, hh, heq⟩
  · rintro _ ⟨h, hh, rfl⟩
    exact circuitAsymptoticStorageRate_ge_of_exact_entropyCone M hh

/-- **Exact entropic characterization of `CircuitAsymptoticStorageRate M`** for every finite
matroid `M`. -/
theorem circuitAsymptoticStorageRate_eq_sSup_entropicFeasible {m : ℕ} (M : FiniteMatroid m) :
    CircuitAsymptoticStorageRate M =
      sSup ((fun h : Profile m => h Finset.univ) '' CircuitEntropicFeasible M) :=
  (isGreatest_circuitEntropicFeasible M).csSup_eq.symm

/-! ## Section 11: Polymatroid laws on `entropyCone`, optimizer uniqueness, unconditional
groupcast sandwiches, and finite-blocklength witnesses -/

/-- Monotonicity of every profile in `entropyCone v`: `S ⊆ T → h S ≤ h T`. -/
theorem entropyCone_mono {v : ℕ} {h : Profile v} (hh : h ∈ entropyCone v)
    {S T : Finset (Fin v)} (hST : S ⊆ T) : h S ≤ h T := by
  have hdiff : ∀ U : Finset (Fin v), h S ≤ h (S ∪ U) := by
    intro U
    induction U using Finset.induction_on with
    | empty => simp
    | insert i U' _ ih =>
      rw [Finset.union_insert]
      exact ih.trans (entropyCone_le_insert hh (S ∪ U') i)
  simpa [Finset.union_sdiff_of_subset hST] using hdiff (T \ S)

/-- Nonnegativity of every profile in `entropyCone v`. -/
theorem entropyCone_nonneg {v : ℕ} {h : Profile v} (hh : h ∈ entropyCone v)
    (S : Finset (Fin v)) : 0 ≤ h S := by
  rw [← entropyCone_empty hh]
  exact entropyCone_mono hh (Finset.empty_subset S)

/-- Shannon submodularity for any finite probability distribution `(p, X)`. -/
private lemma entropyProfile_submod {Ω A : Type} [Fintype Ω] {v : ℕ}
    (p : Ω → ℝ) (X : Ω → Fin v → A) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (S T : Finset (Fin v)) :
    entropyProfile p X (S ∪ T) + entropyProfile p X (S ∩ T) ≤
      entropyProfile p X S + entropyProfile p X T := by
  classical
  let res (U : Finset (Fin v)) (ω : Ω) : {i : Fin v // i ∈ U} → A := fun i => X ω i.1
  let projSub {U V : Finset (Fin v)} (hUV : U ⊆ V)
      (u : {i : Fin v // i ∈ V} → A) : {i : Fin v // i ∈ U} → A :=
    fun i => u ⟨i.1, hUV i.2⟩
  let M (U : Finset (Fin v)) (u : {i : Fin v // i ∈ U} → A) : ℝ :=
    ∑ η ∈ Finset.univ.filter (fun η => res U η = u), p η
  have hM_nonneg (U : Finset (Fin v)) (u : {i : Fin v // i ∈ U} → A) : 0 ≤ M U u :=
    Finset.sum_nonneg fun η _ => hp η
  have hmass_eq (U : Finset (Fin v)) (ω : Ω) :
      (∑ η ∈ Finset.univ.filter (fun η => ∀ i ∈ U, X η i = X ω i), p η) = M U (res U ω) := by
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext η
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, res, funext_iff, Subtype.forall]
  have hM_pos (U : Finset (Fin v)) {ω : Ω} (hω : p ω ≠ 0) : 0 < M U (res U ω) :=
    lt_of_lt_of_le ((hp ω).lt_of_ne hω.symm)
      (Finset.single_le_sum (f := p) (fun η _ => hp η)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ ω, rfl⟩))
  let r (ω : Ω) : ℝ :=
    (M S (res S ω) * M T (res T ω)) /
      (M (S ∪ T) (res (S ∪ T) ω) * M (S ∩ T) (res (S ∩ T) ω))
  have hdiff_eq :
      entropyProfile p X (S ∪ T) + entropyProfile p X (S ∩ T) -
        (entropyProfile p X S + entropyProfile p X T) =
      (∑ ω : Ω, p ω * Real.log (r ω)) / Real.log 2 := by
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    simp only [entropyProfile, hmass_eq]
    rw [Finset.sum_div]
    have hcomb :
        -∑ ω : Ω, p ω * Real.logb 2 (M (S ∪ T) (res (S ∪ T) ω)) +
          -∑ ω : Ω, p ω * Real.logb 2 (M (S ∩ T) (res (S ∩ T) ω)) -
          (-∑ ω : Ω, p ω * Real.logb 2 (M S (res S ω)) +
            -∑ ω : Ω, p ω * Real.logb 2 (M T (res T ω))) =
        ∑ ω : Ω,
          (p ω * Real.logb 2 (M S (res S ω)) + p ω * Real.logb 2 (M T (res T ω)) -
            p ω * Real.logb 2 (M (S ∪ T) (res (S ∪ T) ω)) -
            p ω * Real.logb 2 (M (S ∩ T) (res (S ∩ T) ω))) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      ring
    rw [hcomb]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hω : p ω = 0
    · simp [hω]
    · have hS := hM_pos S hω
      have hT := hM_pos T hω
      have hU := hM_pos (S ∪ T) hω
      have hI := hM_pos (S ∩ T) hω
      simp only [r, Real.logb]
      rw [Real.log_div (mul_pos hS hT).ne' (mul_pos hU hI).ne',
        Real.log_mul hS.ne' hT.ne', Real.log_mul hU.ne' hI.ne']
      field_simp [hlog2_ne]
      ring
  have hlog_le : ∑ ω : Ω, p ω * Real.log (r ω) ≤ ∑ ω : Ω, p ω * r ω - 1 := by
    rw [← hp1, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases hω : p ω = 0
    · simp [hω]
    · have hr_pos : 0 < r ω :=
        div_pos (mul_pos (hM_pos S hω) (hM_pos T hω))
          (mul_pos (hM_pos (S ∪ T) hω) (hM_pos (S ∩ T) hω))
      have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr_pos) (hp ω)
      linarith
  -- Bound `∑ ω, p ω * r ω ≤ 1` by grouping along `(S ∪ T)`-classes, embedding into
  -- compatible `(S, T)`-pairs, and summing over `(S ∩ T)`-classes.
  have hsum_r_le : ∑ ω : Ω, p ω * r ω ≤ 1 := by
    let hSU : S ⊆ S ∪ T := Finset.subset_union_left
    let hTU : T ⊆ S ∪ T := Finset.subset_union_right
    let hSI : S ∩ T ⊆ S := Finset.inter_subset_left
    let hTI : S ∩ T ⊆ T := Finset.inter_subset_right
    let hIU : S ∩ T ⊆ S ∪ T := hSI.trans hSU
    let I_UT := Finset.univ.image (res (S ∪ T))
    let I_S := Finset.univ.image (res S)
    let I_T := Finset.univ.image (res T)
    let I_I := Finset.univ.image (res (S ∩ T))
    have hstep1 :
        ∑ ω : Ω, p ω * r ω ≤
          ∑ u ∈ I_UT, M S (projSub hSU u) * M T (projSub hTU u) / M (S ∩ T) (projSub hIU u) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := res (S ∪ T)) (t := I_UT)
        (fun ω _ => Finset.mem_image_of_mem _ (Finset.mem_univ ω))]
      refine Finset.sum_le_sum fun u _ => ?_
      have hconst :
          ∑ ω ∈ Finset.univ.filter (fun ω => res (S ∪ T) ω = u), p ω * r ω =
            M (S ∪ T) u *
              ((M S (projSub hSU u) * M T (projSub hTU u)) /
                (M (S ∪ T) u * M (S ∩ T) (projSub hIU u))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun ω hω => ?_
        have hωu : res (S ∪ T) ω = u := (Finset.mem_filter.mp hω).2
        have h1 : res S ω = projSub hSU u := by rw [← hωu]
        have h2 : res T ω = projSub hTU u := by rw [← hωu]
        have h3 : res (S ∩ T) ω = projSub hIU u := by rw [← hωu]
        simp only [r, hωu, h1, h2, h3]
      rw [hconst]
      by_cases hu : M (S ∪ T) u = 0
      · rw [hu, zero_mul]
        exact div_nonneg (mul_nonneg (hM_nonneg _ _) (hM_nonneg _ _)) (hM_nonneg _ _)
      · rw [← mul_div_assoc, mul_div_mul_left _ _ hu]
    let φ (u : {i : Fin v // i ∈ S ∪ T} → A) := (projSub hSU u, projSub hTU u)
    let F := (I_S ×ˢ I_T).filter (fun ab => projSub hSI ab.1 = projSub hTI ab.2)
    have hφ_inj : Function.Injective φ := by
      intro u₁ u₂ hφ
      have h1 : projSub hSU u₁ = projSub hSU u₂ := congrArg Prod.fst hφ
      have h2 : projSub hTU u₁ = projSub hTU u₂ := congrArg Prod.snd hφ
      funext ⟨i, hi⟩
      rcases Finset.mem_union.mp hi with hiS | hiT
      · exact congrFun h1 ⟨i, hiS⟩
      · exact congrFun h2 ⟨i, hiT⟩
    have hφ_sub : I_UT.image φ ⊆ F := by
      intro ab hab
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hab
      obtain ⟨ω, -, rfl⟩ := Finset.mem_image.mp hu
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨ω, Finset.mem_univ ω, rfl⟩
      · exact Finset.mem_image.mpr ⟨ω, Finset.mem_univ ω, rfl⟩
    have hstep2 :
        ∑ u ∈ I_UT, M S (projSub hSU u) * M T (projSub hTU u) / M (S ∩ T) (projSub hIU u) ≤
          ∑ ab ∈ F, M S ab.1 * M T ab.2 / M (S ∩ T) (projSub hSI ab.1) := by
      have himg :
          ∑ u ∈ I_UT, M S (projSub hSU u) * M T (projSub hTU u) / M (S ∩ T) (projSub hIU u) =
            ∑ ab ∈ I_UT.image φ, M S ab.1 * M T ab.2 / M (S ∩ T) (projSub hSI ab.1) := by
        rw [Finset.sum_image (fun _ _ _ _ h => hφ_inj h)]
      rw [himg]
      exact Finset.sum_le_sum_of_subset_of_nonneg hφ_sub fun ab _ _ =>
        div_nonneg (mul_nonneg (hM_nonneg _ _) (hM_nonneg _ _)) (hM_nonneg _ _)
    have hmarg (U : Finset (Fin v)) (hIU' : S ∩ T ⊆ U)
        (c : {i : Fin v // i ∈ S ∩ T} → A) :
        ∑ a ∈ (Finset.univ.image (res U)).filter (fun a => projSub hIU' a = c), M U a =
          M (S ∩ T) c := by
      symm
      dsimp only [M]
      rw [← Finset.sum_fiberwise_of_maps_to (g := res U)
        (t := (Finset.univ.image (res U)).filter (fun a => projSub hIU' a = c))]
      · refine Finset.sum_congr rfl fun a ha => ?_
        have hac : projSub hIU' a = c := (Finset.mem_filter.mp ha).2
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
        rw [← hac, ← h]
      · intro ω hω
        have hωc : res (S ∩ T) ω = c := (Finset.mem_filter.mp hω).2
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem _ (Finset.mem_univ ω), hωc⟩
    have hstep3 :
        ∑ ab ∈ F, M S ab.1 * M T ab.2 / M (S ∩ T) (projSub hSI ab.1) = 1 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun ab => projSub hSI ab.1) (t := I_I)]
      · have hfib (c : {i : Fin v // i ∈ S ∩ T} → A) :
            ∑ ab ∈ F.filter (fun ab => projSub hSI ab.1 = c),
                M S ab.1 * M T ab.2 / M (S ∩ T) (projSub hSI ab.1) =
              M (S ∩ T) c := by
          have hset :
              F.filter (fun ab => projSub hSI ab.1 = c) =
                (I_S.filter (fun a => projSub hSI a = c)) ×ˢ
                  (I_T.filter (fun b => projSub hTI b = c)) := by
            ext ⟨a, b⟩
            simp only [F, Finset.mem_filter, Finset.mem_product]
            constructor
            · rintro ⟨⟨⟨ha, hb⟩, hab⟩, hac⟩
              exact ⟨⟨ha, hac⟩, ⟨hb, hab.symm.trans hac⟩⟩
            · rintro ⟨⟨ha, hac⟩, ⟨hb, hbc⟩⟩
              exact ⟨⟨⟨ha, hb⟩, hac.trans hbc.symm⟩, hac⟩
          rw [hset]
          have hrew :
              ∑ ab ∈ (I_S.filter (fun a => projSub hSI a = c)) ×ˢ
                  (I_T.filter (fun b => projSub hTI b = c)),
                M S ab.1 * M T ab.2 / M (S ∩ T) (projSub hSI ab.1) =
              ∑ ab ∈ (I_S.filter (fun a => projSub hSI a = c)) ×ˢ
                  (I_T.filter (fun b => projSub hTI b = c)),
                M S ab.1 * M T ab.2 / M (S ∩ T) c := by
            refine Finset.sum_congr rfl fun ab hab => ?_
            have hac : projSub hSI ab.1 = c :=
              (Finset.mem_filter.mp (Finset.mem_product.mp hab).1).2
            rw [hac]
          rw [hrew, ← Finset.sum_div, Finset.sum_product,
            ← Finset.sum_mul_sum, hmarg S hSI c, hmarg T hTI c]
          by_cases hc : M (S ∩ T) c = 0
          · simp [hc]
          · exact mul_div_cancel_right₀ _ hc
        calc
          ∑ c ∈ I_I, ∑ ab ∈ F.filter (fun ab => projSub hSI ab.1 = c),
              M S ab.1 * M T ab.2 / M (S ∩ T) (projSub hSI ab.1)
              = ∑ c ∈ I_I, M (S ∩ T) c := Finset.sum_congr rfl fun c _ => hfib c
          _ = ∑ ω : Ω, p ω :=
            Finset.sum_fiberwise_of_maps_to (f := p) (g := res (S ∩ T)) (t := I_I)
              (fun ω _ => Finset.mem_image_of_mem _ (Finset.mem_univ ω))
          _ = 1 := hp1
      · intro ab hab
        obtain ⟨ω, -, hω⟩ := Finset.mem_image.mp (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).1
        exact Finset.mem_image.mpr ⟨ω, Finset.mem_univ ω, by rw [← hω]⟩
    exact hstep1.trans (hstep2.trans hstep3.le)
  have hnum_le : ∑ ω : Ω, p ω * Real.log (r ω) ≤ 0 := by linarith [hlog_le, hsum_r_le]
  have hdiv_le : (∑ ω : Ω, p ω * Real.log (r ω)) / Real.log 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hnum_le (Real.log_pos (by norm_num)).le
  linarith [hdiff_eq]

/-- **Shannon submodularity on `entropyCone v`**: every almost-entropic profile is a
polymatroid, satisfying `h (S ∪ T) + h (S ∩ T) ≤ h S + h T`. -/
theorem entropyCone_submod {v : ℕ} {h : Profile v} (hh : h ∈ entropyCone v)
    (S T : Finset (Fin v)) :
    h (S ∪ T) + h (S ∩ T) ≤ h S + h T := by
  have hclosed : IsClosed {g : Profile v | g (S ∪ T) + g (S ∩ T) ≤ g S + g T} :=
    isClosed_le ((continuous_apply (S ∪ T)).add (continuous_apply (S ∩ T)))
      ((continuous_apply S).add (continuous_apply T))
  refine closure_minimal (fun g hg => ?_) hclosed hh
  obtain ⟨Ω, A, _, p, X, hp, hp1, rfl⟩ := hg
  exact entropyProfile_submod p X hp hp1 S T

/-- Subadditivity of every profile in `entropyCone v`: `h (S ∪ T) ≤ h S + h T`. -/
theorem entropyCone_subadd {v : ℕ} {h : Profile v} (hh : h ∈ entropyCone v)
    (S T : Finset (Fin v)) :
    h (S ∪ T) ≤ h S + h T := by
  linarith [entropyCone_submod hh S T, entropyCone_nonneg hh (S ∩ T)]

/-- Singleton sum bound on `entropyCone v`: `h S ≤ ∑ i ∈ S, h {i}`. -/
theorem entropyCone_le_sum_singleton {v : ℕ} {h : Profile v} (hh : h ∈ entropyCone v)
    (S : Finset (Fin v)) :
    h S ≤ ∑ i ∈ S, h {i} := by
  induction S using Finset.induction_on with
  | empty => simp [entropyCone_empty hh]
  | insert i S' hi ih =>
    rw [Finset.sum_insert hi, ← Finset.singleton_union]
    exact (entropyCone_subadd hh {i} S').trans (add_le_add le_rfl ih)

/-- Every profile `h ∈ CircuitEntropicFeasible M` satisfies `h W ≤ |W|`. -/
theorem circuitEntropicFeasible_le_card {m : ℕ} (M : FiniteMatroid m)
    {h : Profile m} (hh : h ∈ CircuitEntropicFeasible M) (W : Finset (Fin m)) :
    h W ≤ (W.card : ℝ) := by
  calc
    h W ≤ ∑ e ∈ W, h {e} := entropyCone_le_sum_singleton hh.1 W
    _ ≤ ∑ _e ∈ W, (1 : ℝ) := Finset.sum_le_sum fun e _ => hh.2.1 e
    _ = (W.card : ℝ) := by simp

private lemma circuitEntropicFeasible_eq_of_basis {m : ℕ} (M : FiniteMatroid m)
    {h : Profile m} (hh : h ∈ CircuitEntropicFeasible M)
    {I W : Finset (Fin m)} (hI : M.Indep I) (hIW : I ⊆ W) (hcard : I.card = M.rank W) :
    h W = h I := by
  refine le_antisymm ?_ (entropyCone_mono hh.1 hIW)
  have hstep : ∀ D : Finset (Fin m), D ⊆ W \ I → h (I ∪ D) ≤ h I := by
    intro D
    induction D using Finset.induction_on with
    | empty => intro _; simp
    | insert e D' heD' ih =>
      intro hsub
      have heW : e ∈ W := (Finset.mem_sdiff.mp (hsub (Finset.mem_insert_self e D'))).1
      have heI : e ∉ I := (Finset.mem_sdiff.mp (hsub (Finset.mem_insert_self e D'))).2
      have hD'sub : D' ⊆ W \ I := (Finset.subset_insert e D').trans hsub
      have hnot_indep : ¬ M.Indep (insert e I) := by
        intro hind
        have hle := M.rank_mono (Finset.insert_subset_iff.mpr ⟨heW, hIW⟩)
        rw [hind, Finset.card_insert_of_notMem heI, hcard] at hle
        omega
      obtain ⟨C, hC, heC, hCsub⟩ := M.exists_circuit_insert hI hnot_indep
      have hCer_sub_I : C.erase e ⊆ I := by
        intro x hx
        have hxe : x ≠ e := (Finset.mem_erase.mp hx).1
        have hxC : x ∈ C := (Finset.mem_erase.mp hx).2
        exact (Finset.mem_insert.mp (hCsub hxC)).resolve_left hxe
      have hCer_sub : C.erase e ⊆ I ∪ D' := hCer_sub_I.trans Finset.subset_union_left
      have hunion : (I ∪ D') ∪ C = insert e (I ∪ D') := by
        ext x
        simp only [Finset.mem_union, Finset.mem_insert]
        constructor
        · rintro (hx | hxC)
          · exact Or.inr hx
          · by_cases hxe : x = e
            · exact Or.inl hxe
            · exact Or.inr (Finset.mem_union.mp (hCer_sub (Finset.mem_erase.mpr ⟨hxe, hxC⟩)))
        · rintro (rfl | hx)
          · exact Or.inr heC
          · exact Or.inl hx
      have hinter : (I ∪ D') ∩ C = C.erase e := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_erase, Finset.mem_union]
        constructor
        · rintro ⟨hx, hxC⟩
          refine ⟨?_, hxC⟩
          rintro rfl
          exact hx.elim heI heD'
        · rintro ⟨hxe, hxC⟩
          exact ⟨Finset.mem_union.mp (hCer_sub (Finset.mem_erase.mpr ⟨hxe, hxC⟩)), hxC⟩
      have hsubmod := entropyCone_submod hh.1 (I ∪ D') C
      rw [hunion, hinter] at hsubmod
      let p : Incidence M := ⟨(e, C), (mem_incidences M).mpr ⟨hC, heC⟩⟩
      have hdet : h C = h (C.erase e) := hh.2.2 p
      have hle_prev : h (insert e (I ∪ D')) ≤ h (I ∪ D') := by linarith
      rw [Finset.union_insert]
      exact hle_prev.trans (ih hD'sub)
  simpa [Finset.union_sdiff_of_subset hIW] using hstep (W \ I) (Finset.Subset.refl _)

/-- Every `h ∈ CircuitEntropicFeasible M` is bounded above by the matroid rank function
`M.rank` on every subset `W` (for *every* finite matroid `M`, without `M.Reduced`). -/
theorem circuitEntropicFeasible_le_rank {m : ℕ} (M : FiniteMatroid m)
    {h : Profile m} (hh : h ∈ CircuitEntropicFeasible M) (W : Finset (Fin m)) :
    h W ≤ (M.rank W : ℝ) := by
  have hempty : M.Indep ∅ := by unfold FiniteMatroid.Indep; simp
  obtain ⟨I, -, hIW, hI, hcard⟩ := M.exists_basis_between hempty (Finset.empty_subset W)
  rw [circuitEntropicFeasible_eq_of_basis M hh hI hIW hcard, ← hcard]
  exact circuitEntropicFeasible_le_card M hh I

/-- Every `h ∈ CircuitEntropicFeasible M` satisfies the one-sided lower bound
`r(W) - (r(M) - h univ) ≤ h W` on every subset `W` (for *every* finite matroid `M`). -/
theorem circuitEntropicFeasible_rank_sub_deficit_le {m : ℕ} (M : FiniteMatroid m)
    {h : Profile m} (hh : h ∈ CircuitEntropicFeasible M) (W : Finset (Fin m)) :
    (M.rank W : ℝ) - ((M.rank Finset.univ : ℝ) - h Finset.univ) ≤ h W := by
  have hempty : M.Indep ∅ := by unfold FiniteMatroid.Indep; simp
  obtain ⟨I, -, hIW, hI, hIcard⟩ := M.exists_basis_between hempty (Finset.empty_subset W)
  obtain ⟨B, hIB, -, hB, hBcard⟩ := M.exists_basis_between hI (Finset.subset_univ I)
  have hB_eq : h Finset.univ = h B :=
    circuitEntropicFeasible_eq_of_basis M hh hB (Finset.subset_univ B) hBcard
  have hI_eq : h W = h I :=
    circuitEntropicFeasible_eq_of_basis M hh hI hIW hIcard
  have hsubadd : h B ≤ h I + h (B \ I) := by
    have := entropyCone_subadd hh.1 I (B \ I)
    rwa [Finset.union_sdiff_of_subset hIB] at this
  have hsdiff_card : ((B \ I).card : ℝ) = (M.rank Finset.univ : ℝ) - (M.rank W : ℝ) := by
    have hnat := Finset.card_sdiff_add_card_eq_card hIB
    have hcast : ((B \ I).card : ℝ) + (I.card : ℝ) = (B.card : ℝ) := by exact_mod_cast hnat
    rw [hIcard, hBcard] at hcast
    linarith
  have hdiff_le : h (B \ I) ≤ (M.rank Finset.univ : ℝ) - (M.rank W : ℝ) :=
    (circuitEntropicFeasible_le_card M hh (B \ I)).trans_eq hsdiff_card
  linarith

/-- Pure entropic lower bound: every `h ∈ CircuitEntropicFeasible M` satisfies
`2 d(M) ≤ r(M) - h univ` (for *every* finite matroid `M`, without `M.Reduced`). -/
theorem circuitEntropicFeasible_two_mul_entropyDistance_le {m : ℕ} (M : FiniteMatroid m)
    {h : Profile m} (hh : h ∈ CircuitEntropicFeasible M) :
    2 * M.entropyDistance ≤ (M.rank Finset.univ : ℝ) - h Finset.univ :=
  M.two_mul_entropyDistance_le_of_one_sided hh.1 fun W =>
    ⟨circuitEntropicFeasible_rank_sub_deficit_le M hh W,
     circuitEntropicFeasible_le_rank M hh W⟩

/-- **Uniqueness of the threshold optimizer in `CircuitEntropicFeasible M`**: a feasible
entropic profile achieves `h univ = r(M)` if and only if it equals `M.rankProfile` on
every subset `W ⊆ Fin m`. -/
theorem circuitEntropicFeasible_eq_rankProfile_iff {m : ℕ} (M : FiniteMatroid m)
    {h : Profile m} (hh : h ∈ CircuitEntropicFeasible M) :
    h Finset.univ = (M.rank Finset.univ : ℝ) ↔ h = M.rankProfile := by
  constructor
  · intro huniv
    funext W
    have hle := circuitEntropicFeasible_le_rank M hh W
    have hge := circuitEntropicFeasible_rank_sub_deficit_le M hh W
    rw [huniv, sub_self, sub_zero] at hge
    exact le_antisymm hle hge
  · rintro rfl
    rfl

/-- `AlmostEntropic M` holds if and only if `M.rankProfile ∈ CircuitEntropicFeasible M`. -/
theorem almostEntropic_iff_rankProfile_mem_circuitEntropicFeasible {m : ℕ}
    (M : FiniteMatroid m) :
    AlmostEntropic M ↔ M.rankProfile ∈ CircuitEntropicFeasible M := by
  constructor
  · intro hAE
    refine ⟨(almostEntropic_iff M).mp hAE, fun e => ?_, fun p => ?_⟩
    · change (M.rank {e} : ℝ) ≤ 1
      exact_mod_cast (M.rank_le_card {e}).trans_eq (Finset.card_singleton e)
    · obtain ⟨hC, heC⟩ := (mem_incidences M).mp p.property
      change (M.rank p.val.2 : ℝ) = (M.rank (p.val.2.erase p.val.1) : ℝ)
      exact_mod_cast ((M.mem_circuits.mp hC).rank_erase heC).symm
  · intro hh
    exact (almostEntropic_iff M).mpr hh.1

/-- **General groupcast entropy-to-storage inequality**: for every `FiniteMatroid m`, every
`h ∈ entropyCone m`, and any nonnegative per-element bounds `μ e` dominating `h {e} - 1`
and all circuit conditional entropies `h C - h (C.erase e)`,
`h univ ≤ CircuitAsymptoticStorageRate M + ∑ e, μ e`. -/
theorem entropy_le_circuitUM08_of_mem_entropyCone {m : ℕ} (M : FiniteMatroid m)
    {h : Profile m} (hh : h ∈ entropyCone m) (μ : Fin m → ℝ)
    (hμ0 : ∀ e : Fin m, 0 ≤ μ e)
    (hμm : ∀ e : Fin m, h {e} - 1 ≤ μ e)
    (hμc : ∀ p : Incidence M, h p.val.2 - h (p.val.2.erase p.val.1) ≤ μ p.val.1) :
    h Finset.univ ≤ CircuitAsymptoticStorageRate M + ∑ e : Fin m, μ e := by
  have h1 := circuitAsymptoticStorageRate_ge_of_mem_entropyCone M hh one_pos μ hμ0 hμm hμc
  rw [div_one] at h1
  linarith

/-- **Unconditional groupcast distance lower bound** (for *every* finite matroid `M`,
without `M.Reduced`): `2 d(M) ≤ r(M) - γ_G(M)`. -/
theorem circuitAsymptoticStorageRate_two_mul_distance_lower_bound {m : ℕ}
    (M : FiniteMatroid m) :
    2 * M.entropyDistance ≤ (M.rank Finset.univ : ℝ) - CircuitAsymptoticStorageRate M := by
  obtain ⟨h, hh, heq⟩ := exists_circuitEntropicFeasible_eq_circuitAsymptoticStorageRate M
  rw [← heq]
  exact circuitEntropicFeasible_two_mul_entropyDistance_le M hh

/-- **Unconditional groupcast linear-slope upper bound** (for *every* finite matroid `M`,
without `M.Reduced`): `r(M) - γ_G(M) ≤ (r(M) + 1 + 2m) d / (1 + d)`. -/
theorem rank_sub_circuitAsymptoticStorageRate_le_linear {m : ℕ} (M : FiniteMatroid m) :
    (M.rank Finset.univ : ℝ) - CircuitAsymptoticStorageRate M ≤
      ((M.rank Finset.univ : ℝ) + 1 + 2 * (m : ℝ)) * M.entropyDistance /
        (1 + M.entropyDistance) := by
  have hd_nonneg : 0 ≤ M.entropyDistance := M.entropyDistance_nonneg
  have hstep : ∀ δ : ℝ, M.entropyDistance < δ →
      (M.rank Finset.univ : ℝ) - CircuitAsymptoticStorageRate M ≤
        ((M.rank Finset.univ : ℝ) + 1 + 2 * (m : ℝ)) * δ / (1 + δ) := by
    intro δ hδ
    have hδ_pos : 0 < δ := lt_of_le_of_lt hd_nonneg hδ
    obtain ⟨h, hh, happrox⟩ := M.entropyDistance_lt_iff.mp hδ
    have h1δ_pos : 0 < 1 + δ := by linarith
    have hγ := circuitAsymptoticStorageRate_ge_of_mem_entropyCone M (subset_closure hh) h1δ_pos
      (fun _ => 2 * δ) (fun _ => by linarith)
      (fun e => by
        have hre : (M.rank {e} : ℝ) ≤ 1 := by
          exact_mod_cast (M.rank_le_card {e}).trans_eq (Finset.card_singleton e)
        have hhe := (abs_lt.mp (happrox {e})).1
        change (M.rank {e} : ℝ) - h {e} > -δ at hhe
        linarith)
      (fun p => by
        obtain ⟨hC, heC⟩ := (mem_incidences M).mp p.property
        have hr_eq : (M.rank p.val.2 : ℝ) = (M.rank (p.val.2.erase p.val.1) : ℝ) := by
          exact_mod_cast ((M.mem_circuits.mp hC).rank_erase heC).symm
        have h1 := (abs_lt.mp (happrox p.val.2)).1
        have h2 := (abs_lt.mp (happrox (p.val.2.erase p.val.1))).2
        change (M.rank p.val.2 : ℝ) - h p.val.2 > -δ at h1
        change (M.rank (p.val.2.erase p.val.1) : ℝ) - h (p.val.2.erase p.val.1) < δ at h2
        linarith)
    have huniv := (abs_lt.mp (happrox Finset.univ)).2
    change (M.rank Finset.univ : ℝ) - h Finset.univ < δ at huniv
    have hsum : ∑ _e : Fin m, (2 * δ) = 2 * (m : ℝ) * δ := by
      simp [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hsum] at hγ
    have hγ' : ((M.rank Finset.univ : ℝ) - δ - 2 * (m : ℝ) * δ) / (1 + δ) ≤
        CircuitAsymptoticStorageRate M :=
      (div_le_div_of_nonneg_right (by linarith) h1δ_pos.le).trans hγ
    have halg :
        (M.rank Finset.univ : ℝ) -
          ((M.rank Finset.univ : ℝ) - δ - 2 * (m : ℝ) * δ) / (1 + δ) =
        ((M.rank Finset.univ : ℝ) + 1 + 2 * (m : ℝ)) * δ / (1 + δ) := by
      field_simp [h1δ_pos.ne']
      ring
    linarith
  let δSeq (n : ℕ) : ℝ := M.entropyDistance + 1 / ((n : ℝ) + 1)
  have hδ_lim : Tendsto δSeq atTop (𝓝 M.entropyDistance) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [δSeq] using tendsto_const_nhds.add h0
  have hnum_lim :
      Tendsto (fun n : ℕ => ((M.rank Finset.univ : ℝ) + 1 + 2 * (m : ℝ)) * δSeq n)
        atTop (𝓝 (((M.rank Finset.univ : ℝ) + 1 + 2 * (m : ℝ)) * M.entropyDistance)) :=
    hδ_lim.const_mul _
  have hden_lim : Tendsto (fun n : ℕ => 1 + δSeq n) atTop (𝓝 (1 + M.entropyDistance)) :=
    tendsto_const_nhds.add hδ_lim
  have hrhs_lim := hnum_lim.div hden_lim (by linarith : 1 + M.entropyDistance ≠ 0)
  refine ge_of_tendsto hrhs_lim (Eventually.of_forall fun n => ?_)
  exact hstep (δSeq n) (by dsimp only [δSeq]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])

/-- **Unconditional groupcast balanced-slope upper bound** (for *every* finite matroid `M`
with `d(M) < 1`, without `M.Reduced`):
`r(M) - γ_G(M) ≤ (2m - r(M) + 1) d / (1 - d)`. -/
theorem rank_sub_circuitAsymptoticStorageRate_le_balanced {m : ℕ} (M : FiniteMatroid m)
    (hd : M.entropyDistance < 1) :
    (M.rank Finset.univ : ℝ) - CircuitAsymptoticStorageRate M ≤
      (2 * (m : ℝ) - (M.rank Finset.univ : ℝ) + 1) * M.entropyDistance /
        (1 - M.entropyDistance) := by
  have hd_nonneg : 0 ≤ M.entropyDistance := M.entropyDistance_nonneg
  have hstep : ∀ δ : ℝ, M.entropyDistance < δ → δ < 1 →
      (M.rank Finset.univ : ℝ) - CircuitAsymptoticStorageRate M ≤
        (2 * (m : ℝ) - (M.rank Finset.univ : ℝ) + 1) * δ / (1 - δ) := by
    intro δ hδ hδ1
    have hδ_pos : 0 < δ := lt_of_le_of_lt hd_nonneg hδ
    have h1δ_pos : 0 < 1 - δ := by linarith
    obtain ⟨h, hh, happrox⟩ := M.entropyDistance_lt_iff.mp hδ
    have hγ := circuitAsymptoticStorageRate_ge_of_mem_entropyCone M (subset_closure hh) h1δ_pos
      (fun _ => 2 * δ) (fun _ => by linarith)
      (fun e => by
        have hre : (M.rank {e} : ℝ) ≤ 1 := by
          exact_mod_cast (M.rank_le_card {e}).trans_eq (Finset.card_singleton e)
        have hhe := (abs_lt.mp (happrox {e})).1
        change (M.rank {e} : ℝ) - h {e} > -δ at hhe
        linarith)
      (fun p => by
        obtain ⟨hC, heC⟩ := (mem_incidences M).mp p.property
        have hr_eq : (M.rank p.val.2 : ℝ) = (M.rank (p.val.2.erase p.val.1) : ℝ) := by
          exact_mod_cast ((M.mem_circuits.mp hC).rank_erase heC).symm
        have h1 := (abs_lt.mp (happrox p.val.2)).1
        have h2 := (abs_lt.mp (happrox (p.val.2.erase p.val.1))).2
        change (M.rank p.val.2 : ℝ) - h p.val.2 > -δ at h1
        change (M.rank (p.val.2.erase p.val.1) : ℝ) - h (p.val.2.erase p.val.1) < δ at h2
        linarith)
    have huniv := (abs_lt.mp (happrox Finset.univ)).2
    change (M.rank Finset.univ : ℝ) - h Finset.univ < δ at huniv
    have hsum : ∑ _e : Fin m, (2 * δ) = 2 * (m : ℝ) * δ := by
      simp [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hsum] at hγ
    have hγ' : ((M.rank Finset.univ : ℝ) - δ - 2 * (m : ℝ) * δ) / (1 - δ) ≤
        CircuitAsymptoticStorageRate M :=
      (div_le_div_of_nonneg_right (by linarith) h1δ_pos.le).trans hγ
    have halg :
        (M.rank Finset.univ : ℝ) -
          ((M.rank Finset.univ : ℝ) - δ - 2 * (m : ℝ) * δ) / (1 - δ) =
        (2 * (m : ℝ) - (M.rank Finset.univ : ℝ) + 1) * δ / (1 - δ) := by
      field_simp [h1δ_pos.ne']
      ring
    linarith
  let δSeq (n : ℕ) : ℝ := M.entropyDistance + (1 - M.entropyDistance) / ((n : ℝ) + 2)
  have hδ_lim : Tendsto δSeq atTop (𝓝 M.entropyDistance) := by
    have h0 : Tendsto (fun n : ℕ => (1 - M.entropyDistance) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [δSeq] using tendsto_const_nhds.add h0
  have hnum_lim :
      Tendsto (fun n : ℕ => (2 * (m : ℝ) - (M.rank Finset.univ : ℝ) + 1) * δSeq n)
        atTop (𝓝 ((2 * (m : ℝ) - (M.rank Finset.univ : ℝ) + 1) * M.entropyDistance)) :=
    hδ_lim.const_mul _
  have hden_lim : Tendsto (fun n : ℕ => 1 - δSeq n) atTop (𝓝 (1 - M.entropyDistance)) :=
    tendsto_const_nhds.sub hδ_lim
  have hrhs_lim := hnum_lim.div hden_lim (by linarith : 1 - M.entropyDistance ≠ 0)
  refine ge_of_tendsto hrhs_lim (Eventually.of_forall fun n => ?_)
  have h1d : 0 < 1 - M.entropyDistance := by linarith
  have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hgt : M.entropyDistance < δSeq n := by
    dsimp only [δSeq]
    linarith [div_pos h1d (by linarith : (0 : ℝ) < (n : ℝ) + 2)]
  have hlt1 : δSeq n < 1 := by
    dsimp only [δSeq]
    have : (1 - M.entropyDistance) / ((n : ℝ) + 2) < 1 - M.entropyDistance :=
      div_lt_self h1d hn2
    linarith
  exact hstep (δSeq n) hgt hlt1

/-- Unconditional groupcast deficit-to-distance inequality for *every* finite matroid `M`
(no `M.Reduced`, no `d < 1` restriction):
`(r - γ_G) / (2m - r + 1 + (r - γ_G)) ≤ d(M)`. -/
theorem groupcast_deficit_div_le_entropyDistance {m : ℕ} (M : FiniteMatroid m) :
    ((M.rank Finset.univ : ℝ) - CircuitAsymptoticStorageRate M) /
        (2 * (m : ℝ) - (M.rank Finset.univ : ℝ) + 1 +
          ((M.rank Finset.univ : ℝ) - CircuitAsymptoticStorageRate M)) ≤
      M.entropyDistance := by
  set Δ : ℝ := (M.rank Finset.univ : ℝ) - CircuitAsymptoticStorageRate M
  set c : ℝ := 2 * (m : ℝ) - (M.rank Finset.univ : ℝ) + 1
  have hΔ_nonneg : 0 ≤ Δ := sub_nonneg.mpr (circuitAsymptoticStorageRate_le_rank M)
  have hr_le_m : (M.rank Finset.univ : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (M.rank_le_card Finset.univ).trans_eq (by simp)
  have hc_pos : 0 < c := by dsimp only [c]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hden_pos : 0 < c + Δ := by linarith
  by_cases hd1 : M.entropyDistance < 1
  · have hbal := rank_sub_circuitAsymptoticStorageRate_le_balanced M hd1
    have h1d_pos : 0 < 1 - M.entropyDistance := by linarith
    have hmul : Δ * (1 - M.entropyDistance) ≤ c * M.entropyDistance :=
      (le_div_iff₀ h1d_pos).mp hbal
    rw [div_le_iff₀ hden_pos]
    linarith
  · have hd1' : 1 ≤ M.entropyDistance := not_lt.mp hd1
    refine le_trans ?_ hd1'
    rw [div_le_one hden_pos]
    linarith

/-- **Complete unconditional two-sided groupcast sandwich** (for *every* finite matroid `M`,
without `M.Reduced` and for all `d ≥ 0`):
`(r - γ_G) / (2m - r + 1 + (r - γ_G)) ≤ d(M) ≤ (r - γ_G) / 2`. -/
theorem groupcast_two_sided_sandwich_all {m : ℕ} (M : FiniteMatroid m) :
    ((M.rank Finset.univ : ℝ) - CircuitAsymptoticStorageRate M) /
        (2 * (m : ℝ) - (M.rank Finset.univ : ℝ) + 1 +
          ((M.rank Finset.univ : ℝ) - CircuitAsymptoticStorageRate M)) ≤
        M.entropyDistance ∧
      M.entropyDistance ≤
        ((M.rank Finset.univ : ℝ) - CircuitAsymptoticStorageRate M) / 2 :=
  ⟨groupcast_deficit_div_le_entropyDistance M,
   by linarith [circuitAsymptoticStorageRate_two_mul_distance_lower_bound M]⟩

/-- **Unconditional exact groupcast equivalence** (for *every* finite matroid `M`, even
with loops, coloops, or `m = 0`):
`CircuitAsymptoticStorageRate M = r(M) ↔ AlmostEntropic M`. -/
theorem circuitAsymptoticStorageRate_eq_rank_iff_almostEntropic_all {m : ℕ}
    (M : FiniteMatroid m) :
    CircuitAsymptoticStorageRate M = (M.rank Finset.univ : ℝ) ↔ AlmostEntropic M := by
  constructor
  · intro heq
    have hlo := circuitAsymptoticStorageRate_two_mul_distance_lower_bound M
    rw [heq, sub_self] at hlo
    exact le_antisymm (by linarith) M.entropyDistance_nonneg
  · intro hAE
    have hup := rank_sub_circuitAsymptoticStorageRate_le_linear M
    rw [show M.entropyDistance = 0 from hAE, mul_zero, zero_div] at hup
    exact le_antisymm (circuitAsymptoticStorageRate_le_rank M) (by linarith)

/-- **Finite-blocklength integer storage witness characterization of `AlmostEntropic M`**
on `circuitGraph M` (for reduced `M`): `AlmostEntropic M` holds iff for every dyadic
precision `n`, there is a finite blocklength `t > 0` witnessing
`2^(t * (m + a) * 2^n) < storageMax (circuitGraph M) t ^ (2^n) * 2^(t * (k * 2^n + 1))`. -/
theorem almostEntropic_iff_forall_storage_witness {m : ℕ} (M : FiniteMatroid m)
    (hM : M.Reduced) :
    AlmostEntropic M ↔
      ∀ n : ℕ, ∃ t : ℕ, 0 < t ∧
        2 ^ (t * (m + incidenceCount M) * 2 ^ n) <
          storageMax (circuitGraph M) t ^ (2 ^ n) * 2 ^ (t * (circuitK M * 2 ^ n + 1)) := by
  rw [← beta_eq_circuitK_iff_almostEntropic M hM]
  have hk_le : (circuitK M : ℝ) ≤ BroadcastRate (circuitGraph M) := by
    linarith [(broadcastRate_lower_sandwich M hM).1,
      div_nonneg M.entropyDistance_nonneg (Nat.cast_nonneg (α := ℝ) m)]
  exact eq_threshold_iff_forall_storage_witness
    (fun I => broadcastRate_eq_sub_storageRate I)
    (circuitGraph M) (circuitK M) hk_le

/-- **Finite-blocklength integer groupcast witness characterization of `AlmostEntropic M`**
(for *every* finite matroid `M`, without `M.Reduced` and without `Nat` subtraction):
`AlmostEntropic M` holds iff for every precision `n`, there exists `t > 0` with
`2^(t * r(M) * 2^n) < circuitStorageMax M t ^ (2^n) * 2^t`. -/
theorem almostEntropic_iff_forall_circuitStorage_witness {m : ℕ} (M : FiniteMatroid m) :
    AlmostEntropic M ↔
      ∀ n : ℕ, ∃ t : ℕ, 0 < t ∧
        2 ^ (t * M.rank Finset.univ * 2 ^ n) <
          circuitStorageMax M t ^ (2 ^ n) * 2 ^ t := by
  rw [← circuitAsymptoticStorageRate_eq_rank_iff_almostEntropic_all M]
  have heq :
      CircuitAsymptoticStorageRate M = (M.rank Finset.univ : ℝ) ↔
        ∀ n : ℕ, (M.rank Finset.univ : ℝ) - 1 / (2 : ℝ) ^ n < CircuitAsymptoticStorageRate M := by
    constructor
    · intro h n
      rw [h]
      linarith [show (0 : ℝ) < 1 / (2 : ℝ) ^ n by positivity]
    · intro h
      refine le_antisymm (circuitAsymptoticStorageRate_le_rank M) ?_
      have h0 : Tendsto (fun n : ℕ => (M.rank Finset.univ : ℝ) - 1 / (2 : ℝ) ^ n)
          atTop (𝓝 (M.rank Finset.univ : ℝ)) := by
        have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (2 : ℝ) ^ n) atTop (𝓝 0) := by
          simpa [one_div, inv_pow] using
            tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
        simpa using tendsto_const_nhds.sub hinv
      exact le_of_tendsto h0 (Eventually.of_forall fun n => (h n).le)
  rw [heq]
  refine forall_congr' fun n => ?_
  have hsup :
      (M.rank Finset.univ : ℝ) - 1 / (2 : ℝ) ^ n < CircuitAsymptoticStorageRate M ↔
        ∃ t : ℕ, 0 < t ∧
          (M.rank Finset.univ : ℝ) - 1 / (2 : ℝ) ^ n <
            Real.logb 2 (circuitStorageMax M t) / (t : ℝ) := by
    refine ⟨?_, fun ⟨t, ht, h⟩ => h.trans_le (circuitStorageRate_le M ht)⟩
    contrapose!
    exact circuitAsymptoticStorageRate_le M
  rw [hsup]
  refine exists_congr fun t => and_congr_right fun ht => ?_
  have ht' : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have ha : (0 : ℝ) < (circuitStorageMax M t : ℝ) :=
    Nat.cast_pos.mpr (circuitStorageMax_pos M t)
  conv_rhs =>
    rw [← Nat.cast_lt (α := ℝ), Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_ofNat,
      ← Real.logb_lt_logb_iff (b := 2) (by norm_num) (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity)]
  simp only [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_one]
  field_simp [ht'.ne', h2n.ne']
  constructor <;> intro h <;> linarith

/-- **Groupcast-to-unicast zero-error code amplification**: any nonempty `CircuitStorageSet M Z`
at blocklength `t > 0` (for reduced `M`) lifts via XOR share splitting and
`StorageSet.xor_cover_amplification` to explicit zero-error single-unicast index codes on
`circuitGraph M` at blocklengths `n * t` whose rate converges to `2m - log₂(|Z|) / t`. -/
theorem CircuitStorageSet.xor_cover_amplification {m t : ℕ} {M : FiniteMatroid m}
    (hM : M.Reduced) {Z : Finset (Tuples m t)} (hZ : CircuitStorageSet M Z)
    (hne : Z.Nonempty) (ht : 0 < t) :
    let b (n : ℕ) :=
      ⌈Real.logb 2 (xorCoverBound (m + incidenceCount M) (n * t)
        ((Z.card * 2 ^ (t * (incidenceCount M - m))) ^ n))⌉₊
    (∀ n, ∃ C : IndexCode (circuitGraph M) (n * t) (b n), ∀ x, C.Success x) ∧
      Tendsto (fun n : ℕ => (b n : ℝ) / (n * t : ℕ)) atTop
        (𝓝 (2 * (m : ℝ) - Real.logb 2 Z.card / (t : ℝ))) := by
  obtain ⟨S, hS, hScard⟩ := hZ.exists_storageSet_xor hM
  have hSne : S.Nonempty :=
    Finset.card_pos.mp (hScard ▸ Nat.mul_pos (Finset.card_pos.mpr hne) (by positivity))
  obtain ⟨hcodes, hlim⟩ := hS.xor_cover_amplification hSne ht
  rw [hScard] at hcodes hlim
  refine ⟨fun n => (hcodes n).2, ?_⟩
  have hma : m ≤ incidenceCount M := le_incidenceCount M hM
  have hZpos : (0 : ℝ) < (Z.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have htpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hrate_eq :
      ((m + incidenceCount M : ℕ) : ℝ) -
        Real.logb 2 ((Z.card * 2 ^ (t * (incidenceCount M - m)) : ℕ) : ℝ) / (t : ℝ) =
      2 * (m : ℝ) - Real.logb 2 Z.card / (t : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Real.logb_mul hZpos.ne' (by positivity), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one,
      Nat.cast_add, Nat.cast_mul, Nat.cast_sub hma, add_div,
      mul_div_cancel_left₀ _ htpos.ne']
    ring
  rwa [hrate_eq] at hlim

/-! ## Section 12: Flat-width sharpening, conditioning/minor closure, exact small-matroid
almost-entropicity, and general index-coding structural bounds -/

/-! ### 12.1 Flat-width sharpening on `CircuitEntropicFeasible` and groupcast/unicast rates -/

/-- Every circuit-feasible entropy profile has monotone rank loss `S ↦ r(S) - h(S)`. -/
theorem circuitEntropicFeasible_rankLoss_mono {m : ℕ} (M : FiniteMatroid m)
    {h : Profile m} (hh : h ∈ CircuitEntropicFeasible M) :
    Monotone (M.rankProfile - h) := by
  intro S T hST
  change (M.rank S : ℝ) - h S ≤ (M.rank T : ℝ) - h T
  obtain ⟨I, hIS, hIind, hIcard⟩ := M.exists_basis_subset S
  obtain ⟨B, hIB, hBT, hBind, hBcard⟩ := M.exists_basis_between hIind (hIS.trans hST)
  have hSI : h S = h I := circuitEntropicFeasible_eq_of_basis M hh hIind hIS hIcard
  have hTB : h T = h B := circuitEntropicFeasible_eq_of_basis M hh hBind hBT hBcard
  have hBsplit : I ∪ (B \ I) = B := Finset.union_sdiff_of_subset hIB
  have hsub : h B ≤ h I + h (B \ I) := by
    simpa [hBsplit] using entropyCone_subadd hh.1 I (B \ I)
  have hcard : h (B \ I) ≤ ((B \ I).card : ℝ) :=
    circuitEntropicFeasible_le_card M hh (B \ I)
  have hcard_eq : (B \ I).card + I.card = B.card := Finset.card_sdiff_add_card_eq_card hIB
  have hcast : ((B \ I).card : ℝ) + (M.rank S : ℝ) = (M.rank T : ℝ) := by
    exact_mod_cast (hIcard ▸ hBcard ▸ hcard_eq)
  linarith

/-- Flat-width sharpening for any `h ∈ CircuitEntropicFeasible M` (for *every* finite matroid
`M`, without `M.Reduced`): `(2L - 1) d(M) ≤ (L - 1) (r(M) - h(univ))`, where
`L = M.flatWidthBound = choose m (min (r - 1) (m / 2))`. -/
theorem circuitEntropicFeasible_flatWidth_mul_entropyDistance_le {m : ℕ} (M : FiniteMatroid m)
    {h : Profile m} (hh : h ∈ CircuitEntropicFeasible M) :
    (2 * (M.flatWidthBound : ℝ) - 1) * M.entropyDistance ≤
      ((M.flatWidthBound : ℝ) - 1) * ((M.rank Finset.univ : ℝ) - h Finset.univ) :=
  M.entropyDistance_le_of_monotone_loss hh.1 (fun _ _ hST => entropyCone_mono hh.1 hST)
    (circuitEntropicFeasible_rankLoss_mono M hh)

/-- Strict factor-`2` sharpening for any `h ∈ CircuitEntropicFeasible M` with positive
deficit `h(univ) < r(M)`: `2 d(M) < r(M) - h(univ)`. -/
theorem circuitEntropicFeasible_two_mul_entropyDistance_lt {m : ℕ} (M : FiniteMatroid m)
    {h : Profile m} (hh : h ∈ CircuitEntropicFeasible M)
    (hlt : h Finset.univ < (M.rank Finset.univ : ℝ)) :
    2 * M.entropyDistance < (M.rank Finset.univ : ℝ) - h Finset.univ := by
  have hL : (1 : ℝ) ≤ (M.flatWidthBound : ℝ) := by exact_mod_cast M.flatWidthBound_pos
  have hfw := circuitEntropicFeasible_flatWidth_mul_entropyDistance_le M hh
  nlinarith

/-- **Unconditional flat-width groupcast converse** (for *every* finite matroid `M`, without
`M.Reduced`): `(2L - 1) d(M) ≤ (L - 1) (r(M) - γ_G(M))`. -/
theorem circuitAsymptoticStorageRate_flatWidth_lower_bound {m : ℕ} (M : FiniteMatroid m) :
    (2 * (M.flatWidthBound : ℝ) - 1) * M.entropyDistance ≤
      ((M.flatWidthBound : ℝ) - 1) *
        ((M.rank Finset.univ : ℝ) - CircuitAsymptoticStorageRate M) := by
  obtain ⟨h, hh, hval⟩ := exists_circuitEntropicFeasible_eq_circuitAsymptoticStorageRate M
  rw [← hval]
  exact circuitEntropicFeasible_flatWidth_mul_entropyDistance_le M hh

/-- Division-safe flat-width upper bound on `d(M)` for *every* finite matroid `M`:
`d(M) ≤ ((L - 1) / (2L - 1)) * (r(M) - γ_G(M))`. Note `(L - 1) / (2L - 1) < 1 / 2` for all
`L ≥ 1`, and equals `0` whenever `L = 1` (e.g. `r(M) ≤ 1`). -/
theorem circuitAsymptoticStorageRate_entropyDistance_le_flatWidth_div {m : ℕ}
    (M : FiniteMatroid m) :
    M.entropyDistance ≤
      (((M.flatWidthBound : ℝ) - 1) / (2 * (M.flatWidthBound : ℝ) - 1)) *
        ((M.rank Finset.univ : ℝ) - CircuitAsymptoticStorageRate M) := by
  have hL : (1 : ℝ) ≤ (M.flatWidthBound : ℝ) := by exact_mod_cast M.flatWidthBound_pos
  have hpos : (0 : ℝ) < 2 * (M.flatWidthBound : ℝ) - 1 := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos, mul_comm]
  exact circuitAsymptoticStorageRate_flatWidth_lower_bound M

/-- Strict factor-`2` groupcast converse for *every* finite matroid `M` with `γ_G(M) < r(M)`:
`2 d(M) < r(M) - γ_G(M)`. -/
theorem circuitAsymptoticStorageRate_two_mul_distance_lt {m : ℕ} (M : FiniteMatroid m)
    (hlt : CircuitAsymptoticStorageRate M < (M.rank Finset.univ : ℝ)) :
    2 * M.entropyDistance < (M.rank Finset.univ : ℝ) - CircuitAsymptoticStorageRate M := by
  obtain ⟨h, hh, hval⟩ := exists_circuitEntropicFeasible_eq_circuitAsymptoticStorageRate M
  rw [← hval] at hlt ⊢
  exact circuitEntropicFeasible_two_mul_entropyDistance_lt M hh hlt

/-- **Sharpened unconditional two-sided groupcast sandwich** (for *every* finite matroid `M`,
without `M.Reduced` and for all `d ≥ 0`):
`(r - γ_G) / (2m - r + 1 + (r - γ_G)) ≤ d(M) ≤ ((L - 1) / (2L - 1)) (r - γ_G)`. -/
theorem groupcast_flatWidth_two_sided_sandwich_all {m : ℕ} (M : FiniteMatroid m) :
    ((M.rank Finset.univ : ℝ) - CircuitAsymptoticStorageRate M) /
        (2 * (m : ℝ) - (M.rank Finset.univ : ℝ) + 1 +
          ((M.rank Finset.univ : ℝ) - CircuitAsymptoticStorageRate M)) ≤
        M.entropyDistance ∧
      M.entropyDistance ≤
        (((M.flatWidthBound : ℝ) - 1) / (2 * (M.flatWidthBound : ℝ) - 1)) *
          ((M.rank Finset.univ : ℝ) - CircuitAsymptoticStorageRate M) :=
  ⟨groupcast_deficit_div_le_entropyDistance M,
   circuitAsymptoticStorageRate_entropyDistance_le_flatWidth_div M⟩

/-- **Sharpened unconditional quantitative groupcast sandwich** (division-free on the lower
side, valid for every finite matroid `M` and every `d ≥ 0`):
`(2L - 1) d ≤ (L - 1) (r - γ_G)` and `r - γ_G ≤ ((r + 1 + 2m) d) / (1 + d)`. -/
theorem groupcast_flatWidth_quantitative_sandwich_all {m : ℕ} (M : FiniteMatroid m) :
    (2 * (M.flatWidthBound : ℝ) - 1) * M.entropyDistance ≤
        ((M.flatWidthBound : ℝ) - 1) *
          ((M.rank Finset.univ : ℝ) - CircuitAsymptoticStorageRate M) ∧
      (M.rank Finset.univ : ℝ) - CircuitAsymptoticStorageRate M ≤
        (((M.rank Finset.univ : ℝ) + 1 + 2 * (m : ℝ)) * M.entropyDistance) /
          (1 + M.entropyDistance) :=
  ⟨circuitAsymptoticStorageRate_flatWidth_lower_bound M,
   rank_sub_circuitAsymptoticStorageRate_le_linear M⟩

/-- **Sharpened two-sided unicast sandwich** for `BroadcastRate (circuitGraph M)` (for all
reduced `M` and all `d ≥ 0`):
`(β - k) / (β + 1) ≤ d(M) ≤ ((L - 1) / (2L - 1)) (β - k)`. -/
theorem flatWidth_two_sided_sandwich {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced) :
    (BroadcastRate (circuitGraph M) - (circuitK M : ℝ)) /
        (BroadcastRate (circuitGraph M) + 1) ≤ M.entropyDistance ∧
      M.entropyDistance ≤
        (((M.flatWidthBound : ℝ) - 1) / (2 * (M.flatWidthBound : ℝ) - 1)) *
          (BroadcastRate (circuitGraph M) - (circuitK M : ℝ)) := by
  refine ⟨deficit_div_le_entropyDistance M hM, ?_⟩
  rw [deficit_eq_rank_sub_circuitAsymptoticStorageRate M hM]
  exact circuitAsymptoticStorageRate_entropyDistance_le_flatWidth_div M

/-- **Sharpened two-sided zero-error unicast sandwich** for `ZeroErrorBroadcastRate`:
`(β₀ - k) / (β₀ + 1) ≤ d(M) ≤ ((L - 1) / (2L - 1)) (β₀ - k)`. -/
theorem zeroError_flatWidth_two_sided_sandwich {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced) :
    (ZeroErrorBroadcastRate (circuitGraph M) - (circuitK M : ℝ)) /
        (ZeroErrorBroadcastRate (circuitGraph M) + 1) ≤ M.entropyDistance ∧
      M.entropyDistance ≤
        (((M.flatWidthBound : ℝ) - 1) / (2 * (M.flatWidthBound : ℝ) - 1)) *
          (ZeroErrorBroadcastRate (circuitGraph M) - (circuitK M : ℝ)) := by
  rw [zeroErrorBroadcastRate_eq_broadcastRate]
  exact flatWidth_two_sided_sandwich M hM

/-- **Sharpened linear quantitative unicast sandwich** (combining the flat-width converse
with balanced-binning achievability for all `d ≥ 0`). -/
theorem flatWidth_quantitative_sandwich_linear {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced) :
    (2 * (M.flatWidthBound : ℝ) - 1) * M.entropyDistance ≤
        ((M.flatWidthBound : ℝ) - 1) *
          (BroadcastRate (circuitGraph M) - (circuitK M : ℝ)) ∧
      BroadcastRate (circuitGraph M) - (circuitK M : ℝ) ≤
        (((M.rank Finset.univ : ℝ) + 1 + 2 * (m : ℝ)) * M.entropyDistance) /
          (1 + M.entropyDistance) := by
  rw [deficit_eq_rank_sub_circuitAsymptoticStorageRate M hM]
  exact groupcast_flatWidth_quantitative_sandwich_all M

/-! ### 12.2 Conditioning/pullback closure of `entropyCone`, convexity/compactness, and
superadditive matroid-minor deficit laws -/

/-- Conditioned coordinate pullback of a profile: `W ↦ h(ι(W) ∪ A) - h(A)`. -/
def condPullbackProfile {v k : ℕ} (ι : Fin k → Fin v) (A : Finset (Fin v))
    (h : Profile v) : Profile k :=
  fun W => h (W.image ι ∪ A) - h A

/-- Unconditioned coordinate pullback of a profile: `W ↦ h(ι(W))`. -/
def pullbackProfile {v k : ℕ} (ι : Fin k → Fin v) (h : Profile v) : Profile k :=
  fun W => h (W.image ι)

/-- **Conditioning and pullback closure of `entropyCone`**: for every `h ∈ entropyCone v`,
every coordinate map `ι : Fin k → Fin v`, and every conditioning subset `A ⊆ Fin v`,
the conditioned pullback `W ↦ h(ι(W) ∪ A) - h(A)` lies in `entropyCone k`. -/
theorem condPullbackProfile_mem_entropyCone {v k : ℕ} {h : Profile v}
    (hh : h ∈ entropyCone v) (ι : Fin k → Fin v) (A : Finset (Fin v)) :
    condPullbackProfile ι A h ∈ entropyCone k := by
  have hcont : Continuous (condPullbackProfile ι A) :=
    continuous_pi fun W => (continuous_apply (W.image ι ∪ A)).sub (continuous_apply A)
  refine closure_minimal ?_ (isClosed_closure.preimage hcont) hh
  rintro _ ⟨Ω, B, _, p, X, hp, hp1, rfl⟩
  let obsA : Ω → (↥A → B) := fun ω i => X ω i.val
  let ImgA : Finset (↥A → B) := Finset.univ.image obsA
  let q : (↥A → B) → ℝ := fun a => ∑ ω ∈ Finset.univ.filter (fun ω => obsA ω = a), p ω
  let Y : Ω → Fin k → B := fun ω j => X ω (ι j)
  let piece : (↥A → B) → Profile k := fun a =>
    if hq : 0 < q a then
      q a • entropyProfile (fun ω => if obsA ω = a then p ω / q a else 0) Y
    else 0
  have hpiece_mem : ∀ a, piece a ∈ entropyCone k := by
    intro a
    dsimp only [piece]
    split_ifs with hq
    · refine smul_mem_entropyCone_of_nonneg (subset_closure ?_) hq.le
      refine ⟨Ω, B, inferInstance, fun ω => if obsA ω = a then p ω / q a else 0, Y,
        fun ω => ?_, ?_, rfl⟩
      · dsimp only
        split_ifs
        · exact div_nonneg (hp ω) hq.le
        · exact le_rfl
      · rw [← Finset.sum_filter, ← Finset.sum_div]
        exact div_self hq.ne'
    · exact subset_closure (zero_mem_entropicProfiles k)
  have hsum_mem : ∀ S : Finset (↥A → B), (∑ a ∈ S, piece a) ∈ entropyCone k := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact subset_closure (zero_mem_entropicProfiles k)
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha]
      exact add_mem_entropyCone (hpiece_mem a) ih
  have heq : condPullbackProfile ι A (entropyProfile p X) = ∑ a ∈ ImgA, piece a := by
    funext W
    rw [Finset.sum_apply]
    let M_UA : Ω → ℝ := fun ω =>
      ∑ η ∈ Finset.univ.filter (fun η => ∀ x ∈ W.image ι ∪ A, X η x = X ω x), p η
    let M_A : Ω → ℝ := fun ω =>
      ∑ η ∈ Finset.univ.filter (fun η => ∀ x ∈ A, X η x = X ω x), p η
    have hpiece_eq : ∀ a ∈ ImgA,
        piece a W =
          -∑ ω ∈ Finset.univ.filter (fun ω => obsA ω = a),
            (p ω * Real.logb 2 (M_UA ω) - p ω * Real.logb 2 (M_A ω)) := by
      intro a _
      have hq_nonneg : 0 ≤ q a := Finset.sum_nonneg fun ω _ => hp ω
      dsimp only [piece]
      split_ifs with hq
      · simp only [Pi.smul_apply, smul_eq_mul, entropyProfile, mul_neg, Finset.mul_sum]
        congr 1
        rw [← Finset.sum_subset (Finset.filter_subset (fun ω => obsA ω = a) Finset.univ)]
        · refine Finset.sum_congr rfl fun ω hω => ?_
          have hobs : obsA ω = a := (Finset.mem_filter.mp hω).2
          simp only [hobs, ↓reduceIte]
          have hMA : M_A ω = q a := by
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext η
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hobs]
            constructor
            · intro h
              funext i
              exact h i.val i.property
            · intro h x hx
              exact congrFun h ⟨x, hx⟩
          have hMY :
              (∑ η ∈ Finset.univ.filter (fun η => ∀ j ∈ W, Y η j = Y ω j),
                if obsA η = a then p η / q a else 0) = M_UA ω / q a := by
            rw [← Finset.sum_filter, ← Finset.sum_div]
            congr 1
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext η
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_image, Y, ← hobs]
            constructor
            · rintro ⟨hW, hA'⟩ x (⟨j, hj, rfl⟩ | hxA)
              · exact hW j hj
              · exact congrFun hA' ⟨x, hxA⟩
            · intro h
              refine ⟨fun j hj => h (ι j) (Or.inl ⟨j, hj, rfl⟩), ?_⟩
              funext i
              exact h i.val (Or.inr i.property)
          rw [hMY, hMA]
          by_cases hpω : p ω = 0
          · simp [hpω]
          · have hpω_pos : 0 < p ω := (hp ω).lt_of_ne' hpω
            have hMUA_pos : 0 < M_UA ω :=
              lt_of_lt_of_le hpω_pos
                (Finset.single_le_sum (f := p) (fun η _ => hp η)
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩))
            rw [Real.logb_div hMUA_pos.ne' hq.ne', ← mul_assoc, mul_div_cancel₀ _ hq.ne', mul_sub]
        · intro ω _ hnot
          have hne : obsA ω ≠ a := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp [hne]
      · have hq0 : q a = 0 := le_antisymm (not_lt.mp hq) hq_nonneg
        have hp_zero : ∀ ω ∈ Finset.univ.filter (fun ω => obsA ω = a), p ω = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun ω _ => hp ω).mp hq0
        have hsum0 :
            ∑ ω ∈ Finset.univ.filter (fun ω => obsA ω = a),
              (p ω * Real.logb 2 (M_UA ω) - p ω * Real.logb 2 (M_A ω)) = 0 :=
          Finset.sum_eq_zero fun ω hω => by simp [hp_zero ω hω]
        simp [hsum0]
    rw [Finset.sum_congr rfl hpiece_eq, Finset.sum_neg_distrib,
      Finset.sum_fiberwise_of_maps_to (fun ω _ => Finset.mem_image_of_mem obsA (Finset.mem_univ ω)),
      Finset.sum_sub_distrib, neg_sub]
    dsimp only [condPullbackProfile, entropyProfile, M_UA, M_A]
    ring
  show condPullbackProfile ι A (entropyProfile p X) ∈ entropyCone k
  rw [heq]
  exact hsum_mem ImgA

/-- Coordinate pullback closure of `entropyCone`: `W ↦ h(ι(W))` lies in `entropyCone k`. -/
theorem pullbackProfile_mem_entropyCone {v k : ℕ} {h : Profile v}
    (hh : h ∈ entropyCone v) (ι : Fin k → Fin v) :
    pullbackProfile ι h ∈ entropyCone k := by
  have heq : pullbackProfile ι h = condPullbackProfile ι ∅ h := by
    funext W
    simp [pullbackProfile, condPullbackProfile, entropyCone_empty hh]
  rw [heq]
  exact condPullbackProfile_mem_entropyCone hh ι ∅

/-- `entropyCone v` is a convex cone in `Profile v`. -/
theorem convex_entropyCone (v : ℕ) : Convex ℝ (entropyCone v) := by
  intro f hf g hg a b ha hb _
  exact add_mem_entropyCone
    (smul_mem_entropyCone_of_nonneg hf ha)
    (smul_mem_entropyCone_of_nonneg hg hb)

/-- `IndexEntropicFeasible I` is convex. -/
theorem convex_indexEntropicFeasible {v : ℕ} (I : IndexInstance v) :
    Convex ℝ (IndexEntropicFeasible I) := by
  intro f hf g hg a b ha hb hab
  refine ⟨convex_entropyCone v hf.1 hg.1 ha hb hab, fun i => ?_, fun i => ?_⟩
  · have h1 := hf.2.1 i
    have h2 := hg.2.1 i
    change a * f {i} + b * g {i} ≤ 1
    nlinarith
  · change a * f (insert i (I.side i)) + b * g (insert i (I.side i)) =
      a * f (I.side i) + b * g (I.side i)
    rw [hf.2.2 i, hg.2.2 i]

/-- `CircuitEntropicFeasible M` is convex. -/
theorem convex_circuitEntropicFeasible {m : ℕ} (M : FiniteMatroid m) :
    Convex ℝ (CircuitEntropicFeasible M) := by
  intro f hf g hg a b ha hb hab
  refine ⟨convex_entropyCone m hf.1 hg.1 ha hb hab, fun e => ?_, fun p => ?_⟩
  · have h1 := hf.2.1 e
    have h2 := hg.2.1 e
    change a * f {e} + b * g {e} ≤ 1
    nlinarith
  · change a * f p.val.2 + b * g p.val.2 =
      a * f (p.val.2.erase p.val.1) + b * g (p.val.2.erase p.val.1)
    rw [hf.2.2 p, hg.2.2 p]

/-- `IndexEntropicFeasible I` is compact in `Profile v`. -/
theorem isCompact_indexEntropicFeasible {v : ℕ} (I : IndexInstance v) :
    IsCompact (IndexEntropicFeasible I) := by
  have hclosed : IsClosed (IndexEntropicFeasible I) := by
    have h1 : IsClosed {h : Profile v | ∀ i : Fin v, h {i} ≤ 1} := by
      simpa only [Set.ofPred_forall] using isClosed_iInter fun i : Fin v =>
        isClosed_le (continuous_apply {i}) continuous_const
    have h2 : IsClosed {h : Profile v | ∀ i : Fin v, h (insert i (I.side i)) = h (I.side i)} := by
      simpa only [Set.ofPred_forall] using isClosed_iInter fun i : Fin v =>
        isClosed_eq (continuous_apply (insert i (I.side i))) (continuous_apply (I.side i))
    exact isClosed_closure.inter (h1.inter h2)
  have hbox : IsCompact (Set.pi Set.univ fun _ : Finset (Fin v) => Set.Icc (0 : ℝ) (v : ℝ)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset hclosed fun h hh S _ => ?_
  refine ⟨entropyCone_nonneg hh.1 S, ?_⟩
  calc h S ≤ ∑ i ∈ S, h {i} := entropyCone_le_sum_singleton hh.1 S
    _ ≤ ∑ _i ∈ S, (1 : ℝ) := Finset.sum_le_sum fun i _ => hh.2.1 i
    _ = (S.card : ℝ) := by simp
    _ ≤ (v : ℝ) := by exact_mod_cast (Finset.card_le_univ S).trans_eq (by simp)

/-- `CircuitEntropicFeasible M` is compact in `Profile m`. -/
theorem isCompact_circuitEntropicFeasible {m : ℕ} (M : FiniteMatroid m) :
    IsCompact (CircuitEntropicFeasible M) := by
  have hclosed : IsClosed (CircuitEntropicFeasible M) := by
    have h1 : IsClosed {h : Profile m | ∀ e : Fin m, h {e} ≤ 1} := by
      simpa only [Set.ofPred_forall] using isClosed_iInter fun e : Fin m =>
        isClosed_le (continuous_apply {e}) continuous_const
    have h2 : IsClosed {h : Profile m | ∀ p : Incidence M, h p.val.2 = h (p.val.2.erase p.val.1)} := by
      simpa only [Set.ofPred_forall] using isClosed_iInter fun p : Incidence M =>
        isClosed_eq (continuous_apply p.val.2) (continuous_apply (p.val.2.erase p.val.1))
    exact isClosed_closure.inter (h1.inter h2)
  have hbox : IsCompact (Set.pi Set.univ fun _ : Finset (Fin m) => Set.Icc (0 : ℝ) (m : ℝ)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset hclosed fun h hh S _ => ?_
  refine ⟨entropyCone_nonneg hh.1 S, ?_⟩
  exact (circuitEntropicFeasible_le_card M hh S).trans
    (by exact_mod_cast (Finset.card_le_univ S).trans_eq (by simp))

/-- Matroid restriction `M | S` relabelled onto `Fin S.card` via the canonical order embedding. -/
def FiniteMatroid.restrictSub {m : ℕ} (M : FiniteMatroid m) (S : Finset (Fin m)) :
    FiniteMatroid S.card where
  rank W := M.rank (W.image (S.orderEmbOfFin rfl))
  rank_le_card W := (M.rank_le_card _).trans Finset.card_image_le
  rank_mono h := M.rank_mono (Finset.image_subset_image h)
  rank_submod U V := by
    rw [Finset.image_union, Finset.image_inter _ _ (S.orderEmbOfFin rfl).injective]
    exact M.rank_submod _ _

/-- Matroid contraction `M / A` relabelled onto `Fin (univ \ A).card` via the canonical
order embedding. -/
def FiniteMatroid.contractSub {m : ℕ} (M : FiniteMatroid m) (A : Finset (Fin m)) :
    FiniteMatroid (Finset.univ \ A).card where
  rank W := M.rank (W.image ((Finset.univ \ A).orderEmbOfFin rfl) ∪ A) - M.rank A
  rank_le_card W := by
    have hsub := M.rank_submod (W.image ((Finset.univ \ A).orderEmbOfFin rfl)) A
    have hle := M.rank_le_card (W.image ((Finset.univ \ A).orderEmbOfFin rfl))
    have hcard : (W.image ((Finset.univ \ A).orderEmbOfFin rfl)).card ≤ W.card :=
      Finset.card_image_le
    omega
  rank_mono h :=
    Nat.sub_le_sub_right
      (M.rank_mono (Finset.union_subset_union_left (Finset.image_subset_image h))) _
  rank_submod U V := by
    let emb := (Finset.univ \ A).orderEmbOfFin rfl
    have hunion :
        (U ∪ V).image emb ∪ A = (U.image emb ∪ A) ∪ (V.image emb ∪ A) := by
      rw [Finset.image_union]
      ext x
      simp only [Finset.mem_union]
      tauto
    have hinter :
        (U ∩ V).image emb ∪ A = (U.image emb ∪ A) ∩ (V.image emb ∪ A) := by
      rw [Finset.image_inter _ _ emb.injective]
      ext x
      simp only [Finset.mem_union, Finset.mem_inter]
      tauto
    have hsub := M.rank_submod (U.image emb ∪ A) (V.image emb ∪ A)
    rw [← hunion, ← hinter] at hsub
    have h1 : M.rank A ≤ M.rank (U.image emb ∪ A) := M.rank_mono Finset.subset_union_right
    have h2 : M.rank A ≤ M.rank (V.image emb ∪ A) := M.rank_mono Finset.subset_union_right
    have h3 : M.rank A ≤ M.rank ((U ∪ V).image emb ∪ A) := M.rank_mono Finset.subset_union_right
    have h4 : M.rank A ≤ M.rank ((U ∩ V).image emb ∪ A) := M.rank_mono Finset.subset_union_right
    change (M.rank ((U ∪ V).image emb ∪ A) - M.rank A) +
        (M.rank ((U ∩ V).image emb ∪ A) - M.rank A) ≤
      (M.rank (U.image emb ∪ A) - M.rank A) + (M.rank (V.image emb ∪ A) - M.rank A)
    omega

@[simp] theorem FiniteMatroid.restrictSub_rank_univ {m : ℕ} (M : FiniteMatroid m)
    (S : Finset (Fin m)) :
    (M.restrictSub S).rank Finset.univ = M.rank S := by
  simp [FiniteMatroid.restrictSub]

@[simp] theorem FiniteMatroid.contractSub_rank_univ {m : ℕ} (M : FiniteMatroid m)
    (A : Finset (Fin m)) :
    (M.contractSub A).rank Finset.univ = M.rank Finset.univ - M.rank A := by
  simp [FiniteMatroid.contractSub, Finset.sdiff_union_of_subset (Finset.subset_univ A)]

/-- Entropy distance is non-increasing under matroid restriction: `d(M | S) ≤ d(M)`. -/
theorem FiniteMatroid.entropyDistance_restrictSub_le {m : ℕ} (M : FiniteMatroid m)
    (S : Finset (Fin m)) :
    (M.restrictSub S).entropyDistance ≤ M.entropyDistance := by
  obtain ⟨f, hf, hdist⟩ := M.entropyDistance_le_iff.mp le_rfl
  rw [(M.restrictSub S).entropyDistance_le_iff]
  refine ⟨pullbackProfile (S.orderEmbOfFin rfl) f,
    pullbackProfile_mem_entropyCone hf _, fun W => ?_⟩
  exact hdist (W.image (S.orderEmbOfFin rfl))

/-- Entropy distance at most doubles under matroid contraction: `d(M / A) ≤ 2 d(M)`. -/
theorem FiniteMatroid.entropyDistance_contractSub_le {m : ℕ} (M : FiniteMatroid m)
    (A : Finset (Fin m)) :
    (M.contractSub A).entropyDistance ≤ 2 * M.entropyDistance := by
  obtain ⟨f, hf, hdist⟩ := M.entropyDistance_le_iff.mp le_rfl
  rw [(M.contractSub A).entropyDistance_le_iff]
  let emb := (Finset.univ \ A).orderEmbOfFin rfl
  refine ⟨condPullbackProfile emb A f, condPullbackProfile_mem_entropyCone hf emb A, fun W => ?_⟩
  have hsub :
      (M.contractSub A).rankProfile W - condPullbackProfile emb A f W =
        (M.rankProfile (W.image emb ∪ A) - f (W.image emb ∪ A)) -
          (M.rankProfile A - f A) := by
    simp only [FiniteMatroid.rankProfile, FiniteMatroid.contractSub, condPullbackProfile, emb]
    rw [Nat.cast_sub (M.rank_mono Finset.subset_union_right)]
    ring
  rw [hsub]
  calc |(M.rankProfile (W.image emb ∪ A) - f (W.image emb ∪ A)) - (M.rankProfile A - f A)|
      ≤ |M.rankProfile (W.image emb ∪ A) - f (W.image emb ∪ A)| + |M.rankProfile A - f A| :=
        abs_sub _ _
    _ ≤ M.entropyDistance + M.entropyDistance := add_le_add (hdist _) (hdist A)
    _ = 2 * M.entropyDistance := by ring

/-- Almost-entropicity is closed under matroid restriction. -/
theorem almostEntropic_restrictSub {m : ℕ} (M : FiniteMatroid m) (S : Finset (Fin m))
    (h : AlmostEntropic M) :
    AlmostEntropic (M.restrictSub S) := by
  have hle := M.entropyDistance_restrictSub_le S
  rw [show M.entropyDistance = 0 from h] at hle
  exact le_antisymm hle (M.restrictSub S).entropyDistance_nonneg

/-- Almost-entropicity is closed under matroid contraction. -/
theorem almostEntropic_contractSub {m : ℕ} (M : FiniteMatroid m) (A : Finset (Fin m))
    (h : AlmostEntropic M) :
    AlmostEntropic (M.contractSub A) := by
  have hle := M.entropyDistance_contractSub_le A
  rw [show M.entropyDistance = 0 from h, mul_zero] at hle
  exact le_antisymm hle (M.contractSub A).entropyDistance_nonneg

/-- Pullback sends `CircuitEntropicFeasible M` into `CircuitEntropicFeasible (M.restrictSub S)`. -/
theorem circuitEntropicFeasible_restrictSub {m : ℕ} (M : FiniteMatroid m)
    (S : Finset (Fin m)) {h : Profile m} (hh : h ∈ CircuitEntropicFeasible M) :
    pullbackProfile (S.orderEmbOfFin rfl) h ∈ CircuitEntropicFeasible (M.restrictSub S) := by
  let emb := S.orderEmbOfFin rfl
  refine ⟨pullbackProfile_mem_entropyCone hh.1 emb, fun e => ?_, fun p => ?_⟩
  · simpa [pullbackProfile] using hh.2.1 (emb e)
  · obtain ⟨hC, he⟩ := (mem_incidences (M.restrictSub S)).mp p.property
    set e := p.val.1
    set C := p.val.2
    have hrank : M.rank ((C.erase e).image emb) = M.rank (C.image emb) :=
      ((M.restrictSub S).mem_circuits.mp hC).rank_erase he
    obtain ⟨I, hIsub, hIind, hIcard⟩ := M.exists_basis_subset ((C.erase e).image emb)
    have hsub : (C.erase e).image emb ⊆ C.image emb :=
      Finset.image_subset_image (Finset.erase_subset e C)
    have h1 := circuitEntropicFeasible_eq_of_basis M hh hIind (hIsub.trans hsub) (hIcard.trans hrank)
    have h2 := circuitEntropicFeasible_eq_of_basis M hh hIind hIsub hIcard
    exact h1.trans h2.symm

/-- Conditioned pullback sends `CircuitEntropicFeasible M` into
`CircuitEntropicFeasible (M.contractSub A)`. -/
theorem circuitEntropicFeasible_contractSub {m : ℕ} (M : FiniteMatroid m)
    (A : Finset (Fin m)) {h : Profile m} (hh : h ∈ CircuitEntropicFeasible M) :
    condPullbackProfile ((Finset.univ \ A).orderEmbOfFin rfl) A h ∈
      CircuitEntropicFeasible (M.contractSub A) := by
  let emb := (Finset.univ \ A).orderEmbOfFin rfl
  refine ⟨condPullbackProfile_mem_entropyCone hh.1 emb A, fun e => ?_, fun p => ?_⟩
  · change h (({e} : Finset _).image emb ∪ A) - h A ≤ 1
    rw [Finset.image_singleton]
    have hsub := entropyCone_subadd hh.1 {emb e} A
    have hle := hh.2.1 (emb e)
    linarith
  · obtain ⟨hC, he⟩ := (mem_incidences (M.contractSub A)).mp p.property
    set e := p.val.1
    set C := p.val.2
    have hrank_sub :
        M.rank ((C.erase e).image emb ∪ A) - M.rank A =
          M.rank (C.image emb ∪ A) - M.rank A :=
      ((M.contractSub A).mem_circuits.mp hC).rank_erase he
    have hA1 : M.rank A ≤ M.rank ((C.erase e).image emb ∪ A) :=
      M.rank_mono Finset.subset_union_right
    have hA2 : M.rank A ≤ M.rank (C.image emb ∪ A) :=
      M.rank_mono Finset.subset_union_right
    have hrank : M.rank ((C.erase e).image emb ∪ A) = M.rank (C.image emb ∪ A) := by omega
    obtain ⟨I, hIsub, hIind, hIcard⟩ := M.exists_basis_subset ((C.erase e).image emb ∪ A)
    have hsub : (C.erase e).image emb ∪ A ⊆ C.image emb ∪ A :=
      Finset.union_subset_union_left (Finset.image_subset_image (Finset.erase_subset e C))
    have h1 := circuitEntropicFeasible_eq_of_basis M hh hIind (hIsub.trans hsub) (hIcard.trans hrank)
    have h2 := circuitEntropicFeasible_eq_of_basis M hh hIind hIsub hIcard
    change h (C.image emb ∪ A) - h A = h ((C.erase e).image emb ∪ A) - h A
    rw [h1, h2]

/-- Subadditivity of `CircuitAsymptoticStorageRate` across any restriction–contraction split:
`γ_G(M) ≤ γ_G(M | A) + γ_G(M / A)`. -/
theorem circuitAsymptoticStorageRate_le_add_minor {m : ℕ} (M : FiniteMatroid m)
    (A : Finset (Fin m)) :
    CircuitAsymptoticStorageRate M ≤
      CircuitAsymptoticStorageRate (M.restrictSub A) +
        CircuitAsymptoticStorageRate (M.contractSub A) := by
  obtain ⟨h, hh, hval⟩ := exists_circuitEntropicFeasible_eq_circuitAsymptoticStorageRate M
  have hres := circuitAsymptoticStorageRate_ge_of_exact_entropyCone (M.restrictSub A)
    (circuitEntropicFeasible_restrictSub M A hh)
  have hcon := circuitAsymptoticStorageRate_ge_of_exact_entropyCone (M.contractSub A)
    (circuitEntropicFeasible_contractSub M A hh)
  have hres_eval : pullbackProfile (A.orderEmbOfFin rfl) h Finset.univ = h A := by
    simp [pullbackProfile]
  have hcon_eval :
      condPullbackProfile ((Finset.univ \ A).orderEmbOfFin rfl) A h Finset.univ =
        h Finset.univ - h A := by
    simp [condPullbackProfile, Finset.sdiff_union_of_subset (Finset.subset_univ A)]
  rw [hres_eval] at hres
  rw [hcon_eval] at hcon
  linarith

/-- **Superadditive matroid-minor deficit law**: for every finite matroid `M` and every
subset `A ⊆ Fin m`, the groupcast deficits of the restriction `M | A` and contraction `M / A`
add up to at most the deficit of `M`:
`Δ_G(M | A) + Δ_G(M / A) ≤ Δ_G(M)`. -/
theorem groupcast_deficit_superadditive {m : ℕ} (M : FiniteMatroid m) (A : Finset (Fin m)) :
    (((M.restrictSub A).rank Finset.univ : ℝ) -
        CircuitAsymptoticStorageRate (M.restrictSub A)) +
      (((M.contractSub A).rank Finset.univ : ℝ) -
        CircuitAsymptoticStorageRate (M.contractSub A)) ≤
      (M.rank Finset.univ : ℝ) - CircuitAsymptoticStorageRate M := by
  rw [M.restrictSub_rank_univ, M.contractSub_rank_univ,
    Nat.cast_sub (M.rank_mono (Finset.subset_univ A))]
  linarith [circuitAsymptoticStorageRate_le_add_minor M A]

/-- Groupcast deficit is monotone under matroid restriction: `Δ_G(M | A) ≤ Δ_G(M)`. -/
theorem groupcast_deficit_restrictSub_le {m : ℕ} (M : FiniteMatroid m) (A : Finset (Fin m)) :
    ((M.restrictSub A).rank Finset.univ : ℝ) -
        CircuitAsymptoticStorageRate (M.restrictSub A) ≤
      (M.rank Finset.univ : ℝ) - CircuitAsymptoticStorageRate M := by
  have h0 : 0 ≤ ((M.contractSub A).rank Finset.univ : ℝ) -
      CircuitAsymptoticStorageRate (M.contractSub A) :=
    sub_nonneg.mpr (circuitAsymptoticStorageRate_le_rank (M.contractSub A))
  linarith [groupcast_deficit_superadditive M A]

/-- Groupcast deficit is monotone under matroid contraction: `Δ_G(M / A) ≤ Δ_G(M)`. -/
theorem groupcast_deficit_contractSub_le {m : ℕ} (M : FiniteMatroid m) (A : Finset (Fin m)) :
    ((M.contractSub A).rank Finset.univ : ℝ) -
        CircuitAsymptoticStorageRate (M.contractSub A) ≤
      (M.rank Finset.univ : ℝ) - CircuitAsymptoticStorageRate M := by
  have h0 : 0 ≤ ((M.restrictSub A).rank Finset.univ : ℝ) -
      CircuitAsymptoticStorageRate (M.restrictSub A) :=
    sub_nonneg.mpr (circuitAsymptoticStorageRate_le_rank (M.restrictSub A))
  linarith [groupcast_deficit_superadditive M A]

/-- Unicast superadditive minor-deficit bound on `circuitGraph M`:
`Δ_G(M | A) + Δ_G(M / A) ≤ β(I_M) - k(M)`. -/
theorem deficit_superadditive {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced)
    (A : Finset (Fin m)) :
    (((M.restrictSub A).rank Finset.univ : ℝ) -
        CircuitAsymptoticStorageRate (M.restrictSub A)) +
      (((M.contractSub A).rank Finset.univ : ℝ) -
        CircuitAsymptoticStorageRate (M.contractSub A)) ≤
      BroadcastRate (circuitGraph M) - (circuitK M : ℝ) := by
  rw [deficit_eq_rank_sub_circuitAsymptoticStorageRate M hM]
  exact groupcast_deficit_superadditive M A

/-! ### 12.3 Exact almost-entropicity for low-rank, low-corank, and small matroids -/

/-- Every finite matroid of rank at most `1` is almost entropic (immediate from
`flatWidthBound = 1`). -/
theorem almostEntropic_of_rank_le_one {m : ℕ} (M : FiniteMatroid m)
    (hr : M.rank Finset.univ ≤ 1) :
    AlmostEntropic M := by
  have hL : M.flatWidthBound = 1 := by
    have h0 : M.rank Finset.univ - 1 = 0 := by omega
    simp [FiniteMatroid.flatWidthBound, h0]
  have hfw := circuitAsymptoticStorageRate_flatWidth_lower_bound M
  rw [hL] at hfw
  norm_num at hfw
  exact le_antisymm hfw M.entropyDistance_nonneg

private lemma uniformProfile_eq_of_const_fiber {m : ℕ} {Ω A : Type} [Fintype Ω] [Nonempty Ω]
    (X : Ω → Fin m → A) (S : Finset (Fin m)) (c : ℕ) (hc : 0 < c)
    [∀ ω : Ω, DecidablePred fun η : Ω => ∀ i ∈ S, X η i = X ω i]
    (hfib : ∀ ω : Ω, (Finset.univ.filter fun η => ∀ i ∈ S, X η i = X ω i).card = c) :
    uniformProfile X S = Real.logb 2 ((Fintype.card Ω : ℝ) / (c : ℝ)) := by
  have hΩ : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc' : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  simp only [uniformProfile, entropyProfile, Finset.sum_const, nsmul_eq_mul]
  trans (-∑ _ω : Ω, (Fintype.card Ω : ℝ)⁻¹ * Real.logb 2 ((c : ℝ) / (Fintype.card Ω : ℝ)))
  · congr 1
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [div_eq_mul_inv]
    refine congrArg ((Fintype.card Ω : ℝ)⁻¹ * ·)
      (congrArg (Real.logb 2) (congrArg (· * (Fintype.card Ω : ℝ)⁻¹) ?_))
    norm_cast
    convert hfib ω
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hΩ.ne',
      one_mul, Real.logb_div hc'.ne' hΩ.ne', Real.logb_div hΩ.ne' hc'.ne']
    ring

/-- Every finite matroid of rank at most `2` is almost entropic (explicit linear
representation over `ZMod p` for a prime `p > m`). -/
theorem almostEntropic_of_rank_le_two {m : ℕ} (M : FiniteMatroid m)
    (hr : M.rank Finset.univ ≤ 2) :
    AlmostEntropic M := by
  obtain ⟨p, hpm, hp⟩ := Nat.exists_infinite_primes (m + 1)
  have : Fact p.Prime := ⟨hp⟩
  let cls : Fin m → Finset (Fin m) := fun e =>
    Finset.univ.filter fun x => M.rank {x} = 1 ∧ M.rank {e, x} = 1
  have hcls_ne : ∀ e : Fin m, M.rank {e} = 1 → (cls e).Nonempty := fun e he =>
    ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, by simpa using he⟩⟩
  let rep : Fin m → Fin m := fun e =>
    if he : M.rank {e} = 1 then (cls e).min' (hcls_ne e he) else e
  have hrep_mem : ∀ e : Fin m, M.rank {e} = 1 →
      M.rank {rep e} = 1 ∧ M.rank {e, rep e} = 1 := by
    intro e he
    have hm : rep e ∈ cls e := by
      simpa [rep, he] using Finset.min'_mem (cls e) (hcls_ne e he)
    exact (Finset.mem_filter.mp hm).2
  have hpar_trans : ∀ e₁ e₂ x : Fin m,
      M.rank {e₁} = 1 → M.rank {e₂} = 1 → M.rank {e₁, e₂} = 1 → M.rank {e₁, x} = 1 →
      M.rank {e₂, x} = 1 := by
    intro e₁ e₂ x he₁ he₂ h12 h1x
    have hsub := M.rank_submod {e₁, e₂} {e₁, x}
    have hcap : {e₁} ⊆ ({e₁, e₂} : Finset (Fin m)) ∩ {e₁, x} := by
      intro z hz
      simp only [Finset.mem_singleton.mp hz, Finset.mem_inter, Finset.mem_insert, true_or, and_self]
    have h2x : ({e₂, x} : Finset (Fin m)) ⊆ {e₁, e₂} ∪ {e₁, x} := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      rcases hz with rfl | rfl <;> tauto
    have hcap_r := M.rank_mono hcap
    have h2x_r := M.rank_mono h2x
    have hge : M.rank {e₂} ≤ M.rank {e₂, x} := M.rank_mono (by simp)
    omega
  have hrep_eq : ∀ e₁ e₂ : Fin m,
      M.rank {e₁} = 1 → M.rank {e₂} = 1 → M.rank {e₁, e₂} = 1 → rep e₁ = rep e₂ := by
    intro e₁ e₂ he₁ he₂ h12
    have hcl : cls e₁ = cls e₂ := by
      ext x
      simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨hx, h1x⟩ => ⟨hx, hpar_trans e₁ e₂ x he₁ he₂ h12 h1x⟩,
        fun ⟨hx, h2x⟩ => ⟨hx, hpar_trans e₂ e₁ x he₂ he₁ (by rwa [Finset.pair_comm]) h2x⟩⟩
    simp only [rep, he₁, he₂, ↓reduceDIte, hcl]
  have hrep_ne : ∀ e₁ e₂ : Fin m,
      M.rank {e₁} = 1 → M.rank {e₂} = 1 → M.rank {e₁, e₂} = 2 →
      ((rep e₁ : ℕ) : ZMod p) ≠ ((rep e₂ : ℕ) : ZMod p) := by
    intro e₁ e₂ he₁ he₂ h12 hcast
    have hlt1 : (rep e₁ : ℕ) < p := lt_of_lt_of_le (rep e₁).isLt (by omega)
    have hlt2 : (rep e₂ : ℕ) < p := lt_of_lt_of_le (rep e₂).isLt (by omega)
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval
    have hreq : rep e₁ = rep e₂ := Fin.ext hval
    obtain ⟨hr0, h1r⟩ := hrep_mem e₁ he₁
    obtain ⟨_, h2r⟩ := hrep_mem e₂ he₂
    rw [← hreq] at h2r
    have hsub := M.rank_submod {e₁, rep e₁} {e₂, rep e₁}
    have hcap : {rep e₁} ⊆ ({e₁, rep e₁} : Finset (Fin m)) ∩ {e₂, rep e₁} := by
      intro z hz
      simp only [Finset.mem_singleton.mp hz, Finset.mem_inter, Finset.mem_insert,
        Finset.mem_singleton, or_true, and_self]
    have h12sub : ({e₁, e₂} : Finset (Fin m)) ⊆ {e₁, rep e₁} ∪ {e₂, rep e₁} := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      rcases hz with rfl | rfl <;> tauto
    have := M.rank_mono hcap
    have := M.rank_mono h12sub
    omega
  let X : ZMod p × ZMod p → Fin m → ZMod p := fun ab e =>
    if M.rank {e} = 0 then 0 else ab.1 + ((rep e : ℕ) : ZMod p) * ab.2
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hlog_pos : 0 < Real.logb 2 (p : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast hp.one_lt)
  have hprof : uniformProfile X = (Real.logb 2 (p : ℝ)) • M.rankProfile := by
    funext S
    simp only [Pi.smul_apply, smul_eq_mul, FiniteMatroid.rankProfile]
    have hSr : M.rank S ≤ 2 := (M.rank_mono (Finset.subset_univ S)).trans hr
    have hcardΩ : Fintype.card (ZMod p × ZMod p) = p * p := by simp [ZMod.card]
    interval_cases hS : M.rank S
    · have hfib : ∀ ω : ZMod p × ZMod p,
          (Finset.univ.filter fun η => ∀ i ∈ S, X η i = X ω i).card = p * p := by
        intro ω
        have heq : (Finset.univ.filter fun η => ∀ i ∈ S, X η i = X ω i) = Finset.univ := by
          ext η
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          intro i hi
          have hi0 : M.rank {i} = 0 := by
            have := M.rank_mono (Finset.singleton_subset_iff.mpr hi)
            omega
          simp [X, hi0]
        rw [heq, Finset.card_univ, hcardΩ]
      rw [uniformProfile_eq_of_const_fiber X S (p * p) (Nat.mul_pos hp.pos hp.pos) hfib, hcardΩ,
        div_self (by exact_mod_cast (Nat.mul_pos hp.pos hp.pos).ne'), Real.logb_one]
      ring
    · obtain ⟨I, hIS, hIind, hIcard⟩ := M.exists_basis_subset S
      rw [hS] at hIcard
      obtain ⟨e₀, rfl⟩ := Finset.card_eq_one.mp hIcard
      have he₀S : e₀ ∈ S := Finset.singleton_subset_iff.mp hIS
      have he₀r : M.rank {e₀} = 1 := hIind
      have hfib : ∀ ω : ZMod p × ZMod p,
          (Finset.univ.filter fun η => ∀ i ∈ S, X η i = X ω i).card = p := by
        intro ω
        let r₀ : ZMod p := ((rep e₀ : ℕ) : ZMod p)
        have hfilt :
            (Finset.univ.filter fun η => ∀ i ∈ S, X η i = X ω i) =
              Finset.univ.image (fun b : ZMod p => (ω.1 + r₀ * (ω.2 - b), b)) := by
          ext η
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hη
            refine ⟨η.2, ?_⟩
            have h0 := hη e₀ he₀S
            simp only [X, he₀r, one_ne_zero, ↓reduceIte] at h0
            ext
            · dsimp only [r₀]
              linear_combination -h0
            · rfl
          · rintro ⟨b, rfl⟩ i hi
            by_cases hi0 : M.rank {i} = 0
            · simp [X, hi0]
            · have hir : M.rank {i} = 1 := by
                have := M.rank_le_card {i}
                simp at this
                omega
              have h0i : M.rank {e₀, i} = 1 := by
                have hle := M.rank_mono (Finset.insert_subset he₀S (Finset.singleton_subset_iff.mpr hi))
                have hge := M.rank_mono (show {e₀} ⊆ ({e₀, i} : Finset (Fin m)) by simp)
                omega
              have hri : rep i = rep e₀ := hrep_eq i e₀ hir he₀r (by rwa [Finset.pair_comm])
              simp only [X, hi0, ↓reduceIte, hri]
              dsimp only [r₀]
              ring
        rw [hfilt, Finset.card_image_of_injective _ (fun b₁ b₂ h => congrArg Prod.snd h),
          Finset.card_univ, ZMod.card]
      rw [uniformProfile_eq_of_const_fiber X S p hp.pos hfib, hcardΩ, Nat.cast_mul,
        mul_div_cancel_right₀ _ hp_pos.ne']
      ring
    · obtain ⟨I, hIS, hIind, hIcard⟩ := M.exists_basis_subset S
      rw [hS] at hIcard
      obtain ⟨e₁, e₂, hne12, rfl⟩ := Finset.card_eq_two.mp hIcard
      have he₁S : e₁ ∈ S := hIS (by simp)
      have he₂S : e₂ ∈ S := hIS (by simp)
      have h12r : M.rank {e₁, e₂} = 2 := by
        simpa [FiniteMatroid.Indep, Finset.card_pair hne12] using hIind
      have he₁r : M.rank {e₁} = 1 := by
        simpa [FiniteMatroid.Indep] using
          hIind.subset (show {e₁} ⊆ ({e₁, e₂} : Finset (Fin m)) by simp)
      have he₂r : M.rank {e₂} = 1 := by
        simpa [FiniteMatroid.Indep] using
          hIind.subset (show {e₂} ⊆ ({e₁, e₂} : Finset (Fin m)) by simp)
      have hne_rep := hrep_ne e₁ e₂ he₁r he₂r h12r
      have hfib : ∀ ω : ZMod p × ZMod p,
          (Finset.univ.filter fun η => ∀ i ∈ S, X η i = X ω i).card = 1 := by
        intro ω
        have hfilt : (Finset.univ.filter fun η => ∀ i ∈ S, X η i = X ω i) = {ω} := by
          ext η
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hη
            have h1 := hη e₁ he₁S
            have h2 := hη e₂ he₂S
            simp only [X, he₁r, he₂r, one_ne_zero, ↓reduceIte] at h1 h2
            have hdiff : (((rep e₁ : ℕ) : ZMod p) - ((rep e₂ : ℕ) : ZMod p)) * (η.2 - ω.2) = 0 := by
              linear_combination h1 - h2
            have hsub_ne : (((rep e₁ : ℕ) : ZMod p) - ((rep e₂ : ℕ) : ZMod p)) ≠ 0 :=
              sub_ne_zero.mpr hne_rep
            have h2eq : η.2 = ω.2 := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hsub_ne)
            have h1eq : η.1 = ω.1 := by linear_combination h1 - ((rep e₁ : ℕ) : ZMod p) * h2eq
            exact Prod.ext h1eq h2eq
          · rintro rfl _ _
            rfl
        rw [hfilt, Finset.card_singleton]
      rw [uniformProfile_eq_of_const_fiber X S 1 Nat.one_pos hfib, hcardΩ, Nat.cast_mul,
        Nat.cast_one, div_one, Real.logb_mul hp_pos.ne' hp_pos.ne']
      ring
  rw [almostEntropic_iff]
  have hmem := smul_mem_entropyCone_of_nonneg (subset_closure (uniformProfile_mem X))
    (inv_nonneg.mpr hlog_pos.le)
  have hscale : (Real.logb 2 (p : ℝ))⁻¹ • uniformProfile X = M.rankProfile := by
    rw [hprof, smul_smul, inv_mul_cancel₀ hlog_pos.ne', one_smul]
  rwa [hscale] at hmem

private lemma fin2_add_eq_zero_iff (a b : Fin 2) : a + b = 0 ↔ a = b := by
  decide +revert

private lemma sum_fin2_eq_zero_iff {m : ℕ} {C : Finset (Fin m)} {c : Fin m} (hc : c ∈ C)
    (x : Fin m → Fin 2) :
    (∑ i ∈ C, x i) = 0 ↔ x c = ∑ i ∈ C.erase c, x i := by
  rw [← Finset.add_sum_erase C x hc, fin2_add_eq_zero_iff]

/-- Every finite matroid of corank at most `1` (`m ≤ r(M) + 1`) is almost entropic
(explicitly representable over `Fin 2` via the unique fundamental circuit parity law). -/
theorem almostEntropic_of_corank_le_one {m : ℕ} (M : FiniteMatroid m)
    (hc : m ≤ M.rank Finset.univ + 1) :
    AlmostEntropic M := by
  rw [almostEntropic_iff]
  have hrm : M.rank Finset.univ ≤ m := (M.rank_le_card Finset.univ).trans_eq (by simp)
  rcases hrm.eq_or_lt with hfull | hlt
  · -- Corank 0 (free matroid): uniform on `Fin m → Fin 2`.
    have hind_univ : M.Indep Finset.univ := by simpa [FiniteMatroid.Indep] using hfull
    let X : (Fin m → Fin 2) → Fin m → Fin 2 := id
    have hprof : uniformProfile X = M.rankProfile := by
      funext S
      have hSr : M.rank S = S.card := hind_univ.subset (Finset.subset_univ S)
      have hfib : ∀ ω : Fin m → Fin 2,
          (Finset.univ.filter fun η => ∀ i ∈ S, X η i = X ω i).card = 2 ^ (m - S.card) := by
        intro ω
        let e : ↥(Finset.univ.filter fun η : Fin m → Fin 2 => ∀ i ∈ S, η i = ω i) ≃
            (↥(Finset.univ \ S) → Fin 2) :=
          { toFun := fun η j => η.val j.val
            invFun := fun g =>
              ⟨fun i => if hi : i ∈ S then ω i else
                  g ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩,
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by simp [hi]⟩⟩
            left_inv := fun η => by
              ext i
              by_cases hi : i ∈ S
              · simp [hi, (Finset.mem_filter.mp η.property).2 i hi]
              · simp [hi]
            right_inv := fun g => by
              funext j
              have hj : j.val ∉ S := (Finset.mem_sdiff.mp j.property).2
              simp [hj] }
        have hcard := Fintype.card_congr e
        simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin,
          Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ] at hcard
        exact hcard
      rw [uniformProfile_eq_of_const_fiber X S (2 ^ (m - S.card)) (by positivity) hfib]
      have hSm : S.card ≤ m := (Finset.card_le_univ S).trans_eq (by simp)
      have hcardΩ : (Fintype.card (Fin m → Fin 2) : ℝ) = (2 : ℝ) ^ m := by
        simp
      rw [hcardΩ, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv,
        ← pow_sub₀ (2 : ℝ) (by norm_num) (Nat.sub_le m S.card),
        Nat.sub_sub_self hSm, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
        mul_one, FiniteMatroid.rankProfile, hSr]
    rw [← hprof]
    exact subset_closure (uniformProfile_mem X)
  · -- Corank 1 (`M.rank univ + 1 = m`): binary parity check on the unique circuit `C`.
    have hrm1 : M.rank Finset.univ + 1 = m := by omega
    obtain ⟨B, _, hBind, hBcard⟩ := M.exists_basis_subset Finset.univ
    have hBbasis : M.IsBasis B := ⟨hBind, hBcard⟩
    have hcompl_ne : (Finset.univ \ B).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ B),
        Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨e₀, he₀_mem⟩ := hcompl_ne
    have he₀ : e₀ ∉ B := (Finset.mem_sdiff.mp he₀_mem).2
    have hB_ins : insert e₀ B = Finset.univ := by
      refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
      rw [Finset.card_insert_of_notMem he₀, hBcard, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨C, ⟨hC_mem, _⟩, hC_uniq⟩ := hBbasis.existsUnique_fundamentalCircuit he₀
    have hC_is : M.IsCircuit C := M.mem_circuits.mp hC_mem
    have he₀C : e₀ ∈ C := by
      by_contra hnot
      have hCB : C ⊆ B := by
        intro x hx
        have := Finset.mem_insert.mp (hB_ins ▸ Finset.mem_univ x)
        exact this.resolve_left (fun h => hnot (h ▸ hx))
      exact hC_is.1 (hBind.subset hCB)
    have hrank_eq : ∀ S : Finset (Fin m),
        M.rank S = if C ⊆ S then S.card - 1 else S.card := by
      intro S
      split_ifs with hCS
      · have hdep : ¬ M.Indep S := fun hS => hC_is.1 (hS.subset hCS)
        have hltS : M.rank S < S.card := (M.rank_le_card S).lt_of_ne hdep
        have heraseB : S.erase e₀ ⊆ B := by
          intro x hx
          have hxne : x ≠ e₀ := (Finset.mem_erase.mp hx).1
          exact (Finset.mem_insert.mp (hB_ins ▸ Finset.mem_univ x)).resolve_left hxne
        have hind_er : M.Indep (S.erase e₀) := hBind.subset heraseB
        have hle_r : (S.erase e₀).card ≤ M.rank S := by
          rw [← hind_er]
          exact M.rank_mono (Finset.erase_subset e₀ S)
        have hcard_er : (S.erase e₀).card = S.card - 1 :=
          Finset.card_erase_of_mem (hCS he₀C)
        omega
      · by_contra hne
        obtain ⟨I, hIS, hIind, hIcard⟩ := M.exists_basis_subset S
        have hltI : I.card < S.card := by
          have := M.rank_le_card S
          omega
        have hdiff_ne : (S \ I).Nonempty := by
          rw [← Finset.card_pos, Finset.card_sdiff_of_subset hIS]
          omega
        obtain ⟨x, hx⟩ := hdiff_ne
        have hxS : x ∈ S := (Finset.mem_sdiff.mp hx).1
        have hxI : x ∉ I := (Finset.mem_sdiff.mp hx).2
        have hdep_ins : ¬ M.Indep (insert x I) := by
          intro hind
          have hle := M.rank_mono (Finset.insert_subset hxS hIS)
          rw [hind, Finset.card_insert_of_notMem hxI, hIcard] at hle
          omega
        obtain ⟨D, hD_mem, _, hD_sub⟩ := M.exists_circuit_insert hIind hdep_ins
        have hDC : D = C := hC_uniq D ⟨hD_mem, hB_ins.symm ▸ Finset.subset_univ D⟩
        exact hCS (hDC ▸ hD_sub.trans (Finset.insert_subset hxS hIS))
    let Ω := {x : Fin m → Fin 2 // ∑ i ∈ C, x i = 0}
    have : Nonempty Ω := ⟨⟨fun _ => 0, by simp⟩⟩
    let X : Ω → Fin m → Fin 2 := Subtype.val
    have hcardΩ : Fintype.card Ω = 2 ^ (m - 1) := by
      let e : Ω ≃ (↥(Finset.univ.erase e₀) → Fin 2) :=
        { toFun := fun x j => x.val j.val
          invFun := fun g =>
            ⟨fun i => if hi : i = e₀ then
                ∑ j ∈ (C.erase e₀).attach,
                  g ⟨j.val, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp j.property).1,
                    Finset.mem_univ _⟩⟩
              else g ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩⟩,
             by
               rw [sum_fin2_eq_zero_iff he₀C]
               simp only [↓reduceDIte]
               rw [← Finset.sum_attach (C.erase e₀)]
               refine Finset.sum_congr rfl fun j _ => ?_
               have hne : j.val ≠ e₀ := (Finset.mem_erase.mp j.property).1
               simp [hne]⟩
          left_inv := fun x => by
            apply Subtype.ext
            funext i
            by_cases hi : i = e₀
            · subst hi
              have hx0 := (sum_fin2_eq_zero_iff he₀C x.val).mp x.property
              simp only [↓reduceDIte, hx0]
              exact Finset.sum_attach (C.erase i) (fun j => x.val j)
            · simp [hi]
          right_inv := fun g => by
            funext j
            have hj : j.val ≠ e₀ := (Finset.mem_erase.mp j.property).1
            simp [hj] }
      have hc := Fintype.card_congr e
      simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
        Finset.card_erase_of_mem (Finset.mem_univ e₀), Finset.card_univ] at hc
      exact hc
    have hprof : uniformProfile X = M.rankProfile := by
      funext S
      rw [FiniteMatroid.rankProfile, hrank_eq S]
      have hSm : S.card ≤ m := (Finset.card_le_univ S).trans_eq (by simp)
      split_ifs with hCS
      · have hSpos : 1 ≤ S.card :=
          Finset.card_pos.mpr ⟨e₀, hCS he₀C⟩
        have hfib : ∀ ω : Ω,
            (Finset.univ.filter fun η : Ω => ∀ i ∈ S, X η i = X ω i).card = 2 ^ (m - S.card) := by
          intro ω
          let e : ↥(Finset.univ.filter fun η : Ω => ∀ i ∈ S, η.val i = ω.val i) ≃
              (↥(Finset.univ \ S) → Fin 2) :=
            { toFun := fun η j => η.val.val j.val
              invFun := fun g =>
                ⟨⟨fun i => if hi : i ∈ S then ω.val i else
                    g ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩,
                  by
                    calc (∑ i ∈ C, if hi : i ∈ S then ω.val i else
                            g ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩)
                        = ∑ i ∈ C, ω.val i := Finset.sum_congr rfl fun i hi => by simp [hCS hi]
                      _ = 0 := ω.property⟩,
                 Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by simp [hi]⟩⟩
              left_inv := fun η => by
                apply Subtype.ext
                apply Subtype.ext
                funext i
                by_cases hi : i ∈ S
                · simp [hi, (Finset.mem_filter.mp η.property).2 i hi]
                · simp [hi]
              right_inv := fun g => by
                funext j
                have hj : j.val ∉ S := (Finset.mem_sdiff.mp j.property).2
                simp [hj] }
          have hc := Fintype.card_congr e
          simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin,
            Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ] at hc
          exact hc
        rw [uniformProfile_eq_of_const_fiber X S (2 ^ (m - S.card)) (by positivity) hfib, hcardΩ,
          Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv,
          ← pow_sub₀ (2 : ℝ) (by norm_num) (by omega : m - S.card ≤ m - 1)]
        have hexp : m - 1 - (m - S.card) = S.card - 1 := by omega
        rw [hexp, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
      · obtain ⟨c, hcC, hcS⟩ : ∃ c ∈ C, c ∉ S := Finset.not_subset.mp hCS
        have hSc_le : S.card + 1 ≤ m := by
          have := (Finset.card_le_univ (insert c S)).trans_eq
            (by simp : (Finset.univ : Finset (Fin m)).card = m)
          rwa [Finset.card_insert_of_notMem hcS] at this
        have hfib : ∀ ω : Ω,
            (Finset.univ.filter fun η : Ω => ∀ i ∈ S, X η i = X ω i).card =
              2 ^ (m - (S.card + 1)) := by
          intro ω
          let T := insert c S
          let e : ↥(Finset.univ.filter fun η : Ω => ∀ i ∈ S, η.val i = ω.val i) ≃
              (↥(Finset.univ \ T) → Fin 2) :=
            { toFun := fun η j => η.val.val j.val
              invFun := fun g =>
                let base : Fin m → Fin 2 := fun i =>
                  if hi : i ∈ S then ω.val i
                  else if hci : i = c then 0
                  else g ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [T, hi, hci]⟩⟩
                ⟨⟨fun i => if i = c then ∑ j ∈ C.erase c, base j else base i,
                  by
                    rw [sum_fin2_eq_zero_iff hcC]
                    simp only [↓reduceIte]
                    refine Finset.sum_congr rfl fun j hj => ?_
                    have hne : j ≠ c := (Finset.mem_erase.mp hj).1
                    simp [hne]⟩,
                 Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by
                   have hic : i ≠ c := fun h => hcS (h ▸ hi)
                   simp [base, hi, hic]⟩⟩
              left_inv := fun η => by
                apply Subtype.ext
                apply Subtype.ext
                funext i
                have hbase_eq : ∀ j, j ≠ c →
                    (if hj : j ∈ S then ω.val j
                     else if hcj : j = c then 0
                     else η.val.val j) = η.val.val j := by
                  intro j hjc
                  by_cases hjS : j ∈ S
                  · simp [hjS, (Finset.mem_filter.mp η.property).2 j hjS]
                  · simp [hjS, hjc]
                dsimp only
                by_cases hic : i = c
                · subst hic
                  simp only [↓reduceIte]
                  have hsum : (∑ j ∈ C.erase i,
                      (if hj : j ∈ S then ω.val j
                       else if hcj : j = i then 0
                       else η.val.val j)) = ∑ j ∈ C.erase i, η.val.val j :=
                    Finset.sum_congr rfl fun j hj => hbase_eq j (Finset.mem_erase.mp hj).1
                  rw [hsum, ← (sum_fin2_eq_zero_iff hcC η.val.val).mp η.val.property]
                · by_cases hiS : i ∈ S
                  · simp [hic, hiS, (Finset.mem_filter.mp η.property).2 i hiS]
                  · simp [hic, hiS]
              right_inv := fun g => by
                funext j
                have hjT : j.val ∉ T := (Finset.mem_sdiff.mp j.property).2
                have hjc : j.val ≠ c := fun h => hjT (h ▸ Finset.mem_insert_self c S)
                have hjS : j.val ∉ S := fun h => hjT (Finset.mem_insert_of_mem h)
                simp [hjc, hjS] }
          have hc := Fintype.card_congr e
          simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin,
            Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ, T,
            Finset.card_insert_of_notMem hcS] at hc
          exact hc
        rw [uniformProfile_eq_of_const_fiber X S (2 ^ (m - (S.card + 1))) (by positivity) hfib,
          hcardΩ, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv,
          ← pow_sub₀ (2 : ℝ) (by norm_num) (by omega : m - (S.card + 1) ≤ m - 1)]
        have hexp : m - 1 - (m - (S.card + 1)) = S.card := by omega
        rw [hexp, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    rw [← hprof]
    exact subset_closure (uniformProfile_mem X)

/-- Every finite matroid on at most `4` elements is almost entropic. -/
theorem almostEntropic_of_card_le_four {m : ℕ} (M : FiniteMatroid m) (hm : m ≤ 4) :
    AlmostEntropic M := by
  by_cases hr : M.rank Finset.univ ≤ 2
  · exact almostEntropic_of_rank_le_two M hr
  · exact almostEntropic_of_corank_le_one M (by omega)

/-! ### 12.4 General single-unicast index-coding bounds: MAIS, closure-invariance, and
polymatroidal outer bound -/

/-- A subset `A ⊆ Fin v` induces an acyclic side-information subgraph of `I` iff every
nonempty subset `W ⊆ A` contains a vertex whose side information is disjoint from `W`. -/
def IndexInstance.IsAcyclic {v : ℕ} (I : IndexInstance v) (A : Finset (Fin v)) : Prop :=
  ∀ W ⊆ A, W.Nonempty → ∃ i ∈ W, Disjoint (I.side i) W

/-- **Finite-blocklength MAIS upper bound on storage sets**: if `A` is an acyclic subset of
`I`, then every storage set `S` at blocklength `t` satisfies `|S| ≤ 2^{t (v - |A|)}`. -/
theorem StorageSet.card_le_of_isAcyclic {v t : ℕ} {I : IndexInstance v}
    {S : Finset (Tuples v t)} (hS : StorageSet I S) {A : Finset (Fin v)}
    (hA : I.IsAcyclic A) :
    S.card ≤ 2 ^ (t * (v - A.card)) := by
  let proj : Tuples v t → (↥(Finset.univ \ A) → Bits t) := fun x j => x j.val
  have hinj : Set.InjOn proj S := by
    intro x hx y hy hxy
    have hWempty : (A.filter fun i => x i ≠ y i) = ∅ := by
      by_contra hne
      obtain ⟨i, hiW, hdisj⟩ :=
        hA _ (Finset.filter_subset _ A) (Finset.nonempty_iff_ne_empty.mpr hne)
      have hside : ∀ j ∈ I.side i, x j = y j := by
        intro j hj
        by_cases hjA : j ∈ A
        · by_contra hneq
          exact Finset.disjoint_left.mp hdisj hj (Finset.mem_filter.mpr ⟨hjA, hneq⟩)
        · exact congrFun hxy ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjA⟩⟩
      exact (Finset.mem_filter.mp hiW).2 (hS x hx y hy i hside)
    funext i
    by_cases hiA : i ∈ A
    · by_contra hneq
      have : i ∈ A.filter fun j => x j ≠ y j := Finset.mem_filter.mpr ⟨hiA, hneq⟩
      rw [hWempty] at this
      exact Finset.notMem_empty i this
    · exact congrFun hxy ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiA⟩⟩
  calc S.card = (S.image proj).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (↥(Finset.univ \ A) → Bits t) := Finset.card_le_univ _
    _ = (2 ^ t) ^ (v - A.card) := by
      simp [Bits]
    _ = 2 ^ (t * (v - A.card)) := (pow_mul 2 t (v - A.card)).symm

/-- Asymptotic storage MAIS bound: `γ(I) ≤ v - |A|` for every acyclic subset `A`. -/
theorem asymptoticStorageRate_le_of_isAcyclic {v : ℕ} (I : IndexInstance v)
    {A : Finset (Fin v)} (hA : I.IsAcyclic A) :
    AsymptoticStorageRate I ≤ (v : ℝ) - (A.card : ℝ) := by
  refine asymptoticStorageRate_le I fun t ht => ?_
  obtain ⟨S, hS, hcard⟩ := exists_storageMax I t
  have hle : (storageMax I t : ℝ) ≤ (2 : ℝ) ^ (t * (v - A.card)) := by
    rw [← hcard]
    exact_mod_cast hS.card_le_of_isAcyclic hA
  have hpos : (0 : ℝ) < (storageMax I t : ℝ) := Nat.cast_pos.mpr (storageMax_pos I t)
  have ht' : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos hle
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one,
    Nat.cast_mul, Nat.cast_sub ((Finset.card_le_univ A).trans_eq (by simp))] at hlog
  rw [div_le_iff₀ ht']
  linarith

/-- **MAIS lower bound on broadcast rate**: `|A| ≤ β(I)` for every acyclic subset `A`. -/
theorem card_le_broadcastRate_of_isAcyclic {v : ℕ} (I : IndexInstance v)
    {A : Finset (Fin v)} (hA : I.IsAcyclic A) :
    (A.card : ℝ) ≤ BroadcastRate I := by
  rw [broadcastRate_eq_sub_storageRate]
  linarith [asymptoticStorageRate_le_of_isAcyclic I hA]

/-- **MAIS lower bound on zero-error broadcast rate**: `|A| ≤ β₀(I)`. -/
theorem card_le_zeroErrorBroadcastRate_of_isAcyclic {v : ℕ} (I : IndexInstance v)
    {A : Finset (Fin v)} (hA : I.IsAcyclic A) :
    (A.card : ℝ) ≤ ZeroErrorBroadcastRate I := by
  rw [zeroErrorBroadcastRate_eq_broadcastRate]
  exact card_le_broadcastRate_of_isAcyclic I hA

/-- Closure operator generated by `I.closedSets`: the intersection of all closed sets
containing `S`. -/
def IndexInstance.closureOf {v : ℕ} (I : IndexInstance v) (S : Finset (Fin v)) :
    Finset (Fin v) :=
  Finset.univ.filter fun i => ∀ F ∈ I.closedSets, S ⊆ F → i ∈ F

theorem IndexInstance.subset_closureOf {v : ℕ} (I : IndexInstance v) (S : Finset (Fin v)) :
    S ⊆ I.closureOf S := by
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ hSF => hSF hi⟩

theorem IndexInstance.closureOf_mem_closedSets {v : ℕ} (I : IndexInstance v)
    (S : Finset (Fin v)) :
    I.closureOf S ∈ I.closedSets := by
  rw [IndexInstance.mem_closedSets]
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun F hF hSF => ?_⟩
  exact (I.mem_closedSets.mp hF) i fun j hj => (Finset.mem_filter.mp (hi hj)).2 F hF hSF

theorem IndexInstance.closureOf_minimal {v : ℕ} (I : IndexInstance v) {S F : Finset (Fin v)}
    (hF : F ∈ I.closedSets) (hSF : S ⊆ F) :
    I.closureOf S ⊆ F := fun _ hi => (Finset.mem_filter.mp hi).2 F hF hSF

/-- Polymatroid profiles on `Fin v` (Shannon inequalities: normalized, monotone, submodular). -/
def PolymatroidProfile (v : ℕ) : Set (Profile v) :=
  {h | h ∅ = 0 ∧ Monotone h ∧ ∀ S T, h (S ∪ T) + h (S ∩ T) ≤ h S + h T}

/-- Polymatroidal feasible region for single-unicast index coding on `I`. -/
def IndexPolymatroidFeasible {v : ℕ} (I : IndexInstance v) : Set (Profile v) :=
  {h ∈ PolymatroidProfile v | (∀ i : Fin v, h {i} ≤ 1) ∧
    ∀ i : Fin v, h (insert i (I.side i)) = h (I.side i)}

/-- Polymatroidal feasible region for matroid circuit groupcast on `M`. -/
def CircuitPolymatroidFeasible {m : ℕ} (M : FiniteMatroid m) : Set (Profile m) :=
  {h ∈ PolymatroidProfile m | (∀ e : Fin m, h {e} ≤ 1) ∧
    ∀ p : Incidence M, h p.val.2 = h (p.val.2.erase p.val.1)}

/-- The polymatroidal (LP) outer bound `β_PM(I) = inf_{h ∈ PM(I)} (v - h(univ))`. -/
noncomputable def polymatroidBroadcastBound {v : ℕ} (I : IndexInstance v) : ℝ :=
  sInf ((fun h : Profile v => (v : ℝ) - h Finset.univ) '' IndexPolymatroidFeasible I)

/-- Every vector in `entropyCone v` is a polymatroid. -/
theorem entropyCone_subset_polymatroid (v : ℕ) :
    entropyCone v ⊆ PolymatroidProfile v :=
  fun _ hh => ⟨entropyCone_empty hh, fun _ _ hST => entropyCone_mono hh hST, entropyCone_submod hh⟩

/-- `IndexEntropicFeasible I ⊆ IndexPolymatroidFeasible I`. -/
theorem indexEntropicFeasible_subset_polymatroid {v : ℕ} (I : IndexInstance v) :
    IndexEntropicFeasible I ⊆ IndexPolymatroidFeasible I :=
  fun _ hh => ⟨entropyCone_subset_polymatroid v hh.1, hh.2.1, hh.2.2⟩

/-- `CircuitEntropicFeasible M ⊆ CircuitPolymatroidFeasible M`. -/
theorem circuitEntropicFeasible_subset_polymatroid {m : ℕ} (M : FiniteMatroid m) :
    CircuitEntropicFeasible M ⊆ CircuitPolymatroidFeasible M :=
  fun _ hh => ⟨entropyCone_subset_polymatroid m hh.1, hh.2.1, hh.2.2⟩

private lemma polymatroid_le_card {v : ℕ} {h : Profile v} (hh : h ∈ PolymatroidProfile v)
    (h1 : ∀ i : Fin v, h {i} ≤ 1) (S : Finset (Fin v)) :
    h S ≤ (S.card : ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp [hh.1]
  | @insert i S hi ih =>
    have hsub := hh.2.2 {i} S
    have hinter : ({i} : Finset (Fin v)) ∩ S = ∅ := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl
      exact hi
    rw [Finset.singleton_union, hinter, hh.1, add_zero] at hsub
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    linarith [h1 i]

/-- One-step side-information propagation for any polymatroidal feasible profile. -/
theorem indexPolymatroidFeasible_insert_of_subset {v : ℕ} {I : IndexInstance v}
    {h : Profile v} (hh : h ∈ IndexPolymatroidFeasible I) {i : Fin v} {S : Finset (Fin v)}
    (hsub : I.side i ⊆ S) :
    h (insert i S) = h S := by
  refine le_antisymm ?_ (hh.1.2.1 (Finset.subset_insert i S))
  have hsm := hh.1.2.2 S (insert i (I.side i))
  have hunion : S ∪ insert i (I.side i) = insert i S := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert]
    exact ⟨by rintro (hx | rfl | hx); exacts [Or.inr hx, Or.inl rfl, Or.inr (hsub hx)],
      by rintro (rfl | hx); exacts [Or.inr (Or.inl rfl), Or.inl hx]⟩
  have hcap : I.side i ⊆ S ∩ insert i (I.side i) :=
    Finset.subset_inter hsub (Finset.subset_insert i (I.side i))
  rw [hunion, hh.2.2 i] at hsm
  linarith [hh.1.2.1 hcap]

/-- One-step side-information propagation for `IndexEntropicFeasible I`. -/
theorem indexEntropicFeasible_insert_of_subset {v : ℕ} {I : IndexInstance v}
    {h : Profile v} (hh : h ∈ IndexEntropicFeasible I) {i : Fin v} {S : Finset (Fin v)}
    (hsub : I.side i ⊆ S) :
    h (insert i S) = h S :=
  indexPolymatroidFeasible_insert_of_subset (indexEntropicFeasible_subset_polymatroid I hh) hsub

/-- Every profile in `IndexEntropicFeasible I` is constant along the closure operator
`S ↦ I.closureOf S`. -/
theorem indexEntropicFeasible_eq_closureOf {v : ℕ} {I : IndexInstance v}
    {h : Profile v} (hh : h ∈ IndexEntropicFeasible I) (S : Finset (Fin v)) :
    h (I.closureOf S) = h S := by
  let F : Finset (Fin v) := Finset.univ.filter fun i => h (insert i S) = h S
  have hSF : S ⊆ F := fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Finset.insert_eq_of_mem hi]⟩
  have hU_eq : ∀ U : Finset (Fin v), U ⊆ F → h (S ∪ U) = h S := by
    intro U hUF
    induction U using Finset.induction_on with
    | empty => simp
    | @insert i U hi ih =>
      obtain ⟨hiF, hU'⟩ := Finset.insert_subset_iff.mp hUF
      have hiEq : h (insert i S) = h S := (Finset.mem_filter.mp hiF).2
      have hSU : h (S ∪ U) = h S := ih hU'
      rw [Finset.union_insert]
      refine le_antisymm ?_
        (hSU ▸ entropyCone_mono hh.1 (Finset.subset_insert i (S ∪ U)))
      have hsm := entropyCone_submod hh.1 (S ∪ U) (insert i S)
      have hunion : (S ∪ U) ∪ insert i S = insert i (S ∪ U) := by
        ext x; simp; tauto
      have hcap : S ⊆ (S ∪ U) ∩ insert i S :=
        Finset.subset_inter Finset.subset_union_left (Finset.subset_insert i S)
      rw [hunion] at hsm
      linarith [entropyCone_mono hh.1 hcap]
  have hF_eq : h F = h S := by
    have := hU_eq F (Finset.Subset.refl F)
    rwa [Finset.union_eq_right.mpr hSF] at this
  have hF_closed : F ∈ I.closedSets := by
    rw [IndexInstance.mem_closedSets]
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hle1 : h S ≤ h (insert i S) := entropyCone_mono hh.1 (Finset.subset_insert i S)
    have hle2 : h (insert i S) ≤ h (insert i F) :=
      entropyCone_mono hh.1 (Finset.insert_subset_insert i hSF)
    have hins := indexEntropicFeasible_insert_of_subset hh hi
    linarith
  have hclF : I.closureOf S ⊆ F := I.closureOf_minimal hF_closed hSF
  exact le_antisymm
    ((entropyCone_mono hh.1 hclF).trans_eq hF_eq)
    (entropyCone_mono hh.1 (I.subset_closureOf S))

/-- **Closure-invariance of `IndexEntropicFeasible`**: two index-coding instances with the
same closed-set family have identical entropic feasible regions. -/
theorem indexEntropicFeasible_eq_of_closedSets_eq {v : ℕ} {I₁ I₂ : IndexInstance v}
    (hcl : I₁.closedSets = I₂.closedSets) :
    IndexEntropicFeasible I₁ = IndexEntropicFeasible I₂ := by
  have hcl_op : I₁.closureOf = I₂.closureOf := by
    funext S
    simp [IndexInstance.closureOf, hcl]
  have hsub : ∀ {J₁ J₂ : IndexInstance v}, J₁.closureOf = J₂.closureOf →
      IndexEntropicFeasible J₁ ⊆ IndexEntropicFeasible J₂ := by
    intro J₁ J₂ hop h hh
    refine ⟨hh.1, hh.2.1, fun i => ?_⟩
    have hins_sub : insert i (J₂.side i) ⊆ J₁.closureOf (J₂.side i) := by
      rw [hop]
      refine Finset.insert_subset ?_ (J₂.subset_closureOf (J₂.side i))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun F hF hSF =>
        (J₂.mem_closedSets.mp hF) i hSF⟩
    have h1 := entropyCone_mono hh.1 (Finset.subset_insert i (J₂.side i))
    have h2 := entropyCone_mono hh.1 hins_sub
    have h3 := indexEntropicFeasible_eq_closureOf hh (J₂.side i)
    linarith
  exact Set.Subset.antisymm (hsub hcl_op) (hsub hcl_op.symm)

/-- Acyclic-peeling identity for polymatroidal feasible profiles: if `A` is acyclic in `I`,
then `h(univ) = h(univ \ A) ≤ v - |A|`. -/
theorem indexPolymatroidFeasible_eq_compl_of_isAcyclic {v : ℕ} {I : IndexInstance v}
    {h : Profile v} (hh : h ∈ IndexPolymatroidFeasible I) {A : Finset (Fin v)}
    (hA : I.IsAcyclic A) :
    h Finset.univ = h (Finset.univ \ A) ∧ h Finset.univ ≤ (v : ℝ) - (A.card : ℝ) := by
  have hpeel : ∀ n : ℕ, ∀ W : Finset (Fin v), W.card = n → W ⊆ A →
      h Finset.univ = h (Finset.univ \ W) := by
    intro n
    induction n with
    | zero =>
      intro W hW _
      rw [Finset.card_eq_zero.mp hW, Finset.sdiff_empty]
    | succ n ih =>
      intro W hW hWA
      obtain ⟨i, hiW, hdisj⟩ := hA W hWA (Finset.card_pos.mp (by omega))
      have hcard_er : (W.erase i).card = n := by
        rw [Finset.card_erase_of_mem hiW, hW]; rfl
      have hih := ih (W.erase i) hcard_er ((Finset.erase_subset i W).trans hWA)
      have hside : I.side i ⊆ Finset.univ \ W := by
        intro j hj
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hdisj hj⟩
      have hins : insert i (Finset.univ \ W) = Finset.univ \ W.erase i := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_erase, not_and]
        by_cases hx : x = i
        · simp [hx]
        · simp [hx]
      rw [hih, ← hins, indexPolymatroidFeasible_insert_of_subset hh hside]
  have heq := hpeel A.card A rfl (Finset.Subset.refl A)
  refine ⟨heq, ?_⟩
  rw [heq]
  have hle := polymatroid_le_card hh.1 hh.2.1 (Finset.univ \ A)
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin,
    Nat.cast_sub ((Finset.card_le_univ A).trans_eq (by simp))] at hle
  exact hle

/-- Acyclic-peeling identity for `IndexEntropicFeasible I`. -/
theorem indexEntropicFeasible_eq_compl_of_isAcyclic {v : ℕ} {I : IndexInstance v}
    {h : Profile v} (hh : h ∈ IndexEntropicFeasible I) {A : Finset (Fin v)}
    (hA : I.IsAcyclic A) :
    h Finset.univ = h (Finset.univ \ A) ∧ h Finset.univ ≤ (v : ℝ) - (A.card : ℝ) :=
  indexPolymatroidFeasible_eq_compl_of_isAcyclic
    (indexEntropicFeasible_subset_polymatroid I hh) hA

/-- **MAIS lower bound on the polymatroidal outer bound**: `|A| ≤ β_PM(I)` for every
acyclic subset `A`. -/
theorem card_le_polymatroidBroadcastBound_of_isAcyclic {v : ℕ} (I : IndexInstance v)
    {A : Finset (Fin v)} (hA : I.IsAcyclic A) :
    (A.card : ℝ) ≤ polymatroidBroadcastBound I := by
  have h0_mem : (0 : Profile v) ∈ IndexPolymatroidFeasible I :=
    ⟨⟨rfl, fun _ _ _ => le_rfl, fun _ _ => by simp⟩,
      fun _ => by norm_num, fun _ => rfl⟩
  refine le_csInf ⟨(v : ℝ) - (0 : Profile v) Finset.univ, 0, h0_mem, rfl⟩ ?_
  rintro _ ⟨h, hh, rfl⟩
  linarith [(indexPolymatroidFeasible_eq_compl_of_isAcyclic hh hA).2]

/-- **Polymatroidal outer bound on single-unicast index coding**: `β_PM(I) ≤ β(I)`. -/
theorem polymatroidBroadcastBound_le_broadcastRate {v : ℕ} (I : IndexInstance v) :
    polymatroidBroadcastBound I ≤ BroadcastRate I := by
  rw [broadcastRate_eq_sInf_entropicFeasible I]
  have hne : ((fun h : Profile v => (v : ℝ) - h Finset.univ) '' IndexEntropicFeasible I).Nonempty :=
    ⟨_, 0, ⟨subset_closure (zero_mem_entropicProfiles v), fun _ => by norm_num, fun _ => rfl⟩, rfl⟩
  have hbdd : BddBelow ((fun h : Profile v => (v : ℝ) - h Finset.univ) '' IndexPolymatroidFeasible I) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨h, hh, rfl⟩
    have hle := polymatroid_le_card hh.1 hh.2.1 Finset.univ
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    linarith
  exact csInf_le_csInf hbdd hne
    (Set.image_mono (indexEntropicFeasible_subset_polymatroid I))

/-- **Polymatroidal outer bound on zero-error broadcast rate**: `β_PM(I) ≤ β₀(I)`. -/
theorem polymatroidBroadcastBound_le_zeroErrorBroadcastRate {v : ℕ} (I : IndexInstance v) :
    polymatroidBroadcastBound I ≤ ZeroErrorBroadcastRate I := by
  rw [zeroErrorBroadcastRate_eq_broadcastRate]
  exact polymatroidBroadcastBound_le_broadcastRate I

end IndexCoding
