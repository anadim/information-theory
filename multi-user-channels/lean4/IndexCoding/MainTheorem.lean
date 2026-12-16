module

public import IndexCoding.Defs
public import IndexCoding.StorageDuality
public import IndexCoding.CircuitGraph
public import IndexCoding.TypeAchievability
public import IndexCoding.MatroidReduction

/-!
# Index Coding Main Theorem Assembly & Axiom Gate (`IndexCoding.MainTheorem`)

This module is the top-level integration entry point for Index Coding
(Single-Unicast & Groupcast Index Coding: Exact Threshold Undecidability,
Quantitative Sandwiches, Finite-Blocklength Perfection, Closure-System Duality,
and the Kupavskii–Terekhov Section 6 Numerical Frontier).

It publicly re-exports `IndexCoding.Defs`, `IndexCoding.StorageDuality`,
`IndexCoding.CircuitGraph`, `IndexCoding.TypeAchievability`, and
`IndexCoding.MatroidReduction`, and establishes:

1. **Basic broadcast-rate bounds, symmetric capacity `1 / β`, and disjoint-copy amplification**
   (`broadcastRate_zero`, `broadcastRate_ge_one`, `broadcastRate_le_card`,
   `broadcastRate_disjointCopy`, `SymmetricIndexCapacity`,
   `symmetricIndexCapacity_eq_inv_k_iff_almostEntropic`, and zero-error counterparts).
2. **Exact equivalences, quantitative sandwiches, entropic optimization, & finite-blocklength
   converses / perfection / submodularity stability**
   (`beta_eq_k_iff_almostEntropic`, `zeroErrorBeta_eq_k_iff_almostEntropic`,
   `dimension_free_quantitative_sandwich` [dimension-free lower bound `2 d ≤ β - k`,
   linear-in-`m` upper bound], `quantitative_sandwich_min_rank` /
   `quantitative_sandwich_min_rank_balanced` [piecewise `min`-with-rank upper envelopes],
   `two_sided_distance_sandwich` / `optimal_two_sided_sandwich`
   [two-sided sandwich without claiming constant sharpness],
   `tendsto_minBroadcastBits_eq_broadcastRate`, `circuitGraph_minBroadcastBits_lower_bound`,
   `tendsto_storage_main_profile_iff_almostEntropic`,
   `isLeast_broadcastRate_circuitEntropicFeasible`,
   `broadcastRate_circuitGraph_eq_sInf_circuitEntropicFeasible`,
   `broadcastRate_circuitGraph_circuitEntropicFeasible_eq_k_iff` [uniqueness of the
   `M.rankProfile` threshold optimizer], `beta_eq_k_iff_rankProfile_mem_circuitEntropicFeasible`,
   `circuitGraph_success_le_of_le_k_dimension_free`,
   `circuitGraph_exists_fiber_rank_and_submod_stability`,
   `circuitGraph_exists_fiber_submod_stability_of_le_k`,
   `beta_eq_k_iff_forall_storage_witness`, `zeroErrorBeta_eq_k_iff_forall_storage_witness`,
   `beta_eq_k_iff_forall_code_witness`, `zeroErrorBeta_eq_k_iff_forall_code_witness`,
   `almostEntropic_iff_forall_code_witness` [direct operational code-witness `Π⁰₂` forms],
   `zeroError_circuitK_iff_circuitStorageMax`, `optimalSuccess_circuitK_one`,
   `flatWidth_quantitative_sandwich_min_rank`, `broadcastRate_flatWidth_ratio_lower_bound`,
   `two_mul_entropyDistance_lt_broadcastRate_deficit`,
   `two_mul_entropyDistance_lt_groupcast_deficit`,
   `circuitGraph_minBroadcastBits_lower_bound_flatWidth`,
   `circuitGraph_success_le_of_le_k_flatWidth`,
   `circuitStorageMax_gap_le_of_density`, `circuitStorageMax_gap_le_nullity`,
   `exists_zeroError_circuitK_of_density_small_error`,
   `exists_zeroError_circuitK_of_small_error`,
   `optimalSuccess_circuitK_eq_one_of_small_error` [finite-blocklength perfection under
   exponentially decaying average error; does not yield a computable asymptotic gap],
   `zeroError_deficit_superadditive`, `unicast_deficit_superadditive_of_reduced_minors`,
   `unicast_deficit_restrictSub_le`, `unicast_deficit_contractSub_le`,
   `beta_eq_k_of_rank_le_two`, `beta_eq_k_of_corank_le_one`, `beta_eq_k_of_card_le_four`,
   `size_bounds_of_circuitK_lt_broadcastRate`, plus re-exported unconditional all-matroid
   groupcast results from `TypeAchievability` including
   `circuitAsymptoticStorageRate_eq_rank_iff_almostEntropic_all`,
   `groupcast_two_sided_sandwich_all` [incidence-free: universal factor `1 / 2` on the
   upper side and `(2m - r + 1 + Δ)`-dependent on the lower side],
   `groupcast_flatWidth_two_sided_sandwich_all`, `groupcast_deficit_superadditive`,
   `almostEntropic_iff_forall_storage_witness`, `almostEntropic_iff_forall_circuitStorage_witness`,
   and `CircuitStorageSet.xor_cover_amplification`).
3. **Graph isomorphism `explicitCircuitGraph N ≃ circuitGraph N` and total raw reduction**
   (`rawMatroidToRawIndex_spec`, `rawMatroidToRawIndex_spec_reduced`) handling arbitrary
   finite matroids including loops, coloops, and empty cores.
4. **Exact threshold undecidability reductions from the external premise
   `AlmostEntropicUndecidable`** (corresponding to Yashfe's theorem, not proved inside this
   module; both stronger partial-promise and total forms, for both vanishing average error
   and zero error):
   - `promise_threshold_undecidable_of_almostEntropicUndecidable`
   - `zeroError_promise_threshold_undecidable_of_almostEntropicUndecidable`
   - `threshold_undecidable_of_almostEntropicUndecidable`
   - `zeroError_threshold_undecidable_of_almostEntropicUndecidable`
5. **Closure-system / matroid-flat duality and Section 6 numerical frontier** (numerical
   uncomputability corollaries are **conditional on the separate open premise
   `¬ NonAlmostEntropicSemidecidable`**, OR on `AlmostEntropicUndecidable` together with a
   **computable** threshold/entropy-distance gap exponent — strictly distinct from
   `AlmostEntropicUndecidable` alone and from merely positive instance-dependent separation):
   - Pairwise-closed agreement-set characterization of `StorageSet` and pairwise-flat
     characterization of `CircuitStorageSet`,
   - Exact c.e. upper-cut and promise/lower-cut equivalences (`re_broadcastRate_lt_dyadic`,
     `indexThresholdUndecidable_iff_promise`, `indexNumericalUncomputable_iff_not_re_dyadic_lt`),
   - Forward implication from a (total or partial) dyadic oracle for `β` or `1 / β` to
     `NonAlmostEntropicSemidecidable`, and unconditional equivalence of dyadic,
     fixed-additive-error, and symmetric-capacity numerical uncomputability
     (`indexNumericalUncomputable_iff_fixedErrorUncomputable`,
     `indexNumericalUncomputable_iff_symmetricCapacityNumericalUncomputable`),
   - Unconditional transfer `ComputableClosureGrowth → ¬ IndexNumericalUncomputable →
     NonAlmostEntropicSemidecidable`, and the conditional Kupavskii–Terekhov Theorem 10.3
     bi-implications parameterized by both `KTTheorem10_3` (`NonAlmostEntropicSemidecidable →
     ComputableClosureGrowth`) and `KTCriterion`,
   - Computable threshold-gap bridges (`re_broadcastRate_le_of_computable_threshold_gap`,
     `indexNumericalUncomputable_of_computable_threshold_gap`,
     `almostEntropicSemidecidable_of_computable_circuitGraph_gap`,
     `almostEntropicSemidecidable_of_computable_entropyDistance_gap`,
     `not_nonAlmostEntropicSemidecidable_of_almostEntropicSemidecidable`, and the
     resulting conditional `IndexNumericalUncomputable` / `IndexFixedErrorUncomputable`
     corollaries from `AlmostEntropicUndecidable` + a computable matroid gap exponent).

All theorems depend solely on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace IndexCoding

open scoped Classical BigOperators

/-! ## Section 1: Elementary Broadcast-Rate Bounds & Disjoint-Copy Scaling -/

section RateBounds

theorem storageMax_zero (I : IndexInstance 0) (t : ℕ) : storageMax I t = 1 := by
  refine le_antisymm ?_ (storageMax_pos I t)
  simpa using storageMax_le I t

theorem asymptoticStorageRate_zero (I : IndexInstance 0) : AsymptoticStorageRate I = 0 := by
  refine le_antisymm ?_ ?_
  · refine asymptoticStorageRate_le I fun t _ => ?_
    simp [storageMax_zero]
  · have h := storageRate_le I Nat.one_pos
    simpa [storageMax_zero] using h

theorem broadcastRate_zero (I : IndexInstance 0) : BroadcastRate I = 0 := by
  rw [broadcastRate_eq_sub_storageRate, asymptoticStorageRate_zero]
  norm_num

theorem zeroErrorBroadcastRate_zero (I : IndexInstance 0) : ZeroErrorBroadcastRate I = 0 := by
  rw [zeroErrorBroadcastRate_eq_broadcastRate]
  exact broadcastRate_zero I

theorem asymptoticStorageRate_nonneg {v : ℕ} (I : IndexInstance v) :
    0 ≤ AsymptoticStorageRate I := by
  have h1 : (1 : ℝ) ≤ (storageMax I 1 : ℝ) := by exact_mod_cast storageMax_pos I 1
  have hlog : (0 : ℝ) ≤ Real.logb 2 (storageMax I 1 : ℝ) :=
    Real.logb_nonneg (by norm_num) h1
  have hle := storageRate_le I Nat.one_pos
  simp only [Nat.cast_one, div_one] at hle
  exact hlog.trans hle

theorem storageMax_le_of_pos {v : ℕ} (I : IndexInstance v) (hv : 0 < v) (t : ℕ) :
    storageMax I t ≤ 2 ^ (t * (v - 1)) := by
  obtain ⟨S, hS, hcard⟩ := exists_storageMax I t
  rw [← hcard]
  let i₀ : Fin v := ⟨0, hv⟩
  let rest : Finset (Fin v) := Finset.univ.erase i₀
  have hrest_card : rest.card = v - 1 := by
    simp [rest, Finset.card_erase_of_mem (Finset.mem_univ i₀)]
  have hinj : Set.InjOn (fun (x : Tuples v t) (j : ↥rest) => x j.val) (S : Set (Tuples v t)) := by
    intro x hx y hy hxy
    funext i
    by_cases hi : i = i₀
    · subst hi
      refine hS x hx y hy i₀ fun j hj => ?_
      have hne : j ≠ i₀ := fun h => I.no_self i₀ (h ▸ hj)
      have hjr : j ∈ rest := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩
      exact congrFun hxy ⟨j, hjr⟩
    · have hir : i ∈ rest := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
      exact congrFun hxy ⟨i, hir⟩
  calc S.card
      ≤ (Finset.univ : Finset (↥rest → Bits t)).card :=
        Finset.card_le_card_of_injOn (fun x j => x j.val) (fun _ _ => Finset.mem_univ _) hinj
    _ = (2 ^ t) ^ rest.card := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, card_bits]
    _ = 2 ^ (t * (v - 1)) := by rw [← pow_mul, hrest_card]

theorem asymptoticStorageRate_le_sub_one {v : ℕ} (I : IndexInstance v) (hv : 0 < v) :
    AsymptoticStorageRate I ≤ (v : ℝ) - 1 := by
  refine asymptoticStorageRate_le I fun t ht => ?_
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hpos : (0 : ℝ) < (storageMax I t : ℝ) := Nat.cast_pos.mpr (storageMax_pos I t)
  have hle : (storageMax I t : ℝ) ≤ (2 : ℝ) ^ (t * (v - 1)) := by
    exact_mod_cast storageMax_le_of_pos I hv t
  have hlog : Real.logb 2 (storageMax I t : ℝ) ≤ (t * (v - 1) : ℕ) := by
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hle
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h1
  have hsub : ((v - 1 : ℕ) : ℝ) = (v : ℝ) - 1 := by simpa using Nat.cast_sub hv
  rw [div_le_iff₀ ht_pos]
  calc Real.logb 2 (storageMax I t : ℝ)
      ≤ ((t * (v - 1) : ℕ) : ℝ) := hlog
    _ = ((v : ℝ) - 1) * (t : ℝ) := by
        rw [Nat.cast_mul, hsub, mul_comm]

theorem broadcastRate_ge_one {v : ℕ} (I : IndexInstance v) (hv : 0 < v) :
    1 ≤ BroadcastRate I := by
  rw [broadcastRate_eq_sub_storageRate]
  linarith [asymptoticStorageRate_le_sub_one I hv]

theorem broadcastRate_le_card {v : ℕ} (I : IndexInstance v) :
    BroadcastRate I ≤ (v : ℝ) := by
  rw [broadcastRate_eq_sub_storageRate]
  linarith [asymptoticStorageRate_nonneg I]

theorem zeroErrorBroadcastRate_ge_one {v : ℕ} (I : IndexInstance v) (hv : 0 < v) :
    1 ≤ ZeroErrorBroadcastRate I := by
  rw [zeroErrorBroadcastRate_eq_broadcastRate]
  exact broadcastRate_ge_one I hv

theorem zeroErrorBroadcastRate_le_card {v : ℕ} (I : IndexInstance v) :
    ZeroErrorBroadcastRate I ≤ (v : ℝ) := by
  rw [zeroErrorBroadcastRate_eq_broadcastRate]
  exact broadcastRate_le_card I

theorem broadcastRate_trivialIndex : BroadcastRate trivialIndex = 1 := by
  rw [broadcastRate_eq_sub_storageRate, asymptoticStorageRate_trivialIndex]
  norm_num

theorem zeroErrorBroadcastRate_trivialIndex : ZeroErrorBroadcastRate trivialIndex = 1 := by
  rw [zeroErrorBroadcastRate_eq_broadcastRate]
  exact broadcastRate_trivialIndex

theorem broadcastRate_disjointCopy {v : ℕ} (I : IndexInstance v) (r : ℕ) :
    BroadcastRate (disjointCopy I r) = (r : ℝ) * BroadcastRate I := by
  rw [broadcastRate_eq_sub_storageRate, broadcastRate_eq_sub_storageRate,
    asymptoticStorageRate_disjointCopy]
  push_cast
  ring

theorem zeroErrorBroadcastRate_disjointCopy {v : ℕ} (I : IndexInstance v) (r : ℕ) :
    ZeroErrorBroadcastRate (disjointCopy I r) = (r : ℝ) * ZeroErrorBroadcastRate I := by
  rw [zeroErrorBroadcastRate_eq_broadcastRate, zeroErrorBroadcastRate_eq_broadcastRate]
  exact broadcastRate_disjointCopy I r

/-- Asymptotic symmetric index-coding capacity `1 / β(I)` for nonempty instances `0 < v`
(vanishing average error; totalized to `0` by Lean's `inv_zero` for the degenerate `v = 0`
empty instance where `BroadcastRate I = 0`). -/
noncomputable def SymmetricIndexCapacity {v : ℕ} (I : IndexInstance v) : ℝ :=
  (BroadcastRate I)⁻¹

/-- Asymptotic zero-error symmetric index-coding capacity `1 / β₀(I)` for `0 < v`
(totalized to `0` by `inv_zero` at `v = 0`). -/
noncomputable def ZeroErrorSymmetricIndexCapacity {v : ℕ} (I : IndexInstance v) : ℝ :=
  (ZeroErrorBroadcastRate I)⁻¹

theorem zeroErrorSymmetricIndexCapacity_eq {v : ℕ} (I : IndexInstance v) :
    ZeroErrorSymmetricIndexCapacity I = SymmetricIndexCapacity I := by
  simp only [ZeroErrorSymmetricIndexCapacity, SymmetricIndexCapacity,
    zeroErrorBroadcastRate_eq_broadcastRate]

theorem symmetricIndexCapacity_bounds {v : ℕ} (I : IndexInstance v) (hv : 0 < v) :
    (v : ℝ)⁻¹ ≤ SymmetricIndexCapacity I ∧ SymmetricIndexCapacity I ≤ 1 := by
  have h1 : (1 : ℝ) ≤ BroadcastRate I := broadcastRate_ge_one I hv
  have hpos : (0 : ℝ) < BroadcastRate I := lt_of_lt_of_le zero_lt_one h1
  have hle : BroadcastRate I ≤ (v : ℝ) := broadcastRate_le_card I
  refine ⟨?_, ?_⟩
  · exact (inv_le_inv₀ (Nat.cast_pos.mpr hv) hpos).mpr hle
  · rw [SymmetricIndexCapacity]
    simpa using (inv_le_inv₀ hpos zero_lt_one).mpr h1

end RateBounds

/-! ## Section 2: Top-Level Exact Equivalences, Sandwiches & Finite-Blocklength Converses -/

section MainSandwiches

/-- **Exact broadcast-rate threshold equivalence (Section 3, eq. (2))**:
for every reduced finite matroid `M`, `β(I_M) = k ↔ M` is almost entropic. -/
theorem beta_eq_k_iff_almostEntropic {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced) :
    BroadcastRate (circuitGraph M) = (circuitK M : ℝ) ↔ AlmostEntropic M :=
  beta_eq_circuitK_iff_almostEntropic M hM

/-- **Exact zero-error broadcast-rate threshold equivalence**:
for every reduced finite matroid `M`, `β₀(I_M) = k ↔ M` is almost entropic. -/
theorem zeroErrorBeta_eq_k_iff_almostEntropic {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced) :
    ZeroErrorBroadcastRate (circuitGraph M) = (circuitK M : ℝ) ↔ AlmostEntropic M :=
  zeroErrorBeta_eq_circuitK_iff_almostEntropic M hM

/-- Zero-error quantitative sandwich with ground-nullity denominator `m - r`. -/
theorem zeroError_quantitative_sandwich_nullity {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced) :
    M.entropyDistance / ((m : ℝ) - (M.rank Finset.univ : ℝ)) ≤
        ZeroErrorBroadcastRate (circuitGraph M) - (circuitK M : ℝ) ∧
      ZeroErrorBroadcastRate (circuitGraph M) - (circuitK M : ℝ) =
        (circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M) ∧
      (circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M) ≤
        ((M.rank Finset.univ : ℝ) + 1 + 2 * (incidenceCount M : ℝ)) * M.entropyDistance /
          (1 + M.entropyDistance) := by
  rw [zeroErrorBroadcastRate_eq_broadcastRate]
  exact quantitative_sandwich_nullity M hM

/-- **Two-sided quantitative sandwich with dimension-free lower bound** combining the
centered lower bound `2 d ≤ β - k` with the linear-in-`m` upper bound
`β - k ≤ (r + 1 + 2 m) d / (1 + d)`. -/
theorem dimension_free_quantitative_sandwich {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced) :
    2 * M.entropyDistance ≤ BroadcastRate (circuitGraph M) - (circuitK M : ℝ) ∧
      BroadcastRate (circuitGraph M) - (circuitK M : ℝ) =
        (circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M) ∧
      (circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M) ≤
        ((M.rank Finset.univ : ℝ) + 1 + 2 * (m : ℝ)) * M.entropyDistance /
          (1 + M.entropyDistance) :=
  ⟨broadcastRate_two_mul_distance_lower_bound M hM,
    (broadcastRate_lower_sandwich M hM).2,
    circuitD_sub_gamma_le_linear M hM⟩

/-- Zero-error two-sided quantitative sandwich with dimension-free lower bound `2 d ≤ β₀ - k`
and linear-in-`m` upper bound `(r + 1 + 2 m) d / (1 + d)`. -/
theorem zeroError_dimension_free_quantitative_sandwich {m : ℕ} (M : FiniteMatroid m)
    (hM : M.Reduced) :
    2 * M.entropyDistance ≤ ZeroErrorBroadcastRate (circuitGraph M) - (circuitK M : ℝ) ∧
      ZeroErrorBroadcastRate (circuitGraph M) - (circuitK M : ℝ) =
        (circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M) ∧
      (circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M) ≤
        ((M.rank Finset.univ : ℝ) + 1 + 2 * (m : ℝ)) * M.entropyDistance /
          (1 + M.entropyDistance) := by
  rw [zeroErrorBroadcastRate_eq_broadcastRate]
  exact dimension_free_quantitative_sandwich M hM

/-- **Two-sided sandwich** for `M.entropyDistance` in terms of `β(I_M)` and `k`:
`(β - k) / (β + 1) ≤ d ≤ (β - k) / 2` (no sharpness of the constants is claimed). -/
theorem optimal_two_sided_sandwich {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced) :
    (BroadcastRate (circuitGraph M) - (circuitK M : ℝ)) /
        (BroadcastRate (circuitGraph M) + 1) ≤ M.entropyDistance ∧
      M.entropyDistance ≤ (BroadcastRate (circuitGraph M) - (circuitK M : ℝ)) / 2 := by
  refine ⟨deficit_div_le_entropyDistance M hM, ?_⟩
  linarith [broadcastRate_two_mul_distance_lower_bound M hM]

/-- Preferred descriptive alias for `optimal_two_sided_sandwich`. -/
alias two_sided_distance_sandwich := optimal_two_sided_sandwich

/-- Zero-error two-sided sandwich for `M.entropyDistance` in terms of `β₀(I_M)` and `k`
(no sharpness of the constants is claimed). -/
theorem zeroError_optimal_two_sided_sandwich {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced) :
    (ZeroErrorBroadcastRate (circuitGraph M) - (circuitK M : ℝ)) /
        (ZeroErrorBroadcastRate (circuitGraph M) + 1) ≤ M.entropyDistance ∧
      M.entropyDistance ≤
        (ZeroErrorBroadcastRate (circuitGraph M) - (circuitK M : ℝ)) / 2 := by
  rw [zeroErrorBroadcastRate_eq_broadcastRate]
  exact optimal_two_sided_sandwich M hM

/-- Preferred descriptive alias for `zeroError_optimal_two_sided_sandwich`. -/
alias zeroError_two_sided_distance_sandwich := zeroError_optimal_two_sided_sandwich

/-- **Piecewise `min`-with-rank quantitative sandwich** combining the dimension-free
lower bound `2 d ≤ β - k` with the unconditional piecewise upper envelope
`β - k ≤ min r ((r + 1 + 2 m) d / (1 + d))`. -/
theorem quantitative_sandwich_min_rank {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced) :
    2 * M.entropyDistance ≤ BroadcastRate (circuitGraph M) - (circuitK M : ℝ) ∧
      BroadcastRate (circuitGraph M) - (circuitK M : ℝ) =
        (circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M) ∧
      (circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M) ≤
        min (M.rank Finset.univ : ℝ)
          (((M.rank Finset.univ : ℝ) + 1 + 2 * (m : ℝ)) * M.entropyDistance /
            (1 + M.entropyDistance)) :=
  ⟨broadcastRate_two_mul_distance_lower_bound M hM,
    (broadcastRate_lower_sandwich M hM).2,
    circuitD_sub_gamma_le_min_rank_linear M hM⟩

/-- Zero-error counterpart of `quantitative_sandwich_min_rank`. -/
theorem zeroError_quantitative_sandwich_min_rank {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced) :
    2 * M.entropyDistance ≤ ZeroErrorBroadcastRate (circuitGraph M) - (circuitK M : ℝ) ∧
      ZeroErrorBroadcastRate (circuitGraph M) - (circuitK M : ℝ) =
        (circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M) ∧
      (circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M) ≤
        min (M.rank Finset.univ : ℝ)
          (((M.rank Finset.univ : ℝ) + 1 + 2 * (m : ℝ)) * M.entropyDistance /
            (1 + M.entropyDistance)) := by
  rw [zeroErrorBroadcastRate_eq_broadcastRate]
  exact quantitative_sandwich_min_rank M hM

/-- **Piecewise `min`-with-rank balanced quantitative sandwich** (for `d < 1`),
combining `2 d ≤ β - k` with `β - k ≤ min r ((k + 1) d / (1 - d))`. -/
theorem quantitative_sandwich_min_rank_balanced {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced)
    (hd1 : M.entropyDistance < 1) :
    2 * M.entropyDistance ≤ BroadcastRate (circuitGraph M) - (circuitK M : ℝ) ∧
      BroadcastRate (circuitGraph M) - (circuitK M : ℝ) =
        (circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M) ∧
      (circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M) ≤
        min (M.rank Finset.univ : ℝ)
          (((circuitK M : ℝ) + 1) * M.entropyDistance / (1 - M.entropyDistance)) :=
  ⟨broadcastRate_two_mul_distance_lower_bound M hM,
    (broadcastRate_lower_sandwich M hM).2,
    circuitD_sub_gamma_le_min_rank_balanced M hM hd1⟩

/-- Zero-error counterpart of `quantitative_sandwich_min_rank_balanced`. -/
theorem zeroError_quantitative_sandwich_min_rank_balanced {m : ℕ} (M : FiniteMatroid m)
    (hM : M.Reduced) (hd1 : M.entropyDistance < 1) :
    2 * M.entropyDistance ≤ ZeroErrorBroadcastRate (circuitGraph M) - (circuitK M : ℝ) ∧
      ZeroErrorBroadcastRate (circuitGraph M) - (circuitK M : ℝ) =
        (circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M) ∧
      (circuitD M : ℝ) - AsymptoticStorageRate (circuitGraph M) ≤
        min (M.rank Finset.univ : ℝ)
          (((circuitK M : ℝ) + 1) * M.entropyDistance / (1 - M.entropyDistance)) := by
  rw [zeroErrorBroadcastRate_eq_broadcastRate]
  exact quantitative_sandwich_min_rank_balanced M hM hd1

/-- Exact elimination of share variables for reduced matroids:
`β(I_M) = 2 m - CircuitAsymptoticStorageRate M`. -/
theorem broadcastRate_circuitGraph_eq_two_mul_sub_circuitStorageRate {m : ℕ}
    (M : FiniteMatroid m) (hM : M.Reduced) :
    BroadcastRate (circuitGraph M) = 2 * (m : ℝ) - CircuitAsymptoticStorageRate M := by
  have hβ := broadcastRate_eq_sub_storageRate (circuitGraph M)
  have hγ := asymptoticStorageRate_eq_add_circuitAsymptoticStorageRate M hM
  have hsub : ((incidenceCount M - m : ℕ) : ℝ) = (incidenceCount M : ℝ) - (m : ℝ) :=
    Nat.cast_sub (le_incidenceCount M hM)
  rw [hβ, hγ, hsub]
  push_cast
  ring

/-- `BroadcastRate (circuitGraph M)` is attained as the exact minimum of `2 m - h univ` over
the `m`-variable matroid entropic region `CircuitEntropicFeasible M` (no share variables). -/
theorem isLeast_broadcastRate_circuitEntropicFeasible {m : ℕ} (M : FiniteMatroid m)
    (hM : M.Reduced) :
    IsLeast ((fun h : Profile m => 2 * (m : ℝ) - h Finset.univ) '' CircuitEntropicFeasible M)
      (BroadcastRate (circuitGraph M)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨h, hh, heq⟩ := exists_circuitEntropicFeasible_eq_circuitAsymptoticStorageRate M
    refine ⟨h, hh, ?_⟩
    dsimp only
    rw [heq, broadcastRate_circuitGraph_eq_two_mul_sub_circuitStorageRate M hM]
  · rintro _ ⟨h, hh, rfl⟩
    rw [broadcastRate_circuitGraph_eq_two_mul_sub_circuitStorageRate M hM]
    linarith [circuitAsymptoticStorageRate_ge_of_exact_entropyCone M hh]

/-- Exact `m`-variable entropic characterization of `BroadcastRate (circuitGraph M)`. -/
theorem broadcastRate_circuitGraph_eq_sInf_circuitEntropicFeasible {m : ℕ} (M : FiniteMatroid m)
    (hM : M.Reduced) :
    BroadcastRate (circuitGraph M) =
      sInf ((fun h : Profile m => 2 * (m : ℝ) - h Finset.univ) '' CircuitEntropicFeasible M) :=
  (isLeast_broadcastRate_circuitEntropicFeasible M hM).csInf_eq.symm

/-- Zero-error counterpart of `broadcastRate_circuitGraph_eq_sInf_circuitEntropicFeasible`. -/
theorem zeroErrorBroadcastRate_circuitGraph_eq_sInf_circuitEntropicFeasible {m : ℕ}
    (M : FiniteMatroid m) (hM : M.Reduced) :
    ZeroErrorBroadcastRate (circuitGraph M) =
      sInf ((fun h : Profile m => 2 * (m : ℝ) - h Finset.univ) '' CircuitEntropicFeasible M) := by
  rw [zeroErrorBroadcastRate_eq_broadcastRate]
  exact broadcastRate_circuitGraph_eq_sInf_circuitEntropicFeasible M hM

/-- **Uniqueness of the threshold optimizer in `CircuitEntropicFeasible M`**:
a feasible `m`-variable entropic profile achieves `2 m - h univ = k` on `circuitGraph M`
if and only if `h = M.rankProfile` on every subset `W ⊆ Fin m`. -/
theorem broadcastRate_circuitGraph_circuitEntropicFeasible_eq_k_iff {m : ℕ}
    (M : FiniteMatroid m) (_hM : M.Reduced) {h : Profile m}
    (hh : h ∈ CircuitEntropicFeasible M) :
    2 * (m : ℝ) - h Finset.univ = (circuitK M : ℝ) ↔ h = M.rankProfile := by
  have hr_le : M.rank Finset.univ ≤ 2 * m :=
    (M.rank_le_card Finset.univ).trans (by simp; omega)
  have hk_cast : (circuitK M : ℝ) = 2 * (m : ℝ) - (M.rank Finset.univ : ℝ) := by
    unfold circuitK
    rw [Nat.cast_sub hr_le, Nat.cast_mul, Nat.cast_ofNat]
  rw [hk_cast, ← circuitEntropicFeasible_eq_rankProfile_iff M hh]
  constructor <;> intro heq <;> linarith

/-- Exact entropic feasibility characterization of the broadcast-rate threshold:
`β(I_M) = k` holds if and only if `M.rankProfile ∈ CircuitEntropicFeasible M`. -/
theorem beta_eq_k_iff_rankProfile_mem_circuitEntropicFeasible {m : ℕ}
    (M : FiniteMatroid m) (hM : M.Reduced) :
    BroadcastRate (circuitGraph M) = (circuitK M : ℝ) ↔
      M.rankProfile ∈ CircuitEntropicFeasible M :=
  (beta_eq_k_iff_almostEntropic M hM).trans
    (almostEntropic_iff_rankProfile_mem_circuitEntropicFeasible M)

open Filter Topology NNReal in
/-- For any index instance `I` and any error-tolerance sequence `p_t → δ < 1` (covering zero
error, vanishing error, and every fixed error strictly below `1`), the normalized minimum
broadcast length converges to `BroadcastRate I`. -/
theorem tendsto_minBroadcastBits_eq_broadcastRate {v : ℕ} (I : IndexInstance v)
    {p : ℕ → ℝ≥0} {δ : ℝ≥0} (hp : Tendsto p atTop (𝓝 δ)) (hδ : δ < 1) :
    Tendsto (fun t => (minBroadcastBits I t (p t) : ℝ) / t)
      atTop (𝓝 (BroadcastRate I)) := by
  rw [broadcastRate_eq_sub_storageRate]
  exact tendsto_minBroadcastBits I hp hδ

open NNReal in
/-- **Finite-blocklength minimum-broadcast-bits lower bound**: for every `t > 0` and every
error tolerance `p < 1`,
`t * (k + 2 * d) + log₂(1 - p) ≤ minBroadcastBits (circuitGraph M) t p`. -/
theorem circuitGraph_minBroadcastBits_lower_bound {m t : ℕ} (M : FiniteMatroid m)
    (hM : M.Reduced) (ht : 0 < t) {p : ℝ≥0} (hp : (p : ℝ) < 1) :
    (t : ℝ) * ((circuitK M : ℝ) + 2 * M.entropyDistance) + Real.logb 2 (1 - (p : ℝ)) ≤
      minBroadcastBits (circuitGraph M) t p := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hlog : Real.logb 2 (storageMax (circuitGraph M) t) ≤
      AsymptoticStorageRate (circuitGraph M) * (t : ℝ) :=
    (div_le_iff₀ ht_pos).mp (storageRate_le (circuitGraph M) ht)
  have hbd := (minBroadcastBits_bounds (circuitGraph M) t hp).1
  have hβ := broadcastRate_eq_sub_storageRate (circuitGraph M)
  have hlow := broadcastRate_two_mul_distance_lower_bound M hM
  have hmul : (t : ℝ) * ((circuitK M : ℝ) + 2 * M.entropyDistance) ≤
      (t : ℝ) * BroadcastRate (circuitGraph M) :=
    mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
  rw [hβ, mul_sub] at hmul
  linarith

open Filter Topology in
/-- For every reduced almost-entropic matroid `M`, any sequence of maximum storage sets for
`circuitGraph M` recovers `M.rankProfile` uniformly in the sup metric. -/
theorem tendsto_storage_main_profile_of_almostEntropic {m : ℕ} (M : FiniteMatroid m)
    (hM : M.Reduced) (hAE : AlmostEntropic M)
    {S : ∀ n : ℕ, Finset (Tuples (m + incidenceCount M) n)}
    (hS : ∀ n, StorageSet (circuitGraph M) (S n))
    (hmax : ∀ n, (S n).card = storageMax (circuitGraph M) n) :
    Tendsto (fun n W => storageEntropy (S n) (mains M W)) atTop (𝓝 M.rankProfile) :=
  tendsto_storage_main_profile M hM ((gamma_eq_circuitD_iff_almostEntropic M hM).mpr hAE) hS hmax

open Filter Topology in
/-- **Uniform rank-profile recovery equivalence**: any sequence of maximum storage sets for
`circuitGraph M` recovers `M.rankProfile` in the sup metric iff `M` is almost entropic. -/
theorem tendsto_storage_main_profile_iff_almostEntropic {m : ℕ} (M : FiniteMatroid m)
    (hM : M.Reduced)
    {S : ∀ n : ℕ, Finset (Tuples (m + incidenceCount M) n)}
    (hS : ∀ n, StorageSet (circuitGraph M) (S n))
    (hmax : ∀ n, (S n).card = storageMax (circuitGraph M) n) :
    Tendsto (fun n W => storageEntropy (S n) (mains M W)) atTop (𝓝 M.rankProfile) ↔
      AlmostEntropic M := by
  refine ⟨fun hlim => (almostEntropic_iff M).mpr ?_,
    fun hAE => tendsto_storage_main_profile_of_almostEntropic M hM hAE hS hmax⟩
  refine isClosed_closure.mem_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hne : (S n).Nonempty :=
    Finset.card_pos.mp ((hmax n).symm ▸ storageMax_pos (circuitGraph M) n)
  exact storageEntropy_mains_mem M hne hn

/-- Symmetric-capacity threshold upper bound on `circuitGraph M`: `1 / β(I_M) ≤ 1 / k`. -/
theorem symmetricIndexCapacity_le_inv_k {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced) :
    SymmetricIndexCapacity (circuitGraph M) ≤ (circuitK M : ℝ)⁻¹ := by
  have hk_pos : (0 : ℝ) < (circuitK M : ℝ) := Nat.cast_pos.mpr (circuitK_pos M hM)
  have hle : (circuitK M : ℝ) ≤ BroadcastRate (circuitGraph M) := circuitK_le_broadcastRate M hM
  exact (inv_le_inv₀ (lt_of_lt_of_le hk_pos hle) hk_pos).mpr hle

/-- **Exact symmetric-capacity threshold equivalence (Result 1)**:
`1 / β(I_M) = 1 / k ↔ M` is almost entropic. -/
theorem symmetricIndexCapacity_eq_inv_k_iff_almostEntropic {m : ℕ} (M : FiniteMatroid m)
    (hM : M.Reduced) :
    SymmetricIndexCapacity (circuitGraph M) = (circuitK M : ℝ)⁻¹ ↔ AlmostEntropic M := by
  rw [SymmetricIndexCapacity, inv_inj, beta_eq_k_iff_almostEntropic M hM]

/-- Exact zero-error symmetric-capacity threshold equivalence. -/
theorem zeroErrorSymmetricIndexCapacity_eq_inv_k_iff_almostEntropic {m : ℕ} (M : FiniteMatroid m)
    (hM : M.Reduced) :
    ZeroErrorSymmetricIndexCapacity (circuitGraph M) = (circuitK M : ℝ)⁻¹ ↔ AlmostEntropic M := by
  rw [zeroErrorSymmetricIndexCapacity_eq]
  exact symmetricIndexCapacity_eq_inv_k_iff_almostEntropic M hM

/-- Finite-blocklength upper bound on storage cardinality of `circuitGraph M`:
`A_t(I_M) ≤ 2 ^ (t * D)`. -/
theorem storageMax_circuitGraph_le_pow_circuitD {m : ℕ} (M : FiniteMatroid m)
    (hM : M.Reduced) (t : ℕ) :
    storageMax (circuitGraph M) t ≤ 2 ^ (t * circuitD M) := by
  obtain ⟨S, hS, hcard⟩ := exists_storageMax (circuitGraph M) t
  obtain ⟨B, -, hi, hr⟩ := M.exists_basis_subset Finset.univ
  have hB : M.IsBasis B := ⟨hi, hr⟩
  obtain ⟨o⟩ := exists_omission hM hB
  have hc := Fintype.card_le_of_injective _ (determiningList_determines hS o).restrict_injective
  rw [Fintype.card_coe, Fintype.card_fun, card_bits, Fintype.card_coe,
    card_determiningList o hB, ← pow_mul, hcard] at hc
  exact hc

/-- **Exact finite-blocklength perfection equivalence (unicast vs. groupcast)**:
at any blocklength `t`, `circuitGraph M` admits a zero-error index code of exact budget
`k * t` if and only if main-only groupcast storage fills all `2 ^ (t * r(M))` basis words.
(This characterizes finite attainment at `t`; asymptotic `β = k` does not imply finite attainment.) -/
theorem zeroError_circuitK_iff_circuitStorageMax {m : ℕ} (M : FiniteMatroid m)
    (hM : M.Reduced) (t : ℕ) :
    (∃ C : IndexCode (circuitGraph M) t (circuitK M * t), ∀ x, C.Success x) ↔
      circuitStorageMax M t = 2 ^ (t * M.rank Finset.univ) := by
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨Z, hZ, hcard⟩ := C.exists_circuit_mains_of_zeroError hM hC
    exact le_antisymm (circuitStorageMax_le_pow_rank M t) (hcard ▸ hZ.card_le)
  · intro hfull
    rw [zeroError_circuitK_iff_storageMax M hM t]
    refine le_antisymm (storageMax_circuitGraph_le_pow_circuitD M hM t) ?_
    have h := mul_circuitStorageMax_le_storageMax M hM t
    rw [hfull, ← pow_add, ← Nat.mul_add] at h
    simpa only [circuitD] using h

/-- Equivalent existential form of finite-blocklength zero-error perfection at budget `k * t`. -/
theorem zeroError_circuitK_iff_exists_circuit_mains {m : ℕ} (M : FiniteMatroid m)
    (hM : M.Reduced) (t : ℕ) :
    (∃ C : IndexCode (circuitGraph M) t (circuitK M * t), ∀ x, C.Success x) ↔
      ∃ Z : Finset (Tuples m t), CircuitStorageSet M Z ∧ Z.card = 2 ^ (t * M.rank Finset.univ) := by
  rw [zeroError_circuitK_iff_circuitStorageMax M hM t]
  constructor
  · intro hfull
    obtain ⟨Z, hZ, hcard⟩ := exists_circuitStorageMax M t
    exact ⟨Z, hZ, hcard.trans hfull⟩
  · rintro ⟨Z, hZ, hcard⟩
    exact le_antisymm (circuitStorageMax_le_pow_rank M t) (hcard ▸ hZ.card_le)

/-- **Exact 1-bit optimal joint success at budget `k`**:
combining `optimalSuccess_circuitK` and the opposite-ends 1-bit identity gives
`P*(I_M, 1, k) = A_1^{groupcast}(M) / 2 ^ r(M)` with no bundle-degree loss. -/
theorem optimalSuccess_circuitK_one {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced) :
    optimalSuccess (circuitGraph M) 1 (circuitK M) =
      (circuitStorageMax M 1 : ℝ) / (2 : ℝ) ^ (M.rank Finset.univ) := by
  have h := optimalSuccess_circuitK M hM 1
  rw [mul_one, one_mul, storageMax_one_eq_mul_circuitStorageMax_one M hM, circuitD, pow_add] at h
  rw [h]
  push_cast
  rw [mul_div_mul_left _ _ (by positivity)]

/-- **Dimension-free finite-blocklength strong-converse (success) bound** at rate `b / t ≤ k`:
joint success probability is at most `2^{-2 d t}`. -/
theorem circuitGraph_success_le_of_le_k_dimension_free {m t b : ℕ} (M : FiniteMatroid m)
    (hM : M.Reduced) (C : IndexCode (circuitGraph M) t b) (ht : 0 < t)
    (hb : b ≤ t * circuitK M) :
    1 - C.avgError ≤ (2 : ℝ) ^ (-(2 * M.entropyDistance) * (t : ℝ)) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hbt : (b : ℝ) / (t : ℝ) ≤ (circuitK M : ℝ) := by
    rw [div_le_iff₀ ht_pos]
    have hbr : (b : ℝ) ≤ (t : ℝ) * (circuitK M : ℝ) := by exact_mod_cast hb
    linarith
  have hgap : (b : ℝ) / (t : ℝ) + 2 * M.entropyDistance ≤ BroadcastRate (circuitGraph M) := by
    linarith [broadcastRate_two_mul_distance_lower_bound M hM]
  exact C.success_le_of_gap ht hgap

/-- Finite-blocklength exponential strong-converse (success) bound at rate `b / t ≤ k`:
joint success probability is at most `2^{-(d / m) t}`. -/
theorem circuitGraph_success_le_of_le_k {m t b : ℕ} (M : FiniteMatroid m) (hM : M.Reduced)
    (C : IndexCode (circuitGraph M) t b) (ht : 0 < t) (hb : b ≤ t * circuitK M) :
    1 - C.avgError ≤ (2 : ℝ) ^ (-(M.entropyDistance / (m : ℝ)) * (t : ℝ)) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hbt : (b : ℝ) / (t : ℝ) ≤ (circuitK M : ℝ) := by
    rw [div_le_iff₀ ht_pos]
    have hbr : (b : ℝ) ≤ (t : ℝ) * (circuitK M : ℝ) := by exact_mod_cast hb
    linarith
  have hgap : (b : ℝ) / (t : ℝ) + M.entropyDistance / (m : ℝ) ≤ BroadcastRate (circuitGraph M) := by
    linarith [(broadcastRate_lower_sandwich M hM).1]
  exact C.success_le_of_gap ht hgap

/-- Sharper finite-blocklength strong-converse (success) bound using ground nullity `m - r`:
joint success probability is at most `2^{-(d / (m - r)) t}`. -/
theorem circuitGraph_success_le_of_le_k_nullity {m t b : ℕ} (M : FiniteMatroid m) (hM : M.Reduced)
    (C : IndexCode (circuitGraph M) t b) (ht : 0 < t) (hb : b ≤ t * circuitK M) :
    1 - C.avgError ≤
      (2 : ℝ) ^ (-(M.entropyDistance / ((m : ℝ) - (M.rank Finset.univ : ℝ))) * (t : ℝ)) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hbt : (b : ℝ) / (t : ℝ) ≤ (circuitK M : ℝ) := by
    rw [div_le_iff₀ ht_pos]
    have hbr : (b : ℝ) ≤ (t : ℝ) * (circuitK M : ℝ) := by exact_mod_cast hb
    linarith
  have hgap : (b : ℝ) / (t : ℝ) + M.entropyDistance / ((m : ℝ) - (M.rank Finset.univ : ℝ)) ≤
      BroadcastRate (circuitGraph M) := by
    linarith [broadcastRate_nullity_lower_bound M hM]
  exact C.success_le_of_gap ht hgap

/-- Finite-blocklength strong-converse (success) bound for any `(q + 1)`-independent-set
cover `F`: joint success probability is at most `2^{-(d / q) t}`. -/
theorem circuitGraph_success_le_of_le_k_cover {m q t b : ℕ} (M : FiniteMatroid m) (hM : M.Reduced)
    (F : Fin (q + 1) → Finset (Fin m)) (hF : ∀ i, M.Indep (F i))
    (hcover : ∀ e, ∃ i, e ∈ F i)
    (C : IndexCode (circuitGraph M) t b) (ht : 0 < t) (hb : b ≤ t * circuitK M) :
    1 - C.avgError ≤ (2 : ℝ) ^ (-(M.entropyDistance / (q : ℝ)) * (t : ℝ)) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hbt : (b : ℝ) / (t : ℝ) ≤ (circuitK M : ℝ) := by
    rw [div_le_iff₀ ht_pos]
    have hbr : (b : ℝ) ≤ (t : ℝ) * (circuitK M : ℝ) := by exact_mod_cast hb
    linarith
  have hgap : (b : ℝ) / (t : ℝ) + M.entropyDistance / (q : ℝ) ≤ BroadcastRate (circuitGraph M) := by
    linarith [broadcastRate_cover_lower_bound M hM F hF hcover]
  exact C.success_le_of_gap ht hgap

/-- **Finite-blocklength single-fiber rank-profile & submodularity stability**:
any index code on `circuitGraph M` achieving joint success probability at least `q > 0`
admits a single broadcast fiber `u` whose successful tuple set `S` is nonempty and
simultaneously approximates `M.rankProfile` (with factor `m - r`) and every conditional
mutual information `I(Z_A; Z_B | Z_{A ∩ B})` (with universal factor `1`) to within
the fiber deficit `((b - log₂ q) / t) - k`. -/
theorem circuitGraph_exists_fiber_rank_and_submod_stability {m t b : ℕ}
    (M : FiniteMatroid m) (hM : M.Reduced) (C : IndexCode (circuitGraph M) t b)
    (ht : 0 < t) {q : ℝ} (hq : 0 < q) (hs : q ≤ 1 - C.avgError) :
    ∃ u : Bits b,
      let S := C.successSet.filter fun x => C.enc x = u
      let ε := ((b : ℝ) - Real.logb 2 q) / (t : ℝ) - (circuitK M : ℝ)
      S.Nonempty ∧
      storageDeficit M S ≤ ε ∧
      dist M.rankProfile (fun W => storageEntropy S (mains M W)) ≤
        ((m : ℝ) - (M.rank Finset.univ : ℝ)) * ε ∧
      ∀ A B : Finset (Fin m),
        |storageMutualInfo S (mains M A) (mains M B) -
            storageEntropy S (mains M (A ∩ B)) -
            ((M.rank A : ℝ) + (M.rank B : ℝ) -
              (M.rank (A ∪ B) : ℝ) - (M.rank (A ∩ B) : ℝ))| ≤ ε := by
  obtain ⟨u, hne, -, hhi⟩ := C.exists_fiber_deficit_bounds hM ht hq hs
  let S := C.successSet.filter fun x => C.enc x = u
  have hS : StorageSet (circuitGraph M) S := C.storage_fiber u
  have hmr : (0 : ℝ) ≤ (m : ℝ) - (M.rank Finset.univ : ℝ) := by
    have hr : M.rank Finset.univ ≤ m := by
      simpa using M.rank_le_card Finset.univ
    exact sub_nonneg.mpr (Nat.cast_le.mpr hr)
  refine ⟨u, hne, hhi, ?_, fun A B => (storage_rank_submod_dist_le hM hS hne ht A B).trans hhi⟩
  exact (storage_rank_dist_le hM hS hne ht).trans (mul_le_mul_of_nonneg_left hhi hmr)

/-- Specialization of `circuitGraph_exists_fiber_rank_and_submod_stability` at budget
`b ≤ t * circuitK M`: every submodularity defect on the fiber is within `-log₂ q / t`. -/
theorem circuitGraph_exists_fiber_submod_stability_of_le_k {m t b : ℕ}
    (M : FiniteMatroid m) (hM : M.Reduced) (C : IndexCode (circuitGraph M) t b)
    (ht : 0 < t) (hb : b ≤ t * circuitK M) {q : ℝ} (hq : 0 < q) (hs : q ≤ 1 - C.avgError) :
    ∃ u : Bits b,
      let S := C.successSet.filter fun x => C.enc x = u
      S.Nonempty ∧
      dist M.rankProfile (fun W => storageEntropy S (mains M W)) ≤
        ((m : ℝ) - (M.rank Finset.univ : ℝ)) * (-Real.logb 2 q / (t : ℝ)) ∧
      ∀ A B : Finset (Fin m),
        |storageMutualInfo S (mains M A) (mains M B) -
            storageEntropy S (mains M (A ∩ B)) -
            ((M.rank A : ℝ) + (M.rank B : ℝ) -
              (M.rank (A ∪ B) : ℝ) - (M.rank (A ∩ B) : ℝ))| ≤
          -Real.logb 2 q / (t : ℝ) := by
  obtain ⟨u, hne, -, hdist, hsub⟩ :=
    circuitGraph_exists_fiber_rank_and_submod_stability M hM C ht hq hs
  have ht' : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hbt : (b : ℝ) / (t : ℝ) ≤ (circuitK M : ℝ) := by
    rw [div_le_iff₀ ht']
    have hbr : (b : ℝ) ≤ (t : ℝ) * (circuitK M : ℝ) := by exact_mod_cast hb
    linarith
  have hε : ((b : ℝ) - Real.logb 2 q) / (t : ℝ) - (circuitK M : ℝ) ≤
      -Real.logb 2 q / (t : ℝ) := by
    rw [sub_div, neg_div]
    linarith
  have hmr : (0 : ℝ) ≤ (m : ℝ) - (M.rank Finset.univ : ℝ) := by
    have hr : M.rank Finset.univ ≤ m := by
      simpa using M.rank_le_card Finset.univ
    exact sub_nonneg.mpr (Nat.cast_le.mpr hr)
  exact ⟨u, hne, hdist.trans (mul_le_mul_of_nonneg_left hε hmr),
    fun A B => (hsub A B).trans hε⟩

/-- Finite-blocklength integer-only witness characterization of `BroadcastRate I = k`
under the promise `k ≤ BroadcastRate I` (exhibiting exact threshold equality as `Π⁰₂`). -/
theorem beta_eq_k_iff_forall_storage_witness {v : ℕ} (I : IndexInstance v) (k : ℕ)
    (hk : (k : ℝ) ≤ BroadcastRate I) :
    BroadcastRate I = (k : ℝ) ↔
      ∀ n : ℕ, ∃ t : ℕ, 0 < t ∧
        2 ^ (t * v * 2 ^ n) < storageMax I t ^ (2 ^ n) * 2 ^ (t * (k * 2 ^ n + 1)) :=
  eq_threshold_iff_forall_storage_witness broadcastRate_eq_sub_storageRate I k hk

/-- Zero-error counterpart of `beta_eq_k_iff_forall_storage_witness`. -/
theorem zeroErrorBeta_eq_k_iff_forall_storage_witness {v : ℕ} (I : IndexInstance v) (k : ℕ)
    (hk : (k : ℝ) ≤ ZeroErrorBroadcastRate I) :
    ZeroErrorBroadcastRate I = (k : ℝ) ↔
      ∀ n : ℕ, ∃ t : ℕ, 0 < t ∧
        2 ^ (t * v * 2 ^ n) < storageMax I t ^ (2 ^ n) * 2 ^ (t * (k * 2 ^ n + 1)) :=
  eq_threshold_iff_forall_storage_witness zeroErrorBroadcastRate_eq_sub_storageRate I k hk

/-! ### 2A. Flat-Width Sharpened Sandwiches, Strict `2 d <` Separation, & Strong Converses -/

/-- Every non-almost-entropic matroid has `1 < M.flatWidthBound`, because `flatWidthBound = 1`
forces `M.entropyDistance = 0`. -/
theorem one_lt_flatWidthBound_of_not_almostEntropic {m : ℕ} (M : FiniteMatroid m)
    (hNAE : ¬ AlmostEntropic M) : 1 < M.flatWidthBound := by
  by_contra hle
  have h1 : M.flatWidthBound = 1 := le_antisymm (not_lt.mp hle) M.flatWidthBound_pos
  have hbd := circuitAsymptoticStorageRate_flatWidth_lower_bound M
  rw [h1] at hbd
  norm_num at hbd
  exact hNAE (le_antisymm hbd M.entropyDistance_nonneg)

/-- Zero-error flat-width quantitative sandwich with linear-in-`m` upper bound. -/
theorem zeroError_flatWidth_quantitative_sandwich_linear {m : ℕ} (M : FiniteMatroid m)
    (hM : M.Reduced) :
    (2 * (M.flatWidthBound : ℝ) - 1) * M.entropyDistance ≤
        ((M.flatWidthBound : ℝ) - 1) *
          (ZeroErrorBroadcastRate (circuitGraph M) - (circuitK M : ℝ)) ∧
      ZeroErrorBroadcastRate (circuitGraph M) - (circuitK M : ℝ) ≤
        (((M.rank Finset.univ : ℝ) + 1 + 2 * (m : ℝ)) * M.entropyDistance) /
          (1 + M.entropyDistance) := by
  rw [zeroErrorBroadcastRate_eq_broadcastRate]
  exact flatWidth_quantitative_sandwich_linear M hM

/-- Flat-width quantitative sandwich combining the division-free flat-width lower bound with
the piecewise `min`-with-rank upper envelope. -/
theorem flatWidth_quantitative_sandwich_min_rank {m : ℕ} (M : FiniteMatroid m)
    (hM : M.Reduced) :
    (2 * (M.flatWidthBound : ℝ) - 1) * M.entropyDistance ≤
        ((M.flatWidthBound : ℝ) - 1) *
          (BroadcastRate (circuitGraph M) - (circuitK M : ℝ)) ∧
      BroadcastRate (circuitGraph M) - (circuitK M : ℝ) ≤
        min (M.rank Finset.univ : ℝ)
          (((M.rank Finset.univ : ℝ) + 1 + 2 * (m : ℝ)) * M.entropyDistance /
            (1 + M.entropyDistance)) :=
  ⟨broadcastRate_flatWidth_lower_bound M hM,
    (broadcastRate_lower_sandwich M hM).2.symm ▸ circuitD_sub_gamma_le_min_rank_linear M hM⟩

/-- Zero-error counterpart of `flatWidth_quantitative_sandwich_min_rank`. -/
theorem zeroError_flatWidth_quantitative_sandwich_min_rank {m : ℕ} (M : FiniteMatroid m)
    (hM : M.Reduced) :
    (2 * (M.flatWidthBound : ℝ) - 1) * M.entropyDistance ≤
        ((M.flatWidthBound : ℝ) - 1) *
          (ZeroErrorBroadcastRate (circuitGraph M) - (circuitK M : ℝ)) ∧
      ZeroErrorBroadcastRate (circuitGraph M) - (circuitK M : ℝ) ≤
        min (M.rank Finset.univ : ℝ)
          (((M.rank Finset.univ : ℝ) + 1 + 2 * (m : ℝ)) * M.entropyDistance /
            (1 + M.entropyDistance)) := by
  rw [zeroErrorBroadcastRate_eq_broadcastRate]
  exact flatWidth_quantitative_sandwich_min_rank M hM

/-- Strict factor-`2` separation for groupcast storage deficit on every non-almost-entropic
finite matroid (all matroids, without `M.Reduced`). -/
theorem two_mul_entropyDistance_lt_groupcast_deficit {m : ℕ} (M : FiniteMatroid m)
    (hNAE : ¬ AlmostEntropic M) :
    2 * M.entropyDistance < (M.rank Finset.univ : ℝ) - CircuitAsymptoticStorageRate M := by
  have hne : CircuitAsymptoticStorageRate M ≠ (M.rank Finset.univ : ℝ) :=
    fun heq => hNAE ((circuitAsymptoticStorageRate_eq_rank_iff_almostEntropic_all M).mp heq)
  exact circuitAsymptoticStorageRate_two_mul_distance_lt M
    ((circuitAsymptoticStorageRate_le_rank M).lt_of_ne hne)

/-- Strict factor-`2` separation for single-unicast broadcast-rate deficit on every reduced
non-almost-entropic matroid: `2 d < β(I_M) - k`. -/
theorem two_mul_entropyDistance_lt_broadcastRate_deficit {m : ℕ} (M : FiniteMatroid m)
    (hM : M.Reduced) (hNAE : ¬ AlmostEntropic M) :
    2 * M.entropyDistance < BroadcastRate (circuitGraph M) - (circuitK M : ℝ) := by
  rw [deficit_eq_rank_sub_circuitAsymptoticStorageRate M hM]
  exact two_mul_entropyDistance_lt_groupcast_deficit M hNAE

/-- Zero-error counterpart of `two_mul_entropyDistance_lt_broadcastRate_deficit`. -/
theorem two_mul_entropyDistance_lt_zeroErrorBroadcastRate_deficit {m : ℕ} (M : FiniteMatroid m)
    (hM : M.Reduced) (hNAE : ¬ AlmostEntropic M) :
    2 * M.entropyDistance < ZeroErrorBroadcastRate (circuitGraph M) - (circuitK M : ℝ) := by
  rw [zeroErrorBroadcastRate_eq_broadcastRate]
  exact two_mul_entropyDistance_lt_broadcastRate_deficit M hM hNAE

/-- Division-guarded flat-width lower bound on the broadcast-rate deficit for
`1 < M.flatWidthBound`: `((2L - 1) / (L - 1)) * d ≤ β(I_M) - k`. Strictly improves `2 d`
whenever `0 < M.entropyDistance` (equivalently `¬ AlmostEntropic M`). -/
theorem broadcastRate_flatWidth_ratio_lower_bound {m : ℕ} (M : FiniteMatroid m)
    (hM : M.Reduced) (hL : 1 < M.flatWidthBound) :
    ((2 * (M.flatWidthBound : ℝ) - 1) / ((M.flatWidthBound : ℝ) - 1)) * M.entropyDistance ≤
      BroadcastRate (circuitGraph M) - (circuitK M : ℝ) := by
  have hL' : (1 : ℝ) < (M.flatWidthBound : ℝ) := by exact_mod_cast hL
  have hpos : (0 : ℝ) < (M.flatWidthBound : ℝ) - 1 := sub_pos.mpr hL'
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos, mul_comm (BroadcastRate (circuitGraph M) - (circuitK M : ℝ))]
  exact broadcastRate_flatWidth_lower_bound M hM

open NNReal in
/-- Flat-width sharpened finite-blocklength minimum-broadcast-bits lower bound for
`1 < M.flatWidthBound`. -/
theorem circuitGraph_minBroadcastBits_lower_bound_flatWidth {m t : ℕ} (M : FiniteMatroid m)
    (hM : M.Reduced) (hL : 1 < M.flatWidthBound) (ht : 0 < t) {p : ℝ≥0} (hp : (p : ℝ) < 1) :
    (t : ℝ) * ((circuitK M : ℝ) +
        ((2 * (M.flatWidthBound : ℝ) - 1) / ((M.flatWidthBound : ℝ) - 1)) * M.entropyDistance) +
      Real.logb 2 (1 - (p : ℝ)) ≤ minBroadcastBits (circuitGraph M) t p := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hlog : Real.logb 2 (storageMax (circuitGraph M) t) ≤
      AsymptoticStorageRate (circuitGraph M) * (t : ℝ) :=
    (div_le_iff₀ ht_pos).mp (storageRate_le (circuitGraph M) ht)
  have hbd := (minBroadcastBits_bounds (circuitGraph M) t hp).1
  have hβ := broadcastRate_eq_sub_storageRate (circuitGraph M)
  have hlow := broadcastRate_flatWidth_ratio_lower_bound M hM hL
  have hmul :
      (t : ℝ) * ((circuitK M : ℝ) +
          ((2 * (M.flatWidthBound : ℝ) - 1) / ((M.flatWidthBound : ℝ) - 1)) * M.entropyDistance) ≤
        (t : ℝ) * BroadcastRate (circuitGraph M) :=
    mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
  rw [hβ, mul_sub] at hmul
  linarith

/-- Flat-width sharpened finite-blocklength strong-converse success bound at rate `b / t ≤ k`
for `1 < M.flatWidthBound`. -/
theorem circuitGraph_success_le_of_le_k_flatWidth {m t b : ℕ} (M : FiniteMatroid m)
    (hM : M.Reduced) (hL : 1 < M.flatWidthBound) (C : IndexCode (circuitGraph M) t b)
    (ht : 0 < t) (hb : b ≤ t * circuitK M) :
    1 - C.avgError ≤
      (2 : ℝ) ^ (-(((2 * (M.flatWidthBound : ℝ) - 1) / ((M.flatWidthBound : ℝ) - 1)) *
        M.entropyDistance) * (t : ℝ)) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hbt : (b : ℝ) / (t : ℝ) ≤ (circuitK M : ℝ) := by
    rw [div_le_iff₀ ht_pos]
    have hbr : (b : ℝ) ≤ (t : ℝ) * (circuitK M : ℝ) := by exact_mod_cast hb
    linarith
  have hgap :
      (b : ℝ) / (t : ℝ) +
          ((2 * (M.flatWidthBound : ℝ) - 1) / ((M.flatWidthBound : ℝ) - 1)) * M.entropyDistance ≤
        BroadcastRate (circuitGraph M) := by
    linarith [broadcastRate_flatWidth_ratio_lower_bound M hM hL]
  exact C.success_le_of_gap ht hgap

/-! ### 2B. Simultaneous Sibling Removal & Finite-Blocklength Small-Error Perfection -/

/-- Quantitative density bound linking the main-only groupcast storage gap at blocklength `t`
to the unicast optimal-success deficit at budget `k * t`. -/
theorem circuitStorageMax_gap_le_of_density {m : ℕ} (M : FiniteMatroid m)
    (hM : M.Reduced) (t : ℕ) {ρ : ℝ} (hρ : 1 ≤ ρ)
    (hd : ∀ A, (A.card : ℝ) ≤ ρ * (M.rank A : ℝ)) :
    1 - (circuitStorageMax M t : ℝ) / (2 : ℝ) ^ (t * M.rank Finset.univ) ≤
      (1 + ρ) * (1 - optimalSuccess (circuitGraph M) t (circuitK M * t)) := by
  obtain ⟨Z, hZ, hgap⟩ := exists_circuit_mains_of_optimalSuccess M hM t hρ hd
  have hle : (Z.card : ℝ) ≤ (circuitStorageMax M t : ℝ) := Nat.cast_le.mpr hZ.card_le
  have hdiv : (Z.card : ℝ) / (2 : ℝ) ^ (t * M.rank Finset.univ) ≤
      (circuitStorageMax M t : ℝ) / (2 : ℝ) ^ (t * M.rank Finset.univ) :=
    div_le_div_of_nonneg_right hle (by positivity)
  linarith

/-- Ground-nullity specialization of `circuitStorageMax_gap_le_of_density` with
`ρ = (m - r(M)) + 1` (so `1 + ρ = m - r(M) + 2`). -/
theorem circuitStorageMax_gap_le_nullity {m : ℕ} (M : FiniteMatroid m)
    (hM : M.Reduced) (t : ℕ) :
    1 - (circuitStorageMax M t : ℝ) / (2 : ℝ) ^ (t * M.rank Finset.univ) ≤
      ((m : ℝ) - (M.rank Finset.univ : ℝ) + 2) *
        (1 - optimalSuccess (circuitGraph M) t (circuitK M * t)) := by
  have hrlt : M.rank Finset.univ < m := rank_lt_groundSize M hM
  have hρ : (1 : ℝ) ≤ (m : ℝ) - (M.rank Finset.univ : ℝ) + 1 := by
    have : (M.rank Finset.univ : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hrlt
    linarith
  have hd : ∀ A : Finset (Fin m),
      (A.card : ℝ) ≤ ((m : ℝ) - (M.rank Finset.univ : ℝ) + 1) * (M.rank A : ℝ) := by
    intro A
    by_cases hA : A.Nonempty
    · obtain ⟨e, he⟩ := hA
      obtain ⟨C, hC, heC⟩ := hM.incident e
      have hCcard := hM.size C hC
      obtain ⟨f, hfC, hfe⟩ : ∃ f ∈ C, f ≠ e :=
        Finset.exists_mem_ne (by omega : 1 < C.card) e
      have hind : M.Indep {e} :=
        ((M.mem_circuits.mp hC).erase_indep hfC).subset
          (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hfe.symm, heC⟩))
      have h1 : (1 : ℝ) ≤ (M.rank A : ℝ) := by
        have hnat : 1 ≤ M.rank A := by
          calc 1 = ({e} : Finset (Fin m)).card := by simp
            _ = M.rank {e} := hind.symm
            _ ≤ M.rank A := M.rank_mono (Finset.singleton_subset_iff.mpr he)
        exact_mod_cast hnat
      have hnull : (A.card : ℝ) - (M.rank A : ℝ) ≤ (m : ℝ) - (M.rank Finset.univ : ℝ) :=
        nullity_le_ground_nullity M A
      have hdiff : 0 ≤ (m : ℝ) - (M.rank Finset.univ : ℝ) := by
        have : (M.rank Finset.univ : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast (by simpa using M.rank_le_card Finset.univ : M.rank Finset.univ ≤ m)
        linarith
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hA]
      simp
  have h := circuitStorageMax_gap_le_of_density M hM t hρ hd
  linarith

/-- Finite-blocklength small-error-to-zero-error perfection under a matroid density bound `ρ`.
Note: the error threshold `1 / ((1 + ρ) * 2^(t * r(M)))` decays exponentially with `t`, so this
is a finite-blocklength perfection result and does not establish a computable asymptotic gap. -/
theorem exists_zeroError_circuitK_of_density_small_error {m t : ℕ} {M : FiniteMatroid m}
    (C : IndexCode (circuitGraph M) t (circuitK M * t)) (hM : M.Reduced)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (hd : ∀ A, (A.card : ℝ) ≤ ρ * (M.rank A : ℝ))
    (he : (1 + ρ) * C.avgError < 1 / (2 : ℝ) ^ (t * M.rank Finset.univ)) :
    ∃ C' : IndexCode (circuitGraph M) t (circuitK M * t), ∀ x, C'.Success x := by
  have hopt : 1 - C.avgError ≤ optimalSuccess (circuitGraph M) t (circuitK M * t) :=
    (optimalSuccess_spec (circuitGraph M) t (circuitK M * t)).2 (Set.mem_range_self C)
  have hgap := circuitStorageMax_gap_le_of_density M hM t hρ hd
  have hlt : 1 - (circuitStorageMax M t : ℝ) / (2 : ℝ) ^ (t * M.rank Finset.univ) <
      1 / (2 : ℝ) ^ (t * M.rank Finset.univ) := by
    have hmul : (1 + ρ) * (1 - optimalSuccess (circuitGraph M) t (circuitK M * t)) ≤
        (1 + ρ) * C.avgError :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (t * M.rank Finset.univ) := by positivity
  have hlt' : (2 : ℝ) ^ (t * M.rank Finset.univ) - (circuitStorageMax M t : ℝ) < 1 := by
    have h1 := (mul_lt_mul_iff_right₀ hpow_pos).mpr hlt
    field_simp at h1
    linarith
  have hfull : circuitStorageMax M t = 2 ^ (t * M.rank Finset.univ) := by
    have hle := circuitStorageMax_le_pow_rank M t
    have hge : 2 ^ (t * M.rank Finset.univ) < circuitStorageMax M t + 1 := by
      exact_mod_cast (show ((2 ^ (t * M.rank Finset.univ) : ℕ) : ℝ) <
        ((circuitStorageMax M t + 1 : ℕ) : ℝ) by push_cast; linarith)
    omega
  exact (zeroError_circuitK_iff_circuitStorageMax M hM t).mpr hfull

/-- Ground-nullity finite-blocklength perfection: any `(t, k * t)` code on `circuitGraph M`
with average error strictly below `1 / ((m - r(M) + 2) * 2^(t * r(M)))` yields an exact
zero-error `(t, k * t)` code at the same blocklength `t`. (Exponentially decaying threshold in
`t`; does not yield a computable asymptotic gap.) -/
theorem exists_zeroError_circuitK_of_small_error {m t : ℕ} {M : FiniteMatroid m}
    (C : IndexCode (circuitGraph M) t (circuitK M * t)) (hM : M.Reduced)
    (he : ((m : ℝ) - (M.rank Finset.univ : ℝ) + 2) * C.avgError <
      1 / (2 : ℝ) ^ (t * M.rank Finset.univ)) :
    ∃ C' : IndexCode (circuitGraph M) t (circuitK M * t), ∀ x, C'.Success x :=
  (zeroError_circuitK_iff_exists_circuit_mains M hM t).mpr
    (C.exists_circuit_mains_of_small_error hM he)

/-- Under the finite-blocklength perfection threshold of `exists_zeroError_circuitK_of_small_error`,
optimal joint success at `(t, k * t)` equals `1` and main-only groupcast storage attains its full
rank bound `2^(t * r(M))`. -/
theorem optimalSuccess_circuitK_eq_one_of_small_error {m t : ℕ} {M : FiniteMatroid m}
    (C : IndexCode (circuitGraph M) t (circuitK M * t)) (hM : M.Reduced)
    (he : ((m : ℝ) - (M.rank Finset.univ : ℝ) + 2) * C.avgError <
      1 / (2 : ℝ) ^ (t * M.rank Finset.univ)) :
    optimalSuccess (circuitGraph M) t (circuitK M * t) = 1 ∧
      circuitStorageMax M t = 2 ^ (t * M.rank Finset.univ) := by
  obtain ⟨C', hC'⟩ := exists_zeroError_circuitK_of_small_error C hM he
  refine ⟨?_, (zeroError_circuitK_iff_circuitStorageMax M hM t).mp ⟨C', hC'⟩⟩
  have hge : 1 ≤ optimalSuccess (circuitGraph M) t (circuitK M * t) := by
    have h1 := (optimalSuccess_spec (circuitGraph M) t (circuitK M * t)).2 (Set.mem_range_self C')
    rwa [C'.avgError_eq_zero hC', sub_zero] at h1
  have hle : optimalSuccess (circuitGraph M) t (circuitK M * t) ≤ 1 := by
    obtain ⟨⟨C₀, hC₀⟩, _⟩ := optimalSuccess_spec (circuitGraph M) t (circuitK M * t)
    linarith [C₀.avgError_nonneg]
  exact le_antisymm hle hge

/-! ### 2C. Direct Operational Code-Witness `Π⁰₂` Characterizations -/

/-- Direct operational `Π⁰₂` code-witness characterization of `BroadcastRate I = k`
under the promise `k ≤ BroadcastRate I`. -/
theorem beta_eq_k_iff_forall_code_witness {v : ℕ} (I : IndexInstance v) (k : ℕ)
    (hk : (k : ℝ) ≤ BroadcastRate I) :
    BroadcastRate I = (k : ℝ) ↔
      ∀ p : ℕ, ∃ (t b : ℕ) (C : IndexCode I t b), p ≤ t ∧ C.ThresholdWitness false k p := by
  simpa only [Bool.false_eq_true, ↓reduceIte] using
    eq_threshold_iff_forall_code_witness I k false (by simpa using hk)

/-- Zero-error counterpart of `beta_eq_k_iff_forall_code_witness`. -/
theorem zeroErrorBeta_eq_k_iff_forall_code_witness {v : ℕ} (I : IndexInstance v) (k : ℕ)
    (hk : (k : ℝ) ≤ ZeroErrorBroadcastRate I) :
    ZeroErrorBroadcastRate I = (k : ℝ) ↔
      ∀ p : ℕ, ∃ (t b : ℕ) (C : IndexCode I t b), p ≤ t ∧ C.ThresholdWitness true k p := by
  simpa only [↓reduceIte] using
    eq_threshold_iff_forall_code_witness I k true (by simpa using hk)

/-- Direct operational code-witness characterization of almost-entropicity for every reduced
matroid `M` (both vanishing-error `z = false` and zero-error `z = true`). -/
theorem almostEntropic_iff_forall_code_witness {m : ℕ} (M : FiniteMatroid m)
    (hM : M.Reduced) (z : Bool) :
    AlmostEntropic M ↔
      ∀ p : ℕ, ∃ (t b : ℕ) (C : IndexCode (circuitGraph M) t b),
        p ≤ t ∧ C.ThresholdWitness z (circuitK M) p := by
  cases z
  · exact (beta_eq_k_iff_almostEntropic M hM).symm.trans
      (beta_eq_k_iff_forall_code_witness (circuitGraph M) (circuitK M)
        (circuitK_le_broadcastRate M hM))
  · exact (zeroErrorBeta_eq_k_iff_almostEntropic M hM).symm.trans
      (zeroErrorBeta_eq_k_iff_forall_code_witness (circuitGraph M) (circuitK M)
        (circuitK_le_zeroErrorBroadcastRate M hM))

/-! ### 2D. Matroid-Minor Deficit Superadditivity & Exact Small-Matroid Threshold Attainment -/

/-- Zero-error superadditive minor-deficit bound on `circuitGraph M`:
`Δ_G(M | A) + Δ_G(M / A) ≤ β₀(I_M) - k(M)`. -/
theorem zeroError_deficit_superadditive {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced)
    (A : Finset (Fin m)) :
    (((M.restrictSub A).rank Finset.univ : ℝ) -
        CircuitAsymptoticStorageRate (M.restrictSub A)) +
      (((M.contractSub A).rank Finset.univ : ℝ) -
        CircuitAsymptoticStorageRate (M.contractSub A)) ≤
      ZeroErrorBroadcastRate (circuitGraph M) - (circuitK M : ℝ) := by
  rw [zeroErrorBroadcastRate_eq_broadcastRate]
  exact deficit_superadditive M hM A

/-- Pure single-unicast minor-deficit superadditivity when both `M | A` and `M / A` are reduced:
`(β(I_{M|A}) - k(M|A)) + (β(I_{M/A}) - k(M/A)) ≤ β(I_M) - k(M)`. -/
theorem unicast_deficit_superadditive_of_reduced_minors {m : ℕ} (M : FiniteMatroid m)
    (hM : M.Reduced) (A : Finset (Fin m))
    (hR : (M.restrictSub A).Reduced) (hC : (M.contractSub A).Reduced) :
    (BroadcastRate (circuitGraph (M.restrictSub A)) - (circuitK (M.restrictSub A) : ℝ)) +
      (BroadcastRate (circuitGraph (M.contractSub A)) - (circuitK (M.contractSub A) : ℝ)) ≤
      BroadcastRate (circuitGraph M) - (circuitK M : ℝ) := by
  rw [deficit_eq_rank_sub_circuitAsymptoticStorageRate (M.restrictSub A) hR,
    deficit_eq_rank_sub_circuitAsymptoticStorageRate (M.contractSub A) hC]
  exact deficit_superadditive M hM A

/-- Single-unicast deficit monotonicity under restriction to a reduced minor `M | A`. -/
theorem unicast_deficit_restrictSub_le {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced)
    (A : Finset (Fin m)) (hR : (M.restrictSub A).Reduced) :
    BroadcastRate (circuitGraph (M.restrictSub A)) - (circuitK (M.restrictSub A) : ℝ) ≤
      BroadcastRate (circuitGraph M) - (circuitK M : ℝ) := by
  rw [deficit_eq_rank_sub_circuitAsymptoticStorageRate (M.restrictSub A) hR,
    deficit_eq_rank_sub_circuitAsymptoticStorageRate M hM]
  exact groupcast_deficit_restrictSub_le M A

/-- Single-unicast deficit monotonicity under contraction to a reduced minor `M / A`. -/
theorem unicast_deficit_contractSub_le {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced)
    (A : Finset (Fin m)) (hC : (M.contractSub A).Reduced) :
    BroadcastRate (circuitGraph (M.contractSub A)) - (circuitK (M.contractSub A) : ℝ) ≤
      BroadcastRate (circuitGraph M) - (circuitK M : ℝ) := by
  rw [deficit_eq_rank_sub_circuitAsymptoticStorageRate (M.contractSub A) hC,
    deficit_eq_rank_sub_circuitAsymptoticStorageRate M hM]
  exact groupcast_deficit_contractSub_le M A

/-- Every reduced matroid of rank at most `2` attains exact broadcast threshold `β(I_M) = k`. -/
theorem beta_eq_k_of_rank_le_two {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced)
    (hr : M.rank Finset.univ ≤ 2) :
    BroadcastRate (circuitGraph M) = (circuitK M : ℝ) :=
  (beta_eq_k_iff_almostEntropic M hM).mpr (almostEntropic_of_rank_le_two M hr)

/-- Zero-error counterpart of `beta_eq_k_of_rank_le_two`. -/
theorem zeroErrorBeta_eq_k_of_rank_le_two {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced)
    (hr : M.rank Finset.univ ≤ 2) :
    ZeroErrorBroadcastRate (circuitGraph M) = (circuitK M : ℝ) :=
  (zeroErrorBeta_eq_k_iff_almostEntropic M hM).mpr (almostEntropic_of_rank_le_two M hr)

/-- Every reduced matroid of corank at most `1` attains exact broadcast threshold `β(I_M) = k`. -/
theorem beta_eq_k_of_corank_le_one {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced)
    (hcr : m - M.rank Finset.univ ≤ 1) :
    BroadcastRate (circuitGraph M) = (circuitK M : ℝ) :=
  (beta_eq_k_iff_almostEntropic M hM).mpr (almostEntropic_of_corank_le_one M (by omega))

/-- Zero-error counterpart of `beta_eq_k_of_corank_le_one`. -/
theorem zeroErrorBeta_eq_k_of_corank_le_one {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced)
    (hcr : m - M.rank Finset.univ ≤ 1) :
    ZeroErrorBroadcastRate (circuitGraph M) = (circuitK M : ℝ) :=
  (zeroErrorBeta_eq_k_iff_almostEntropic M hM).mpr (almostEntropic_of_corank_le_one M (by omega))

/-- Every reduced matroid on at most `4` elements attains exact broadcast threshold `β(I_M) = k`. -/
theorem beta_eq_k_of_card_le_four {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced)
    (hm : m ≤ 4) :
    BroadcastRate (circuitGraph M) = (circuitK M : ℝ) :=
  (beta_eq_k_iff_almostEntropic M hM).mpr (almostEntropic_of_card_le_four M hm)

/-- Zero-error counterpart of `beta_eq_k_of_card_le_four`. -/
theorem zeroErrorBeta_eq_k_of_card_le_four {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced)
    (hm : m ≤ 4) :
    ZeroErrorBroadcastRate (circuitGraph M) = (circuitK M : ℝ) :=
  (zeroErrorBeta_eq_k_iff_almostEntropic M hM).mpr (almostEntropic_of_card_le_four M hm)

/-- Any reduced matroid with strict broadcast excess `k < β(I_M)` must satisfy `r ≥ 3`,
corank `m - r ≥ 2`, and ground size `m ≥ 5`. -/
theorem size_bounds_of_circuitK_lt_broadcastRate {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced)
    (hlt : (circuitK M : ℝ) < BroadcastRate (circuitGraph M)) :
    3 ≤ M.rank Finset.univ ∧ M.rank Finset.univ + 2 ≤ m ∧ 5 ≤ m := by
  have hne : BroadcastRate (circuitGraph M) ≠ (circuitK M : ℝ) := ne_of_gt hlt
  have hr : 3 ≤ M.rank Finset.univ := by
    by_contra h
    exact hne (beta_eq_k_of_rank_le_two M hM (by omega))
  have hcr : 2 ≤ m - M.rank Finset.univ := by
    by_contra h
    exact hne (beta_eq_k_of_corank_le_one M hM (by omega))
  have hr_le : M.rank Finset.univ ≤ m := by simpa using M.rank_le_card Finset.univ
  exact ⟨hr, by omega, by omega⟩

end MainSandwiches

/-! ## Section 3: Isomorphism `explicitCircuitGraph N ≃ circuitGraph N` & Raw Reduction Spec -/

section ExplicitCircuitIso

private theorem asymptoticStorageRate_eq_of_finEquiv {v₁ v₂ : ℕ}
    {I₁ : IndexInstance v₁} {I₂ : IndexInstance v₂} (e : Fin v₁ ≃ Fin v₂)
    (he : ∀ i j, e j ∈ I₂.side (e i) ↔ j ∈ I₁.side i) :
    AsymptoticStorageRate I₁ = AsymptoticStorageRate I₂ := by
  have hv : v₁ = v₂ := by simpa using Fintype.card_congr e
  subst hv
  exact asymptoticStorageRate_eq_of_equiv e he

private theorem broadcastRate_eq_of_finEquiv {v₁ v₂ : ℕ}
    {I₁ : IndexInstance v₁} {I₂ : IndexInstance v₂} (e : Fin v₁ ≃ Fin v₂)
    (he : ∀ i j, e j ∈ I₂.side (e i) ↔ j ∈ I₁.side i) :
    BroadcastRate I₁ = BroadcastRate I₂ := by
  have hv : v₁ = v₂ := by simpa using Fintype.card_congr e
  subst hv
  exact broadcastRate_eq_of_equiv e he

private theorem zeroErrorBroadcastRate_eq_of_finEquiv {v₁ v₂ : ℕ}
    {I₁ : IndexInstance v₁} {I₂ : IndexInstance v₂} (e : Fin v₁ ≃ Fin v₂)
    (he : ∀ i j, e j ∈ I₂.side (e i) ↔ j ∈ I₁.side i) :
    ZeroErrorBroadcastRate I₁ = ZeroErrorBroadcastRate I₂ := by
  have hv : v₁ = v₂ := by simpa using Fintype.card_congr e
  subst hv
  exact zeroErrorBroadcastRate_eq_of_equiv e he

/-- Bijection between indices of `rawIncList` and `Incidence N`. -/
noncomputable def rawIncToIncidence {m' : ℕ} (N : FiniteMatroid m') :
    Fin (rawIncList m' N.toRaw.2).length ≃ Incidence N :=
  (rawIncEquiv N).trans (Equiv.subtypeEquivRight fun _ => (mem_incidences N).symm)

theorem rawIncLength_eq_incidenceCount {m' : ℕ} (N : FiniteMatroid m') :
    (rawIncList m' N.toRaw.2).length = incidenceCount N := by
  simpa [incidenceCount, Fintype.card_coe] using Fintype.card_congr (rawIncToIncidence N)

/-- Explicit vertex bijection between `explicitCircuitGraph N` and `circuitGraph N`. -/
noncomputable def explicitCircuitEquiv {m' : ℕ} (N : FiniteMatroid m') :
    Fin (m' + (rawIncList m' N.toRaw.2).length) ≃ Fin (m' + incidenceCount N) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl (Fin m')) (rawIncToIncidence N))).trans
    (vertexEquiv N)

private theorem explicitCircuitEquiv_lt {m' : ℕ} (N : FiniteMatroid m')
    (i : Fin (m' + (rawIncList m' N.toRaw.2).length)) (hi : i.val < m') :
    explicitCircuitEquiv N i = main N ⟨i.val, hi⟩ := by
  have hsum : finSumFinEquiv.symm i = Sum.inl ⟨i.val, hi⟩ := by
    apply finSumFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    simp [finSumFinEquiv]
  simp [explicitCircuitEquiv, main, hsum]

private theorem explicitCircuitEquiv_ge {m' : ℕ} (N : FiniteMatroid m')
    (i : Fin (m' + (rawIncList m' N.toRaw.2).length)) (hi : m' ≤ i.val) :
    explicitCircuitEquiv N i =
      share N (rawIncToIncidence N ⟨i.val - m', by omega⟩) := by
  have hsum : finSumFinEquiv.symm i = Sum.inr ⟨i.val - m', by omega⟩ := by
    apply finSumFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    simp [finSumFinEquiv, Nat.add_sub_of_le hi]
  simp [explicitCircuitEquiv, share, hsum]

theorem explicitCircuitEquiv_side_iff {m' : ℕ} (N : FiniteMatroid m')
    (row col : Fin (m' + (rawIncList m' N.toRaw.2).length)) :
    explicitCircuitEquiv N col ∈ (circuitGraph N).side (explicitCircuitEquiv N row) ↔
      col ∈ (explicitCircuitGraph N).side row := by
  by_cases hrow : row.val < m'
  · rw [explicitCircuitEquiv_lt N row hrow, side_main]
    by_cases hcol : col.val < m'
    · rw [explicitCircuitEquiv_lt N col hcol]
      simp [explicitCircuitGraph, hrow, show ¬ m' ≤ col.val by omega]
    · have hcol_ge : m' ≤ col.val := Nat.le_of_not_lt hcol
      rw [explicitCircuitEquiv_ge N col hcol_ge, mem_bundle]
      simp only [explicitCircuitGraph, Finset.mem_filter, Finset.mem_univ, true_and,
        hrow, ↓reduceIte, hcol_ge, true_and]
      have hfst : ((rawIncToIncidence N ⟨col.val - m', by omega⟩).val.1).val =
          ((rawIncList m' N.toRaw.2).getD (col.val - m') (0, 0)).1 :=
        rawIncEquiv_fst N ⟨col.val - m', by omega⟩
      rw [Fin.ext_iff, hfst]
  · have hrow_ge : m' ≤ row.val := Nat.le_of_not_lt hrow
    let idxR : Fin (rawIncList m' N.toRaw.2).length := ⟨row.val - m', by omega⟩
    let p := rawIncToIncidence N idxR
    rw [explicitCircuitEquiv_ge N row hrow_ge, side_share]
    by_cases hcol : col.val < m'
    · rw [explicitCircuitEquiv_lt N col hcol]
      simp only [Finset.mem_union, siblings, Finset.mem_erase, main_not_mem_bundle, and_false,
        false_or, mem_mains, Finset.mem_erase]
      simp only [explicitCircuitGraph, Finset.mem_filter, Finset.mem_univ, true_and,
        hrow, hcol, ↓reduceIte]
      have hfst : (p.val.1).val = ((rawIncList m' N.toRaw.2).getD (row.val - m') (0, 0)).1 :=
        rawIncEquiv_fst N idxR
      have hsnd : (⟨col.val, hcol⟩ : Fin m') ∈ p.val.2 ↔
          ((rawIncList m' N.toRaw.2).getD (row.val - m') (0, 0)).2.testBit col.val = true :=
        rawIncEquiv_mem_snd N idxR ⟨col.val, hcol⟩
      rw [ne_eq, Fin.ext_iff, hfst, hsnd]
    · have hcol_ge : m' ≤ col.val := Nat.le_of_not_lt hcol
      let idxC : Fin (rawIncList m' N.toRaw.2).length := ⟨col.val - m', by omega⟩
      let q := rawIncToIncidence N idxC
      rw [explicitCircuitEquiv_ge N col hcol_ge]
      simp only [Finset.mem_union, mem_siblings, share_not_mem_mains, or_false]
      simp only [explicitCircuitGraph, Finset.mem_filter, Finset.mem_univ, true_and,
        hrow, hcol, ↓reduceIte]
      have hfstP : (p.val.1).val = ((rawIncList m' N.toRaw.2).getD (row.val - m') (0, 0)).1 :=
        rawIncEquiv_fst N idxR
      have hfstQ : (q.val.1).val = ((rawIncList m' N.toRaw.2).getD (col.val - m') (0, 0)).1 :=
        rawIncEquiv_fst N idxC
      have hne_iff : q ≠ p ↔ col.val ≠ row.val := by
        rw [ne_eq, (rawIncToIncidence N).injective.eq_iff, Fin.ext_iff]
        dsimp only [idxC, idxR]
        omega
      rw [hne_iff, Fin.ext_iff, hfstQ, hfstP]

theorem explicitCircuitGraph_asymptoticStorageRate {m' : ℕ} (N : FiniteMatroid m') :
    AsymptoticStorageRate (explicitCircuitGraph N) = AsymptoticStorageRate (circuitGraph N) :=
  asymptoticStorageRate_eq_of_finEquiv (explicitCircuitEquiv N) (explicitCircuitEquiv_side_iff N)

theorem explicitCircuitGraph_broadcastRate {m' : ℕ} (N : FiniteMatroid m') :
    BroadcastRate (explicitCircuitGraph N) = BroadcastRate (circuitGraph N) :=
  broadcastRate_eq_of_finEquiv (explicitCircuitEquiv N) (explicitCircuitEquiv_side_iff N)

theorem explicitCircuitGraph_zeroErrorBroadcastRate {m' : ℕ} (N : FiniteMatroid m') :
    ZeroErrorBroadcastRate (explicitCircuitGraph N) = ZeroErrorBroadcastRate (circuitGraph N) :=
  zeroErrorBroadcastRate_eq_of_finEquiv (explicitCircuitEquiv N) (explicitCircuitEquiv_side_iff N)

/-- Complete correctness specification of the primitive-recursive compiler
`rawMatroidToRawIndex : RawMatroid → RawIndex × ℕ` on **every** finite matroid `M`
(including matroids with loops, coloops, or empty core). -/
theorem rawMatroidToRawIndex_spec {m : ℕ} (M : FiniteMatroid m) :
    ∃ (v : ℕ) (I : IndexInstance v),
      0 < v ∧
      0 < (rawMatroidToRawIndex M.toRaw).2 ∧
      (rawMatroidToRawIndex M.toRaw).1 = I.toRaw ∧
      ((rawMatroidToRawIndex M.toRaw).2 : ℝ) ≤ BroadcastRate I ∧
      ((rawMatroidToRawIndex M.toRaw).2 : ℝ) ≤ ZeroErrorBroadcastRate I ∧
      (BroadcastRate I = ((rawMatroidToRawIndex M.toRaw).2 : ℝ) ↔ AlmostEntropic M) ∧
      (ZeroErrorBroadcastRate I = ((rawMatroidToRawIndex M.toRaw).2 : ℝ) ↔ AlmostEntropic M) := by
  by_cases hcore : M.core.Nonempty
  · let N := M.restrictCore
    have hN : N.Reduced := M.reduced_restrictCore hcore
    have hraw := rawMatroidToRawIndex_nonempty_core M hcore
    refine ⟨M.core.card + (rawIncList M.core.card N.toRaw.2).length,
      explicitCircuitGraph N, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Nat.add_pos_left hN.pos _
    · rw [hraw]; exact circuitK_pos N hN
    · rw [hraw]
    · rw [hraw, explicitCircuitGraph_broadcastRate]
      exact circuitK_le_broadcastRate N hN
    · rw [hraw, explicitCircuitGraph_zeroErrorBroadcastRate]
      exact circuitK_le_zeroErrorBroadcastRate N hN
    · rw [hraw, explicitCircuitGraph_broadcastRate]
      exact (beta_eq_k_iff_almostEntropic N hN).trans M.almostEntropic_iff_restrictCore.symm
    · rw [hraw, explicitCircuitGraph_zeroErrorBroadcastRate]
      exact (zeroErrorBeta_eq_k_iff_almostEntropic N hN).trans
        M.almostEntropic_iff_restrictCore.symm
  · have hempty : M.core = ∅ := Finset.not_nonempty_iff_eq_empty.mp hcore
    have hraw := rawMatroidToRawIndex_empty_core M hempty
    have hAE : AlmostEntropic M := M.almostEntropic_of_core_empty hempty
    refine ⟨1, trivialIndex, Nat.one_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hraw]; exact Nat.one_pos
    · rw [hraw]
    · rw [hraw, broadcastRate_trivialIndex]; norm_num
    · rw [hraw, zeroErrorBroadcastRate_trivialIndex]; norm_num
    · rw [hraw, broadcastRate_trivialIndex]; simp [hAE]
    · rw [hraw, zeroErrorBroadcastRate_trivialIndex]; simp [hAE]

/-- On a reduced matroid `M`, `rawMatroidToRawIndex M.toRaw` coincides directly with
`(explicitCircuitGraph M).toRaw` and `circuitK M`. -/
theorem rawMatroidToRawIndex_spec_reduced {m : ℕ} (M : FiniteMatroid m) (hM : M.Reduced) :
    rawMatroidToRawIndex M.toRaw = ((explicitCircuitGraph M).toRaw, circuitK M) ∧
    BroadcastRate (explicitCircuitGraph M) = BroadcastRate (circuitGraph M) ∧
    ZeroErrorBroadcastRate (explicitCircuitGraph M) = ZeroErrorBroadcastRate (circuitGraph M) := by
  have hcore_all : M.core = Finset.univ := by
    ext e
    simp only [FiniteMatroid.mem_core, Finset.mem_univ, iff_true]
    obtain ⟨C, hCmem, heC⟩ := hM.incident e
    have hC := (M.mem_circuits).mp hCmem
    have h2 := hM.size C hCmem
    refine ⟨?_, ?_⟩
    · intro hl
      exact M.not_mem_circuit_of_isLoop_of_two_le hl hC h2 heC
    · intro hc
      exact M.not_mem_circuit_of_isColoop hc hC heC
  have hcard : M.core.card = m := by simp [hcore_all]
  have hcoreEmb_val : ∀ j : Fin M.core.card, (M.coreEmb j).val = j.val := by
    have hlt : ∀ n (hn : n < M.core.card), n ≤ (M.coreEmb ⟨n, hn⟩).val := by
      intro n
      induction n with
      | zero => intro _; exact Nat.zero_le _
      | succ n ih =>
        intro hn
        have hprev := ih (Nat.lt_of_succ_lt hn)
        have hst : (M.coreEmb ⟨n, Nat.lt_of_succ_lt hn⟩).val < (M.coreEmb ⟨n + 1, hn⟩).val :=
          M.coreEmb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self n))
        omega
    intro j
    have hge : (M.coreEmb j).val ≤ j.val := by
      by_contra hgt
      push Not at hgt
      have hinj : Function.Injective (fun x : Fin M.core.card => (M.coreEmb x).val) :=
        fun _ _ h => M.coreEmb.injective (Fin.ext h)
      have hsub : (Finset.univ.filter fun x : Fin M.core.card => j ≤ x).image
          (fun x => (M.coreEmb x).val) ⊆ Finset.Ico (j.val + 1) m := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
        have hjx : j ≤ x := (Finset.mem_filter.mp hx).2
        have hle : (M.coreEmb j).val ≤ (M.coreEmb x).val := M.coreEmb.monotone hjx
        exact Finset.mem_Ico.mpr ⟨by omega, (M.coreEmb x).isLt⟩
      have hc1 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, Nat.card_Ico] at hc1
      have hc2 : (Finset.univ.filter fun x : Fin M.core.card => j ≤ x).card =
          M.core.card - j.val := by
        have hbij : (Finset.univ.filter fun x : Fin M.core.card => j ≤ x).card =
            (Finset.Ico j.val M.core.card).card := by
          refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
          · intro x hx
            exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hx).2, x.isLt⟩
          · intro x _ y _ h; exact Fin.ext h
          · intro n hn
            rcases Finset.mem_Ico.mp hn with ⟨hjn, hnm⟩
            exact ⟨⟨n, hnm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjn⟩, rfl⟩
        rw [hbij, Nat.card_Ico]
      rw [hc2] at hc1
      have hjlt : j.val < M.core.card := j.isLt
      omega
    exact le_antisymm hge (hlt j.val j.isLt)
  have hcoreL : rawCoreList m M.toRaw.2 = List.range m := by
    rw [rawCoreList_eq M]
    apply List.ext_getElem
    · simp [hcard]
    · intro i h1 h2
      simp only [List.getElem_ofFn, List.getElem_range]
      exact hcoreEmb_val ⟨i, by simpa using h1⟩
  have hrestrict : rawRestrictRanks M.toRaw.2 (List.range m) = M.toRaw.2 := by
    unfold rawRestrictRanks
    apply List.ext_getElem
    · simp [pow2_eq, FiniteMatroid.toRaw]
    · intro a h1 h2
      simp only [List.getElem_map, List.getElem_range]
      have ha : a < 2 ^ m := by simpa [pow2_eq] using h1
      have hlift : liftMask (List.range m) a = a := by
        rw [← hcoreL, liftMask_eq M a]
        have hmap : (maskToFinset M.core.card a).map M.coreEmb.toEmbedding = maskToFinset m a := by
          ext e
          simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, maskToFinset,
            Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩
            rwa [hcoreEmb_val i]
          · intro he
            let i : Fin M.core.card := ⟨e.val, hcard.symm ▸ e.isLt⟩
            exact ⟨i, he, Fin.ext (hcoreEmb_val i)⟩
        rw [hmap, finsetToMask_maskToFinset ha]
      rw [hlift, toRaw_getD M ha]
      simp [FiniteMatroid.toRaw, maskToFinset]
  have hm_ne : m ≠ 0 := hM.pos.ne'
  have hfull_lt : 2 ^ m - 1 < 2 ^ m := Nat.sub_lt (by positivity) (by norm_num)
  refine ⟨?_, explicitCircuitGraph_broadcastRate M, explicitCircuitGraph_zeroErrorBroadcastRate M⟩
  dsimp only [rawMatroidToRawIndex]
  have hm1 : M.toRaw.1 = m := rfl
  rw [hm1, hcoreL, List.length_range, hrestrict, rawCircuitIndex_eq_toRaw M, pow2_eq,
    toRaw_getD M hfull_lt, maskToFinset_full]
  simp only [hm_ne, ↓reduceIte, circuitK]

end ExplicitCircuitIso

/-! ## Section 4: Exact Threshold Undecidability Reductions -/

section ThresholdUndecidability

/-- **Stronger promise threshold undecidability (vanishing average error)**:
if almost-entropic recognition of finite matroids is undecidable, then no partial
computable algorithm can decide `β(I) = k` even promised `0 < k` and `k ≤ β(I)`
(allowing arbitrary divergence off the promise or on malformed inputs). -/
theorem promise_threshold_undecidable_of_almostEntropicUndecidable
    (hAE : AlmostEntropicUndecidable) : IndexPromiseThresholdUndecidable := by
  rintro ⟨d, hd, hdspec⟩
  apply hAE.not_partrec
  refine ⟨fun r => d (rawMatroidToRawIndex r).1 (rawMatroidToRawIndex r).2,
    hd.comp (Computable.fst.comp computable_rawMatroidToRawIndex).partrec
      (Computable.snd.comp computable_rawMatroidToRawIndex).partrec, fun {m} M => ?_⟩
  obtain ⟨v, I, _, hk_pos, hraw_eq, hk_le, _, hiff, _⟩ := rawMatroidToRawIndex_spec M
  dsimp only
  rw [hraw_eq]
  obtain ⟨b, hb, hbiff⟩ := hdspec I (rawMatroidToRawIndex M.toRaw).2 hk_pos hk_le
  exact ⟨b, hb, hbiff.trans hiff⟩

/-- **Stronger promise threshold undecidability (zero error)**:
exact zero-error broadcast-rate threshold undecidability from `AlmostEntropicUndecidable`. -/
theorem zeroError_promise_threshold_undecidable_of_almostEntropicUndecidable
    (hAE : AlmostEntropicUndecidable) : ZeroErrorIndexPromiseThresholdUndecidable := by
  rintro ⟨d, hd, hdspec⟩
  apply promise_threshold_undecidable_of_almostEntropicUndecidable hAE
  refine ⟨d, hd, fun {v} I k hk hkle => ?_⟩
  dsimp only at hkle ⊢
  rw [← zeroErrorBroadcastRate_eq_broadcastRate] at hkle ⊢
  exact hdspec I k hk hkle

/-- **Exact threshold undecidability (Main Result 1, vanishing average error)**:
`AlmostEntropicUndecidable → IndexThresholdUndecidable`. -/
theorem threshold_undecidable_of_almostEntropicUndecidable
    (hAE : AlmostEntropicUndecidable) : IndexThresholdUndecidable :=
  (promise_threshold_undecidable_of_almostEntropicUndecidable hAE).total

/-- **Exact threshold undecidability (Main Result 1, zero error)**:
`AlmostEntropicUndecidable → ZeroErrorIndexThresholdUndecidable`. -/
theorem zeroError_threshold_undecidable_of_almostEntropicUndecidable
    (hAE : AlmostEntropicUndecidable) : ZeroErrorIndexThresholdUndecidable :=
  (zeroError_promise_threshold_undecidable_of_almostEntropicUndecidable hAE).total

end ThresholdUndecidability

/-! ## Section 5: Kupavskii–Terekhov Numerical Frontier & Disjoint-Copy Fixed-Error Upgrade -/

section NumericalFrontier

/-- Existence of a partial computable halting procedure recognizing **all**
non-almost-entropic finite matroids (Kupavskii–Terekhov Conjecture 10.2). -/
def NonAlmostEntropicSemidecidable : Prop :=
  ∃ s : RawMatroid →. Unit, Partrec s ∧
    ∀ {m : ℕ} (M : FiniteMatroid m), (s M.toRaw).Dom ↔ ¬ AlmostEntropic M

/-- Same halting-procedure predicate restricted to reduced finite matroids. -/
def NonAlmostEntropicReducedSemidecidable : Prop :=
  ∃ s : RawMatroid →. Unit, Partrec s ∧
    ∀ {m : ℕ} (M : FiniteMatroid m), M.Reduced → ((s M.toRaw).Dom ↔ ¬ AlmostEntropic M)

private theorem primrec_decide_eq0 :
    Primrec (fun r : RawMatroid => decide ((rawCoreList r.1 r.2).length = 0)) := by
  have hp : PrimrecPred (fun r : RawMatroid => (rawCoreList r.1 r.2).length = 0) :=
    Primrec.eq.comp (Primrec.list_length.comp primrec₂_rawCoreList) (Primrec.const 0)
  exact (Primrec.ite hp (Primrec.const true) (Primrec.const false)).of_eq fun r => by
    by_cases h : (rawCoreList r.1 r.2).length = 0 <;> simp [h]

/-- Removing loops and coloops makes non-almost-entropic semidecidability on all finite
matroids equivalent to semidecidability on reduced finite matroids. -/
theorem nonAlmostEntropicSemidecidable_iff_reduced :
    NonAlmostEntropicSemidecidable ↔ NonAlmostEntropicReducedSemidecidable := by
  constructor
  · rintro ⟨s, hs, hspec⟩
    exact ⟨s, hs, fun M _ => hspec M⟩
  · rintro ⟨s, hs, hspec⟩
    let reduceRaw : RawMatroid → RawMatroid := fun r =>
      let coreL := rawCoreList r.1 r.2
      (coreL.length, rawRestrictRanks r.2 coreL)
    have hred_comp : Computable reduceRaw :=
      ((Primrec.list_length.comp primrec₂_rawCoreList).pair
        (primrec₂_rawRestrictRanks.comp Primrec.snd primrec₂_rawCoreList)).to_comp
    let sAll : RawMatroid →. Unit := fun r =>
      if (rawCoreList r.1 r.2).length = 0 then Part.none
      else s (reduceRaw r)
    have hsAll : Partrec sAll := by
      have hcond := Partrec.cond primrec_decide_eq0.to_comp.partrec
        Partrec.none (hs.comp hred_comp.partrec)
      exact hcond.of_eq fun r => by
        dsimp only [sAll]
        by_cases h0 : (rawCoreList r.1 r.2).length = 0 <;> simp [h0]
    refine ⟨sAll, hsAll, fun {m} M => ?_⟩
    dsimp only [sAll]
    have hm1 : M.toRaw.1 = m := rfl
    have hlen : (rawCoreList m M.toRaw.2).length = M.core.card := by
      rw [rawCoreList_eq M, List.length_ofFn]
    by_cases hcore : M.core.Nonempty
    · have hne : M.core.card ≠ 0 := Finset.card_ne_zero.mpr hcore
      have hred_eq : reduceRaw M.toRaw = M.restrictCore.toRaw := by
        dsimp only [reduceRaw]
        rw [hm1, hlen, rawRestrictRanks_eq M]
        rfl
      rw [hm1, hlen]
      simp only [hne, ↓reduceIte]
      rw [hred_eq, hspec M.restrictCore (M.reduced_restrictCore hcore),
        M.almostEntropic_iff_restrictCore]
    · have hempty : M.core = ∅ := Finset.not_nonempty_iff_eq_empty.mp hcore
      have h0 : M.core.card = 0 := by simp [hempty]
      rw [hm1, hlen, h0]
      simp [M.almostEntropic_of_core_empty hempty]

/-- **Section 6 Forward Direction (partial oracle)**: any partial computable dyadic
approximation scheme for `BroadcastRate` yields a partial computable halting procedure
recognizing exactly the non-almost-entropic finite matroids. -/
theorem nonAlmostEntropicSemidecidable_of_partrecDyadicOracle
    (h : ∃ f : RawIndex → ℕ →. ℕ, Partrec₂ f ∧
      ∀ {v : ℕ} (I : IndexInstance v) (n : ℕ),
        ∃ x ∈ f I.toRaw n, |(x : ℝ) / 2 ^ n - BroadcastRate I| ≤ 1 / 2 ^ n) :
    NonAlmostEntropicSemidecidable := by
  obtain ⟨f, hf, hfspec⟩ := h
  let step : RawMatroid → ℕ →. Bool := fun r n =>
    let p := rawMatroidToRawIndex r
    (f p.1 n).bind fun x => Part.some (decide (p.2 * pow2 n + 1 < x))
  have hstep : Partrec₂ step := by
    have hp : Computable (fun t : RawMatroid × ℕ => rawMatroidToRawIndex t.1) :=
      computable_rawMatroidToRawIndex.comp Computable.fst
    have hk : Computable (fun t : RawMatroid × ℕ => (rawMatroidToRawIndex t.1).2) :=
      Computable.snd.comp hp
    have hraw : Computable (fun t : RawMatroid × ℕ => (rawMatroidToRawIndex t.1).1) :=
      Computable.fst.comp hp
    have h2n : Computable (fun t : RawMatroid × ℕ => pow2 t.2) :=
      primrec_pow2.to_comp.comp Computable.snd
    have hlhs : Computable (fun t : RawMatroid × ℕ =>
        (rawMatroidToRawIndex t.1).2 * pow2 t.2 + 1) :=
      Primrec.succ.to_comp.comp (Primrec.nat_mul.to_comp.comp hk h2n)
    have hf_comp : Partrec (fun t : RawMatroid × ℕ => f (rawMatroidToRawIndex t.1).1 t.2) :=
      hf.comp hraw.partrec Computable.snd.partrec
    have hcmp : Computable (fun q : (RawMatroid × ℕ) × ℕ =>
        decide ((rawMatroidToRawIndex q.1.1).2 * pow2 q.1.2 + 1 < q.2)) :=
      Primrec.nat_lt.decide.to_comp.comp (hlhs.comp Computable.fst) Computable.snd
    exact (Partrec.bind hf_comp hcmp.partrec.to₂).to₂
  let search : RawMatroid →. Unit := fun r =>
    (Nat.rfind (step r)).bind fun _ => Part.some ()
  have hsearch : Partrec search :=
    Partrec.bind (Partrec.rfind hstep) (Computable.const ()).partrec.to₂
  refine ⟨search, hsearch, fun {m} M => ?_⟩
  obtain ⟨v, I, _, _, hraw_eq, hk_le, _, hiff, _⟩ := rawMatroidToRawIndex_spec M
  set k := (rawMatroidToRawIndex M.toRaw).2
  have hstep_dom : ∀ n : ℕ, (step M.toRaw n).Dom := fun n => by
    obtain ⟨x, hx, _⟩ := hfspec I n
    dsimp only [step]
    rw [hraw_eq, Part.bind_dom]
    exact ⟨Part.dom_iff_mem.mpr ⟨x, hx⟩, trivial⟩
  have hdom : (search M.toRaw).Dom ↔
      ∃ n : ℕ, ∃ x ∈ f I.toRaw n, k * 2 ^ n + 1 < x := by
    dsimp only [search]
    rw [Part.bind_dom, Nat.rfind_dom]
    constructor
    · rintro ⟨⟨n, hn, _⟩, _⟩
      dsimp only [step] at hn
      rw [hraw_eq, Part.mem_bind_iff] at hn
      obtain ⟨x, hx, hdec⟩ := hn
      rw [Part.mem_some_iff] at hdec
      exact ⟨n, x, hx, by simpa [k, pow2_eq] using of_decide_eq_true hdec.symm⟩
    · rintro ⟨n, x, hx, hlt⟩
      refine ⟨⟨n, ?_, fun {_} _ => hstep_dom _⟩, trivial⟩
      dsimp only [step]
      rw [hraw_eq, Part.mem_bind_iff]
      exact ⟨x, hx, by simp [k, pow2_eq, hlt]⟩
  rw [hdom]
  constructor
  · rintro ⟨n, x, hx, hlt⟩ hAE
    have hβk : BroadcastRate I = (k : ℝ) := hiff.mpr hAE
    obtain ⟨x', hx', happrox⟩ := hfspec I n
    have hxx : x = x' := Part.mem_unique hx hx'
    subst hxx
    rw [hβk] at happrox
    have hhi : (x : ℝ) / (2 : ℝ) ^ n ≤ (k : ℝ) + 1 / (2 : ℝ) ^ n := by
      linarith [(abs_le.mp happrox).2]
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hmul : (x : ℝ) ≤ (k : ℝ) * (2 : ℝ) ^ n + 1 := by
      have h1 := mul_le_mul_of_nonneg_right hhi h2n_pos.le
      field_simp at h1
      linarith
    have hlt_r : (k : ℝ) * (2 : ℝ) ^ n + 1 < (x : ℝ) := by exact_mod_cast hlt
    linarith
  · intro hnotAE
    have hne : BroadcastRate I ≠ (k : ℝ) := fun heq => hnotAE (hiff.mp heq)
    have hgt : (k : ℝ) < BroadcastRate I := lt_of_le_of_ne hk_le hne.symm
    set δ := BroadcastRate I - (k : ℝ)
    have hδ : 0 < δ := sub_pos.mpr hgt
    set n : ℕ := Nat.ceil (2 / δ) + 1
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have h2n_gt : 2 / δ < (2 : ℝ) ^ n := by
      have h1 : 2 / δ < (n : ℝ) := by
        have := Nat.le_ceil (2 / δ)
        push_cast [n]
        linarith
      have h2 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
      linarith
    have hinv_lt : (2 : ℝ) / (2 : ℝ) ^ n < δ := by
      rw [div_lt_iff₀ h2n_pos]
      have h1 := mul_lt_mul_of_pos_right h2n_gt hδ
      rw [div_mul_cancel₀ 2 hδ.ne'] at h1
      linarith
    obtain ⟨x, hx, happrox⟩ := hfspec I n
    have hlo : BroadcastRate I - 1 / (2 : ℝ) ^ n ≤ (x : ℝ) / (2 : ℝ) ^ n := by
      linarith [(abs_le.mp happrox).1]
    have hstrict : (k : ℝ) + 1 / (2 : ℝ) ^ n < (x : ℝ) / (2 : ℝ) ^ n := by
      have : (2 : ℝ) / (2 : ℝ) ^ n = 1 / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n := by ring
      dsimp only [δ] at hinv_lt
      linarith
    have hmul : (k : ℝ) * (2 : ℝ) ^ n + 1 < (x : ℝ) := by
      have h1 := mul_lt_mul_of_pos_right hstrict h2n_pos
      field_simp at h1
      linarith
    exact ⟨n, x, hx, by exact_mod_cast hmul⟩

/-- **Section 6 Forward Direction (total oracle)**: any computable dyadic approximation
scheme for `BroadcastRate` yields a partial computable halting procedure recognizing
exactly the non-almost-entropic finite matroids. -/
theorem nonAlmostEntropicSemidecidable_of_dyadicOracle
    (h : ∃ f : RawIndex → ℕ → ℕ, Computable₂ f ∧
      ∀ {v : ℕ} (I : IndexInstance v) (n : ℕ),
        |(f I.toRaw n : ℝ) / 2 ^ n - BroadcastRate I| ≤ 1 / 2 ^ n) :
    NonAlmostEntropicSemidecidable := by
  rcases h with ⟨f, hf, hfspec⟩
  refine nonAlmostEntropicSemidecidable_of_partrecDyadicOracle
    ⟨fun raw n => Part.some (f raw n), hf.partrec.to₂,
      fun I n => ⟨f I.toRaw n, Part.mem_some _, hfspec I n⟩⟩

/-- Zero-error counterpart of `nonAlmostEntropicSemidecidable_of_dyadicOracle`. -/
theorem nonAlmostEntropicSemidecidable_of_zeroErrorDyadicOracle
    (h : ∃ f : RawIndex → ℕ → ℕ, Computable₂ f ∧
      ∀ {v : ℕ} (I : IndexInstance v) (n : ℕ),
        |(f I.toRaw n : ℝ) / 2 ^ n - ZeroErrorBroadcastRate I| ≤ 1 / 2 ^ n) :
    NonAlmostEntropicSemidecidable := by
  apply nonAlmostEntropicSemidecidable_of_dyadicOracle
  rcases h with ⟨f, hf, hspec⟩
  exact ⟨f, hf, fun I n => by simpa [zeroErrorBroadcastRate_eq_broadcastRate] using hspec I n⟩

/-- Contrapositive (Section 6 frontier): if non-almost-entropicness of finite matroids is
not semidecidable (refuting Kupavskii–Terekhov Conjecture 10.2), then the asymptotic
single-unicast index-coding broadcast rate has NO computable dyadic approximation scheme. -/
theorem indexNumericalUncomputable_of_not_nonAlmostEntropicSemidecidable
    (h : ¬ NonAlmostEntropicSemidecidable) : IndexNumericalUncomputable :=
  fun horacle => h (nonAlmostEntropicSemidecidable_of_dyadicOracle horacle)

/-- Zero-error Section 6 frontier theorem. -/
theorem zeroError_indexNumericalUncomputable_of_not_nonAlmostEntropicSemidecidable
    (h : ¬ NonAlmostEntropicSemidecidable) : ZeroErrorIndexNumericalUncomputable :=
  fun horacle => h (nonAlmostEntropicSemidecidable_of_zeroErrorDyadicOracle horacle)

/-! ### Fixed-additive-error uncomputability upgrade via `disjointCopy` -/

/-- Signed rational estimate `(neg, num, den_pred)` representing `± num / (den_pred + 1)`. -/
abbrev RawEstimate := Bool × ℕ × ℕ

/-- Real value decoded from a `RawEstimate`. -/
noncomputable def estimateValue (q : RawEstimate) : ℝ :=
  let mag : ℝ := (q.2.1 : ℝ) / ((q.2.2 : ℝ) + 1)
  if q.1 then -mag else mag

/-- No computable algorithm approximates `β I` within ANY fixed additive error `ε > 0`. -/
def IndexFixedErrorUncomputableFor (β : ∀ {v : ℕ}, IndexInstance v → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ¬ ∃ f : RawIndex → RawEstimate, Computable f ∧
      ∀ {v : ℕ} (I : IndexInstance v), |estimateValue (f I.toRaw) - β I| ≤ ε

def IndexFixedErrorUncomputable : Prop := IndexFixedErrorUncomputableFor BroadcastRate
def ZeroErrorIndexFixedErrorUncomputable : Prop :=
  IndexFixedErrorUncomputableFor ZeroErrorBroadcastRate

private lemma abs_roundDiv_sub_le (a b : ℕ) (hb : 0 < b) :
    |(((2 * a + b) / (2 * b) : ℕ) : ℝ) - (a : ℝ) / (b : ℝ)| ≤ 1 / 2 := by
  have hb2 : 0 < 2 * b := by omega
  have hle_nat : 2 * b * ((2 * a + b) / (2 * b)) ≤ 2 * a + b :=
    Nat.mul_div_le (2 * a + b) (2 * b)
  have hlt_nat : 2 * a + b < 2 * b * ((2 * a + b) / (2 * b) + 1) := by
    have h := Nat.lt_div_mul_add (a := 2 * a + b) hb2
    linarith
  have hle_r : (2 : ℝ) * (b : ℝ) * (((2 * a + b) / (2 * b) : ℕ) : ℝ) ≤
      2 * (a : ℝ) + (b : ℝ) := by exact_mod_cast hle_nat
  have hlt_r : 2 * (a : ℝ) + (b : ℝ) <
      (2 : ℝ) * (b : ℝ) * ((((2 * a + b) / (2 * b) : ℕ) : ℝ) + 1) := by
    exact_mod_cast hlt_nat
  have hbr : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le]
    have h : (a : ℝ) ≤ ((((2 * a + b) / (2 * b) : ℕ) : ℝ) + 1 / 2) * (b : ℝ) := by linarith
    have h' := (div_le_iff₀ hbr).mpr h
    linarith
  · rw [sub_le_iff_le_add]
    have h : ((((2 * a + b) / (2 * b) : ℕ) : ℝ) - 1 / 2) * (b : ℝ) ≤ (a : ℝ) := by linarith
    have h' := (le_div_iff₀ hbr).mpr h
    linarith

private lemma clamped_estimate_error (q : RawEstimate) {target ε : ℝ}
    (ht : 0 ≤ target) (herr : |estimateValue q - target| ≤ ε) :
    |(if q.1 then (0 : ℝ) else (q.2.1 : ℝ) / ((q.2.2 : ℝ) + 1)) - target| ≤ ε := by
  cases hsign : q.1
  · simpa [estimateValue, hsign] using herr
  · simp only [estimateValue, hsign, ↓reduceIte] at herr ⊢
    have hx : 0 ≤ (q.2.1 : ℝ) / ((q.2.2 : ℝ) + 1) := by positivity
    rw [abs_le] at herr ⊢
    constructor <;> linarith

/-- Disjoint-copy amplification (`I^{⊕ r}`) upgrades `IndexNumericalUncomputable`
to fixed-additive-error uncomputability at EVERY `ε > 0`. -/
theorem fixedErrorUncomputable_of_numericalUncomputable
    (hnum : IndexNumericalUncomputable) : IndexFixedErrorUncomputable := by
  intro ε hε ⟨f, hf, hfspec⟩
  set K : ℕ := Nat.ceil (2 * ε) + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  have hK_ge : 2 * ε ≤ (K : ℝ) := by
    have := Nat.le_ceil (2 * ε)
    push_cast [K]
    linarith
  let g : RawIndex → ℕ → ℕ := fun raw n =>
    let q := f (rawDisjointCopy raw (K * pow2 n))
    if q.1 then 0 else (2 * q.2.1 + K * (q.2.2 + 1)) / (2 * (K * (q.2.2 + 1)))
  have hg_comp : Computable₂ g := by
    have hk2 : Computable (fun t : RawIndex × ℕ => K * pow2 t.2) :=
      Primrec.nat_mul.to_comp.comp (Computable.const K) (primrec_pow2.to_comp.comp Computable.snd)
    have hq : Computable (fun t : RawIndex × ℕ => f (rawDisjointCopy t.1 (K * pow2 t.2))) :=
      hf.comp (computable₂_rawDisjointCopy.comp Computable.fst hk2)
    have hq1 := Computable.fst.comp hq
    have hqa := Computable.fst.comp (Computable.snd.comp hq)
    have hqb := Primrec.succ.to_comp.comp (Computable.snd.comp (Computable.snd.comp hq))
    have hKb := Primrec.nat_mul.to_comp.comp (Computable.const K) hqb
    have hnum_c := Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) hqa) hKb
    have hden_c := Primrec.nat_mul.to_comp.comp (Computable.const 2) hKb
    have hdiv_c := Primrec.nat_div.to_comp.comp hnum_c hden_c
    have hite := Computable.cond hq1 (Computable.const 0) hdiv_c
    have hg' : Computable (fun t : RawIndex × ℕ => g t.1 t.2) :=
      hite.of_eq fun t => by
        dsimp only [g]
        cases (f (rawDisjointCopy t.1 (K * pow2 t.2))).1 <;> simp
    exact hg'.to₂
  apply hnum
  refine ⟨g, hg_comp, fun {v} I n => ?_⟩
  set r : ℕ := K * 2 ^ n
  have hraw_eq : rawDisjointCopy I.toRaw (K * pow2 n) = (disjointCopy I r).toRaw := by
    rw [pow2_eq, rawDisjointCopy_toRaw]
  set q := f (rawDisjointCopy I.toRaw (K * pow2 n))
  have herr_q : |estimateValue q - (r : ℝ) * BroadcastRate I| ≤ ε := by
    have h := hfspec (disjointCopy I r)
    dsimp only at h
    rwa [← hraw_eq, broadcastRate_disjointCopy] at h
  have hβ_nn : 0 ≤ BroadcastRate I := by
    by_cases hv : v = 0
    · subst hv; simp [broadcastRate_zero]
    · exact zero_le_one.trans (broadcastRate_ge_one I (Nat.pos_of_ne_zero hv))
  have htarget_nn : 0 ≤ (r : ℝ) * BroadcastRate I := mul_nonneg (Nat.cast_nonneg _) hβ_nn
  have hclamp := clamped_estimate_error q htarget_nn herr_q
  set u : ℝ := if q.1 then 0 else (q.2.1 : ℝ) / ((q.2.2 : ℝ) + 1)
  have hK_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have h2n_r : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hdivK : |u / (K : ℝ) - (2 : ℝ) ^ n * BroadcastRate I| ≤ 1 / 2 := by
    have heq : u / (K : ℝ) - (2 : ℝ) ^ n * BroadcastRate I =
        (u - (r : ℝ) * BroadcastRate I) / (K : ℝ) := by
      dsimp only [r]
      push_cast
      field_simp
    rw [heq, abs_div, abs_of_pos hK_r, div_le_iff₀ hK_r]
    linarith
  have hround : |(g I.toRaw n : ℝ) - u / (K : ℝ)| ≤ 1 / 2 := by
    dsimp only [g, u]
    cases hsign : q.1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hKb_pos : 0 < K * (q.2.2 + 1) := Nat.mul_pos hK_pos (Nat.succ_pos _)
      have h := abs_roundDiv_sub_le q.2.1 (K * (q.2.2 + 1)) hKb_pos
      have hrew : (q.2.1 : ℝ) / ((K * (q.2.2 + 1) : ℕ) : ℝ) =
          (q.2.1 : ℝ) / ((q.2.2 : ℝ) + 1) / (K : ℝ) := by
        push_cast
        field_simp
      rwa [hrew] at h
    · simp
  have htri : |(g I.toRaw n : ℝ) - (2 : ℝ) ^ n * BroadcastRate I| ≤ 1 := by
    calc |(g I.toRaw n : ℝ) - (2 : ℝ) ^ n * BroadcastRate I|
        = |((g I.toRaw n : ℝ) - u / (K : ℝ)) +
            (u / (K : ℝ) - (2 : ℝ) ^ n * BroadcastRate I)| := by ring_nf
      _ ≤ |(g I.toRaw n : ℝ) - u / (K : ℝ)| +
            |u / (K : ℝ) - (2 : ℝ) ^ n * BroadcastRate I| := abs_add_le _ _
      _ ≤ 1 / 2 + 1 / 2 := add_le_add hround hdivK
      _ = 1 := by norm_num
  have hrew2 : (g I.toRaw n : ℝ) / (2 : ℝ) ^ n - BroadcastRate I =
      ((g I.toRaw n : ℝ) - (2 : ℝ) ^ n * BroadcastRate I) / (2 : ℝ) ^ n := by
    field_simp
  rw [hrew2, abs_div, abs_of_pos h2n_r]
  exact div_le_div_of_nonneg_right htri h2n_r.le

/-- Zero-error counterpart of `fixedErrorUncomputable_of_numericalUncomputable`. -/
theorem zeroError_fixedErrorUncomputable_of_numericalUncomputable
    (hnum : ZeroErrorIndexNumericalUncomputable) : ZeroErrorIndexFixedErrorUncomputable := by
  intro ε hε ⟨f, hf, hfspec⟩
  apply fixedErrorUncomputable_of_numericalUncomputable
  · rintro ⟨g, hg, hgspec⟩
    exact hnum ⟨g, hg, fun I n => by simpa [zeroErrorBroadcastRate_eq_broadcastRate] using hgspec I n⟩
  · exact hε
  · exact ⟨f, hf, fun I => by simpa [zeroErrorBroadcastRate_eq_broadcastRate] using hfspec I⟩

theorem indexFixedErrorUncomputable_of_not_nonAlmostEntropicSemidecidable
    (h : ¬ NonAlmostEntropicSemidecidable) : IndexFixedErrorUncomputable :=
  fixedErrorUncomputable_of_numericalUncomputable
    (indexNumericalUncomputable_of_not_nonAlmostEntropicSemidecidable h)

theorem zeroError_indexFixedErrorUncomputable_of_not_nonAlmostEntropicSemidecidable
    (h : ¬ NonAlmostEntropicSemidecidable) : ZeroErrorIndexFixedErrorUncomputable :=
  zeroError_fixedErrorUncomputable_of_numericalUncomputable
    (zeroError_indexNumericalUncomputable_of_not_nonAlmostEntropicSemidecidable h)

/-- Converse of `fixedErrorUncomputable_of_numericalUncomputable`: any computable dyadic
approximation scheme yields a computable `ε`-approximator for every `ε > 0`. -/
theorem numericalUncomputable_of_fixedErrorUncomputable
    (hfix : IndexFixedErrorUncomputable) : IndexNumericalUncomputable := by
  rintro ⟨f, hf, hfspec⟩
  apply hfix 1 zero_lt_one
  refine ⟨fun raw => (false, f raw 0, 0),
    Computable.pair (Computable.const false)
      (Computable.pair (hf.comp Computable.id (Computable.const 0)) (Computable.const 0)),
    fun {v} I => ?_⟩
  simpa [estimateValue] using hfspec I 0

theorem zeroError_numericalUncomputable_of_fixedErrorUncomputable
    (hfix : ZeroErrorIndexFixedErrorUncomputable) : ZeroErrorIndexNumericalUncomputable := by
  rintro ⟨f, hf, hfspec⟩
  apply hfix 1 zero_lt_one
  refine ⟨fun raw => (false, f raw 0, 0),
    Computable.pair (Computable.const false)
      (Computable.pair (hf.comp Computable.id (Computable.const 0)) (Computable.const 0)),
    fun {v} I => ?_⟩
  simpa [estimateValue] using hfspec I 0

/-- Exact equivalence between dyadic-scheme and fixed-additive-error uncomputability
(vanishing average error). -/
theorem indexNumericalUncomputable_iff_fixedErrorUncomputable :
    IndexNumericalUncomputable ↔ IndexFixedErrorUncomputable :=
  ⟨fixedErrorUncomputable_of_numericalUncomputable,
    numericalUncomputable_of_fixedErrorUncomputable⟩

/-- Exact equivalence between dyadic-scheme and fixed-additive-error uncomputability
(zero error). -/
theorem zeroError_indexNumericalUncomputable_iff_fixedErrorUncomputable :
    ZeroErrorIndexNumericalUncomputable ↔ ZeroErrorIndexFixedErrorUncomputable :=
  ⟨zeroError_fixedErrorUncomputable_of_numericalUncomputable,
    zeroError_numericalUncomputable_of_fixedErrorUncomputable⟩

/-- Partial fixed-error strengthening: `IndexNumericalUncomputable` rules out even
partial computable fixed-error estimators halting on all valid `I.toRaw`. -/
theorem not_partrec_fixedError_of_numericalUncomputable
    (hnum : IndexNumericalUncomputable) {ε : ℝ} (_hε : 0 < ε) :
    ¬ ∃ f : RawIndex →. RawEstimate, Partrec f ∧
      ∀ {v : ℕ} (I : IndexInstance v), ∃ q ∈ f I.toRaw,
        |estimateValue q - BroadcastRate I| ≤ ε := by
  rintro ⟨f, hf, hfspec⟩
  set K : ℕ := Nat.ceil (2 * ε) + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  have hK_ge : 2 * ε ≤ (K : ℝ) := by
    have := Nat.le_ceil (2 * ε)
    push_cast [K]
    linarith
  let post : RawEstimate → ℕ := fun q =>
    if q.1 then 0 else (2 * q.2.1 + K * (q.2.2 + 1)) / (2 * (K * (q.2.2 + 1)))
  have hpost : Computable post := by
    have hq1 : Computable (fun q : RawEstimate => q.1) := Computable.fst
    have hqa : Computable (fun q : RawEstimate => q.2.1) := Computable.fst.comp Computable.snd
    have hqb : Computable (fun q : RawEstimate => q.2.2 + 1) :=
      Primrec.succ.to_comp.comp (Computable.snd.comp Computable.snd)
    have hKb : Computable (fun q : RawEstimate => K * (q.2.2 + 1)) :=
      Primrec.nat_mul.to_comp.comp (Computable.const K) hqb
    have hnum_c := Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) hqa) hKb
    have hden_c := Primrec.nat_mul.to_comp.comp (Computable.const 2) hKb
    have hdiv_c := Primrec.nat_div.to_comp.comp hnum_c hden_c
    exact (Computable.cond hq1 (Computable.const 0) hdiv_c).of_eq fun q => by
      dsimp only [post]; cases q.1 <;> simp
  let g : RawIndex → ℕ →. ℕ := fun raw n =>
    (f (rawDisjointCopy raw (K * pow2 n))).map post
  have hg_partrec : Partrec₂ g := by
    have hk2 : Computable (fun t : RawIndex × ℕ => K * pow2 t.2) :=
      Primrec.nat_mul.to_comp.comp (Computable.const K) (primrec_pow2.to_comp.comp Computable.snd)
    have harg : Computable (fun t : RawIndex × ℕ => rawDisjointCopy t.1 (K * pow2 t.2)) :=
      computable₂_rawDisjointCopy.comp Computable.fst hk2
    have hpost₂ : Computable₂ (fun (_ : RawIndex × ℕ) (q : RawEstimate) => post q) :=
      (hpost.comp Computable.snd).to₂
    exact (Partrec.map (hf.comp harg.partrec) hpost₂).to₂
  apply hnum.not_partrec
  refine ⟨g, hg_partrec, fun {v} I n => ?_⟩
  set r : ℕ := K * 2 ^ n
  have hraw_eq : rawDisjointCopy I.toRaw (K * pow2 n) = (disjointCopy I r).toRaw := by
    rw [pow2_eq, rawDisjointCopy_toRaw]
  obtain ⟨q, hq_mem, hq_err⟩ := hfspec (disjointCopy I r)
  have hq_mem' : q ∈ f (rawDisjointCopy I.toRaw (K * pow2 n)) := hraw_eq.symm ▸ hq_mem
  refine ⟨post q, Part.mem_map post hq_mem', ?_⟩
  have herr_q : |estimateValue q - (r : ℝ) * BroadcastRate I| ≤ ε := by
    rwa [broadcastRate_disjointCopy] at hq_err
  have hβ_nn : 0 ≤ BroadcastRate I := by
    by_cases hv : v = 0
    · subst hv; simp [broadcastRate_zero]
    · exact zero_le_one.trans (broadcastRate_ge_one I (Nat.pos_of_ne_zero hv))
  have hclamp := clamped_estimate_error q (mul_nonneg (Nat.cast_nonneg _) hβ_nn) herr_q
  set u : ℝ := if q.1 then 0 else (q.2.1 : ℝ) / ((q.2.2 : ℝ) + 1)
  have hK_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have h2n_r : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hdivK : |u / (K : ℝ) - (2 : ℝ) ^ n * BroadcastRate I| ≤ 1 / 2 := by
    have heq : u / (K : ℝ) - (2 : ℝ) ^ n * BroadcastRate I =
        (u - (r : ℝ) * BroadcastRate I) / (K : ℝ) := by
      dsimp only [r]; push_cast; field_simp
    rw [heq, abs_div, abs_of_pos hK_r, div_le_iff₀ hK_r]
    linarith
  have hround : |(post q : ℝ) - u / (K : ℝ)| ≤ 1 / 2 := by
    dsimp only [post, u]
    cases hsign : q.1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hKb_pos : 0 < K * (q.2.2 + 1) := Nat.mul_pos hK_pos (Nat.succ_pos _)
      have h := abs_roundDiv_sub_le q.2.1 (K * (q.2.2 + 1)) hKb_pos
      have hrew : (q.2.1 : ℝ) / ((K * (q.2.2 + 1) : ℕ) : ℝ) =
          (q.2.1 : ℝ) / ((q.2.2 : ℝ) + 1) / (K : ℝ) := by
        push_cast; field_simp
      rwa [hrew] at h
    · simp
  have htri : |(post q : ℝ) - (2 : ℝ) ^ n * BroadcastRate I| ≤ 1 := by
    calc |(post q : ℝ) - (2 : ℝ) ^ n * BroadcastRate I|
        = |((post q : ℝ) - u / (K : ℝ)) + (u / (K : ℝ) - (2 : ℝ) ^ n * BroadcastRate I)| := by
          ring_nf
      _ ≤ |(post q : ℝ) - u / (K : ℝ)| + |u / (K : ℝ) - (2 : ℝ) ^ n * BroadcastRate I| :=
          abs_add_le _ _
      _ ≤ 1 / 2 + 1 / 2 := add_le_add hround hdivK
      _ = 1 := by norm_num
  have hrew2 : (post q : ℝ) / (2 : ℝ) ^ n - BroadcastRate I =
      ((post q : ℝ) - (2 : ℝ) ^ n * BroadcastRate I) / (2 : ℝ) ^ n := by
    field_simp
  rw [hrew2, abs_div, abs_of_pos h2n_r]
  exact div_le_div_of_nonneg_right htri h2n_r.le

theorem zeroError_not_partrec_fixedError_of_numericalUncomputable
    (hnum : ZeroErrorIndexNumericalUncomputable) {ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ f : RawIndex →. RawEstimate, Partrec f ∧
      ∀ {v : ℕ} (I : IndexInstance v), ∃ q ∈ f I.toRaw,
        |estimateValue q - ZeroErrorBroadcastRate I| ≤ ε := by
  have hnum' : IndexNumericalUncomputable := by
    rintro ⟨g, hg, hgspec⟩
    exact hnum ⟨g, hg, fun I n => by simpa [zeroErrorBroadcastRate_eq_broadcastRate] using hgspec I n⟩
  rintro ⟨f, hf, hfspec⟩
  exact not_partrec_fixedError_of_numericalUncomputable hnum' hε
    ⟨f, hf, fun I => by simpa [zeroErrorBroadcastRate_eq_broadcastRate] using hfspec I⟩

/-! ### Section 6 Forward Direction via Symmetric Capacity `1 / β` -/

/-- Any (partial) computable dyadic approximation scheme for `SymmetricIndexCapacity`
(`1 / β`) on nonempty instances directly yields a halting procedure recognizing all
non-almost-entropic finite matroids (Section 6: inverting the symmetric rate). -/
theorem nonAlmostEntropicSemidecidable_of_partrecSymmetricCapacityOracle
    (h : ∃ f : RawIndex → ℕ →. ℕ, Partrec₂ f ∧
      ∀ {v : ℕ} (I : IndexInstance v), 0 < v → ∀ n : ℕ,
        ∃ x ∈ f I.toRaw n, |(x : ℝ) / 2 ^ n - SymmetricIndexCapacity I| ≤ 1 / 2 ^ n) :
    NonAlmostEntropicSemidecidable := by
  obtain ⟨f, hf, hfspec⟩ := h
  let step : RawMatroid → ℕ →. Bool := fun r n =>
    let p := rawMatroidToRawIndex r
    (f p.1 n).bind fun x => Part.some (decide (p.2 * (x + 1) < pow2 n))
  have hstep : Partrec₂ step := by
    have hp : Computable (fun t : RawMatroid × ℕ => rawMatroidToRawIndex t.1) :=
      computable_rawMatroidToRawIndex.comp Computable.fst
    have hk : Computable (fun t : RawMatroid × ℕ => (rawMatroidToRawIndex t.1).2) :=
      Computable.snd.comp hp
    have hraw : Computable (fun t : RawMatroid × ℕ => (rawMatroidToRawIndex t.1).1) :=
      Computable.fst.comp hp
    have h2n : Computable (fun t : RawMatroid × ℕ => pow2 t.2) :=
      primrec_pow2.to_comp.comp Computable.snd
    have hf_comp : Partrec (fun t : RawMatroid × ℕ => f (rawMatroidToRawIndex t.1).1 t.2) :=
      hf.comp hraw.partrec Computable.snd.partrec
    have hlhs : Computable (fun q : (RawMatroid × ℕ) × ℕ =>
        (rawMatroidToRawIndex q.1.1).2 * (q.2 + 1)) :=
      Primrec.nat_mul.to_comp.comp (hk.comp Computable.fst)
        (Primrec.succ.to_comp.comp Computable.snd)
    have hcmp : Computable (fun q : (RawMatroid × ℕ) × ℕ =>
        decide ((rawMatroidToRawIndex q.1.1).2 * (q.2 + 1) < pow2 q.1.2)) :=
      Primrec.nat_lt.decide.to_comp.comp hlhs (h2n.comp Computable.fst)
    exact (Partrec.bind hf_comp hcmp.partrec.to₂).to₂
  let search : RawMatroid →. Unit := fun r =>
    (Nat.rfind (step r)).bind fun _ => Part.some ()
  have hsearch : Partrec search :=
    Partrec.bind (Partrec.rfind hstep) (Computable.const ()).partrec.to₂
  refine ⟨search, hsearch, fun {m} M => ?_⟩
  obtain ⟨v, I, hv_pos, hk_pos, hraw_eq, hk_le, _, hiff, _⟩ := rawMatroidToRawIndex_spec M
  set k := (rawMatroidToRawIndex M.toRaw).2
  have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hβ_pos : (0 : ℝ) < BroadcastRate I := lt_of_lt_of_le hk_r hk_le
  have hstep_dom : ∀ n : ℕ, (step M.toRaw n).Dom := fun n => by
    obtain ⟨x, hx, _⟩ := hfspec I hv_pos n
    dsimp only [step]
    rw [hraw_eq, Part.bind_dom]
    exact ⟨Part.dom_iff_mem.mpr ⟨x, hx⟩, trivial⟩
  have hdom : (search M.toRaw).Dom ↔
      ∃ n : ℕ, ∃ x ∈ f I.toRaw n, k * (x + 1) < 2 ^ n := by
    dsimp only [search]
    rw [Part.bind_dom, Nat.rfind_dom]
    constructor
    · rintro ⟨⟨n, hn, _⟩, _⟩
      dsimp only [step] at hn
      rw [hraw_eq, Part.mem_bind_iff] at hn
      obtain ⟨x, hx, hdec⟩ := hn
      rw [Part.mem_some_iff] at hdec
      exact ⟨n, x, hx, by simpa [k, pow2_eq] using of_decide_eq_true hdec.symm⟩
    · rintro ⟨n, x, hx, hlt⟩
      refine ⟨⟨n, ?_, fun {_} _ => hstep_dom _⟩, trivial⟩
      dsimp only [step]
      rw [hraw_eq, Part.mem_bind_iff]
      exact ⟨x, hx, by simp [k, pow2_eq, hlt]⟩
  rw [hdom]
  constructor
  · rintro ⟨n, x, hx, hlt⟩ hAE
    have hβk : BroadcastRate I = (k : ℝ) := hiff.mpr hAE
    obtain ⟨x', hx', happrox⟩ := hfspec I hv_pos n
    have hxx : x = x' := Part.mem_unique hx hx'
    subst hxx
    rw [SymmetricIndexCapacity, hβk] at happrox
    have hlo : (k : ℝ)⁻¹ - 1 / (2 : ℝ) ^ n ≤ (x : ℝ) / (2 : ℝ) ^ n := by
      linarith [(abs_le.mp happrox).1]
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hmul : (2 : ℝ) ^ n ≤ (k : ℝ) * ((x : ℝ) + 1) := by
      have h1 : (k : ℝ)⁻¹ ≤ ((x : ℝ) + 1) / (2 : ℝ) ^ n := by
        rw [add_div]; linarith
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hk_r.le) h2n_pos.le
      rw [mul_inv_cancel₀ hk_r.ne', one_mul, mul_div_assoc',
        div_mul_cancel₀ _ h2n_pos.ne'] at h2
      exact h2
    have hlt_r : (k : ℝ) * ((x : ℝ) + 1) < (2 : ℝ) ^ n := by exact_mod_cast hlt
    linarith
  · intro hnotAE
    have hne : BroadcastRate I ≠ (k : ℝ) := fun heq => hnotAE (hiff.mp heq)
    have hgt : (k : ℝ) < BroadcastRate I := lt_of_le_of_ne hk_le hne.symm
    have hinv_lt : SymmetricIndexCapacity I < (k : ℝ)⁻¹ :=
      (inv_lt_inv₀ hβ_pos hk_r).mpr hgt
    set δ := (k : ℝ)⁻¹ - SymmetricIndexCapacity I
    have hδ : 0 < δ := sub_pos.mpr hinv_lt
    set n : ℕ := Nat.ceil (2 / δ) + 1
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have h2n_gt : 2 / δ < (2 : ℝ) ^ n := by
      have h1 : 2 / δ < (n : ℝ) := by
        have := Nat.le_ceil (2 / δ)
        push_cast [n]
        linarith
      have h2 : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
      linarith
    have hgap : (2 : ℝ) / (2 : ℝ) ^ n < δ := by
      rw [div_lt_iff₀ h2n_pos]
      have h1 := mul_lt_mul_of_pos_right h2n_gt hδ
      rw [div_mul_cancel₀ 2 hδ.ne'] at h1
      linarith
    obtain ⟨x, hx, happrox⟩ := hfspec I hv_pos n
    have hhi : (x : ℝ) / (2 : ℝ) ^ n ≤ SymmetricIndexCapacity I + 1 / (2 : ℝ) ^ n := by
      linarith [(abs_le.mp happrox).2]
    have hstrict : ((x : ℝ) + 1) / (2 : ℝ) ^ n < (k : ℝ)⁻¹ := by
      have h2split : (2 : ℝ) / (2 : ℝ) ^ n = 1 / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n := by ring
      rw [add_div]
      dsimp only [δ] at hgap
      linarith
    have hmul : (k : ℝ) * ((x : ℝ) + 1) < (2 : ℝ) ^ n := by
      have h1 := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hstrict hk_r) h2n_pos
      rw [mul_inv_cancel₀ hk_r.ne', one_mul, mul_div_assoc',
        div_mul_cancel₀ _ h2n_pos.ne'] at h1
      exact h1
    exact ⟨n, x, hx, by exact_mod_cast hmul⟩

theorem nonAlmostEntropicSemidecidable_of_symmetricCapacityOracle
    (h : ∃ f : RawIndex → ℕ → ℕ, Computable₂ f ∧
      ∀ {v : ℕ} (I : IndexInstance v), 0 < v → ∀ n : ℕ,
        |(f I.toRaw n : ℝ) / 2 ^ n - SymmetricIndexCapacity I| ≤ 1 / 2 ^ n) :
    NonAlmostEntropicSemidecidable := by
  rcases h with ⟨f, hf, hfspec⟩
  exact nonAlmostEntropicSemidecidable_of_partrecSymmetricCapacityOracle
    ⟨fun raw n => Part.some (f raw n), hf.partrec.to₂,
      fun I hv n => ⟨f I.toRaw n, Part.mem_some _, hfspec I hv n⟩⟩

theorem nonAlmostEntropicSemidecidable_of_zeroErrorSymmetricCapacityOracle
    (h : ∃ f : RawIndex → ℕ → ℕ, Computable₂ f ∧
      ∀ {v : ℕ} (I : IndexInstance v), 0 < v → ∀ n : ℕ,
        |(f I.toRaw n : ℝ) / 2 ^ n - ZeroErrorSymmetricIndexCapacity I| ≤ 1 / 2 ^ n) :
    NonAlmostEntropicSemidecidable := by
  apply nonAlmostEntropicSemidecidable_of_symmetricCapacityOracle
  rcases h with ⟨f, hf, hfspec⟩
  exact ⟨f, hf, fun I hv n => by simpa [zeroErrorSymmetricIndexCapacity_eq] using hfspec I hv n⟩

/-- Uniform numerical uncomputability of `SymmetricIndexCapacity` (`1 / β`) on nonempty
index-coding instances (`0 < v`). -/
def IndexSymmetricCapacityNumericalUncomputable : Prop :=
  ¬ ∃ f : RawIndex → ℕ → ℕ, Computable₂ f ∧
    ∀ {v : ℕ} (I : IndexInstance v), 0 < v → ∀ n : ℕ,
      |(f I.toRaw n : ℝ) / 2 ^ n - SymmetricIndexCapacity I| ≤ 1 / 2 ^ n

/-- Zero-error counterpart of `IndexSymmetricCapacityNumericalUncomputable`. -/
def ZeroErrorIndexSymmetricCapacityNumericalUncomputable : Prop :=
  ¬ ∃ f : RawIndex → ℕ → ℕ, Computable₂ f ∧
    ∀ {v : ℕ} (I : IndexInstance v), 0 < v → ∀ n : ℕ,
      |(f I.toRaw n : ℝ) / 2 ^ n - ZeroErrorSymmetricIndexCapacity I| ≤ 1 / 2 ^ n

/-- Unconditional equivalence of numerical uncomputability for `BroadcastRate` and
`SymmetricIndexCapacity` (`1 / β`): on `0 < v`, `β ∈ [1, v]` makes reciprocal inversion
`1`-Lipschitz forward and `v^2`-Lipschitz backward. -/
theorem indexNumericalUncomputable_iff_symmetricCapacityNumericalUncomputable :
    IndexNumericalUncomputable ↔ IndexSymmetricCapacityNumericalUncomputable := by
  constructor
  · rintro hnum ⟨f, hf, hfspec⟩
    let g : RawIndex → ℕ → ℕ := fun raw n =>
      let m := n + 2 * raw.1 + 1
      let y := pow2 m + (raw.1 * f raw m - pow2 m)
      (2 * (pow2 n * (raw.1 * pow2 m)) + y) / (2 * y)
    have hg : Computable₂ g := by
      have hv : Computable (fun t : RawIndex × ℕ => t.1.1) :=
        Computable.fst.comp Computable.fst
      have hm : Computable (fun t : RawIndex × ℕ => t.2 + 2 * t.1.1 + 1) :=
        Primrec.succ.to_comp.comp
          (Primrec.nat_add.to_comp.comp Computable.snd
            (Primrec.nat_mul.to_comp.comp (Computable.const 2) hv))
      have h2m : Computable (fun t : RawIndex × ℕ => pow2 (t.2 + 2 * t.1.1 + 1)) :=
        primrec_pow2.to_comp.comp hm
      have h2n : Computable (fun t : RawIndex × ℕ => pow2 t.2) :=
        primrec_pow2.to_comp.comp Computable.snd
      have hvf : Computable (fun t : RawIndex × ℕ => t.1.1 * f t.1 (t.2 + 2 * t.1.1 + 1)) :=
        Primrec.nat_mul.to_comp.comp hv (hf.comp Computable.fst hm)
      have hy : Computable (fun t : RawIndex × ℕ =>
          pow2 (t.2 + 2 * t.1.1 + 1) +
            (t.1.1 * f t.1 (t.2 + 2 * t.1.1 + 1) - pow2 (t.2 + 2 * t.1.1 + 1))) :=
        Primrec.nat_add.to_comp.comp h2m (Primrec.nat_sub.to_comp.comp hvf h2m)
      have hnum_c := Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 2)
          (Primrec.nat_mul.to_comp.comp h2n (Primrec.nat_mul.to_comp.comp hv h2m))) hy
      have hden_c := Primrec.nat_mul.to_comp.comp (Computable.const 2) hy
      exact (Primrec.nat_div.to_comp.comp hnum_c hden_c).to₂
    apply hnum
    refine ⟨g, hg, fun {v} I n => ?_⟩
    by_cases hv : v = 0
    · subst hv
      have hg0 : g I.toRaw n = 0 := by
        dsimp only [g]
        change (2 * (pow2 n * (0 * pow2 (n + 2 * 0 + 1))) +
            (pow2 (n + 2 * 0 + 1) + (0 * f I.toRaw (n + 2 * 0 + 1) - pow2 (n + 2 * 0 + 1)))) /
          (2 * (pow2 (n + 2 * 0 + 1) +
            (0 * f I.toRaw (n + 2 * 0 + 1) - pow2 (n + 2 * 0 + 1)))) = 0
        have hp : 0 < pow2 (n + 2 * 0 + 1) := by rw [pow2_eq]; positivity
        exact Nat.div_eq_of_lt (by omega)
      dsimp only
      rw [hg0, broadcastRate_zero]
      simp only [Nat.cast_zero, zero_div, sub_zero, abs_zero]
      positivity
    · have hv_pos : 0 < v := Nat.pos_of_ne_zero hv
      have hvr : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv_pos
      set m : ℕ := n + 2 * v + 1
      set d : ℕ := f I.toRaw m
      set y : ℕ := pow2 m + (v * d - pow2 m)
      have hraw1 : I.toRaw.1 = v := rfl
      have hy_ge : 2 ^ m ≤ y := by
        dsimp only [y]; rw [pow2_eq]; omega
      have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_ge
      have hy_r : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr hy_pos
      have h2m_r : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have h2n_r : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hβ_ge1 : (1 : ℝ) ≤ BroadcastRate I := broadcastRate_ge_one I hv_pos
      have hβ_pos : (0 : ℝ) < BroadcastRate I := lt_of_lt_of_le zero_lt_one hβ_ge1
      have hβ_lev : BroadcastRate I ≤ (v : ℝ) := broadcastRate_le_card I
      have hcap_ge : (v : ℝ)⁻¹ ≤ SymmetricIndexCapacity I :=
        (inv_le_inv₀ hvr hβ_pos).mpr hβ_lev
      set u : ℝ := (y : ℝ) / ((v : ℝ) * (2 : ℝ) ^ m)
      have hu_ge : (v : ℝ)⁻¹ ≤ u := by
        have h1 : (2 : ℝ) ^ m ≤ (y : ℝ) := by exact_mod_cast hy_ge
        rw [inv_eq_one_div, div_le_div_iff₀ hvr (mul_pos hvr h2m_r)]
        nlinarith
      have hu_pos : 0 < u := lt_of_lt_of_le (inv_pos.mpr hvr) hu_ge
      have herr_f : |(d : ℝ) / (2 : ℝ) ^ m - SymmetricIndexCapacity I| ≤ 1 / (2 : ℝ) ^ m :=
        hfspec I hv_pos m
      have hu_err : |u - SymmetricIndexCapacity I| ≤ 1 / (2 : ℝ) ^ m := by
        by_cases hcmp : 2 ^ m ≤ v * d
        · have hy_eq : y = v * d := by dsimp only [y]; rw [pow2_eq]; omega
          have hu_eq : u = (d : ℝ) / (2 : ℝ) ^ m := by
            dsimp only [u]; rw [hy_eq, Nat.cast_mul]
            field_simp
          rwa [hu_eq]
        · have hy_eq : y = 2 ^ m := by dsimp only [y]; rw [pow2_eq]; omega
          have hu_eq : u = (v : ℝ)⁻¹ := by
            dsimp only [u]; rw [hy_eq, Nat.cast_pow, Nat.cast_ofNat]
            field_simp
          have hd_lt : (d : ℝ) / (2 : ℝ) ^ m ≤ (v : ℝ)⁻¹ := by
            have hlt : v * d ≤ 2 ^ m := by omega
            have hlt_r : (v : ℝ) * (d : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hlt
            rw [inv_eq_one_div, div_le_div_iff₀ h2m_r hvr]
            linarith
          rw [hu_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hcap_ge)]
          have hle1 : SymmetricIndexCapacity I - (v : ℝ)⁻¹ ≤
              SymmetricIndexCapacity I - (d : ℝ) / (2 : ℝ) ^ m := by linarith
          have hle2 : SymmetricIndexCapacity I - (d : ℝ) / (2 : ℝ) ^ m ≤
              |(d : ℝ) / (2 : ℝ) ^ m - SymmetricIndexCapacity I| := by
            rw [abs_sub_comm]; exact le_abs_self _
          linarith
      have hinv_err : |u⁻¹ - BroadcastRate I| ≤ 1 / (2 * (2 : ℝ) ^ n) := by
        have hcap_pos : 0 < SymmetricIndexCapacity I := inv_pos.mpr hβ_pos
        have hrew : u⁻¹ - BroadcastRate I =
            (SymmetricIndexCapacity I - u) / (u * SymmetricIndexCapacity I) := by
          rw [SymmetricIndexCapacity]
          field_simp
        rw [hrew, abs_div, abs_of_pos (mul_pos hu_pos hcap_pos), abs_sub_comm]
        have hprod : ((v : ℝ) ^ 2)⁻¹ ≤ u * SymmetricIndexCapacity I := by
          have h1 := mul_le_mul hu_ge hcap_ge (inv_nonneg.mpr hvr.le) hu_pos.le
          simpa [sq, mul_inv] using h1
        have hdiv1 : |u - SymmetricIndexCapacity I| / (u * SymmetricIndexCapacity I) ≤
            (v : ℝ) ^ 2 * |u - SymmetricIndexCapacity I| := by
          rw [div_le_iff₀ (mul_pos hu_pos hcap_pos)]
          have h1 := mul_le_mul_of_nonneg_left hprod (sq_nonneg (v : ℝ))
          rw [mul_inv_cancel₀ (pow_ne_zero 2 hvr.ne')] at h1
          nlinarith [abs_nonneg (u - SymmetricIndexCapacity I)]
        have hv2_le : (v : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * v) := by
          have hlt : (v : ℝ) ≤ (2 : ℝ) ^ v := by exact_mod_cast (Nat.lt_two_pow_self (n := v)).le
          calc (v : ℝ) ^ 2 ≤ ((2 : ℝ) ^ v) ^ 2 := by nlinarith
            _ = (2 : ℝ) ^ (2 * v) := by rw [← pow_mul, mul_comm]
        have h2m_split : (2 : ℝ) ^ m = (2 : ℝ) ^ n * (2 : ℝ) ^ (2 * v) * 2 := by
          dsimp only [m]
          rw [pow_add, pow_add, pow_one]
        have hfrac : (v : ℝ) ^ 2 * (1 / (2 : ℝ) ^ m) ≤ 1 / (2 * (2 : ℝ) ^ n) := by
          rw [h2m_split]
          have hpos2v : (0 : ℝ) < (2 : ℝ) ^ (2 * v) := by positivity
          have h1 : (v : ℝ) ^ 2 * (1 / ((2 : ℝ) ^ n * (2 : ℝ) ^ (2 * v) * 2)) ≤
              (2 : ℝ) ^ (2 * v) * (1 / ((2 : ℝ) ^ n * (2 : ℝ) ^ (2 * v) * 2)) :=
            mul_le_mul_of_nonneg_right hv2_le (by positivity)
          have h2 : (2 : ℝ) ^ (2 * v) * (1 / ((2 : ℝ) ^ n * (2 : ℝ) ^ (2 * v) * 2)) =
              1 / (2 * (2 : ℝ) ^ n) := by field_simp
          linarith
        exact hdiv1.trans ((mul_le_mul_of_nonneg_left hu_err (sq_nonneg (v : ℝ))).trans hfrac)
      have hround : |(g I.toRaw n : ℝ) / (2 : ℝ) ^ n - u⁻¹| ≤ 1 / (2 * (2 : ℝ) ^ n) := by
        have hg_eq : g I.toRaw n = (2 * (2 ^ n * (v * 2 ^ m)) + y) / (2 * y) := by
          dsimp only [g, m, d, y]
          rw [hraw1, pow2_eq, pow2_eq]
        rw [hg_eq]
        have hr := abs_roundDiv_sub_le (2 ^ n * (v * 2 ^ m)) y hy_pos
        have hrew : ((2 ^ n * (v * 2 ^ m) : ℕ) : ℝ) / (y : ℝ) = (2 : ℝ) ^ n * u⁻¹ := by
          dsimp only [u]; push_cast; field_simp
        rw [hrew] at hr
        have hrew2 : (((2 * (2 ^ n * (v * 2 ^ m)) + y) / (2 * y) : ℕ) : ℝ) / (2 : ℝ) ^ n - u⁻¹ =
            ((((2 * (2 ^ n * (v * 2 ^ m)) + y) / (2 * y) : ℕ) : ℝ) - (2 : ℝ) ^ n * u⁻¹) /
              (2 : ℝ) ^ n := by field_simp
        rw [hrew2, abs_div, abs_of_pos h2n_r]
        have h := div_le_div_of_nonneg_right hr h2n_r.le
        have hhalf : (1 / 2 : ℝ) / (2 : ℝ) ^ n = 1 / (2 * (2 : ℝ) ^ n) := by ring
        rwa [hhalf] at h
      calc |(g I.toRaw n : ℝ) / (2 : ℝ) ^ n - BroadcastRate I|
          = |((g I.toRaw n : ℝ) / (2 : ℝ) ^ n - u⁻¹) + (u⁻¹ - BroadcastRate I)| := by ring_nf
        _ ≤ |(g I.toRaw n : ℝ) / (2 : ℝ) ^ n - u⁻¹| + |u⁻¹ - BroadcastRate I| := abs_add_le _ _
        _ ≤ 1 / (2 * (2 : ℝ) ^ n) + 1 / (2 * (2 : ℝ) ^ n) := add_le_add hround hinv_err
        _ = 1 / (2 : ℝ) ^ n := by ring
  · rintro hcap ⟨f, hf, hfspec⟩
    let g : RawIndex → ℕ → ℕ := fun raw n =>
      let m := n + 1
      let x := pow2 m + (f raw m - pow2 m)
      (2 * (pow2 n * pow2 m) + x) / (2 * x)
    have hg : Computable₂ g := by
      have hm : Computable (fun t : RawIndex × ℕ => t.2 + 1) :=
        Primrec.succ.to_comp.comp Computable.snd
      have h2m : Computable (fun t : RawIndex × ℕ => pow2 (t.2 + 1)) :=
        primrec_pow2.to_comp.comp hm
      have h2n : Computable (fun t : RawIndex × ℕ => pow2 t.2) :=
        primrec_pow2.to_comp.comp Computable.snd
      have hf_c : Computable (fun t : RawIndex × ℕ => f t.1 (t.2 + 1)) :=
        hf.comp Computable.fst hm
      have hx : Computable (fun t : RawIndex × ℕ =>
          pow2 (t.2 + 1) + (f t.1 (t.2 + 1) - pow2 (t.2 + 1))) :=
        Primrec.nat_add.to_comp.comp h2m (Primrec.nat_sub.to_comp.comp hf_c h2m)
      have hnum_c := Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 2)
          (Primrec.nat_mul.to_comp.comp h2n h2m)) hx
      have hden_c := Primrec.nat_mul.to_comp.comp (Computable.const 2) hx
      exact (Primrec.nat_div.to_comp.comp hnum_c hden_c).to₂
    apply hcap
    refine ⟨g, hg, fun {v} I hv n => ?_⟩
    set m : ℕ := n + 1
    set d : ℕ := f I.toRaw m
    set x : ℕ := pow2 m + (d - pow2 m)
    have hx_ge : 2 ^ m ≤ x := by dsimp only [x]; rw [pow2_eq]; omega
    have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx_ge
    have hx_r : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr hx_pos
    have h2m_r : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have h2n_r : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hβ_ge1 : (1 : ℝ) ≤ BroadcastRate I := broadcastRate_ge_one I hv
    have hβ_pos : (0 : ℝ) < BroadcastRate I := lt_of_lt_of_le zero_lt_one hβ_ge1
    set u : ℝ := (x : ℝ) / (2 : ℝ) ^ m
    have hu_ge1 : (1 : ℝ) ≤ u := (one_le_div h2m_r).mpr (by exact_mod_cast hx_ge)
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu_ge1
    have herr_f : |(d : ℝ) / (2 : ℝ) ^ m - BroadcastRate I| ≤ 1 / (2 : ℝ) ^ m := hfspec I m
    have hu_err : |u - BroadcastRate I| ≤ 1 / (2 : ℝ) ^ m := by
      by_cases hcmp : 2 ^ m ≤ d
      · have hx_eq : x = d := by dsimp only [x]; rw [pow2_eq]; omega
        simpa [u, hx_eq] using herr_f
      · have hx_eq : x = 2 ^ m := by dsimp only [x]; rw [pow2_eq]; omega
        have hu_eq : u = 1 := by
          dsimp only [u]; rw [hx_eq, Nat.cast_pow, Nat.cast_ofNat, div_self h2m_r.ne']
        have hd_le1 : (d : ℝ) / (2 : ℝ) ^ m ≤ 1 :=
          (div_le_one h2m_r).mpr (by exact_mod_cast (by omega : d ≤ 2 ^ m))
        rw [hu_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hβ_ge1)]
        have h1 : BroadcastRate I - 1 ≤ BroadcastRate I - (d : ℝ) / (2 : ℝ) ^ m := by linarith
        have h2 : BroadcastRate I - (d : ℝ) / (2 : ℝ) ^ m ≤
            |(d : ℝ) / (2 : ℝ) ^ m - BroadcastRate I| := by
          rw [abs_sub_comm]; exact le_abs_self _
        linarith
    have hinv_err : |u⁻¹ - SymmetricIndexCapacity I| ≤ 1 / (2 * (2 : ℝ) ^ n) := by
      have hrew : u⁻¹ - SymmetricIndexCapacity I =
          (BroadcastRate I - u) / (u * BroadcastRate I) := by
        rw [SymmetricIndexCapacity]; field_simp
      rw [hrew, abs_div, abs_of_pos (mul_pos hu_pos hβ_pos), abs_sub_comm]
      have hprod : (1 : ℝ) ≤ u * BroadcastRate I := by nlinarith
      have hdiv1 : |u - BroadcastRate I| / (u * BroadcastRate I) ≤ |u - BroadcastRate I| :=
        div_le_self (abs_nonneg _) hprod
      have h2m_eq : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ n := by
        dsimp only [m]; rw [pow_succ, mul_comm]
      rw [h2m_eq] at hu_err
      exact hdiv1.trans hu_err
    have hround : |(g I.toRaw n : ℝ) / (2 : ℝ) ^ n - u⁻¹| ≤ 1 / (2 * (2 : ℝ) ^ n) := by
      have hg_eq : g I.toRaw n = (2 * (2 ^ n * 2 ^ m) + x) / (2 * x) := by
        dsimp only [g, m, d, x]; rw [pow2_eq, pow2_eq]
      rw [hg_eq]
      have hr := abs_roundDiv_sub_le (2 ^ n * 2 ^ m) x hx_pos
      have hrew : ((2 ^ n * 2 ^ m : ℕ) : ℝ) / (x : ℝ) = (2 : ℝ) ^ n * u⁻¹ := by
        dsimp only [u]; push_cast; field_simp
      rw [hrew] at hr
      have hrew2 : (((2 * (2 ^ n * 2 ^ m) + x) / (2 * x) : ℕ) : ℝ) / (2 : ℝ) ^ n - u⁻¹ =
          ((((2 * (2 ^ n * 2 ^ m) + x) / (2 * x) : ℕ) : ℝ) - (2 : ℝ) ^ n * u⁻¹) /
            (2 : ℝ) ^ n := by field_simp
      rw [hrew2, abs_div, abs_of_pos h2n_r]
      have h := div_le_div_of_nonneg_right hr h2n_r.le
      have hhalf : (1 / 2 : ℝ) / (2 : ℝ) ^ n = 1 / (2 * (2 : ℝ) ^ n) := by ring
      rwa [hhalf] at h
    calc |(g I.toRaw n : ℝ) / (2 : ℝ) ^ n - SymmetricIndexCapacity I|
        = |((g I.toRaw n : ℝ) / (2 : ℝ) ^ n - u⁻¹) + (u⁻¹ - SymmetricIndexCapacity I)| := by
          ring_nf
      _ ≤ |(g I.toRaw n : ℝ) / (2 : ℝ) ^ n - u⁻¹| + |u⁻¹ - SymmetricIndexCapacity I| :=
          abs_add_le _ _
      _ ≤ 1 / (2 * (2 : ℝ) ^ n) + 1 / (2 * (2 : ℝ) ^ n) := add_le_add hround hinv_err
      _ = 1 / (2 : ℝ) ^ n := by ring

theorem indexSymmetricCapacityNumericalUncomputable_iff_zeroError :
    IndexSymmetricCapacityNumericalUncomputable ↔
      ZeroErrorIndexSymmetricCapacityNumericalUncomputable := by
  simp only [IndexSymmetricCapacityNumericalUncomputable,
    ZeroErrorIndexSymmetricCapacityNumericalUncomputable, zeroErrorSymmetricIndexCapacity_eq]

theorem zeroError_indexNumericalUncomputable_iff_symmetricCapacityNumericalUncomputable :
    ZeroErrorIndexNumericalUncomputable ↔
      ZeroErrorIndexSymmetricCapacityNumericalUncomputable := by
  have h0 : ZeroErrorIndexNumericalUncomputable ↔ IndexNumericalUncomputable := by
    simp only [ZeroErrorIndexNumericalUncomputable, IndexNumericalUncomputable,
      IndexNumericalUncomputableFor, zeroErrorBroadcastRate_eq_broadcastRate]
  rw [h0, ← indexSymmetricCapacityNumericalUncomputable_iff_zeroError]
  exact indexNumericalUncomputable_iff_symmetricCapacityNumericalUncomputable

theorem indexSymmetricCapacityNumericalUncomputable_of_not_nonAlmostEntropicSemidecidable
    (h : ¬ NonAlmostEntropicSemidecidable) : IndexSymmetricCapacityNumericalUncomputable :=
  indexNumericalUncomputable_iff_symmetricCapacityNumericalUncomputable.mp
    (indexNumericalUncomputable_of_not_nonAlmostEntropicSemidecidable h)

theorem zeroError_indexSymmetricCapacityNumericalUncomputable_of_not_nonAlmostEntropicSemidecidable
    (h : ¬ NonAlmostEntropicSemidecidable) :
    ZeroErrorIndexSymmetricCapacityNumericalUncomputable :=
  indexSymmetricCapacityNumericalUncomputable_iff_zeroError.mp
    (indexSymmetricCapacityNumericalUncomputable_of_not_nonAlmostEntropicSemidecidable h)

/-! ### Exact Computability Criteria & Kupavskii–Terekhov Conditional Bi-implication -/

/-- The strict upper cut `β(I) < k / 2^n` is uniformly recursively enumerable. -/
theorem re_broadcastRate_lt_dyadic :
    REPred fun p : AnyIndexInstance × ℕ × ℕ => BroadcastRate p.1.2 < (p.2.1 : ℝ) / 2 ^ p.2.2 :=
  re_lt_dyadic_of_storage_duality broadcastRate_eq_sub_storageRate

/-- The strict zero-error upper cut `β₀(I) < k / 2^n` is uniformly recursively enumerable. -/
theorem re_zeroErrorBroadcastRate_lt_dyadic :
    REPred fun p : AnyIndexInstance × ℕ × ℕ =>
      ZeroErrorBroadcastRate p.1.2 < (p.2.1 : ℝ) / 2 ^ p.2.2 :=
  re_lt_dyadic_of_storage_duality zeroErrorBroadcastRate_eq_sub_storageRate

/-- Total and partial-promise threshold undecidability coincide for `BroadcastRate`. -/
theorem indexThresholdUndecidable_iff_promise :
    IndexThresholdUndecidable ↔ IndexPromiseThresholdUndecidable :=
  indexThresholdUndecidableFor_iff_promise broadcastRate_eq_sub_storageRate

/-- Total and partial-promise threshold undecidability coincide for `ZeroErrorBroadcastRate`. -/
theorem zeroError_indexThresholdUndecidable_iff_promise :
    ZeroErrorIndexThresholdUndecidable ↔ ZeroErrorIndexPromiseThresholdUndecidable :=
  indexThresholdUndecidableFor_iff_promise zeroErrorBroadcastRate_eq_sub_storageRate

/-- Threshold undecidability is identical under vanishing average error and zero error. -/
theorem indexThresholdUndecidable_iff_zeroError :
    IndexThresholdUndecidable ↔ ZeroErrorIndexThresholdUndecidable := by
  simp only [IndexThresholdUndecidable, ZeroErrorIndexThresholdUndecidable,
    IndexThresholdUndecidableFor, zeroErrorBroadcastRate_eq_broadcastRate]

/-- Numerical uncomputability is identical under vanishing average error and zero error. -/
theorem indexNumericalUncomputable_iff_zeroError :
    IndexNumericalUncomputable ↔ ZeroErrorIndexNumericalUncomputable := by
  simp only [IndexNumericalUncomputable, ZeroErrorIndexNumericalUncomputable,
    IndexNumericalUncomputableFor, zeroErrorBroadcastRate_eq_broadcastRate]

/-- Fixed-error uncomputability is identical under vanishing average error and zero error. -/
theorem indexFixedErrorUncomputable_iff_zeroError :
    IndexFixedErrorUncomputable ↔ ZeroErrorIndexFixedErrorUncomputable := by
  simp only [IndexFixedErrorUncomputable, ZeroErrorIndexFixedErrorUncomputable,
    IndexFixedErrorUncomputableFor, zeroErrorBroadcastRate_eq_broadcastRate]

/-- Exact characterization of numerical uncomputability: `BroadcastRate` fails to have a
computable dyadic approximation scheme iff the strict lower cut `k / 2^n < β(I)` is not r.e. -/
theorem indexNumericalUncomputable_iff_not_re_dyadic_lt :
    IndexNumericalUncomputable ↔
      ¬ REPred (fun p : AnyIndexInstance × ℕ × ℕ => (p.2.1 : ℝ) / 2 ^ p.2.2 < BroadcastRate p.1.2) :=
  indexNumericalUncomputableFor_iff_not_re broadcastRate_eq_sub_storageRate

/-- Zero-error counterpart of `indexNumericalUncomputable_iff_not_re_dyadic_lt`. -/
theorem zeroError_indexNumericalUncomputable_iff_not_re_dyadic_lt :
    ZeroErrorIndexNumericalUncomputable ↔
      ¬ REPred (fun p : AnyIndexInstance × ℕ × ℕ =>
        (p.2.1 : ℝ) / 2 ^ p.2.2 < ZeroErrorBroadcastRate p.1.2) :=
  indexNumericalUncomputableFor_iff_not_re zeroErrorBroadcastRate_eq_sub_storageRate

/-- Exact gap-separator characterization of numerical uncomputability: `BroadcastRate` is
numerically uncomputable iff it admits no uniformly r.e. one-sided dyadic gap separator. -/
theorem indexNumericalUncomputable_iff_no_re_gap_separator :
    IndexNumericalUncomputable ↔
      ¬ DyadicGapSemidecidable (fun I : AnyIndexInstance => BroadcastRate I.2) :=
  indexNumericalUncomputableFor_iff_no_re_gap_separator broadcastRate_eq_sub_storageRate

/-- Zero-error counterpart of `indexNumericalUncomputable_iff_no_re_gap_separator`. -/
theorem zeroError_indexNumericalUncomputable_iff_no_re_gap_separator :
    ZeroErrorIndexNumericalUncomputable ↔
      ¬ DyadicGapSemidecidable (fun I : AnyIndexInstance => ZeroErrorBroadcastRate I.2) :=
  indexNumericalUncomputableFor_iff_no_re_gap_separator zeroErrorBroadcastRate_eq_sub_storageRate

/-- Reverse direction of Kupavskii–Terekhov Theorem 10.3 specialized to index-coding
closure systems: a halting procedure for non-almost-entropic matroids implies recursive
enumerability of the strict lower cut `k / 2^n < β(I)`. (External literature premise, not
proved inside this module.) -/
def KTCriterion : Prop :=
  NonAlmostEntropicSemidecidable →
    REPred (fun p : AnyIndexInstance × ℕ × ℕ => (p.2.1 : ℝ) / 2 ^ p.2.2 < BroadcastRate p.1.2)

/-- **Section 6 Kupavskii–Terekhov equivalence (vanishing average error)**:
under `KTCriterion`, uniform numerical uncomputability of `BroadcastRate` is equivalent to
the non-existence of a halting procedure recognizing non-almost-entropic finite matroids. -/
theorem indexNumericalUncomputable_iff_not_nonAlmostEntropicSemidecidable_of_KT
    (hKT : KTCriterion) :
    IndexNumericalUncomputable ↔ ¬ NonAlmostEntropicSemidecidable :=
  ⟨fun hnum hsemi => (indexNumericalUncomputable_iff_not_re_dyadic_lt.mp hnum) (hKT hsemi),
    indexNumericalUncomputable_of_not_nonAlmostEntropicSemidecidable⟩

theorem indexFixedErrorUncomputable_iff_not_nonAlmostEntropicSemidecidable_of_KT
    (hKT : KTCriterion) :
    IndexFixedErrorUncomputable ↔ ¬ NonAlmostEntropicSemidecidable :=
  indexNumericalUncomputable_iff_fixedErrorUncomputable.symm.trans
    (indexNumericalUncomputable_iff_not_nonAlmostEntropicSemidecidable_of_KT hKT)

theorem zeroError_indexNumericalUncomputable_iff_not_nonAlmostEntropicSemidecidable_of_KT
    (hKT : KTCriterion) :
    ZeroErrorIndexNumericalUncomputable ↔ ¬ NonAlmostEntropicSemidecidable :=
  indexNumericalUncomputable_iff_zeroError.symm.trans
    (indexNumericalUncomputable_iff_not_nonAlmostEntropicSemidecidable_of_KT hKT)

theorem zeroError_indexFixedErrorUncomputable_iff_not_nonAlmostEntropicSemidecidable_of_KT
    (hKT : KTCriterion) :
    ZeroErrorIndexFixedErrorUncomputable ↔ ¬ NonAlmostEntropicSemidecidable :=
  indexFixedErrorUncomputable_iff_zeroError.symm.trans
    (indexFixedErrorUncomputable_iff_not_nonAlmostEntropicSemidecidable_of_KT hKT)

theorem indexSymmetricCapacityNumericalUncomputable_iff_not_nonAlmostEntropicSemidecidable_of_KT
    (hKT : KTCriterion) :
    IndexSymmetricCapacityNumericalUncomputable ↔ ¬ NonAlmostEntropicSemidecidable :=
  indexNumericalUncomputable_iff_symmetricCapacityNumericalUncomputable.symm.trans
    (indexNumericalUncomputable_iff_not_nonAlmostEntropicSemidecidable_of_KT hKT)

theorem zeroError_indexSymmetricCapacityNumericalUncomputable_iff_not_nonAlmostEntropicSemidecidable_of_KT
    (hKT : KTCriterion) :
    ZeroErrorIndexSymmetricCapacityNumericalUncomputable ↔ ¬ NonAlmostEntropicSemidecidable :=
  indexSymmetricCapacityNumericalUncomputable_iff_zeroError.symm.trans
    (indexSymmetricCapacityNumericalUncomputable_iff_not_nonAlmostEntropicSemidecidable_of_KT hKT)

/-! ### Closure-System Growth Bridge (`ComputableClosureGrowth` / `KTTheorem10_3`) -/

/-- Unconditional transfer: uniform computability of closure-system growth exponents gives
a computable dyadic oracle for `BroadcastRate`, refuting `IndexNumericalUncomputable`. -/
theorem not_indexNumericalUncomputable_of_computableClosureGrowth
    (h : ComputableClosureGrowth) : ¬ IndexNumericalUncomputable :=
  fun hnum => hnum (h.indexOracle tendsto_storageRate broadcastRate_eq_sub_storageRate)

/-- Zero-error counterpart of `not_indexNumericalUncomputable_of_computableClosureGrowth`. -/
theorem not_zeroErrorIndexNumericalUncomputable_of_computableClosureGrowth
    (h : ComputableClosureGrowth) : ¬ ZeroErrorIndexNumericalUncomputable :=
  fun hnum => hnum (h.indexOracle tendsto_storageRate zeroErrorBroadcastRate_eq_sub_storageRate)

/-- Unconditional forward chain: uniform computability of closure-system growth exponents
implies semidecidability of non-almost-entropic finite matroids. -/
theorem nonAlmostEntropicSemidecidable_of_computableClosureGrowth
    (h : ComputableClosureGrowth) : NonAlmostEntropicSemidecidable :=
  nonAlmostEntropicSemidecidable_of_dyadicOracle
    (h.indexOracle tendsto_storageRate broadcastRate_eq_sub_storageRate)

/-- Full closure-system form of the reverse direction of Kupavskii–Terekhov Theorem 10.3:
a halting recognizer for non-almost-entropic finite matroids yields a uniform approximation
algorithm for the growth exponent of every finite closure system.
(External literature premise, not proved inside this module.) -/
def KTTheorem10_3 : Prop :=
  NonAlmostEntropicSemidecidable → ComputableClosureGrowth

/-- `KTTheorem10_3` directly implies `KTCriterion` via closure-system duality and the exact
lower-cut characterization of numerical uncomputability. -/
theorem ktCriterion_of_ktTheorem10_3 (hKT : KTTheorem10_3) : KTCriterion := by
  intro hs
  by_contra hnotre
  exact not_indexNumericalUncomputable_of_computableClosureGrowth (hKT hs)
    (indexNumericalUncomputable_iff_not_re_dyadic_lt.mpr hnotre)

/-- Under `KTTheorem10_3`, uniform closure-growth computability is equivalent to
semidecidability of non-almost-entropic finite matroids. -/
theorem computableClosureGrowth_iff_nonAlmostEntropicSemidecidable_of_KT10_3
    (hKT : KTTheorem10_3) :
    ComputableClosureGrowth ↔ NonAlmostEntropicSemidecidable :=
  ⟨nonAlmostEntropicSemidecidable_of_computableClosureGrowth, hKT⟩

/-- **Section 6 Kupavskii–Terekhov equivalence directly from `KTTheorem10_3`**:
uniform numerical uncomputability of `BroadcastRate` is equivalent to
`¬ NonAlmostEntropicSemidecidable`. -/
theorem indexNumericalUncomputable_iff_not_nonAlmostEntropicSemidecidable_of_KT10_3
    (hKT : KTTheorem10_3) :
    IndexNumericalUncomputable ↔ ¬ NonAlmostEntropicSemidecidable :=
  indexNumericalUncomputable_iff_not_nonAlmostEntropicSemidecidable_of_KT
    (ktCriterion_of_ktTheorem10_3 hKT)

theorem indexFixedErrorUncomputable_iff_not_nonAlmostEntropicSemidecidable_of_KT10_3
    (hKT : KTTheorem10_3) :
    IndexFixedErrorUncomputable ↔ ¬ NonAlmostEntropicSemidecidable :=
  indexFixedErrorUncomputable_iff_not_nonAlmostEntropicSemidecidable_of_KT
    (ktCriterion_of_ktTheorem10_3 hKT)

theorem indexSymmetricCapacityNumericalUncomputable_iff_not_nonAlmostEntropicSemidecidable_of_KT10_3
    (hKT : KTTheorem10_3) :
    IndexSymmetricCapacityNumericalUncomputable ↔ ¬ NonAlmostEntropicSemidecidable :=
  indexSymmetricCapacityNumericalUncomputable_iff_not_nonAlmostEntropicSemidecidable_of_KT
    (ktCriterion_of_ktTheorem10_3 hKT)

theorem zeroError_indexNumericalUncomputable_iff_not_nonAlmostEntropicSemidecidable_of_KT10_3
    (hKT : KTTheorem10_3) :
    ZeroErrorIndexNumericalUncomputable ↔ ¬ NonAlmostEntropicSemidecidable :=
  zeroError_indexNumericalUncomputable_iff_not_nonAlmostEntropicSemidecidable_of_KT
    (ktCriterion_of_ktTheorem10_3 hKT)

theorem zeroError_indexFixedErrorUncomputable_iff_not_nonAlmostEntropicSemidecidable_of_KT10_3
    (hKT : KTTheorem10_3) :
    ZeroErrorIndexFixedErrorUncomputable ↔ ¬ NonAlmostEntropicSemidecidable :=
  zeroError_indexFixedErrorUncomputable_iff_not_nonAlmostEntropicSemidecidable_of_KT
    (ktCriterion_of_ktTheorem10_3 hKT)

theorem zeroError_indexSymmetricCapacityNumericalUncomputable_iff_not_nonAlmostEntropicSemidecidable_of_KT10_3
    (hKT : KTTheorem10_3) :
    ZeroErrorIndexSymmetricCapacityNumericalUncomputable ↔ ¬ NonAlmostEntropicSemidecidable :=
  zeroError_indexSymmetricCapacityNumericalUncomputable_iff_not_nonAlmostEntropicSemidecidable_of_KT
    (ktCriterion_of_ktTheorem10_3 hKT)

/-! ### Computable Threshold-Gap Bridges (Instance-Level & Matroid-Level) -/

/-- Existence of a partial computable halting procedure recognizing **all**
almost-entropic finite matroids (complementary to `NonAlmostEntropicSemidecidable`). -/
def AlmostEntropicSemidecidable : Prop :=
  ∃ s : RawMatroid →. Unit, Partrec s ∧
    ∀ {m : ℕ} (M : FiniteMatroid m), (s M.toRaw).Dom ↔ AlmostEntropic M

private theorem matroid_semidecidable_iff_re (P : ∀ {m : ℕ}, FiniteMatroid m → Prop) :
    (∃ s : RawMatroid →. Unit, Partrec s ∧
      ∀ {m : ℕ} (M : FiniteMatroid m), (s M.toRaw).Dom ↔ P M) ↔
    REPred (fun M : AnyFiniteMatroid => P M.2) := by
  constructor
  · rintro ⟨s, hs, hspec⟩
    exact (hs.comp AnyFiniteMatroid.primrec_toRaw.to_comp.partrec).dom_re.of_eq fun M =>
      hspec M.2
  · intro hre
    let dec : RawMatroid →. AnyFiniteMatroid := fun r =>
      (Encodable.decode (α := AnyFiniteMatroid) (Encodable.encode r) : Part AnyFiniteMatroid)
    have hdec : Partrec dec :=
      (Computable.decode.comp Computable.encode).ofOption
    refine ⟨fun r => (dec r).bind fun M => Part.assert (P M.2) fun _ => Part.some (),
      hdec.bind (hre.comp Computable.snd).to₂, fun {m} M => ?_⟩
    have henc : Encodable.encode M.toRaw = Encodable.encode (⟨m, M⟩ : AnyFiniteMatroid) := rfl
    have hdecM : dec M.toRaw = Part.some ⟨m, M⟩ := by
      simp [dec, henc, Encodable.encodek]
    dsimp only
    rw [hdecM, Part.bind_some]
    exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, trivial⟩⟩

/-- Exact `REPred` characterization of `NonAlmostEntropicSemidecidable`. -/
theorem nonAlmostEntropicSemidecidable_iff_re :
    NonAlmostEntropicSemidecidable ↔ REPred (fun M : AnyFiniteMatroid => ¬ AlmostEntropic M.2) :=
  matroid_semidecidable_iff_re (fun M => ¬ AlmostEntropic M)

/-- Exact `REPred` characterization of `AlmostEntropicSemidecidable`. -/
theorem almostEntropicSemidecidable_iff_re :
    AlmostEntropicSemidecidable ↔ REPred (fun M : AnyFiniteMatroid => AlmostEntropic M.2) :=
  matroid_semidecidable_iff_re (fun M => AlmostEntropic M)

/-- Post's theorem for finite matroids: if `AlmostEntropic` is both undecidable and
semidecidable, then `¬ AlmostEntropic` cannot be semidecidable (refuting KT Conjecture 10.2). -/
theorem not_nonAlmostEntropicSemidecidable_of_almostEntropicSemidecidable
    (hAE : AlmostEntropicUndecidable) (hpos : AlmostEntropicSemidecidable) :
    ¬ NonAlmostEntropicSemidecidable := by
  intro hneg
  exact (almostEntropicUndecidable_iff.mp hAE)
    (ComputablePred.computable_iff_re_compl_re'.mpr
      ⟨almostEntropicSemidecidable_iff_re.mp hpos,
       nonAlmostEntropicSemidecidable_iff_re.mp hneg⟩)

/-- Canonical `AnyIndexInstance` produced from any finite matroid by `rawMatroidToRawIndex`. -/
def matroidToAnyIndex (M : AnyFiniteMatroid) : AnyIndexInstance :=
  AnyIndexInstance.equivValidRaw.symm
    ⟨(rawMatroidToRawIndex M.toRaw).1, by
      obtain ⟨_, I, -, -, hraw, -, -, -, -⟩ := rawMatroidToRawIndex_spec M.2
      exact hraw ▸ I.isValid_toRaw⟩

private theorem equivValidRaw_symm_toRaw (x : { r : RawIndex // IsValidRawIndex r }) :
    (AnyIndexInstance.equivValidRaw.symm x).toRaw = x.1 :=
  congrArg Subtype.val (AnyIndexInstance.equivValidRaw.apply_symm_apply x)

theorem matroidToAnyIndex_toRaw (M : AnyFiniteMatroid) :
    (matroidToAnyIndex M).toRaw = (rawMatroidToRawIndex M.toRaw).1 :=
  equivValidRaw_symm_toRaw _

theorem computable_matroidToAnyIndex : Computable matroidToAnyIndex := by
  rw [AnyIndexInstance.computable_iff]
  have hfn : (fun M => (matroidToAnyIndex M).toRaw) =
      fun M => (rawMatroidToRawIndex M.toRaw).1 :=
    funext matroidToAnyIndex_toRaw
  rw [hfn]
  exact (Computable.fst.comp computable_rawMatroidToRawIndex).comp
    AnyFiniteMatroid.primrec_toRaw.to_comp

/-- Instance-level bridge: a **computable** threshold gap exponent `n : α → ℕ` turns
`BroadcastRate (I a).2 ≤ k a` into a recursively enumerable predicate.
(Requires computability of `n`, not merely positive instance-dependent separation.) -/
theorem re_broadcastRate_le_of_computable_threshold_gap {α : Type} [Primcodable α]
    {I : α → AnyIndexInstance} {k n : α → ℕ} (hI : Computable I) (hk : Computable k)
    (hn : Computable n)
    (hgap : ∀ a, (k a : ℝ) < BroadcastRate (I a).2 →
      (k a : ℝ) + 1 / (2 : ℝ) ^ n a ≤ BroadcastRate (I a).2) :
    REPred fun a => BroadcastRate (I a).2 ≤ (k a : ℝ) :=
  re_le_of_computable_threshold_gap broadcastRate_eq_sub_storageRate hI hk hn hgap

/-- Zero-error counterpart of `re_broadcastRate_le_of_computable_threshold_gap`. -/
theorem re_zeroErrorBroadcastRate_le_of_computable_threshold_gap {α : Type} [Primcodable α]
    {I : α → AnyIndexInstance} {k n : α → ℕ} (hI : Computable I) (hk : Computable k)
    (hn : Computable n)
    (hgap : ∀ a, (k a : ℝ) < ZeroErrorBroadcastRate (I a).2 →
      (k a : ℝ) + 1 / (2 : ℝ) ^ n a ≤ ZeroErrorBroadcastRate (I a).2) :
    REPred fun a => ZeroErrorBroadcastRate (I a).2 ≤ (k a : ℝ) :=
  re_le_of_computable_threshold_gap zeroErrorBroadcastRate_eq_sub_storageRate hI hk hn hgap

/-- Threshold undecidability plus enumerability of `β(I) ≤ k` yields numerical uncomputability. -/
theorem indexNumericalUncomputable_of_re_le (ht : IndexThresholdUndecidable)
    (hle : REPred fun p : AnyIndexInstance × ℕ => BroadcastRate p.1.2 ≤ (p.2.succ : ℝ)) :
    IndexNumericalUncomputable :=
  ht.numerical_of_re_le hle

/-- Zero-error counterpart of `indexNumericalUncomputable_of_re_le`. -/
theorem zeroError_indexNumericalUncomputable_of_re_le (ht : ZeroErrorIndexThresholdUndecidable)
    (hle : REPred fun p : AnyIndexInstance × ℕ =>
      ZeroErrorBroadcastRate p.1.2 ≤ (p.2.succ : ℝ)) :
    ZeroErrorIndexNumericalUncomputable :=
  ht.numerical_of_re_le hle

/-- Instance-level gap bridge: threshold undecidability together with a **computable**
gap exponent `g : RawIndex → ℕ → ℕ` separating `k < β(I)` from `β(I) ≤ k` implies
`IndexNumericalUncomputable`. -/
theorem indexNumericalUncomputable_of_computable_threshold_gap (ht : IndexThresholdUndecidable)
    {g : RawIndex → ℕ → ℕ} (hg : Computable₂ g)
    (hgap : ∀ {v : ℕ} (I : IndexInstance v) (k : ℕ), 0 < k → (k : ℝ) < BroadcastRate I →
      (k : ℝ) + 1 / (2 : ℝ) ^ g I.toRaw k ≤ BroadcastRate I) :
    IndexNumericalUncomputable :=
  ht.numerical_of_gap broadcastRate_eq_sub_storageRate hg hgap

/-- Zero-error counterpart of `indexNumericalUncomputable_of_computable_threshold_gap`. -/
theorem zeroError_indexNumericalUncomputable_of_computable_threshold_gap
    (ht : ZeroErrorIndexThresholdUndecidable) {g : RawIndex → ℕ → ℕ} (hg : Computable₂ g)
    (hgap : ∀ {v : ℕ} (I : IndexInstance v) (k : ℕ), 0 < k →
      (k : ℝ) < ZeroErrorBroadcastRate I →
      (k : ℝ) + 1 / (2 : ℝ) ^ g I.toRaw k ≤ ZeroErrorBroadcastRate I) :
    ZeroErrorIndexNumericalUncomputable :=
  ht.numerical_of_gap zeroErrorBroadcastRate_eq_sub_storageRate hg hgap

/-- **Matroid-level computable broadcast-rate gap collapses `AlmostEntropic` to `Σ⁰₁`**:
any **computable** gap exponent `g : RawMatroid → ℕ` separating `β(I_M)` from `k` on
non-almost-entropic reduced matroids implies `AlmostEntropicSemidecidable`. -/
theorem almostEntropicSemidecidable_of_computable_circuitGraph_gap
    {g : RawMatroid → ℕ} (hg : Computable g)
    (hgap : ∀ {m : ℕ} (M : FiniteMatroid m), M.Reduced → ¬ AlmostEntropic M →
      (circuitK M : ℝ) + 1 / (2 : ℝ) ^ g M.toRaw ≤ BroadcastRate (circuitGraph M)) :
    AlmostEntropicSemidecidable := by
  let reduceRaw : RawMatroid → RawMatroid := fun r =>
    let coreL := rawCoreList r.1 r.2
    (coreL.length, rawRestrictRanks r.2 coreL)
  have hred_comp : Computable reduceRaw :=
    ((Primrec.list_length.comp primrec₂_rawCoreList).pair
      (primrec₂_rawRestrictRanks.comp Primrec.snd primrec₂_rawCoreList)).to_comp
  let k : AnyFiniteMatroid → ℕ := fun M => (rawMatroidToRawIndex M.toRaw).2
  have hk : Computable k :=
    (Computable.snd.comp computable_rawMatroidToRawIndex).comp
      AnyFiniteMatroid.primrec_toRaw.to_comp
  have hn : Computable (fun M : AnyFiniteMatroid => g (reduceRaw M.toRaw)) :=
    hg.comp (hred_comp.comp AnyFiniteMatroid.primrec_toRaw.to_comp)
  have hre_le : REPred fun M : AnyFiniteMatroid =>
      BroadcastRate (matroidToAnyIndex M).2 ≤ (k M : ℝ) := by
    refine re_broadcastRate_le_of_computable_threshold_gap
      computable_matroidToAnyIndex hk hn fun M hlt => ?_
    have hnotAE : ¬ AlmostEntropic M.2 := by
      obtain ⟨v, I, -, -, hraw, -, -, hiff, -⟩ := rawMatroidToRawIndex_spec M.2
      have hEq : matroidToAnyIndex M = ⟨v, I⟩ :=
        AnyIndexInstance.equivValidRaw.injective
          (Subtype.ext ((matroidToAnyIndex_toRaw M).trans hraw))
      have hβ : BroadcastRate (matroidToAnyIndex M).2 = BroadcastRate I :=
        congrArg (fun J : AnyIndexInstance => BroadcastRate J.2) hEq
      intro hAE
      have hβk : BroadcastRate I = (k M : ℝ) := hiff.mpr hAE
      linarith
    have hcore : M.2.core.Nonempty := by
      by_contra hempty
      exact hnotAE (M.2.almostEntropic_of_core_empty (Finset.not_nonempty_iff_eq_empty.mp hempty))
    let N := M.2.restrictCore
    have hN : N.Reduced := M.2.reduced_restrictCore hcore
    have hnotAEN : ¬ AlmostEntropic N := fun h =>
      hnotAE (M.2.almostEntropic_iff_restrictCore.mpr h)
    have hraw_core := rawMatroidToRawIndex_nonempty_core M.2 hcore
    have hEq : matroidToAnyIndex M = ⟨_, explicitCircuitGraph N⟩ := by
      apply AnyIndexInstance.equivValidRaw.injective
      apply Subtype.ext
      change (matroidToAnyIndex M).toRaw = (explicitCircuitGraph N).toRaw
      rw [matroidToAnyIndex_toRaw]
      change (rawMatroidToRawIndex M.2.toRaw).1 = (explicitCircuitGraph N).toRaw
      rw [hraw_core]
    have hβ : BroadcastRate (matroidToAnyIndex M).2 = BroadcastRate (circuitGraph N) := by
      have h1 : BroadcastRate (matroidToAnyIndex M).2 = BroadcastRate (explicitCircuitGraph N) :=
        congrArg (fun J : AnyIndexInstance => BroadcastRate J.2) hEq
      exact h1.trans (explicitCircuitGraph_broadcastRate N)
    have hkN : k M = circuitK N := by
      change (rawMatroidToRawIndex M.2.toRaw).2 = circuitK N
      rw [hraw_core]
      rfl
    have hred_eq : reduceRaw M.toRaw = N.toRaw := by
      change ((rawCoreList M.1 M.2.toRaw.2).length,
        rawRestrictRanks M.2.toRaw.2 (rawCoreList M.1 M.2.toRaw.2)) = N.toRaw
      have hlen : (rawCoreList M.1 M.2.toRaw.2).length = M.2.core.card := by
        rw [rawCoreList_eq M.2, List.length_ofFn]
      rw [hlen, rawRestrictRanks_eq M.2]
      rfl
    rw [hβ, hkN, hred_eq]
    exact hgap N hN hnotAEN
  refine almostEntropicSemidecidable_iff_re.mpr (hre_le.of_eq fun M => ?_)
  obtain ⟨v, I, -, -, hraw, hkle, -, hiff, -⟩ := rawMatroidToRawIndex_spec M.2
  have hEq : matroidToAnyIndex M = ⟨v, I⟩ :=
    AnyIndexInstance.equivValidRaw.injective
      (Subtype.ext ((matroidToAnyIndex_toRaw M).trans hraw))
  have hβ : BroadcastRate (matroidToAnyIndex M).2 = BroadcastRate I :=
    congrArg (fun J : AnyIndexInstance => BroadcastRate J.2) hEq
  rw [hβ]
  exact ⟨fun hle => hiff.mp (le_antisymm hle hkle), fun hAE => (hiff.mpr hAE).le⟩

/-- **Matroid-level computable entropy-distance gap collapses `AlmostEntropic` to `Σ⁰₁`**:
any **computable** gap exponent `g : RawMatroid → ℕ` bounding `M.entropyDistance` away
from `0` on non-almost-entropic reduced matroids implies `AlmostEntropicSemidecidable`
(via the dimension-free lower bound `2 d ≤ β(I_M) - k`). -/
theorem almostEntropicSemidecidable_of_computable_entropyDistance_gap
    {g : RawMatroid → ℕ} (hg : Computable g)
    (hgap : ∀ {m : ℕ} (M : FiniteMatroid m), M.Reduced → ¬ AlmostEntropic M →
      1 / (2 : ℝ) ^ g M.toRaw ≤ M.entropyDistance) :
    AlmostEntropicSemidecidable :=
  almostEntropicSemidecidable_of_computable_circuitGraph_gap hg fun M hM hnotAE => by
    have h1 := hgap M hM hnotAE
    have h2 := broadcastRate_two_mul_distance_lower_bound M hM
    have h3 := M.entropyDistance_nonneg
    linarith

/-- Combining `AlmostEntropicUndecidable` with a computable broadcast-rate gap on reduced
matroids refutes Kupavskii–Terekhov Conjecture 10.2 (`¬ NonAlmostEntropicSemidecidable`). -/
theorem not_nonAlmostEntropicSemidecidable_of_computable_circuitGraph_gap
    (hAE : AlmostEntropicUndecidable) {g : RawMatroid → ℕ} (hg : Computable g)
    (hgap : ∀ {m : ℕ} (M : FiniteMatroid m), M.Reduced → ¬ AlmostEntropic M →
      (circuitK M : ℝ) + 1 / (2 : ℝ) ^ g M.toRaw ≤ BroadcastRate (circuitGraph M)) :
    ¬ NonAlmostEntropicSemidecidable :=
  not_nonAlmostEntropicSemidecidable_of_almostEntropicSemidecidable hAE
    (almostEntropicSemidecidable_of_computable_circuitGraph_gap hg hgap)

/-- Combining `AlmostEntropicUndecidable` with a computable entropy-distance gap on reduced
matroids refutes Kupavskii–Terekhov Conjecture 10.2 (`¬ NonAlmostEntropicSemidecidable`). -/
theorem not_nonAlmostEntropicSemidecidable_of_computable_entropyDistance_gap
    (hAE : AlmostEntropicUndecidable) {g : RawMatroid → ℕ} (hg : Computable g)
    (hgap : ∀ {m : ℕ} (M : FiniteMatroid m), M.Reduced → ¬ AlmostEntropic M →
      1 / (2 : ℝ) ^ g M.toRaw ≤ M.entropyDistance) :
    ¬ NonAlmostEntropicSemidecidable :=
  not_nonAlmostEntropicSemidecidable_of_almostEntropicSemidecidable hAE
    (almostEntropicSemidecidable_of_computable_entropyDistance_gap hg hgap)

/-- **Conditional numerical uncomputability from `AlmostEntropicUndecidable` + computable
matroid broadcast-rate gap** (requiring neither `KTTheorem10_3` nor `KTCriterion`, but
explicitly requiring a **computable** gap exponent `g : RawMatroid → ℕ`). -/
theorem indexNumericalUncomputable_of_almostEntropicUndecidable_of_computable_circuitGraph_gap
    (hAE : AlmostEntropicUndecidable) {g : RawMatroid → ℕ} (hg : Computable g)
    (hgap : ∀ {m : ℕ} (M : FiniteMatroid m), M.Reduced → ¬ AlmostEntropic M →
      (circuitK M : ℝ) + 1 / (2 : ℝ) ^ g M.toRaw ≤ BroadcastRate (circuitGraph M)) :
    IndexNumericalUncomputable :=
  indexNumericalUncomputable_of_not_nonAlmostEntropicSemidecidable
    (not_nonAlmostEntropicSemidecidable_of_computable_circuitGraph_gap hAE hg hgap)

/-- **Conditional numerical uncomputability from `AlmostEntropicUndecidable` + computable
matroid entropy-distance gap** (no `KTTheorem10_3` / `KTCriterion` needed; requires a
**computable** gap exponent `g : RawMatroid → ℕ`). -/
theorem indexNumericalUncomputable_of_almostEntropicUndecidable_of_computable_entropyDistance_gap
    (hAE : AlmostEntropicUndecidable) {g : RawMatroid → ℕ} (hg : Computable g)
    (hgap : ∀ {m : ℕ} (M : FiniteMatroid m), M.Reduced → ¬ AlmostEntropic M →
      1 / (2 : ℝ) ^ g M.toRaw ≤ M.entropyDistance) :
    IndexNumericalUncomputable :=
  indexNumericalUncomputable_of_not_nonAlmostEntropicSemidecidable
    (not_nonAlmostEntropicSemidecidable_of_computable_entropyDistance_gap hAE hg hgap)

/-- Zero-error counterpart of
`indexNumericalUncomputable_of_almostEntropicUndecidable_of_computable_entropyDistance_gap`. -/
theorem zeroError_indexNumericalUncomputable_of_almostEntropicUndecidable_of_computable_entropyDistance_gap
    (hAE : AlmostEntropicUndecidable) {g : RawMatroid → ℕ} (hg : Computable g)
    (hgap : ∀ {m : ℕ} (M : FiniteMatroid m), M.Reduced → ¬ AlmostEntropic M →
      1 / (2 : ℝ) ^ g M.toRaw ≤ M.entropyDistance) :
    ZeroErrorIndexNumericalUncomputable :=
  indexNumericalUncomputable_iff_zeroError.mp
    (indexNumericalUncomputable_of_almostEntropicUndecidable_of_computable_entropyDistance_gap
      hAE hg hgap)

/-- Fixed-additive-error counterpart of
`indexNumericalUncomputable_of_almostEntropicUndecidable_of_computable_entropyDistance_gap`. -/
theorem indexFixedErrorUncomputable_of_almostEntropicUndecidable_of_computable_entropyDistance_gap
    (hAE : AlmostEntropicUndecidable) {g : RawMatroid → ℕ} (hg : Computable g)
    (hgap : ∀ {m : ℕ} (M : FiniteMatroid m), M.Reduced → ¬ AlmostEntropic M →
      1 / (2 : ℝ) ^ g M.toRaw ≤ M.entropyDistance) :
    IndexFixedErrorUncomputable :=
  fixedErrorUncomputable_of_numericalUncomputable
    (indexNumericalUncomputable_of_almostEntropicUndecidable_of_computable_entropyDistance_gap
      hAE hg hgap)

end NumericalFrontier

/-! ## Section 6: Closure-System & Matroid-Flat Characterization of Storage Sets -/

section ClosureSystems

/-- A vertex subset `F` is closed for an index instance `I` if every vertex whose side
information lies in `F` also belongs to `F` (Seed Section 6). -/
def IsClosedSet {v : ℕ} (I : IndexInstance v) (F : Finset (Fin v)) : Prop :=
  ∀ i : Fin v, I.side i ⊆ F → i ∈ F

theorem isClosedSet_univ {v : ℕ} (I : IndexInstance v) :
    IsClosedSet I Finset.univ := fun _ _ => Finset.mem_univ _

theorem isClosedSet_inter {v : ℕ} (I : IndexInstance v) {F₁ F₂ : Finset (Fin v)}
    (h₁ : IsClosedSet I F₁) (h₂ : IsClosedSet I F₂) :
    IsClosedSet I (F₁ ∩ F₂) := by
  intro i hi
  rw [Finset.subset_inter_iff] at hi
  exact Finset.mem_inter.mpr ⟨h₁ i hi.1, h₂ i hi.2⟩

theorem isClosedSet_sInter {v : ℕ} (I : IndexInstance v) (𝒜 : Finset (Finset (Fin v)))
    (h𝒜 : ∀ F ∈ 𝒜, IsClosedSet I F) :
    IsClosedSet I (Finset.univ.filter fun i => ∀ F ∈ 𝒜, i ∈ F) := by
  intro i hi
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun F hF => h𝒜 F hF i fun j hj => ?_⟩
  exact (Finset.mem_filter.mp (hi hj)).2 F hF

theorem isClosedSet_iff_mem_closedSets {v : ℕ} (I : IndexInstance v) (F : Finset (Fin v)) :
    IsClosedSet I F ↔ F ∈ I.closedSets :=
  (I.mem_closedSets).symm

/-- Coordinates on which two tuples `x, y : Tuples v t` agree. -/
def agreeSet {v t : ℕ} (x y : Tuples v t) : Finset (Fin v) :=
  Finset.univ.filter fun i => x i = y i

@[simp]
theorem mem_agreeSet {v t : ℕ} {x y : Tuples v t} {i : Fin v} :
    i ∈ agreeSet x y ↔ x i = y i := by
  simp [agreeSet]

theorem agreeSet_eq_agreementSet {v t : ℕ} (x y : Tuples v t) :
    agreeSet x y = agreementSet x y := rfl

/-- **Closure-system characterization (Seed Section 6)**:
a family `S` of tuples is a `StorageSet` for `I` if and only if the agreement set of every
pair in `S` is closed in the closure system of `I`. -/
theorem storageSet_iff_pairwise_closed {v t : ℕ} (I : IndexInstance v)
    (S : Finset (Tuples v t)) :
    StorageSet I S ↔ ∀ x ∈ S, ∀ y ∈ S, IsClosedSet I (agreeSet x y) := by
  simpa only [isClosedSet_iff_mem_closedSets, agreeSet_eq_agreementSet] using
    storageSet_iff_closed_agreements I S

open Filter Topology in
/-- Uniqueness of limits identifies any arbitrary-alphabet closure-system growth limit `L`
for `I.closedSets` with `AsymptoticStorageRate I`. -/
theorem asymptoticStorageRate_eq_of_agreementMax {v : ℕ} (I : IndexInstance v) {L : ℝ}
    (h : Tendsto (fun q : ℕ => Real.logb 2 (agreementMax I.closedSets q) / Real.logb 2 q)
      atTop (𝓝 L)) :
    AsymptoticStorageRate I = L :=
  tendsto_nhds_unique (tendsto_storageRate I) (tendsto_storageRate_of_agreementMax I h)

open Filter Topology in
/-- Combining `asymptoticStorageRate_eq_of_agreementMax` with storage duality gives
`β(I) = v - L` for any closure-system growth limit `L`. -/
theorem broadcastRate_eq_sub_of_agreementMax {v : ℕ} (I : IndexInstance v) {L : ℝ}
    (h : Tendsto (fun q : ℕ => Real.logb 2 (agreementMax I.closedSets q) / Real.logb 2 q)
      atTop (𝓝 L)) :
    BroadcastRate I = (v : ℝ) - L := by
  rw [broadcastRate_eq_sub_storageRate, asymptoticStorageRate_eq_of_agreementMax I h]

open Filter Topology in
theorem zeroErrorBroadcastRate_eq_sub_of_agreementMax {v : ℕ} (I : IndexInstance v) {L : ℝ}
    (h : Tendsto (fun q : ℕ => Real.logb 2 (agreementMax I.closedSets q) / Real.logb 2 q)
      atTop (𝓝 L)) :
    ZeroErrorBroadcastRate I = (v : ℝ) - L := by
  rw [zeroErrorBroadcastRate_eq_broadcastRate]
  exact broadcastRate_eq_sub_of_agreementMax I h

/-- A subset `F` of a finite matroid `M` is a flat (closed set) if adding any element
outside `F` strictly increases its rank. -/
def FiniteMatroid.IsFlat {m : ℕ} (M : FiniteMatroid m) (F : Finset (Fin m)) : Prop :=
  ∀ e : Fin m, M.rank (insert e F) = M.rank F → e ∈ F

instance {m : ℕ} (M : FiniteMatroid m) (F : Finset (Fin m)) : Decidable (M.IsFlat F) := by
  unfold FiniteMatroid.IsFlat
  infer_instance

/-- The lattice (closure system) of flats of a finite matroid `M`. -/
def FiniteMatroid.flats {m : ℕ} (M : FiniteMatroid m) : Finset (Finset (Fin m)) :=
  Finset.univ.filter fun F => M.IsFlat F

@[simp]
theorem FiniteMatroid.mem_flats {m : ℕ} (M : FiniteMatroid m) {F : Finset (Fin m)} :
    F ∈ M.flats ↔ M.IsFlat F := by
  simp [FiniteMatroid.flats]

theorem FiniteMatroid.isFlat_univ {m : ℕ} (M : FiniteMatroid m) :
    M.IsFlat Finset.univ := fun _ _ => Finset.mem_univ _

theorem FiniteMatroid.isFlat_inter {m : ℕ} (M : FiniteMatroid m) {F₁ F₂ : Finset (Fin m)}
    (h₁ : M.IsFlat F₁) (h₂ : M.IsFlat F₂) : M.IsFlat (F₁ ∩ F₂) := by
  intro e he
  have hle1 : M.rank (insert e F₁) ≤ M.rank F₁ := by
    have hsub := M.rank_submod (insert e (F₁ ∩ F₂)) F₁
    have hunion : insert e (F₁ ∩ F₂) ∪ F₁ = insert e F₁ := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_inter]; tauto
    have hinter : F₁ ∩ F₂ ⊆ insert e (F₁ ∩ F₂) ∩ F₁ := by
      intro x hx
      exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hx, (Finset.mem_inter.mp hx).1⟩
    have hr := M.rank_mono hinter
    rw [hunion, he] at hsub
    omega
  have hle2 : M.rank (insert e F₂) ≤ M.rank F₂ := by
    have hsub := M.rank_submod (insert e (F₁ ∩ F₂)) F₂
    have hunion : insert e (F₁ ∩ F₂) ∪ F₂ = insert e F₂ := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_inter]; tauto
    have hinter : F₁ ∩ F₂ ⊆ insert e (F₁ ∩ F₂) ∩ F₂ := by
      intro x hx
      exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hx, (Finset.mem_inter.mp hx).2⟩
    have hr := M.rank_mono hinter
    rw [hunion, he] at hsub
    omega
  exact Finset.mem_inter.mpr
    ⟨h₁ e (le_antisymm hle1 (M.rank_mono (Finset.subset_insert e F₁))),
      h₂ e (le_antisymm hle2 (M.rank_mono (Finset.subset_insert e F₂)))⟩

/-- Flats of `M` are precisely the sets closed under every circuit-incidence recovery rule. -/
theorem FiniteMatroid.isFlat_iff_circuits {m : ℕ} (M : FiniteMatroid m) (F : Finset (Fin m)) :
    M.IsFlat F ↔ ∀ C ∈ M.circuits, ∀ e ∈ C, C.erase e ⊆ F → e ∈ F := by
  constructor
  · intro hF C hCmem e heC herase
    have hC : M.IsCircuit C := (M.mem_circuits).mp hCmem
    have hsub := M.rank_submod F C
    have hunion : F ∪ C = insert e F := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro (hx | hx)
        · exact Or.inr hx
        · by_cases hxe : x = e
          · exact Or.inl hxe
          · exact Or.inr (herase (Finset.mem_erase.mpr ⟨hxe, hx⟩))
      · rintro (rfl | hx)
        · exact Or.inr heC
        · exact Or.inl hx
    have hinter : C.erase e ⊆ F ∩ C := fun x hx =>
      Finset.mem_inter.mpr ⟨herase hx, (Finset.mem_erase.mp hx).2⟩
    have hr : M.rank (C.erase e) ≤ M.rank (F ∩ C) := M.rank_mono hinter
    have hrc : M.rank (C.erase e) = M.rank C := hC.rank_erase heC
    rw [hunion] at hsub
    have hle : M.rank (insert e F) ≤ M.rank F := by omega
    exact hF e (le_antisymm hle (M.rank_mono (Finset.subset_insert e F)))
  · intro hcl e he
    by_contra heF
    obtain ⟨I, hIF, hIind, hIcard⟩ := M.exists_basis_subset F
    have heI : e ∉ I := fun h => heF (hIF h)
    have hdep : ¬ M.Indep (insert e I) := by
      intro hind
      have h1 : M.rank (insert e I) = (insert e I).card := hind
      have h2 : (insert e I).card = I.card + 1 := Finset.card_insert_of_notMem heI
      have h3 : M.rank (insert e I) ≤ M.rank (insert e F) :=
        M.rank_mono (Finset.insert_subset_insert e hIF)
      omega
    obtain ⟨C, hCmem, heC, hCsub⟩ := M.exists_circuit_insert hIind hdep
    have herase : C.erase e ⊆ F := fun x hx => by
      obtain ⟨hne, hxC⟩ := Finset.mem_erase.mp hx
      have hxI : x ∈ I := (Finset.mem_insert.mp (hCsub hxC)).resolve_left hne
      exact hIF hxI
    exact heF (hcl C hCmem e heC herase)

/-- **Matroid-flat characterization of groupcast storage**:
a family `Z` of main tuples is a `CircuitStorageSet M` if and only if the agreement set of
every pair in `Z` is a flat of `M`. -/
theorem circuitStorageSet_iff_pairwise_flat {m t : ℕ} (M : FiniteMatroid m)
    (Z : Finset (Tuples m t)) :
    CircuitStorageSet M Z ↔ ∀ x ∈ Z, ∀ y ∈ Z, M.IsFlat (agreeSet x y) := by
  constructor
  · intro hZ x hx y hy
    rw [M.isFlat_iff_circuits]
    intro C hCmem e heC herase
    exact mem_agreeSet.mpr (hZ x hx y hy ⟨(e, C), (mem_incidences M).mpr ⟨hCmem, heC⟩⟩
      fun j hj => mem_agreeSet.mp (herase hj))
  · intro hflat x hx y hy p hagree
    obtain ⟨hCmem, heC⟩ := (mem_incidences M).mp p.property
    have hF := (M.isFlat_iff_circuits _).mp (hflat x hx y hy)
    exact mem_agreeSet.mp (hF p.val.2 hCmem p.val.1 heC fun j hj => mem_agreeSet.mpr (hagree j hj))

theorem circuitStorageSet_iff_flat_agreements {m t : ℕ} (M : FiniteMatroid m)
    (Z : Finset (Tuples m t)) :
    CircuitStorageSet M Z ↔ ∀ x ∈ Z, ∀ y ∈ Z, agreementSet x y ∈ M.flats := by
  simpa only [FiniteMatroid.mem_flats, agreeSet_eq_agreementSet] using
    circuitStorageSet_iff_pairwise_flat M Z

/-- Groupcast main-only storage cardinality equals the `2^t`-ary closure-system agreement
maximum over the lattice of flats `M.flats`. -/
theorem circuitStorageMax_eq_agreementMax {m : ℕ} (M : FiniteMatroid m) (t : ℕ) :
    circuitStorageMax M t = agreementMax M.flats (2 ^ t) := by
  let e : Tuples m t ≃ (Fin m → Fin (2 ^ t)) := (Equiv.refl _).arrowCongr finFunctionFinEquiv
  have he (x y : Tuples m t) : agreementSet (e x) (e y) = agreementSet x y := by
    ext i
    simp [agreementSet, e, Equiv.arrowCongr]
  apply eq_of_forall_ge_iff
  intro n
  simp only [circuitStorageMax, agreementMax, Finset.sup_le_iff, Finset.mem_filter,
    Finset.mem_univ, true_and]
  apply e.finsetCongr.forall_congr
  intro Z
  simp only [Equiv.finsetCongr_apply, Finset.forall_mem_map, Equiv.coe_toEmbedding, he,
    Finset.card_map, circuitStorageSet_iff_flat_agreements]

open Filter Topology in
/-- Unconditional all-matroid Fekete convergence of groupcast (main-only) storage rate
`log₂ A_t^G(M) / t → γ_G(M)`, valid for every finite matroid `M` without `M.Reduced`. -/
theorem tendsto_circuitStorageRate_all {m : ℕ} (M : FiniteMatroid m) :
    Tendsto (fun t : ℕ => Real.logb 2 (circuitStorageMax M t) / t)
      atTop (𝓝 (CircuitAsymptoticStorageRate M)) := by
  have hs : Subadditive (fun n => -Real.logb 2 (circuitStorageMax M n)) := by
    intro a b
    have ha : 0 < (circuitStorageMax M a : ℝ) := Nat.cast_pos.mpr (circuitStorageMax_pos M a)
    have hb : 0 < (circuitStorageMax M b : ℝ) := Nat.cast_pos.mpr (circuitStorageMax_pos M b)
    rw [← neg_add, neg_le_neg_iff, ← Real.logb_mul ha.ne' hb.ne']
    exact Real.logb_le_logb_of_le (by norm_num) (mul_pos ha hb)
      (by exact_mod_cast circuitStorageMax_mul_le M a b)
  refine tendsto_order.2 ⟨fun l hl => ?_, fun u hu => ?_⟩
  · obtain ⟨n, hn, h⟩ : ∃ n : ℕ, 0 < n ∧ l < Real.logb 2 (circuitStorageMax M n) / n := by
      by_contra! h
      exact hl.not_ge (circuitAsymptoticStorageRate_le M h)
    have he := hs.eventually_div_lt_of_div_lt (L := -l) hn.ne'
      (by simpa only [neg_div, neg_lt_neg_iff] using h)
    simpa only [neg_div, neg_lt_neg_iff] using he
  · exact (eventually_gt_atTop 0).mono fun n hn => (circuitStorageRate_le M hn).trans_lt hu

open Filter Topology in
/-- Any arbitrary-alphabet growth limit `L` for the flat lattice `M.flats` equals
`CircuitAsymptoticStorageRate M` (valid for all finite matroids without `M.Reduced`). -/
theorem circuitAsymptoticStorageRate_eq_of_agreementMax_all {m : ℕ} (M : FiniteMatroid m)
    {L : ℝ}
    (h : Tendsto (fun q : ℕ => Real.logb 2 (agreementMax M.flats q) / Real.logb 2 q)
      atTop (𝓝 L)) :
    CircuitAsymptoticStorageRate M = L := by
  have h2 : Tendsto (fun t : ℕ => Real.logb 2 (circuitStorageMax M t) / t) atTop (𝓝 L) := by
    simpa only [Function.comp_def, ← circuitStorageMax_eq_agreementMax, Nat.cast_pow,
      Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2),
      mul_one] using h.comp (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ)))
  exact tendsto_nhds_unique (tendsto_circuitStorageRate_all M) h2

open Filter Topology in
/-- Any arbitrary-alphabet growth limit `L` for the flat lattice `M.flats` equals
`CircuitAsymptoticStorageRate M`. -/
theorem circuitAsymptoticStorageRate_eq_of_agreementMax {m : ℕ} (M : FiniteMatroid m)
    (_hM : M.Reduced) {L : ℝ}
    (h : Tendsto (fun q : ℕ => Real.logb 2 (agreementMax M.flats q) / Real.logb 2 q)
      atTop (𝓝 L)) :
    CircuitAsymptoticStorageRate M = L :=
  circuitAsymptoticStorageRate_eq_of_agreementMax_all M h

/-- **Closure-invariance of storage sets**: instances with the same closed-set family have
identical storage sets at every blocklength `t`. -/
theorem storageSet_iff_of_closedSets_eq {v t : ℕ} {I₁ I₂ : IndexInstance v}
    (hcl : I₁.closedSets = I₂.closedSets) (S : Finset (Tuples v t)) :
    StorageSet I₁ S ↔ StorageSet I₂ S := by
  rw [storageSet_iff_closed_agreements, storageSet_iff_closed_agreements, hcl]

/-- Closure-invariance of finite-blocklength storage maxima. -/
theorem storageMax_eq_of_closedSets_eq {v : ℕ} {I₁ I₂ : IndexInstance v}
    (hcl : I₁.closedSets = I₂.closedSets) (t : ℕ) :
    storageMax I₁ t = storageMax I₂ t := by
  rw [storageMax_eq_agreementMax, storageMax_eq_agreementMax, hcl]

/-- Closure-invariance of the asymptotic storage rate `γ(I)`. -/
theorem asymptoticStorageRate_eq_of_closedSets_eq {v : ℕ} {I₁ I₂ : IndexInstance v}
    (hcl : I₁.closedSets = I₂.closedSets) :
    AsymptoticStorageRate I₁ = AsymptoticStorageRate I₂ := by
  simp only [AsymptoticStorageRate, storageMax_eq_of_closedSets_eq hcl]

/-- Closure-invariance of the vanishing-error broadcast rate `β(I)`. -/
theorem broadcastRate_eq_of_closedSets_eq {v : ℕ} {I₁ I₂ : IndexInstance v}
    (hcl : I₁.closedSets = I₂.closedSets) :
    BroadcastRate I₁ = BroadcastRate I₂ := by
  rw [broadcastRate_eq_sub_storageRate, broadcastRate_eq_sub_storageRate,
    asymptoticStorageRate_eq_of_closedSets_eq hcl]

/-- Closure-invariance of the zero-error broadcast rate `β₀(I)`. -/
theorem zeroErrorBroadcastRate_eq_of_closedSets_eq {v : ℕ} {I₁ I₂ : IndexInstance v}
    (hcl : I₁.closedSets = I₂.closedSets) :
    ZeroErrorBroadcastRate I₁ = ZeroErrorBroadcastRate I₂ := by
  rw [zeroErrorBroadcastRate_eq_broadcastRate, zeroErrorBroadcastRate_eq_broadcastRate,
    broadcastRate_eq_of_closedSets_eq hcl]

/-- Every profile in `IndexPolymatroidFeasible I` is constant along `I.closureOf`. -/
theorem indexPolymatroidFeasible_eq_closureOf {v : ℕ} {I : IndexInstance v}
    {h : Profile v} (hh : h ∈ IndexPolymatroidFeasible I) (S : Finset (Fin v)) :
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
        (hSU ▸ hh.1.2.1 (Finset.subset_insert i (S ∪ U)))
      have hsm := hh.1.2.2 (S ∪ U) (insert i S)
      have hunion : (S ∪ U) ∪ insert i S = insert i (S ∪ U) := by
        ext x; simp; tauto
      have hcap : S ⊆ (S ∪ U) ∩ insert i S :=
        Finset.subset_inter Finset.subset_union_left (Finset.subset_insert i S)
      rw [hunion] at hsm
      linarith [hh.1.2.1 hcap]
  have hF_eq : h F = h S := by
    have := hU_eq F (Finset.Subset.refl F)
    rwa [Finset.union_eq_right.mpr hSF] at this
  have hF_closed : F ∈ I.closedSets := by
    rw [IndexInstance.mem_closedSets]
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hle1 : h S ≤ h (insert i S) := hh.1.2.1 (Finset.subset_insert i S)
    have hle2 : h (insert i S) ≤ h (insert i F) :=
      hh.1.2.1 (Finset.insert_subset_insert i hSF)
    have hins := indexPolymatroidFeasible_insert_of_subset hh hi
    linarith
  have hclF : I.closureOf S ⊆ F := I.closureOf_minimal hF_closed hSF
  exact le_antisymm
    ((hh.1.2.1 hclF).trans_eq hF_eq)
    (hh.1.2.1 (I.subset_closureOf S))

/-- Closure-invariance of the polymatroidal feasible region `IndexPolymatroidFeasible`. -/
theorem indexPolymatroidFeasible_eq_of_closedSets_eq {v : ℕ} {I₁ I₂ : IndexInstance v}
    (hcl : I₁.closedSets = I₂.closedSets) :
    IndexPolymatroidFeasible I₁ = IndexPolymatroidFeasible I₂ := by
  have hcl_op : I₁.closureOf = I₂.closureOf := by
    funext S
    simp [IndexInstance.closureOf, hcl]
  have hsub : ∀ {J₁ J₂ : IndexInstance v}, J₁.closureOf = J₂.closureOf →
      IndexPolymatroidFeasible J₁ ⊆ IndexPolymatroidFeasible J₂ := by
    intro J₁ J₂ hop h hh
    refine ⟨hh.1, hh.2.1, fun i => ?_⟩
    have hins_sub : insert i (J₂.side i) ⊆ J₁.closureOf (J₂.side i) := by
      rw [hop]
      refine Finset.insert_subset ?_ (J₂.subset_closureOf (J₂.side i))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun F hF hSF =>
        (J₂.mem_closedSets.mp hF) i hSF⟩
    have h1 := hh.1.2.1 (Finset.subset_insert i (J₂.side i))
    have h2 := hh.1.2.1 hins_sub
    have h3 := indexPolymatroidFeasible_eq_closureOf hh (J₂.side i)
    linarith
  exact Set.Subset.antisymm (hsub hcl_op) (hsub hcl_op.symm)

/-- Closure-invariance of the polymatroidal outer bound `β_PM(I)`. -/
theorem polymatroidBroadcastBound_eq_of_closedSets_eq {v : ℕ} {I₁ I₂ : IndexInstance v}
    (hcl : I₁.closedSets = I₂.closedSets) :
    polymatroidBroadcastBound I₁ = polymatroidBroadcastBound I₂ := by
  simp only [polymatroidBroadcastBound, indexPolymatroidFeasible_eq_of_closedSets_eq hcl]

/-- **MAIS–Polymatroid–Broadcast hierarchy** for every single-unicast index instance `I` and
every acyclic induced subset `A`: `|A| ≤ β_PM(I) ≤ β(I) = β₀(I)`. -/
theorem mais_le_polymatroid_le_broadcastRate {v : ℕ} (I : IndexInstance v)
    {A : Finset (Fin v)} (hA : I.IsAcyclic A) :
    (A.card : ℝ) ≤ polymatroidBroadcastBound I ∧
      polymatroidBroadcastBound I ≤ BroadcastRate I ∧
      BroadcastRate I = ZeroErrorBroadcastRate I :=
  ⟨card_le_polymatroidBroadcastBound_of_isAcyclic I hA,
    polymatroidBroadcastBound_le_broadcastRate I,
    (zeroErrorBroadcastRate_eq_broadcastRate I).symm⟩

end ClosureSystems

end IndexCoding
