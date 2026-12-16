module

public import IndexCoding.CircuitGraph
public import IndexCoding.Defs
public import IndexCoding.MainTheorem
public import IndexCoding.MatroidReduction
public import IndexCoding.StorageDuality
public import IndexCoding.TypeAchievability
public import K2.Defs
public import K2.MainTheorem
public import NetworkCoding.Defs
public import NetworkCoding.DiamondRelay
public import NetworkCoding.DiamondSaturation
public import NetworkCoding.GapBridge
public import NetworkCoding.IndexToDAG

@[expose] public section

/-!
# Network Coding Capacity Uncomputability: Main Theorem Assembly & Axiom Gate

This module is the top-level integration gate for the Multiple-Unicast
Network Coding: Noiseless Unit-Edge DAGs & Noisy Primitive Diamond Networks), assembling
all 13 `NetworkCoding` modules (`Defs`, `BroadcastLowerCert`, `DiamondCoupling`,
`DiamondExtraction`, `DiamondDouble`, `DiamondFresh`, `DiamondSaturation`,
`DiamondBalance`, `DiamondRounding`, `DiamondRelay`, `IndexToDAG`, `GapBridge`,
`MainTheorem`).

## Theorem Scope & Unconditionality Summary
1. **100% Unconditional Noisy 2-Relay Diamond Theorems** (from `K2.MainTheorem`, ZERO extra
   axioms): `diamond_saturation_undecidable`, `diamond_numerical_uncomputable` (with
   `diamond_numerical_uncomputable_via_cutSearch`), `no_diamond_approximation_scheme`
   (dyadic alias), `no_diamond_rational_approximation_scheme` (signed-rational `1 / (k + 1)`
   formulation on typed `PrimitiveDiamondNet`), `diamond_capacity_uncomputable` (with three
   independent proofs: direct DMBC product reduction, `diamond_capacity_uncomputable_via_pow`,
   and `diamond_capacity_uncomputable_via_gridRefine`), integer-budget restrictions
   `diamond_numerical_uncomputable_on_intBudgets` and
   `diamond_capacity_uncomputable_on_intBudgets`, equal-positive-integer-link restrictions
   `diamond_fixed_error_uncomputable_on_equal_links`,
   `diamond_numerical_uncomputable_on_equal_links`, and
   `diamond_saturation_undecidable_on_equal_links`, strictly-positive-dyadic equal-link
   restrictions `diamond_fixed_error_uncomputable_on_positive_dyadic` and
   `diamond_numerical_uncomputable_on_positive_dyadic` (via `DiamondRounding`), non-RE
   cut-infeasibility
   `diamond_not_cutFeasible_not_re` / `diamond_strict_cut_not_re`, partial-recursive
   `.not_partrec` variants, and `no_computable_diamond_alphabet_algorithm_family`.
2. **100% Unconditional Noiseless Matroid-to-DAG Equivalences, Storage-Witness &
   Flat-Lattice Identities, & Quantitative Sandwiches** (ZERO extra axioms):
   `dag_unit_capacity_iff_almostEntropic` (for the splitter gadget
   `G_M = dagOfIndex (circuitGraph M) (circuitK M)`, where `0 < k ≤ β` yields `C = k / β`;
   the general positive case is `min 1 (k / β)`), `dag_unit_capacity_iff_forall_storage_witness`,
   `dag_circuit_capacity_eq_of_flat_agreementMax`,
   `dag_eventually_zeroError_of_almostEntropic`,
   `dagPow_dag_unit_capacity_iff_almostEntropic`, `dag_almostEntropic_iff_successExponent`,
   `dagPow_dag_almostEntropic_iff_successExponent`, `dag_quantitative_sandwich_dimension_free`
   (6-conjunct view), `dag_quantitative_sandwich_incidence_free` (full 8-conjunct sandwich),
   `dag_flatWidth_gap_lower_bound`, `dag_strict_two_mul_gap_of_lt_one`,
   `dag_quantitative_sandwich_linear`, `dag_quantitative_sandwich_sharp`,
   `dag_unit_rate_fiber_deficit_bounds`, `dag_unit_rate_fiber_rank_and_submod_stability`,
   finite-block strong converses (including `dag_unit_rate_success_le_of_flatWidth` and
   `dag_success_le_capacity`), finite-width exact zero-error perfection & density bounds
   (`dag_circuit_zeroError_iff_circuitStorageMax`,
   `dag_circuit_storageMax_of_optimalNetSuccess`, `dag_circuit_zeroError_of_small_error`),
   polymatroidal & MAIS capacity outer bounds (`dag_capacity_le_polymatroid_bound`,
   `dag_capacity_le_mais_bound`), closure-system invariance
   (`dag_capacity_eq_of_closedSets_eq`), small-matroid exact unit capacity
   (`dag_circuit_unit_capacity_of_small_matroid`), and amplified zero-error achievability
   bridges (`dagPow_dag_eventually_zeroError_matched_of_storageSet`,
   `dagPow_dag_eventually_zeroError_of_entropyDistance`).
3. **Effective Reductions from `IndexCoding.AlmostEntropicUndecidable`** (implications):
   `dag_threshold_undecidable_of_almostEntropicUndecidable`,
   `zeroError_dag_threshold_undecidable_of_almostEntropicUndecidable`, and their
   promise-threshold counterparts.
4. **Conditional Noiseless DAG Numerical Frontier Implications** (one-way implications; no
   general-DAG converse is proved or claimed):
   - Conditional on `NonAlmostEntropicNotRE` (`↔ ¬ IndexCoding.NonAlmostEntropicSemidecidable`,
     refutation of Kupavskii–Terekhov Conjecture 10.2):
     `dag_not_unitFeasible_not_re_of_nonAlmostEntropicNotRE`,
     `dag_numerical_uncomputable_of_nonAlmostEntropicNotRE`,
     `dag_no_rational_approximation_scheme_of_nonAlmostEntropicNotRE`,
     `dag_capacity_uncomputable_of_nonAlmostEntropicNotRE`, and their zero-error and
     partial-recursive variants.
   - Conditional on `AlmostEntropicUndecidable` plus a **computable** gap exponent `g`
     (DAG-level via `DAGThresholdUndecidableFor.numerical_of_gap`, or reduced-matroid
     entropy-distance / DAG-deficit level without needing `KTCriterion` or `KTTheorem10_3`):
     `dag_numerical_uncomputable_of_computable_gap`,
     `dag_capacity_uncomputable_of_computable_gap`,
     `dag_numerical_uncomputable_of_computable_matroid_entropyDistance_gap`,
     `dag_capacity_uncomputable_of_computable_matroid_entropyDistance_gap`,
     `dag_capacity_uncomputable_of_computable_matroid_dag_gap`, and zero-error variants.
   - **No unconditional noiseless DAG numerical uncomputability theorem is proved or claimed**
     (Kupavskii–Terekhov Conjecture 10.2 remains open).

Every theorem in this module is completely proved without unfinished placeholders,
custom axioms, or unsafe escape hatches, depending ONLY on the three standard Lean
axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace NetworkCoding

open scoped Classical

set_option synthInstance.maxSize 1536

private lemma primrec₂_pow : Primrec₂ (fun a b : ℕ => a ^ b) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

/-! ## Section 1: Product-Form Diamond & Computable `K2.RationalDMBC → RawDiamond` Bridge -/

/-- Product-form primitive diamond network built from a rational two-receiver DMBC `W`
and nonnegative rational link budgets `(c1, c2)`. -/
def productDiamond (W : K2.RationalDMBC) (c1 c2 : ℚ) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) :
    PrimitiveDiamondNet where
  a := W.a
  b := W.b
  c := W.c
  a_pos := W.a_pos
  b_pos := W.b_pos
  c_pos := W.c_pos
  W x y z := W.W_Y x y * W.W_Z x z
  W_nonneg x y z := mul_nonneg (W.W_Y_nonneg x y) (W.W_Z_nonneg x z)
  W_sum_one x := by
    simp_rw [← Finset.mul_sum, W.W_Z_sum_one x, mul_one, W.W_Y_sum_one x]
  c1 := c1
  c2 := c2
  c1_nonneg := hc1
  c2_nonneg := hc2

/-- Primitive-recursive raw-table builder for `productDiamond W i j` directly from
`K2.RawDMBC` and natural link budgets `(i, j)`. -/
def rawProductDiamondOfRaw (raw : K2.RawDMBC) (i j : ℕ) : RawDiamond :=
  let a := raw.1
  let b := raw.2.1
  let c := raw.2.2.1
  let lY := raw.2.2.2.1
  let lZ := raw.2.2.2.2
  let table : List (ℕ × ℕ) :=
    (List.range (a * (b * c))).map fun k =>
      let x := k / (b * c)
      let yz := k % (b * c)
      let y := yz / c
      let z := yz % c
      let pY := lY.getD (x * b + y) (0, 1)
      let pZ := lZ.getD (x * c + z) (0, 1)
      K2.reduceFrac (pY.1 * pZ.1, pY.2 * pZ.2)
  ((a, b, c, table), (i, 1), (j, 1))

def rawProductDiamond (W : K2.RationalDMBC) (i j : ℕ) : RawDiamond :=
  rawProductDiamondOfRaw W.toRaw i j

lemma primrec_rawProductDiamondOfRaw :
    Primrec (fun t : K2.RawDMBC × ℕ × ℕ => rawProductDiamondOfRaw t.1 t.2.1 t.2.2) := by
  have ha : Primrec (fun t : K2.RawDMBC × ℕ × ℕ => t.1.1) := Primrec.fst.comp Primrec.fst
  have hb : Primrec (fun t : K2.RawDMBC × ℕ × ℕ => t.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hc : Primrec (fun t : K2.RawDMBC × ℕ × ℕ => t.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hlY : Primrec (fun t : K2.RawDMBC × ℕ × ℕ => t.1.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hlZ : Primrec (fun t : K2.RawDMBC × ℕ × ℕ => t.1.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hrange : Primrec (fun t : K2.RawDMBC × ℕ × ℕ =>
      List.range (t.1.1 * (t.1.2.1 * t.1.2.2.1))) :=
    Primrec.list_range.comp (Primrec.nat_mul.comp ha (Primrec.nat_mul.comp hb hc))
  have hstep : Primrec (fun p : (K2.RawDMBC × ℕ × ℕ) × ℕ =>
      let b := p.1.1.2.1
      let c := p.1.1.2.2.1
      let lY := p.1.1.2.2.2.1
      let lZ := p.1.1.2.2.2.2
      let k := p.2
      let x := k / (b * c)
      let yz := k % (b * c)
      let y := yz / c
      let z := yz % c
      let pY := lY.getD (x * b + y) (0, 1)
      let pZ := lZ.getD (x * c + z) (0, 1)
      K2.reduceFrac (pY.1 * pZ.1, pY.2 * pZ.2)) := by
    have pb : Primrec (fun p : (K2.RawDMBC × ℕ × ℕ) × ℕ => p.1.1.2.1) := hb.comp Primrec.fst
    have pc : Primrec (fun p : (K2.RawDMBC × ℕ × ℕ) × ℕ => p.1.1.2.2.1) := hc.comp Primrec.fst
    have plY : Primrec (fun p : (K2.RawDMBC × ℕ × ℕ) × ℕ => p.1.1.2.2.2.1) := hlY.comp Primrec.fst
    have plZ : Primrec (fun p : (K2.RawDMBC × ℕ × ℕ) × ℕ => p.1.1.2.2.2.2) := hlZ.comp Primrec.fst
    have pk : Primrec (fun p : (K2.RawDMBC × ℕ × ℕ) × ℕ => p.2) := Primrec.snd
    have pbc := Primrec.nat_mul.comp pb pc
    have px := Primrec.nat_div.comp pk pbc
    have pyz := Primrec.nat_mod.comp pk pbc
    have py := Primrec.nat_div.comp pyz pc
    have pz := Primrec.nat_mod.comp pyz pc
    have pidxY := Primrec.nat_add.comp (Primrec.nat_mul.comp px pb) py
    have pidxZ := Primrec.nat_add.comp (Primrec.nat_mul.comp px pc) pz
    have ppY := (Primrec.list_getD (0, 1)).comp plY pidxY
    have ppZ := (Primrec.list_getD (0, 1)).comp plZ pidxZ
    exact K2.primrec_reduceFrac.comp
      ((Primrec.nat_mul.comp (Primrec.fst.comp ppY) (Primrec.fst.comp ppZ)).pair
        (Primrec.nat_mul.comp (Primrec.snd.comp ppY) (Primrec.snd.comp ppZ)))
  have htable := Primrec.list_map hrange hstep.to₂
  have hi : Primrec (fun t : K2.RawDMBC × ℕ × ℕ => (t.2.1, 1)) :=
    (Primrec.fst.comp Primrec.snd).pair (Primrec.const 1)
  have hj : Primrec (fun t : K2.RawDMBC × ℕ × ℕ => (t.2.2, 1)) :=
    (Primrec.snd.comp Primrec.snd).pair (Primrec.const 1)
  exact (ha.pair (hb.pair (hc.pair htable))).pair (hi.pair hj)

lemma primrec_rawProductDiamond :
    Primrec (fun t : K2.RationalDMBC × ℕ × ℕ => rawProductDiamond t.1 t.2.1 t.2.2) :=
  primrec_rawProductDiamondOfRaw.comp
    ((K2.RationalDMBC.primrec_toRaw.comp Primrec.fst).pair Primrec.snd)

lemma computable_rawProductDiamond :
    Computable (fun t : K2.RationalDMBC × ℕ × ℕ => rawProductDiamond t.1 t.2.1 t.2.2) :=
  primrec_rawProductDiamond.to_comp

private lemma nonnegRatPair_natCast (n : ℕ) : nonnegRatPair (n : ℚ) = (n, 1) := by
  simp [nonnegRatPair]

/-- Exact bit-for-bit equality between the primitive-recursive raw builder
`rawProductDiamond W i j` and `(productDiamond W i j _ _).toRaw`. -/
theorem rawProductDiamond_eq (W : K2.RationalDMBC) (i j : ℕ) :
    rawProductDiamond W i j =
      (productDiamond W (i : ℚ) (j : ℚ) (Nat.cast_nonneg i) (Nat.cast_nonneg j)).toRaw := by
  unfold rawProductDiamond rawProductDiamondOfRaw PrimitiveDiamondNet.toRaw productDiamond
  simp only [K2.RationalDMBC.toRaw, nonnegRatPair_natCast]
  congr 1
  congr 1
  congr 1
  congr 1
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    have hk : k < W.a * (W.b * W.c) := by simpa using hk1
    let kf : Fin (W.a * (W.b * W.c)) := ⟨k, hk⟩
    let xyz := finProdFinEquiv.symm kf
    let yz := finProdFinEquiv.symm xyz.2
    have hx_val : xyz.1.1 = k / (W.b * W.c) := by
      change (finProdFinEquiv.symm kf).1.1 = k / (W.b * W.c)
      simp [finProdFinEquiv_symm_apply, Fin.divNat, kf]
    have hyz_val : xyz.2.1 = k % (W.b * W.c) := by
      change (finProdFinEquiv.symm kf).2.1 = k % (W.b * W.c)
      simp [finProdFinEquiv_symm_apply, Fin.modNat, kf]
    have hy_val : yz.1.1 = (k % (W.b * W.c)) / W.c := by
      change (finProdFinEquiv.symm xyz.2).1.1 = (k % (W.b * W.c)) / W.c
      simp [finProdFinEquiv_symm_apply, Fin.divNat, hyz_val]
    have hz_val : yz.2.1 = (k % (W.b * W.c)) % W.c := by
      change (finProdFinEquiv.symm xyz.2).2.1 = (k % (W.b * W.c)) % W.c
      simp [finProdFinEquiv_symm_apply, Fin.modNat, hyz_val]
    have hidxY : (finProdFinEquiv (xyz.1, yz.1)).1 =
        (k / (W.b * W.c)) * W.b + (k % (W.b * W.c)) / W.c := by
      simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk, hx_val, hy_val]
      ring
    have hidxZ : (finProdFinEquiv (xyz.1, yz.2)).1 =
        (k / (W.b * W.c)) * W.c + (k % (W.b * W.c)) % W.c := by
      simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk, hx_val, hz_val]
      ring
    have hltY : (k / (W.b * W.c)) * W.b + (k % (W.b * W.c)) / W.c < W.a * W.b := by
      rw [← hidxY]; exact (finProdFinEquiv (xyz.1, yz.1)).2
    have hltZ : (k / (W.b * W.c)) * W.c + (k % (W.b * W.c)) % W.c < W.a * W.c := by
      rw [← hidxZ]; exact (finProdFinEquiv (xyz.1, yz.2)).2
    have hgetY : (List.ofFn (fun t : Fin (W.a * W.b) =>
        K2.ratToPair (W.W_Y (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2))).getD
        ((k / (W.b * W.c)) * W.b + (k % (W.b * W.c)) / W.c) (0, 1) =
        K2.ratToPair (W.W_Y xyz.1 yz.1) := by
      rw [List.getD_eq_getElem _ _ (by simpa using hltY)]
      simp only [List.getElem_ofFn]
      have hfin : (⟨(k / (W.b * W.c)) * W.b + (k % (W.b * W.c)) / W.c, hltY⟩ : Fin (W.a * W.b)) =
          finProdFinEquiv (xyz.1, yz.1) := Fin.ext hidxY.symm
      rw [hfin, Equiv.symm_apply_apply]
    have hgetZ : (List.ofFn (fun t : Fin (W.a * W.c) =>
        K2.ratToPair (W.W_Z (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2))).getD
        ((k / (W.b * W.c)) * W.c + (k % (W.b * W.c)) % W.c) (0, 1) =
        K2.ratToPair (W.W_Z xyz.1 yz.2) := by
      rw [List.getD_eq_getElem _ _ (by simpa using hltZ)]
      simp only [List.getElem_ofFn]
      have hfin : (⟨(k / (W.b * W.c)) * W.c + (k % (W.b * W.c)) % W.c, hltZ⟩ : Fin (W.a * W.c)) =
          finProdFinEquiv (xyz.1, yz.2) := Fin.ext hidxZ.symm
      rw [hfin, Equiv.symm_apply_apply]
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [hgetY, hgetZ]
    have hqY := K2.ratToPair_valid (W.W_Y xyz.1 yz.1) (W.W_Y_nonneg _ _)
    have hqZ := K2.ratToPair_valid (W.W_Z xyz.1 yz.2) (W.W_Z_nonneg _ _)
    have heqY : ((K2.ratToPair (W.W_Y xyz.1 yz.1)).1 : ℚ) /
        ((K2.ratToPair (W.W_Y xyz.1 yz.1)).2 : ℚ) = W.W_Y xyz.1 yz.1 := by
      rw [← K2.pairToRat_eq_div _ hqY.1 hqY.2,
        K2.pairToRat_ratToPair _ (W.W_Y_nonneg _ _) hqY.1 hqY.2]
    have heqZ : ((K2.ratToPair (W.W_Z xyz.1 yz.2)).1 : ℚ) /
        ((K2.ratToPair (W.W_Z xyz.1 yz.2)).2 : ℚ) = W.W_Z xyz.1 yz.2 := by
      rw [← K2.pairToRat_eq_div _ hqZ.1 hqZ.2,
        K2.pairToRat_ratToPair _ (W.W_Z_nonneg _ _) hqZ.1 hqZ.2]
    rw [K2.reduceFrac_eq_ratToPair _ _ (Nat.mul_pos hqY.1 hqZ.1)]
    have hprod : ((((K2.ratToPair (W.W_Y xyz.1 yz.1)).1 *
          (K2.ratToPair (W.W_Z xyz.1 yz.2)).1 : ℕ) : ℚ) /
        (((K2.ratToPair (W.W_Y xyz.1 yz.1)).2 *
          (K2.ratToPair (W.W_Z xyz.1 yz.2)).2 : ℕ) : ℚ)) =
        W.W_Y xyz.1 yz.1 * W.W_Z xyz.1 yz.2 := by
      push_cast
      rw [mul_div_mul_comm, heqY, heqZ]
    rw [hprod]
    rfl

set_option maxHeartbeats 800000 in
private lemma computable_rawProductDiamond_comp {α : Type*} [Primcodable α]
    {W : α → K2.RationalDMBC} {i j : α → ℕ}
    (hW : Computable W) (hi : Computable i) (hj : Computable j) :
    Computable (fun x => rawProductDiamond (W x) (i x) (j x)) :=
  Computable.comp (f := fun p : K2.RationalDMBC × ℕ × ℕ => rawProductDiamond p.1 p.2.1 p.2.2)
    (g := fun x : α => (W x, i x, j x))
    computable_rawProductDiamond (hW.pair (hi.pair hj))

/-! ## Section 3: Diamond Uncomputability Contracts & Direct Reductions from `K2.MainTheorem` -/

/-- Exact saturation equivalence for product-form primitive diamond networks
(discharged by `NetworkCoding.DiamondRelay`). -/
def DiamondSaturationContract : Prop :=
  ∀ (W : K2.RationalDMBC) (c1 c2 : ℚ) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2),
    DiamondCapacity (productDiamond W c1 c2 hc1 hc2) = (c1 : ℝ) + (c2 : ℝ) ↔
      K2.InCapacityRegion W ((c1 : ℝ), (c2 : ℝ))

/-- Parallel-copy amplification contract for primitive diamond networks
(discharged by `NetworkCoding.GapBridge`): for every `D` and `k > 0`, there is a
computably raw-encoded `k`-copy diamond whose capacity equals `k * DiamondCapacity D`. -/
def DiamondPowContract : Prop :=
  ∃ (pow : PrimitiveDiamondNet → ℕ → PrimitiveDiamondNet)
    (rawPow : RawDiamond → ℕ → RawDiamond),
    Computable₂ rawPow ∧
    ∀ (D : PrimitiveDiamondNet) (k : ℕ), 0 < k →
      rawPow D.toRaw k = (pow D k).toRaw ∧
      DiamondCapacity (pow D k) = (k : ℝ) * DiamondCapacity D

/-- No computable family of programs indexed by alphabet sizes `(D.a, D.b, D.c)` can
approximate `DiamondCapacity D` within any fixed additive error `ε > 0`. -/
def NoComputableDiamondAlphabetAlgorithmFamily : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ¬ ∃ gen : ℕ × ℕ × ℕ → Nat.Partrec.Code, Computable gen ∧
      ∀ D : PrimitiveDiamondNet,
        ∃ q : RawEstimate,
          Encodable.encode q ∈ (gen (D.a, D.b, D.c)).eval (Encodable.encode D.toRaw) ∧
          |estimateValue q - DiamondCapacity D| ≤ ε

/-- Natural-grid split lemma: if `R ≤ SumCapacity W`, there is a nonnegative integer
split `i + j = R - 2` (with truncated subtraction in `ℕ`) lying inside `CapacityRegion W`. -/
private lemma exists_nat_split_inCapacityRegion {W : K2.RationalDMBC} {R : ℕ}
    (hR : (R : ℝ) ≤ K2.SumCapacity W) :
    ∃ i : ℕ, i ≤ R - 2 ∧ K2.InCapacityRegion W ((i : ℝ), (((R - 2 - i : ℕ) : ℝ))) := by
  by_cases hR2 : R < 2
  · have hsub : R - 2 = 0 := Nat.sub_eq_zero_of_le (by omega)
    refine ⟨0, by omega, ?_⟩
    simp [hsub]
    exact K2.zero_mem_capacityRegion W
  · push Not at hR2
    have hlt : (R : ℝ) - 1 < K2.SumCapacity W := by linarith
    obtain ⟨s, ⟨pair, hpair, rfl⟩, hs⟩ := exists_lt_of_lt_csSup (K2.sumCapacity_nonempty W) hlt
    have hr1 : 0 ≤ pair.1 := hpair.1
    have hr2 : 0 ≤ pair.2 := hpair.2.1
    set a : ℕ := Nat.floor pair.1
    set b : ℕ := Nat.floor pair.2
    have ha1 : (a : ℝ) ≤ pair.1 := Nat.floor_le hr1
    have ha2 : pair.1 < (a : ℝ) + 1 := Nat.lt_floor_add_one pair.1
    have hb1 : (b : ℝ) ≤ pair.2 := Nat.floor_le hr2
    have hb2 : pair.2 < (b : ℝ) + 1 := Nat.lt_floor_add_one pair.2
    have hab_real : (R : ℝ) < ((a + b + 3 : ℕ) : ℝ) := by
      push_cast; linarith
    have hab_nat : R < a + b + 3 := by exact_mod_cast hab_real
    have hge : R - 2 ≤ a + b := by omega
    set i : ℕ := min a (R - 2)
    have hi_le : i ≤ R - 2 := min_le_right _ _
    have hi_a : i ≤ a := min_le_left _ _
    have hj_b : R - 2 - i ≤ b := by omega
    refine ⟨i, hi_le, ?_⟩
    have hi_r : (i : ℝ) ≤ pair.1 := le_trans (by exact_mod_cast hi_a) ha1
    have hj_r : ((R - 2 - i : ℕ) : ℝ) ≤ pair.2 := le_trans (by exact_mod_cast hj_b) hb1
    exact K2.inCapacityRegion_downward hpair (Nat.cast_nonneg i)
      (Nat.cast_nonneg (R - 2 - i)) hi_r hj_r

/-- Conversely, if `SumCapacity W ≤ R - 4`, no integer split `i + j = R - 2` lies in
`CapacityRegion W`. -/
private lemma not_inCapacityRegion_nat_split {W : K2.RationalDMBC} {R : ℕ}
    (hR : K2.SumCapacity W ≤ (R : ℝ) - 4) {i : ℕ} (hi : i ≤ R - 2) :
    ¬ K2.InCapacityRegion W ((i : ℝ), (((R - 2 - i : ℕ) : ℝ))) := by
  intro hin
  have h0 : 0 ≤ K2.SumCapacity W := by
    have hz := K2.le_sumCapacity (K2.zero_mem_capacityRegion W)
    simpa using hz
  have hR4_real : (4 : ℝ) ≤ (R : ℝ) := by linarith
  have hR4 : 4 ≤ R := by exact_mod_cast hR4_real
  have hsum := K2.le_sumCapacity hin
  have hij_nat : i + (R - 2 - i) = R - 2 := by omega
  have hij_real : (i : ℝ) + ((R - 2 - i : ℕ) : ℝ) = (R : ℝ) - 2 := by
    have h1 : ((i + (R - 2 - i) : ℕ) : ℝ) = ((R - 2 : ℕ) : ℝ) := by exact_mod_cast hij_nat
    push_cast at h1
    rw [Nat.cast_sub (by omega : 2 ≤ R)] at h1
    simpa using h1
  linarith

/-- Bounded universal quantification over `i < bound x` is computable for any
`Computable₂` boolean predicate `p`, via terminating `Partrec.rfind`. -/
private lemma computable_all_range {α : Type*} [Primcodable α]
    (p : α → ℕ → Bool) (hp : Computable₂ p)
    (bound : α → ℕ) (hb : Computable bound) :
    Computable (fun x : α => (List.range (bound x)).all (p x)) := by
  let stop : α → ℕ →. Bool := fun x i =>
    Part.some (decide (i = bound x) || !(p x i))
  have hstop : Partrec₂ stop := by
    have heq : Computable (fun t : α × ℕ => decide (t.2 = bound t.1)) :=
      Primrec.eq.decide.to_comp.comp Computable.snd (hb.comp Computable.fst)
    have hnot : Computable (fun t : α × ℕ => !(p t.1 t.2)) :=
      Primrec.not.to_comp.comp hp
    exact (Primrec.or.to_comp.comp heq hnot).partrec.to₂
  have hfind : Partrec (fun x : α => Nat.rfind (stop x)) := Partrec.rfind hstop
  have htot : ∀ x : α, (Nat.rfind (stop x)).Dom := fun x => by
    rw [Nat.rfind_dom]
    exact ⟨bound x, by simp [stop], fun _ => trivial⟩
  let firstBad : α → ℕ := fun x => (Nat.rfind (stop x)).get (htot x)
  have hfirstBad : Computable firstBad :=
    Partrec.of_eq_tot hfind fun x => Part.get_mem (htot x)
  have hcmp : Computable (fun x : α => decide (firstBad x = bound x)) :=
    Primrec.eq.decide.to_comp.comp hfirstBad hb
  refine hcmp.of_eq fun x => ?_
  have hspec := Nat.rfind_spec (Part.get_mem (htot x))
  have hmin : ∀ {m : ℕ}, m < firstBad x → (decide (m = bound x) || !(p x m)) = false := by
    intro m hm
    have hne := Nat.rfind_min (Part.get_mem (htot x)) hm
    simpa [stop] using hne
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, List.all_eq_true]
  constructor
  · intro heq i hi
    have hlt : i < firstBad x := by rw [heq]; exact List.mem_range.mp hi
    have hf := hmin hlt
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hf
    exact hf.2
  · intro hall
    by_contra hne
    have hle : firstBad x ≤ bound x := by
      by_contra hgt
      push Not at hgt
      have hf := hmin hgt
      simp at hf
    have hlt : firstBad x < bound x := lt_of_le_of_ne hle hne
    have hpi : p x (firstBad x) = true := hall _ (List.mem_range.mpr hlt)
    have htrue : (decide (firstBad x = bound x) || !(p x (firstBad x))) = true := by
      simpa [stop] using hspec
    simp [hne, hpi] at htrue

/-- Direct natural-grid undecidability of diamond saturation from `DiamondSaturationContract`,
using `K2.enumeratedCatalogue` + `K2.pointwiseChannelTransfer` + `K2.FA.halting_reduction`. -/
theorem diamondSaturationUndecidable_of_saturation (hsat : DiamondSaturationContract) :
    DiamondSaturationUndecidable := by
  obtain ⟨G, hG, hGspec⟩ := K2.enumeratedCatalogue
  obtain ⟨chan, bench, hchan, hbench, hptSpec⟩ := K2.pointwiseChannelTransfer
  obtain ⟨compile, hcomp, hred⟩ := K2.FA.halting_reduction
  let denom : Nat.Partrec.Code → ℕ := fun c => K2.Catalogue.denominator (compile c) 2
  have hdenom : Computable denom :=
    K2.Catalogue.primrec_denominator.to_comp.comp hcomp (Computable.const 2)
  rintro ⟨d, hd, hdspec⟩
  let W : Nat.Partrec.Code → ℕ → K2.RationalDMBC :=
    fun c k => chan (G (compile c) k) 1 (denom c) 4
  let R : Nat.Partrec.Code → ℕ → ℕ :=
    fun c k => bench (G (compile c) k) 1 (denom c) 4
  have harg : Computable (fun p : Nat.Partrec.Code × ℕ =>
      (G (compile p.1) p.2, (1 : ℕ), denom p.1, (4 : ℕ))) :=
    (hG.comp (hcomp.comp Computable.fst) Computable.snd).pair
      ((Computable.const 1).pair ((hdenom.comp Computable.fst).pair (Computable.const 4)))
  have hW : Computable (fun p : Nat.Partrec.Code × ℕ => W p.1 p.2) := hchan.comp harg
  have hR : Computable (fun p : Nat.Partrec.Code × ℕ => R p.1 p.2) := hbench.comp harg
  let T : Nat.Partrec.Code × ℕ → ℕ := fun p => R p.1 p.2 - 2
  have hT : Computable T :=
    Primrec.nat_sub.to_comp.comp hR (Computable.const 2)
  let splitFails : (Nat.Partrec.Code × ℕ) → ℕ → Bool := fun p i =>
    !(d (rawProductDiamond (W p.1 p.2) i (T p - i)))
  have hsplitFails : Computable₂ splitFails := by
    have h1 : Computable (fun q : (Nat.Partrec.Code × ℕ) × ℕ => W q.1.1 q.1.2) :=
      hW.comp Computable.fst
    have h2 : Computable (fun q : (Nat.Partrec.Code × ℕ) × ℕ => T q.1 - q.2) :=
      Primrec.nat_sub.to_comp.comp (hT.comp Computable.fst) Computable.snd
    have hraw : Computable (fun q : (Nat.Partrec.Code × ℕ) × ℕ =>
        rawProductDiamond (W q.1.1 q.1.2) q.2 (T q.1 - q.2)) :=
      computable_rawProductDiamond_comp h1 Computable.snd h2
    exact (Primrec.not.to_comp.comp (hd.comp hraw)).to₂
  let fails : Nat.Partrec.Code → ℕ → Bool := fun c k =>
    (List.range (T (c, k) + 1)).all (splitFails (c, k))
  have hfails : Computable (fun p : Nat.Partrec.Code × ℕ => fails p.1 p.2) :=
    computable_all_range splitFails hsplitFails (fun p => T p + 1)
      (Primrec.succ.to_comp.comp hT)
  let searchP : Nat.Partrec.Code → ℕ →. Bool := fun c k => Part.some (fails c k)
  have hsearch : Partrec (fun c : Nat.Partrec.Code => Nat.rfind (searchP c)) :=
    Partrec.rfind (show Partrec₂ searchP from hfails.partrec.to₂)
  have hdom_iff : ∀ c : Nat.Partrec.Code,
      (Nat.rfind (searchP c)).Dom ↔ ¬ (c.eval 0).Dom := by
    intro c
    rw [Nat.rfind_dom]
    have hiff_ex : (∃ n : ℕ, true ∈ searchP c n ∧
        ∀ {k : ℕ}, k < n → (searchP c k).Dom) ↔ ∃ k : ℕ, fails c k = true := by
      constructor
      · rintro ⟨k, hk, _⟩; exact ⟨k, by simpa [searchP] using hk⟩
      · rintro ⟨k, hk⟩; exact ⟨k, by simpa [searchP] using hk, fun _ => trivial⟩
    rw [hiff_ex]
    obtain ⟨hnGen, hwt, hyes, hno⟩ := hred c
    have hden_pos : 0 < denom c := by
      dsimp only [denom]; unfold K2.Catalogue.denominator; positivity
    have hu_eq : ((1 : ℕ) : ℝ) / (denom c : ℝ) =
        (K2.Catalogue.u (compile c).nGen (K2.Catalogue.width (compile c) 2) : ℝ) := by
      dsimp only [denom]; rw [K2.Catalogue.u_fraction]; push_cast; rfl
    obtain ⟨hGyes, hGno⟩ := hGspec (compile c)
    constructor
    · rintro ⟨k, hfk⟩ hhalt
      obtain ⟨σ, hσ⟩ := hyes hhalt
      have hval_yes : (((1 : ℕ) : ℝ) / (denom c : ℝ)) ^ σ.N ≤ (G (compile c) k).val σ.N := by
        rw [hu_eq]; exact hGyes σ hσ k
      have hcap : (R c k : ℝ) ≤ K2.SumCapacity (W c k) :=
        (hptSpec (G (compile c) k) 1 (denom c) 4 Nat.one_pos hden_pos le_rfl).1
          ⟨σ.N, σ.N_pos, hval_yes⟩
      obtain ⟨i, hi, hin⟩ := exists_nat_split_inCapacityRegion hcap
      have hall := List.all_eq_true.mp hfk i (List.mem_range.mpr (Nat.lt_succ_of_le hi))
      have hsat_i : DiamondCapacity
          (productDiamond (W c k) (i : ℚ) ((T (c, k) - i : ℕ) : ℚ)
            (Nat.cast_nonneg i) (Nat.cast_nonneg (T (c, k) - i))) =
          ((i : ℚ) : ℝ) + (((T (c, k) - i : ℕ) : ℚ) : ℝ) := by
        rw [hsat]
        simpa [T] using hin
      have hd_true : d (rawProductDiamond (W c k) i (T (c, k) - i)) = true := by
        rw [rawProductDiamond_eq, hdspec]
        exact hsat_i
      simp [splitFails, hd_true] at hall
    · intro hnhalt
      obtain ⟨C⟩ := K2.Catalogue.source_exists (compile c) 2
      obtain ⟨k, hk⟩ := hGno C
      refine ⟨k, List.all_eq_true.mpr fun i hi => ?_⟩
      have hi_le : i ≤ R c k - 2 := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
      have hgap_fa : ∀ σ : SubgroupTestValue.FiniteAction (compile c).nGen,
          (1 : ℝ) / ((2 : ℕ) : ℝ) ≤ 1 - (compile c).value σ := fun σ => by
        simpa using hno hnhalt σ
      have hval_no : ∀ n : ℕ, 0 < n →
          (G (compile c) k).val n ≤ ((((1 : ℕ) : ℝ) / (denom c : ℝ)) / 4) ^ n := by
        intro n hn
        rw [hk n, hu_eq]
        exact K2.PartitionSum.source_no_val C hnGen hwt (by decide : 0 < 2) hgap_fa hn
      have hcap : K2.SumCapacity (W c k) ≤ (R c k : ℝ) - 4 := by
        simpa using (hptSpec (G (compile c) k) 1 (denom c) 4 Nat.one_pos hden_pos le_rfl).2 hval_no
      have hnot_in := not_inCapacityRegion_nat_split hcap hi_le
      have hnot_sat : DiamondCapacity
          (productDiamond (W c k) (i : ℚ) ((T (c, k) - i : ℕ) : ℚ)
            (Nat.cast_nonneg i) (Nat.cast_nonneg (T (c, k) - i))) ≠
          ((i : ℚ) : ℝ) + (((T (c, k) - i : ℕ) : ℚ) : ℝ) := by
        intro h
        exact hnot_in (by simpa [T] using (hsat _ _ _ _ _).mp h)
      have hd_false : d (rawProductDiamond (W c k) i (T (c, k) - i)) = false := by
        cases h : d (rawProductDiamond (W c k) i (T (c, k) - i))
        · rfl
        · rw [rawProductDiamond_eq, hdspec] at h
          exact False.elim (hnot_sat h)
      simp [splitFails, hd_false]
  have hre_dom : REPred (fun c : Nat.Partrec.Code => (Nat.rfind (searchP c)).Dom) :=
    hsearch.dom_re
  have hre_not_halt : REPred (fun c : Nat.Partrec.Code => ¬ (c.eval 0).Dom) := by
    have hfun : (fun c : Nat.Partrec.Code => (Nat.rfind (searchP c)).Dom) =
        (fun c : Nat.Partrec.Code => ¬ (c.eval 0).Dom) :=
      funext fun c => propext (hdom_iff c)
    rwa [← hfun]
  exact ComputablePred.halting_problem_not_re 0 hre_not_halt

/-- Direct natural-grid numerical uncomputability of `DiamondCapacity` from
`DiamondSaturationContract`, without Marton enumeration or outer-code certificates. -/
theorem diamondNumericalUncomputable_of_saturation (hsat : DiamondSaturationContract) :
    DiamondNumericalUncomputable := by
  obtain ⟨G, hG, hGspec⟩ := K2.enumeratedCatalogue
  obtain ⟨chan, bench, hchan, hbench, hptSpec⟩ := K2.pointwiseChannelTransfer
  obtain ⟨compile, hcomp, hred⟩ := K2.FA.halting_reduction
  let denom : Nat.Partrec.Code → ℕ := fun c => K2.Catalogue.denominator (compile c) 2
  have hdenom : Computable denom :=
    K2.Catalogue.primrec_denominator.to_comp.comp hcomp (Computable.const 2)
  rintro ⟨f, hf, hfspec⟩
  let W : Nat.Partrec.Code → ℕ → K2.RationalDMBC :=
    fun c k => chan (G (compile c) k) 1 (denom c) 4
  let R : Nat.Partrec.Code → ℕ → ℕ :=
    fun c k => bench (G (compile c) k) 1 (denom c) 4
  have harg : Computable (fun p : Nat.Partrec.Code × ℕ =>
      (G (compile p.1) p.2, (1 : ℕ), denom p.1, (4 : ℕ))) :=
    (hG.comp (hcomp.comp Computable.fst) Computable.snd).pair
      ((Computable.const 1).pair ((hdenom.comp Computable.fst).pair (Computable.const 4)))
  have hW : Computable (fun p : Nat.Partrec.Code × ℕ => W p.1 p.2) := hchan.comp harg
  have hR : Computable (fun p : Nat.Partrec.Code × ℕ => R p.1 p.2) := hbench.comp harg
  -- Unpair `s` into `(k, m)` and test whether EVERY split `i + j = R c k - 2`
  -- has oracle value strictly below `(R c k - 2) * 2^m - 1`.
  let T : Nat.Partrec.Code × ℕ → ℕ := fun p => R p.1 (Nat.unpair p.2).1 - 2
  have hunpair : Computable (fun p : Nat.Partrec.Code × ℕ => Nat.unpair p.2) :=
    Primrec.unpair.to_comp.comp Computable.snd
  have hk_comp : Computable (fun p : Nat.Partrec.Code × ℕ => (Nat.unpair p.2).1) :=
    Computable.fst.comp hunpair
  have hm_comp : Computable (fun p : Nat.Partrec.Code × ℕ => (Nat.unpair p.2).2) :=
    Computable.snd.comp hunpair
  have hT : Computable T :=
    Primrec.nat_sub.to_comp.comp
      (hR.comp (Computable.fst.pair hk_comp)) (Computable.const 2)
  let splitStrict : (Nat.Partrec.Code × ℕ) → ℕ → Bool := fun p i =>
    let k := (Nat.unpair p.2).1
    let m := (Nat.unpair p.2).2
    let t := T p
    decide (f (rawProductDiamond (W p.1 k) i (t - i)) m + 1 < t * 2 ^ m)
  have hsplitStrict : Computable₂ splitStrict := by
    have hck : Computable (fun q : (Nat.Partrec.Code × ℕ) × ℕ =>
        (q.1.1, (Nat.unpair q.1.2).1)) :=
      (Computable.fst.comp Computable.fst).pair (hk_comp.comp Computable.fst)
    have h1 : Computable (fun q : (Nat.Partrec.Code × ℕ) × ℕ =>
        W q.1.1 (Nat.unpair q.1.2).1) :=
      hW.comp hck
    have h2 : Computable (fun q : (Nat.Partrec.Code × ℕ) × ℕ => T q.1 - q.2) :=
      Primrec.nat_sub.to_comp.comp (hT.comp Computable.fst) Computable.snd
    have hraw : Computable (fun q : (Nat.Partrec.Code × ℕ) × ℕ =>
        rawProductDiamond (W q.1.1 (Nat.unpair q.1.2).1) q.2 (T q.1 - q.2)) :=
      computable_rawProductDiamond_comp h1 Computable.snd h2
    have hm_q : Computable (fun q : (Nat.Partrec.Code × ℕ) × ℕ => (Nat.unpair q.1.2).2) :=
      hm_comp.comp Computable.fst
    have hfval : Computable (fun q : (Nat.Partrec.Code × ℕ) × ℕ =>
        f (rawProductDiamond (W q.1.1 (Nat.unpair q.1.2).1) q.2 (T q.1 - q.2))
          (Nat.unpair q.1.2).2) :=
      hf.comp hraw hm_q
    have hlhs := Primrec.succ.to_comp.comp hfval
    have hpow := primrec₂_pow.to_comp.comp (Computable.const 2) hm_q
    have hrhs := Primrec.nat_mul.to_comp.comp (hT.comp Computable.fst) hpow
    exact (Primrec.nat_lt.decide.to_comp.comp hlhs hrhs).to₂
  let fails : Nat.Partrec.Code → ℕ → Bool := fun c s =>
    (List.range (T (c, s) + 1)).all (splitStrict (c, s))
  have hfails : Computable (fun p : Nat.Partrec.Code × ℕ => fails p.1 p.2) :=
    computable_all_range splitStrict hsplitStrict (fun p => T p + 1)
      (Primrec.succ.to_comp.comp hT)
  let searchP : Nat.Partrec.Code → ℕ →. Bool := fun c s => Part.some (fails c s)
  have hsearch : Partrec (fun c : Nat.Partrec.Code => Nat.rfind (searchP c)) :=
    Partrec.rfind (show Partrec₂ searchP from hfails.partrec.to₂)
  have hdom_iff : ∀ c : Nat.Partrec.Code,
      (Nat.rfind (searchP c)).Dom ↔ ¬ (c.eval 0).Dom := by
    intro c
    rw [Nat.rfind_dom]
    have hiff_ex : (∃ n : ℕ, true ∈ searchP c n ∧
        ∀ {s : ℕ}, s < n → (searchP c s).Dom) ↔ ∃ s : ℕ, fails c s = true := by
      constructor
      · rintro ⟨s, hs, _⟩; exact ⟨s, by simpa [searchP] using hs⟩
      · rintro ⟨s, hs⟩; exact ⟨s, by simpa [searchP] using hs, fun _ => trivial⟩
    rw [hiff_ex]
    obtain ⟨hnGen, hwt, hyes, hno⟩ := hred c
    have hden_pos : 0 < denom c := by
      dsimp only [denom]; unfold K2.Catalogue.denominator; positivity
    have hu_eq : ((1 : ℕ) : ℝ) / (denom c : ℝ) =
        (K2.Catalogue.u (compile c).nGen (K2.Catalogue.width (compile c) 2) : ℝ) := by
      dsimp only [denom]; rw [K2.Catalogue.u_fraction]; push_cast; rfl
    obtain ⟨hGyes, hGno⟩ := hGspec (compile c)
    constructor
    · rintro ⟨s, hfs⟩ hhalt
      set k := (Nat.unpair s).1
      set m := (Nat.unpair s).2
      obtain ⟨σ, hσ⟩ := hyes hhalt
      have hval_yes : (((1 : ℕ) : ℝ) / (denom c : ℝ)) ^ σ.N ≤ (G (compile c) k).val σ.N := by
        rw [hu_eq]; exact hGyes σ hσ k
      have hcap : (R c k : ℝ) ≤ K2.SumCapacity (W c k) :=
        (hptSpec (G (compile c) k) 1 (denom c) 4 Nat.one_pos hden_pos le_rfl).1
          ⟨σ.N, σ.N_pos, hval_yes⟩
      obtain ⟨i, hi, hin⟩ := exists_nat_split_inCapacityRegion hcap
      have hall := List.all_eq_true.mp hfs i (List.mem_range.mpr (Nat.lt_succ_of_le hi))
      have hlt_nat : f (rawProductDiamond (W c k) i (T (c, s) - i)) m + 1 < T (c, s) * 2 ^ m := by
        simpa [splitStrict, k, m] using hall
      let D := productDiamond (W c k) (i : ℚ) ((T (c, s) - i : ℕ) : ℚ)
        (Nat.cast_nonneg i) (Nat.cast_nonneg (T (c, s) - i))
      have hsat_i : DiamondCapacity D = (T (c, s) : ℝ) := by
        have h1 : DiamondCapacity D = ((i : ℚ) : ℝ) + (((T (c, s) - i : ℕ) : ℚ) : ℝ) := by
          rw [hsat]; simpa [T, k] using hin
        rw [h1]
        have hsum_nat : i + (T (c, s) - i) = T (c, s) := by dsimp [T, k] at hi ⊢; omega
        have hsum_real : (i : ℝ) + ((T (c, s) - i : ℕ) : ℝ) = (T (c, s) : ℝ) := by
          exact_mod_cast hsum_nat
        simpa using hsum_real
      have happrox := hfspec D m
      rw [← rawProductDiamond_eq, hsat_i] at happrox
      have hlo : (T (c, s) : ℝ) - 1 / (2 : ℝ) ^ m ≤
          (f (rawProductDiamond (W c k) i (T (c, s) - i)) m : ℝ) / (2 : ℝ) ^ m := by
        linarith [(abs_le.mp happrox).1]
      have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hmul : (T (c, s) : ℝ) * (2 : ℝ) ^ m - 1 ≤
          (f (rawProductDiamond (W c k) i (T (c, s) - i)) m : ℝ) := by
        have h := mul_le_mul_of_nonneg_right hlo h2m.le
        field_simp at h
        linarith
      have hlt_real : (f (rawProductDiamond (W c k) i (T (c, s) - i)) m : ℝ) + 1 <
          (T (c, s) : ℝ) * (2 : ℝ) ^ m := by
        exact_mod_cast hlt_nat
      linarith
    · intro hnhalt
      obtain ⟨C⟩ := K2.Catalogue.source_exists (compile c) 2
      obtain ⟨k, hk⟩ := hGno C
      have hgap_fa : ∀ σ : SubgroupTestValue.FiniteAction (compile c).nGen,
          (1 : ℝ) / ((2 : ℕ) : ℝ) ≤ 1 - (compile c).value σ := fun σ => by
        simpa using hno hnhalt σ
      have hval_no : ∀ n : ℕ, 0 < n →
          (G (compile c) k).val n ≤ ((((1 : ℕ) : ℝ) / (denom c : ℝ)) / 4) ^ n := by
        intro n hn
        rw [hk n, hu_eq]
        exact K2.PartitionSum.source_no_val C hnGen hwt (by decide : 0 < 2) hgap_fa hn
      have hcap : K2.SumCapacity (W c k) ≤ (R c k : ℝ) - 4 := by
        simpa using (hptSpec (G (compile c) k) 1 (denom c) 4 Nat.one_pos hden_pos le_rfl).2 hval_no
      -- Every split `i ≤ R c k - 2` has strictly sub-saturated capacity.
      set t := R c k - 2
      have hstrict : ∀ i : Fin (t + 1),
          DiamondCapacity (productDiamond (W c k) (i.1 : ℚ) ((t - i.1 : ℕ) : ℚ)
            (Nat.cast_nonneg i.1) (Nat.cast_nonneg (t - i.1))) < (t : ℝ) := by
        intro i
        let D := productDiamond (W c k) (i.1 : ℚ) ((t - i.1 : ℕ) : ℚ)
          (Nat.cast_nonneg i.1) (Nat.cast_nonneg (t - i.1))
        have hle : DiamondCapacity D ≤ ((i.1 : ℚ) : ℝ) + (((t - i.1 : ℕ) : ℚ) : ℝ) :=
          diamond_capacity_le_sum D
        have hsum_nat : i.1 + (t - i.1) = t := by omega
        have hsum_real : ((i.1 : ℚ) : ℝ) + (((t - i.1 : ℕ) : ℚ) : ℝ) = (t : ℝ) := by
          simpa using (show ((i.1 + (t - i.1) : ℕ) : ℝ) = (t : ℝ) by exact_mod_cast hsum_nat)
        have hne : DiamondCapacity D ≠ ((i.1 : ℚ) : ℝ) + (((t - i.1 : ℕ) : ℚ) : ℝ) := by
          intro heq
          exact not_inCapacityRegion_nat_split hcap (Nat.lt_succ_iff.mp i.2)
            (by simpa [t] using (hsat _ _ _ _ _).mp heq)
        exact lt_of_le_of_ne (hsum_real ▸ hle) (hsum_real ▸ hne)
      -- Pick a single precision `m` beating the finite minimum gap across all `t + 1` splits.
      have hgap_exists : ∃ δ : ℝ, 0 < δ ∧ ∀ i : Fin (t + 1),
          DiamondCapacity (productDiamond (W c k) (i.1 : ℚ) ((t - i.1 : ℕ) : ℚ)
            (Nat.cast_nonneg i.1) (Nat.cast_nonneg (t - i.1))) + δ ≤ (t : ℝ) := by
        let gaps : Finset ℝ := Finset.univ.image fun i : Fin (t + 1) =>
          (t : ℝ) - DiamondCapacity (productDiamond (W c k) (i.1 : ℚ) ((t - i.1 : ℕ) : ℚ)
            (Nat.cast_nonneg i.1) (Nat.cast_nonneg (t - i.1)))
        have hne : gaps.Nonempty := by
          exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, Nat.succ_pos t⟩)⟩
        refine ⟨gaps.min' hne, ?_, fun i => ?_⟩
        · rw [Finset.lt_min'_iff]
          intro r hr
          rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
          linarith [hstrict i]
        · have hle := Finset.min'_le gaps _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
          linarith
      obtain ⟨δ, hδ, hδ_spec⟩ := hgap_exists
      set m : ℕ := Nat.ceil (2 / δ) + 1
      have h2m_gt : 2 / δ < (2 : ℝ) ^ m := by
        have h1 : 2 / δ < (m : ℝ) := by
          have := Nat.le_ceil (2 / δ)
          push_cast [m]
          linarith
        have h2 : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self (n := m)
        linarith
      have hinv_lt : (2 : ℝ) / (2 : ℝ) ^ m < δ := by
        have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        rw [div_lt_iff₀ h2m]
        have h := mul_lt_mul_of_pos_right h2m_gt hδ
        rw [div_mul_cancel₀ 2 hδ.ne'] at h
        linarith
      refine ⟨Nat.pair k m, List.all_eq_true.mpr fun i hi => ?_⟩
      have hi_lt : i < t + 1 := by
        simpa [T, t, Nat.unpair_pair] using List.mem_range.mp hi
      let D := productDiamond (W c k) (i : ℚ) ((t - i : ℕ) : ℚ)
        (Nat.cast_nonneg i) (Nat.cast_nonneg (t - i))
      have happrox := hfspec D m
      rw [← rawProductDiamond_eq] at happrox
      have hhi : (f (rawProductDiamond (W c k) i (t - i)) m : ℝ) / (2 : ℝ) ^ m ≤
          DiamondCapacity D + 1 / (2 : ℝ) ^ m := by
        linarith [(abs_le.mp happrox).2]
      have hcap_gap := hδ_spec ⟨i, hi_lt⟩
      have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hlt_real : (f (rawProductDiamond (W c k) i (t - i)) m : ℝ) + 1 <
          (t : ℝ) * (2 : ℝ) ^ m := by
        have h1 : (f (rawProductDiamond (W c k) i (t - i)) m : ℝ) / (2 : ℝ) ^ m +
            1 / (2 : ℝ) ^ m < (t : ℝ) := by
          have : 1 / (2 : ℝ) ^ m + 1 / (2 : ℝ) ^ m = 2 / (2 : ℝ) ^ m := by ring
          linarith
        have h2 := mul_lt_mul_of_pos_right h1 h2m
        field_simp at h2
        linarith
      have hlt_nat : f (rawProductDiamond (W c k) i (t - i)) m + 1 < t * 2 ^ m := by
        exact_mod_cast hlt_real
      simpa [splitStrict, T, t, Nat.unpair_pair] using hlt_nat
  have hre_dom : REPred (fun c : Nat.Partrec.Code => (Nat.rfind (searchP c)).Dom) :=
    hsearch.dom_re
  have hre_not_halt : REPred (fun c : Nat.Partrec.Code => ¬ (c.eval 0).Dom) := by
    have hfun : (fun c : Nat.Partrec.Code => (Nat.rfind (searchP c)).Dom) =
        (fun c : Nat.Partrec.Code => ¬ (c.eval 0).Dom) :=
      funext fun c => propext (hdom_iff c)
    rwa [← hfun]
  exact ComputablePred.halting_problem_not_re 0 hre_not_halt

theorem noDiamondApproximationScheme_of_saturation (hsat : DiamondSaturationContract) :
    NoDiamondApproximationScheme :=
  diamondNumericalUncomputable_of_saturation hsat

/-! ## Section 4: Nearest-Integer Rounding & Fixed-Error Amplification -/

/-- Rounding `a / b` (with `b > 0`) via `(2 * a + b) / (2 * b)` incurs error at most `1 / 2`. -/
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

/-- Clamping a signed `RawEstimate` to `[0, ∞)` never worsens error to a nonnegative target. -/
private lemma clamped_estimate_error (q : RawEstimate) {target ε : ℝ}
    (ht : 0 ≤ target) (herr : |estimateValue q - target| ≤ ε) :
    |(if q.1 then (0 : ℝ) else (q.2.1 : ℝ) / ((q.2.2 : ℝ) + 1)) - target| ≤ ε := by
  cases hsign : q.1
  · simpa [estimateValue, hsign] using herr
  · simp only [estimateValue, hsign, ↓reduceIte] at herr ⊢
    have hx : 0 ≤ (q.2.1 : ℝ) / ((q.2.2 : ℝ) + 1) := by positivity
    rw [abs_le] at herr ⊢
    constructor <;> linarith

/-- Parallel-copy amplification upgrades `DiamondNumericalUncomputable` to fixed-error
`DiamondCapacityUncomputable` for EVERY additive error `ε > 0`. -/
theorem diamondCapacityUncomputable_of_numerical
    (hpow : DiamondPowContract) (hnum : DiamondNumericalUncomputable) :
    DiamondCapacityUncomputable := by
  obtain ⟨pow, rawPow, hrawPow, hpowSpec⟩ := hpow
  intro ε hε ⟨f, hf, hfspec⟩
  set K : ℕ := Nat.ceil (2 * ε) + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  have hK_ge : 2 * ε ≤ (K : ℝ) := by
    have := Nat.le_ceil (2 * ε)
    push_cast [K]; linarith
  let g : RawDiamond → ℕ → ℕ := fun raw m =>
    let q := f (rawPow raw (K * 2 ^ m))
    if q.1 then 0 else (2 * q.2.1 + K * (q.2.2 + 1)) / (2 * (K * (q.2.2 + 1)))
  have hg_comp : Computable₂ g := by
    have hk2 : Computable (fun p : RawDiamond × ℕ => K * 2 ^ p.2) :=
      Primrec.nat_mul.to_comp.comp (Computable.const K)
        (primrec₂_pow.to_comp.comp (Computable.const 2) Computable.snd)
    have hq : Computable (fun p : RawDiamond × ℕ => f (rawPow p.1 (K * 2 ^ p.2))) :=
      hf.comp (hrawPow.comp Computable.fst hk2)
    have hq1 := Computable.fst.comp hq
    have hqa := Computable.fst.comp (Computable.snd.comp hq)
    have hqb := Primrec.succ.to_comp.comp (Computable.snd.comp (Computable.snd.comp hq))
    have hKb := Primrec.nat_mul.to_comp.comp (Computable.const K) hqb
    have hnum_c := Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) hqa) hKb
    have hden_c := Primrec.nat_mul.to_comp.comp (Computable.const 2) hKb
    have hdiv_c := Primrec.nat_div.to_comp.comp hnum_c hden_c
    have hite := Computable.cond hq1 (Computable.const 0) hdiv_c
    have hg' : Computable (fun p : RawDiamond × ℕ => g p.1 p.2) :=
      hite.of_eq fun p => by
        dsimp only [g]
        cases hb : (f (rawPow p.1 (K * 2 ^ p.2))).1 <;> simp
    exact hg'.to₂
  apply hnum
  refine ⟨g, hg_comp, fun D m => ?_⟩
  have hk_pos : 0 < K * 2 ^ m := Nat.mul_pos hK_pos (by positivity)
  obtain ⟨hraw_eq, hcap_eq⟩ := hpowSpec D (K * 2 ^ m) hk_pos
  set q := f (rawPow D.toRaw (K * 2 ^ m))
  have herr_q : |estimateValue q - ((K * 2 ^ m : ℕ) : ℝ) * DiamondCapacity D| ≤ ε := by
    have h := hfspec (pow D (K * 2 ^ m))
    rwa [← hraw_eq, hcap_eq] at h
  have htarget_nn : 0 ≤ ((K * 2 ^ m : ℕ) : ℝ) * DiamondCapacity D :=
    mul_nonneg (Nat.cast_nonneg _) (diamondCapacity_nonneg D)
  have hclamp := clamped_estimate_error q htarget_nn herr_q
  set u : ℝ := if q.1 then 0 else (q.2.1 : ℝ) / ((q.2.2 : ℝ) + 1)
  have hK_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have h2m_r : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hdivK : |u / (K : ℝ) - (2 : ℝ) ^ m * DiamondCapacity D| ≤ 1 / 2 := by
    have heq : u / (K : ℝ) - (2 : ℝ) ^ m * DiamondCapacity D =
        (u - ((K * 2 ^ m : ℕ) : ℝ) * DiamondCapacity D) / (K : ℝ) := by
      push_cast; field_simp
    rw [heq, abs_div, abs_of_pos hK_r, div_le_iff₀ hK_r]
    linarith
  have hround : |(g D.toRaw m : ℝ) - u / (K : ℝ)| ≤ 1 / 2 := by
    dsimp only [g, u]
    cases hsign : q.1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hKb_pos : 0 < K * (q.2.2 + 1) := Nat.mul_pos hK_pos (Nat.succ_pos _)
      have h := abs_roundDiv_sub_le q.2.1 (K * (q.2.2 + 1)) hKb_pos
      have hrew : (q.2.1 : ℝ) / ((K * (q.2.2 + 1) : ℕ) : ℝ) =
          (q.2.1 : ℝ) / ((q.2.2 : ℝ) + 1) / (K : ℝ) := by
        push_cast; field_simp
      rwa [hrew] at h
    · simp
  have htri : |(g D.toRaw m : ℝ) - (2 : ℝ) ^ m * DiamondCapacity D| ≤ 1 := by
    calc |(g D.toRaw m : ℝ) - (2 : ℝ) ^ m * DiamondCapacity D|
        = |((g D.toRaw m : ℝ) - u / (K : ℝ)) +
            (u / (K : ℝ) - (2 : ℝ) ^ m * DiamondCapacity D)| := by ring_nf
      _ ≤ |(g D.toRaw m : ℝ) - u / (K : ℝ)| +
            |u / (K : ℝ) - (2 : ℝ) ^ m * DiamondCapacity D| := abs_add_le _ _
      _ ≤ 1 / 2 + 1 / 2 := add_le_add hround hdivK
      _ = 1 := by norm_num
  have hrew2 : (g D.toRaw m : ℝ) / (2 : ℝ) ^ m - DiamondCapacity D =
      ((g D.toRaw m : ℝ) - (2 : ℝ) ^ m * DiamondCapacity D) / (2 : ℝ) ^ m := by
    field_simp
  rw [hrew2, abs_div, abs_of_pos h2m_r]
  exact div_le_div_of_nonneg_right htri h2m_r.le

theorem diamondCapacityUncomputable_of_saturation
    (hsat : DiamondSaturationContract) (hpow : DiamondPowContract) :
    DiamondCapacityUncomputable :=
  diamondCapacityUncomputable_of_numerical hpow (diamondNumericalUncomputable_of_saturation hsat)

theorem noComputableDiamondAlphabetAlgorithmFamily_of_uncomputable
    (huncomp : DiamondCapacityUncomputable) :
    NoComputableDiamondAlphabetAlgorithmFamily := by
  intro ε hε ⟨gen, hgen, hspec⟩
  let dimsOfRaw : RawDiamond → ℕ × ℕ × ℕ := fun r => (r.1.1, r.1.2.1, r.1.2.2.1)
  have hdims : Computable dimsOfRaw :=
    (Computable.fst.comp Computable.fst).pair
      ((Computable.fst.comp (Computable.snd.comp Computable.fst)).pair
        (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))))
  let fallback : RawEstimate := (false, 0, 0)
  have hvalidDec : Computable (fun r : RawDiamond => decide (IsValidRawDiamond r)) :=
    primrecPred_isValidRawDiamond.decide.to_comp
  let codeFor : RawDiamond → Nat.Partrec.Code := fun r =>
    bif decide (IsValidRawDiamond r) then gen (dimsOfRaw r)
    else Nat.Partrec.Code.const (Encodable.encode fallback)
  have hcodeFor : Computable codeFor :=
    Computable.cond hvalidDec (hgen.comp hdims)
      (Computable.const (Nat.Partrec.Code.const (Encodable.encode fallback)))
  let p : RawDiamond →. ℕ := fun r => (codeFor r).eval (Encodable.encode r)
  have hp_rec : Partrec p :=
    Nat.Partrec.Code.eval_part.comp hcodeFor Computable.encode
  have hdom : ∀ r : RawDiamond, (p r).Dom := fun r => by
    dsimp only [p, codeFor]
    by_cases hv : IsValidRawDiamond r
    · simp only [hv, decide_true, Bool.cond_true]
      obtain ⟨D, rfl⟩ := (isValidRawDiamond_iff r).mp hv
      obtain ⟨q, hq, _⟩ := hspec D
      exact Part.dom_iff_mem.mpr ⟨Encodable.encode q, hq⟩
    · simp only [hv, decide_false, Bool.cond_false, Nat.Partrec.Code.eval_const]
      trivial
  let codeOut : RawDiamond → ℕ := fun r => (p r).get (hdom r)
  have hcodeOut : Computable codeOut :=
    Partrec.of_eq_tot hp_rec fun r => Part.get_mem (hdom r)
  let f : RawDiamond → RawEstimate := fun r =>
    (Encodable.decode (α := RawEstimate) (codeOut r)).getD fallback
  have hf_comp : Computable f := by
    have hdec : Computable (fun r : RawDiamond =>
        Encodable.decode (α := RawEstimate) (codeOut r)) :=
      Primrec.decode.to_comp.comp hcodeOut
    have hget : Primrec (fun o : Option RawEstimate => o.getD fallback) :=
      (Primrec.option_casesOn Primrec.id (Primrec.const fallback) Primrec.snd.to₂).of_eq fun o => by
        cases o <;> rfl
    exact hget.to_comp.comp hdec
  apply huncomp ε hε
  refine ⟨f, hf_comp, fun D => ?_⟩
  obtain ⟨q, hq_mem, hq_err⟩ := hspec D
  have hval_D : IsValidRawDiamond D.toRaw := D.isValid_toRaw
  have hp_mem : Encodable.encode q ∈ p D.toRaw := by
    change Encodable.encode q ∈ (codeFor D.toRaw).eval (Encodable.encode D.toRaw)
    dsimp only [codeFor]
    rw [decide_eq_true hval_D, Bool.cond_true]
    exact hq_mem
  have hcode_eq : codeOut D.toRaw = Encodable.encode q :=
    Part.mem_unique (Part.get_mem (hdom D.toRaw)) hp_mem
  have hf_eq : f D.toRaw = q := by
    change (Encodable.decode (α := RawEstimate) (codeOut D.toRaw)).getD fallback = q
    rw [hcode_eq, Encodable.encodek]
    rfl
  rwa [hf_eq]

/-! ## Section 5: Noiseless Unit-Edge Multiple-Unicast DAG Master Reductions -/

/-- Exact index-to-DAG capacity transfer contract (discharged by `NetworkCoding.IndexToDAG`). -/
def IndexToDAGContract (cap : ∀ {v : ℕ}, DAGNetwork v → ℝ)
    (β : ∀ {v : ℕ}, IndexCoding.IndexInstance v → ℝ) : Prop :=
  ∃ (dagOf : ∀ {v : ℕ}, IndexCoding.IndexInstance v → ℕ → DAGNetwork v)
    (rawDagOf : IndexCoding.RawIndex → ℕ → RawDAG),
    Computable₂ rawDagOf ∧
    (∀ {v : ℕ} (I : IndexCoding.IndexInstance v) (k : ℕ),
      ∃ (m : ℕ) (e : (dagOf I k).V ≃ Fin m),
        rawDagOf I.toRaw k = (dagOf I k).toRaw e) ∧
    (∀ {v : ℕ} (I : IndexCoding.IndexInstance v) (k : ℕ),
      0 < v → cap (dagOf I k) ≤ 1) ∧
    (∀ {v : ℕ} (I : IndexCoding.IndexInstance v) (k : ℕ),
      0 < v → 0 < k → (k : ℝ) ≤ β I → cap (dagOf I k) = (k : ℝ) / β I)

/-- Parallel-edge subdivision amplification contract for noiseless unit-edge DAGs
(discharged by `NetworkCoding.GapBridge`). -/
def DAGPowContract (cap : ∀ {v : ℕ}, DAGNetwork v → ℝ) : Prop :=
  ∃ (pow : ∀ {v : ℕ}, DAGNetwork v → ℕ → DAGNetwork v)
    (rawPow : RawDAG → ℕ → RawDAG),
    Computable₂ rawPow ∧
    ∀ {v m : ℕ} (G : DAGNetwork v) (e : G.V ≃ Fin m) (k : ℕ), 0 < k →
      (∃ (m' : ℕ) (e' : (pow G k).V ≃ Fin m'),
        rawPow (G.toRaw e) k = (pow G k).toRaw e') ∧
      cap (pow G k) = (k : ℝ) * cap G

/-- Elementary bound: for `v = 0`, both vanishing-error and zero-error index coding
broadcast rates equal `0`. -/
theorem indexBroadcastRate_zero (I : IndexCoding.IndexInstance 0) (z : Bool) :
    sInf {R : ℝ | IndexCoding.BroadcastAchievable I z R} = 0 := by
  have h0 : IndexCoding.BroadcastAchievable I z 0 := by
    intro ε hε T
    refine ⟨T + 1, 0, Nat.succ_pos T, Nat.le_succ T, by simp [hε.le],
      { enc := fun _ => Fin.elim0
        dec := fun i => i.elim0 }, ?_⟩
    have hsucc : ∀ x : IndexCoding.Tuples 0 (T + 1),
        ({ enc := fun _ => Fin.elim0, dec := fun i => i.elim0 } :
          IndexCoding.IndexCode I (T + 1) 0).Success x :=
      fun _ i => i.elim0
    cases z
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [IndexCoding.IndexCode.avgError_eq_zero _ hsucc]
      exact hε.le
    · exact hsucc
  have hlb : ∀ R ∈ {R : ℝ | IndexCoding.BroadcastAchievable I z R}, (0 : ℝ) ≤ R := by
    intro R hR
    by_contra hlt
    push Not at hlt
    obtain ⟨t, b, ht, _, hrate, _, _⟩ := hR (-R / 2) (by linarith) 0
    have hnonneg : (0 : ℝ) ≤ (b : ℝ) / (t : ℝ) := by positivity
    linarith
  exact le_antisymm (csInf_le ⟨0, hlb⟩ h0) (le_csInf ⟨0, h0⟩ hlb)

/-- Threshold undecidability transfer: any `IndexToDAGContract` transports
`IndexThresholdUndecidableFor β` directly into `DAGThresholdUndecidableFor cap`. -/
theorem dagThresholdUndecidable_of_indexToDAG
    {cap : ∀ {v : ℕ}, DAGNetwork v → ℝ}
    {β : ∀ {v : ℕ}, IndexCoding.IndexInstance v → ℝ}
    (hred : IndexToDAGContract cap β)
    (hzero : ∀ I : IndexCoding.IndexInstance 0, β I = 0)
    (hundec : IndexCoding.IndexThresholdUndecidableFor β) :
    DAGThresholdUndecidableFor cap := by
  obtain ⟨dagOf, rawDagOf, hrawComp, hrawSpec, hle1, hcapEq⟩ := hred
  rintro ⟨d, hd, hdspec⟩
  apply hundec
  refine ⟨fun raw k => d (rawDagOf raw k), (hd.comp hrawComp).to₂, fun {v} I k hk hkle => ?_⟩
  have hv : 0 < v := by
    by_contra hv0
    have hvz : v = 0 := by omega
    subst hvz
    have hβ0 := hzero I
    have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    linarith
  obtain ⟨m, e, hraw⟩ := hrawSpec I k
  dsimp only
  rw [hraw, hdspec (dagOf I k) e hv (hle1 I k hv), hcapEq I k hv hk hkle]
  have hβpos : 0 < β I := lt_of_lt_of_le (Nat.cast_pos.mpr hk) hkle
  rw [div_eq_one_iff_eq hβpos.ne', eq_comm]

/-- Numerical uncomputability transfer: any `IndexToDAGContract` (used only at `k = 1`!)
transports `IndexNumericalUncomputableFor β` directly into `DAGNumericalUncomputableFor cap`. -/
theorem dagNumericalUncomputable_of_indexToDAG
    {cap : ∀ {v : ℕ}, DAGNetwork v → ℝ}
    {β : ∀ {v : ℕ}, IndexCoding.IndexInstance v → ℝ}
    (hred : IndexToDAGContract cap β)
    (hbounds : ∀ {v : ℕ} (I : IndexCoding.IndexInstance v), 0 < v → 1 ≤ β I ∧ β I ≤ (v : ℝ))
    (hzero : ∀ I : IndexCoding.IndexInstance 0, β I = 0)
    (hnum : IndexCoding.IndexNumericalUncomputableFor β) :
    DAGNumericalUncomputableFor cap := by
  obtain ⟨dagOf, rawDagOf, hrawComp, hrawSpec, _, hcapEq⟩ := hred
  rintro ⟨f, hf, hfspec⟩
  let g : IndexCoding.RawIndex → ℕ → ℕ := fun raw n =>
    let v := raw.1
    if v = 0 then 0
    else
      let p := n + 2 * v + 2
      let q := f (rawDagOf raw 1) p
      if q = 0 then 0 else (2 * 2 ^ (n + p) + q) / (2 * q)
  have hg_comp : Computable₂ g := by
    have hv := Computable.fst.comp (Computable.fst : Computable (fun t : IndexCoding.RawIndex × ℕ => t.1))
    have hn : Computable (fun t : IndexCoding.RawIndex × ℕ => t.2) := Computable.snd
    have hp := Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp hn (Primrec.nat_mul.to_comp.comp (Computable.const 2) hv))
      (Computable.const 2)
    have hq := hf.comp (hrawComp.comp Computable.fst (Computable.const 1)) hp
    have hpow := primrec₂_pow.to_comp.comp (Computable.const 2)
      (Primrec.nat_add.to_comp.comp hn hp)
    have hnum_c := Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) hpow) hq
    have hden_c := Primrec.nat_mul.to_comp.comp (Computable.const 2) hq
    have hdiv_c := Primrec.nat_div.to_comp.comp hnum_c hden_c
    have hinner := Computable.cond
      (Primrec.eq.decide.to_comp.comp hq (Computable.const 0))
      (Computable.const 0) hdiv_c
    have houter := Computable.cond
      (Primrec.eq.decide.to_comp.comp hv (Computable.const 0))
      (Computable.const 0) hinner
    have hg' : Computable (fun t : IndexCoding.RawIndex × ℕ => g t.1 t.2) :=
      houter.of_eq fun t => by
        dsimp only [g]
        by_cases hv0 : t.1.1 = 0
        · simp [hv0]
        · simp only [hv0, decide_false, Bool.cond_false, ↓reduceIte]
          by_cases hq0 : f (rawDagOf t.1 1) (t.2 + 2 * t.1.1 + 2) = 0
          · simp [hq0]
          · simp [hq0]
    exact hg'.to₂
  apply hnum
  refine ⟨g, hg_comp, fun {v} I n => ?_⟩
  by_cases hv0 : v = 0
  · subst hv0
    have hraw1 : I.toRaw.1 = 0 := rfl
    simp [g, hraw1, hzero I]
  · have hv : 0 < v := Nat.pos_of_ne_zero hv0
    have hraw1 : I.toRaw.1 = v := rfl
    obtain ⟨h1β, hβv⟩ := hbounds I hv
    set p : ℕ := n + 2 * v + 2
    obtain ⟨m, e, hraw⟩ := hrawSpec I 1
    have hcap1 : cap (dagOf I 1) = 1 / β I := by
      have h := hcapEq I 1 hv Nat.one_pos (by simpa using h1β)
      simpa using h
    set q : ℕ := f (rawDagOf I.toRaw 1) p
    have happrox : |(q : ℝ) / (2 : ℝ) ^ p - 1 / β I| ≤ 1 / (2 : ℝ) ^ p := by
      have h := hfspec (dagOf I 1) e hv p
      dsimp only at h
      rwa [← hraw, hcap1] at h
    have hv_le_2v : (v : ℝ) ≤ (2 : ℝ) ^ v := by
      exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := v))
    have h4v2_le : 4 * (v : ℝ) ^ 2 * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ p := by
      have hp_eq : (2 : ℝ) ^ p = (2 : ℝ) ^ n * ((2 : ℝ) ^ v) ^ 2 * 4 := by
        dsimp only [p]
        rw [pow_add, pow_add, show 2 * v = v * 2 by ring, pow_mul]
        norm_num
      rw [hp_eq]
      have hv2 : (v : ℝ) ^ 2 ≤ ((2 : ℝ) ^ v) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg v) hv_le_2v 2
      have h2n : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
      nlinarith
    have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
    have hvr : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv
    have hβpos : (0 : ℝ) < β I := lt_of_lt_of_le zero_lt_one h1β
    have h1_le_2n : (1 : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast Nat.one_le_two_pow
    have h1_le_v : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
    have h4v2_ge : 2 * (v : ℝ) ≤ (2 : ℝ) ^ p := by
      have h1 : 2 * (v : ℝ) ≤ 4 * (v : ℝ) ^ 2 * (2 : ℝ) ^ n := by nlinarith
      linarith
    have hinv_le : 1 / (2 : ℝ) ^ p ≤ 1 / (2 * (v : ℝ)) := by
      rw [div_le_div_iff₀ h2p_pos (by positivity)]
      linarith
    have hq_div_ge : 1 / (2 * (v : ℝ)) ≤ (q : ℝ) / (2 : ℝ) ^ p := by
      have hlo : 1 / β I - 1 / (2 : ℝ) ^ p ≤ (q : ℝ) / (2 : ℝ) ^ p := by
        linarith [(abs_le.mp happrox).1]
      have h1v : 1 / (v : ℝ) ≤ 1 / β I := by
        rw [div_le_div_iff₀ hvr hβpos]; linarith
      have hhalf : 1 / (2 * (v : ℝ)) = 1 / (v : ℝ) - 1 / (2 * (v : ℝ)) := by
        field_simp; ring
      linarith
    have hq_pos_r : (0 : ℝ) < (q : ℝ) := by
      have hpos : (0 : ℝ) < (q : ℝ) / (2 : ℝ) ^ p := lt_of_lt_of_le (by positivity) hq_div_ge
      exact (div_pos_iff_of_pos_right h2p_pos).mp hpos
    have hq_pos : 0 < q := by exact_mod_cast hq_pos_r
    have hq_ne : q ≠ 0 := hq_pos.ne'
    have hg_eq : g I.toRaw n = (2 * 2 ^ (n + p) + q) / (2 * q) := by
      dsimp only [g]
      simp [hraw1, hv0, p, q, hq_ne]
    -- Error 1: rounding `(2^(n+p)) / q` to nearest integer, divided by `2^n`.
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hround : |(g I.toRaw n : ℝ) / (2 : ℝ) ^ n - (2 : ℝ) ^ p / (q : ℝ)| ≤
        1 / (2 * (2 : ℝ) ^ n) := by
      rw [hg_eq]
      have h := abs_roundDiv_sub_le (2 ^ (n + p)) q hq_pos
      have hrew : (((2 * 2 ^ (n + p) + q) / (2 * q) : ℕ) : ℝ) / (2 : ℝ) ^ n -
          (2 : ℝ) ^ p / (q : ℝ) =
          ((((2 * 2 ^ (n + p) + q) / (2 * q) : ℕ) : ℝ) -
            ((2 ^ (n + p) : ℕ) : ℝ) / (q : ℝ)) / (2 : ℝ) ^ n := by
        push_cast [pow_add]
        field_simp
      rw [hrew, abs_div, abs_of_pos h2n_pos]
      have h2 := div_le_div_of_nonneg_right h h2n_pos.le
      have h12 : (1 / 2 : ℝ) / (2 : ℝ) ^ n = 1 / (2 * (2 : ℝ) ^ n) := by field_simp
      linarith
    -- Error 2: inverting `q / 2^p ≈ 1 / β I`.
    have hinv_err : |(2 : ℝ) ^ p / (q : ℝ) - β I| ≤ 1 / (2 * (2 : ℝ) ^ n) := by
      have heq : (2 : ℝ) ^ p / (q : ℝ) - β I =
          (1 / β I - (q : ℝ) / (2 : ℝ) ^ p) / (((q : ℝ) / (2 : ℝ) ^ p) * (1 / β I)) := by
        field_simp [hq_pos_r.ne', hβpos.ne', h2p_pos.ne']
      rw [heq, abs_div, abs_sub_comm]
      have hden_ge : 1 / (2 * (v : ℝ) ^ 2) ≤ ((q : ℝ) / (2 : ℝ) ^ p) * (1 / β I) := by
        have h1v : 1 / (v : ℝ) ≤ 1 / β I := by
          rw [div_le_div_iff₀ hvr hβpos]; linarith
        have hmul := mul_le_mul hq_div_ge h1v (by positivity) (by positivity)
        have hrew : 1 / (2 * (v : ℝ)) * (1 / (v : ℝ)) = 1 / (2 * (v : ℝ) ^ 2) := by
          field_simp
        linarith
      have hden_pos : 0 < ((q : ℝ) / (2 : ℝ) ^ p) * (1 / β I) :=
        lt_of_lt_of_le (by positivity) hden_ge
      rw [abs_of_pos hden_pos]
      calc |(q : ℝ) / (2 : ℝ) ^ p - 1 / β I| / (((q : ℝ) / (2 : ℝ) ^ p) * (1 / β I))
          ≤ (1 / (2 : ℝ) ^ p) / (1 / (2 * (v : ℝ) ^ 2)) :=
            div_le_div₀ (by positivity) happrox (by positivity) hden_ge
        _ = 2 * (v : ℝ) ^ 2 / (2 : ℝ) ^ p := by field_simp
        _ ≤ 1 / (2 * (2 : ℝ) ^ n) := by
            rw [div_le_div_iff₀ h2p_pos (by positivity)]
            linarith
    calc |(g I.toRaw n : ℝ) / (2 : ℝ) ^ n - β I|
        = |((g I.toRaw n : ℝ) / (2 : ℝ) ^ n - (2 : ℝ) ^ p / (q : ℝ)) +
            ((2 : ℝ) ^ p / (q : ℝ) - β I)| := by ring_nf
      _ ≤ |(g I.toRaw n : ℝ) / (2 : ℝ) ^ n - (2 : ℝ) ^ p / (q : ℝ)| +
            |(2 : ℝ) ^ p / (q : ℝ) - β I| := abs_add_le _ _
      _ ≤ 1 / (2 * (2 : ℝ) ^ n) + 1 / (2 * (2 : ℝ) ^ n) := add_le_add hround hinv_err
      _ = 1 / (2 : ℝ) ^ n := by field_simp; ring

/-- Parallel-edge subdivision amplification upgrades `DAGNumericalUncomputableFor cap`
to fixed-error `DAGCapacityUncomputableFor cap` for EVERY additive error `ε > 0`. -/
theorem dagCapacityUncomputable_of_numerical
    {cap : ∀ {v : ℕ}, DAGNetwork v → ℝ}
    (hpow : DAGPowContract cap)
    (hnn : ∀ {v : ℕ} (G : DAGNetwork v), 0 ≤ cap G)
    (hnum : DAGNumericalUncomputableFor cap) :
    DAGCapacityUncomputableFor cap := by
  obtain ⟨pow, rawPow, hrawPow, hpowSpec⟩ := hpow
  intro ε hε ⟨f, hf, hfspec⟩
  set K : ℕ := Nat.ceil (2 * ε) + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  have hK_ge : 2 * ε ≤ (K : ℝ) := by
    have := Nat.le_ceil (2 * ε)
    push_cast [K]; linarith
  let g : RawDAG → ℕ → ℕ := fun raw p =>
    let q := f (rawPow raw (K * 2 ^ p))
    if q.1 then 0 else (2 * q.2.1 + K * (q.2.2 + 1)) / (2 * (K * (q.2.2 + 1)))
  have hg_comp : Computable₂ g := by
    have hk2 : Computable (fun t : RawDAG × ℕ => K * 2 ^ t.2) :=
      Primrec.nat_mul.to_comp.comp (Computable.const K)
        (primrec₂_pow.to_comp.comp (Computable.const 2) Computable.snd)
    have hq : Computable (fun t : RawDAG × ℕ => f (rawPow t.1 (K * 2 ^ t.2))) :=
      hf.comp (hrawPow.comp Computable.fst hk2)
    have hq1 := Computable.fst.comp hq
    have hqa := Computable.fst.comp (Computable.snd.comp hq)
    have hqb := Primrec.succ.to_comp.comp (Computable.snd.comp (Computable.snd.comp hq))
    have hKb := Primrec.nat_mul.to_comp.comp (Computable.const K) hqb
    have hnum_c := Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) hqa) hKb
    have hden_c := Primrec.nat_mul.to_comp.comp (Computable.const 2) hKb
    have hdiv_c := Primrec.nat_div.to_comp.comp hnum_c hden_c
    have hite := Computable.cond hq1 (Computable.const 0) hdiv_c
    have hg' : Computable (fun t : RawDAG × ℕ => g t.1 t.2) :=
      hite.of_eq fun t => by
        dsimp only [g]
        cases hb : (f (rawPow t.1 (K * 2 ^ t.2))).1 <;> simp
    exact hg'.to₂
  apply hnum
  refine ⟨g, hg_comp, fun {v m} G e hv p => ?_⟩
  have hk_pos : 0 < K * 2 ^ p := Nat.mul_pos hK_pos (by positivity)
  obtain ⟨⟨m', e', hraw_eq⟩, hcap_eq⟩ := hpowSpec G e (K * 2 ^ p) hk_pos
  set q := f (rawPow (G.toRaw e) (K * 2 ^ p))
  have herr_q : |estimateValue q - ((K * 2 ^ p : ℕ) : ℝ) * cap G| ≤ ε := by
    have h := hfspec (pow G (K * 2 ^ p)) e' hv
    rwa [← hraw_eq, hcap_eq] at h
  have htarget_nn : 0 ≤ ((K * 2 ^ p : ℕ) : ℝ) * cap G :=
    mul_nonneg (Nat.cast_nonneg _) (hnn G)
  have hclamp := clamped_estimate_error q htarget_nn herr_q
  set u : ℝ := if q.1 then 0 else (q.2.1 : ℝ) / ((q.2.2 : ℝ) + 1)
  have hK_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have h2p_r : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have hdivK : |u / (K : ℝ) - (2 : ℝ) ^ p * cap G| ≤ 1 / 2 := by
    have heq : u / (K : ℝ) - (2 : ℝ) ^ p * cap G =
        (u - ((K * 2 ^ p : ℕ) : ℝ) * cap G) / (K : ℝ) := by
      push_cast; field_simp
    rw [heq, abs_div, abs_of_pos hK_r, div_le_iff₀ hK_r]
    linarith
  have hround : |(g (G.toRaw e) p : ℝ) - u / (K : ℝ)| ≤ 1 / 2 := by
    dsimp only [g, u]
    cases hsign : q.1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hKb_pos : 0 < K * (q.2.2 + 1) := Nat.mul_pos hK_pos (Nat.succ_pos _)
      have h := abs_roundDiv_sub_le q.2.1 (K * (q.2.2 + 1)) hKb_pos
      have hrew : (q.2.1 : ℝ) / ((K * (q.2.2 + 1) : ℕ) : ℝ) =
          (q.2.1 : ℝ) / ((q.2.2 : ℝ) + 1) / (K : ℝ) := by
        push_cast; field_simp
      rwa [hrew] at h
    · simp
  have htri : |(g (G.toRaw e) p : ℝ) - (2 : ℝ) ^ p * cap G| ≤ 1 := by
    calc |(g (G.toRaw e) p : ℝ) - (2 : ℝ) ^ p * cap G|
        = |((g (G.toRaw e) p : ℝ) - u / (K : ℝ)) +
            (u / (K : ℝ) - (2 : ℝ) ^ p * cap G)| := by ring_nf
      _ ≤ |(g (G.toRaw e) p : ℝ) - u / (K : ℝ)| +
            |u / (K : ℝ) - (2 : ℝ) ^ p * cap G| := abs_add_le _ _
      _ ≤ 1 / 2 + 1 / 2 := add_le_add hround hdivK
      _ = 1 := by norm_num
  have hrew2 : (g (G.toRaw e) p : ℝ) / (2 : ℝ) ^ p - cap G =
      ((g (G.toRaw e) p : ℝ) - (2 : ℝ) ^ p * cap G) / (2 : ℝ) ^ p := by
    field_simp
  rw [hrew2, abs_div, abs_of_pos h2p_r]
  exact div_le_div_of_nonneg_right htri h2p_r.le

/-! ## Section 6: Noiseless DAG Numerical Frontier (Kupavskii–Terekhov §6 Bridge) -/

/-- Effective matroid-to-DAG unit-capacity reduction contract. -/
def MatroidToDAGContract (cap : ∀ {v : ℕ}, DAGNetwork v → ℝ) : Prop :=
  ∃ (rawDagOfMatroid : IndexCoding.RawMatroid → RawDAG),
    Computable rawDagOfMatroid ∧
    ∀ {m : ℕ} (M : IndexCoding.FiniteMatroid m), M.Reduced →
      ∃ (v nv : ℕ) (G : DAGNetwork v) (e : G.V ≃ Fin nv),
        0 < v ∧
        rawDagOfMatroid M.toRaw = G.toRaw e ∧
        cap G ≤ 1 ∧
        (cap G = 1 ↔ IndexCoding.AlmostEntropic M)

/-- Absence of a partial recursive semidecision procedure recognizing non-almost-entropic
reduced finite matroids (a refutation of Kupavskii–Terekhov Conjecture 10.2). -/
def NonAlmostEntropicNotRE : Prop :=
  ¬ ∃ s : IndexCoding.RawMatroid →. Unit, Partrec s ∧
    ∀ {m : ℕ} (M : IndexCoding.FiniteMatroid m), M.Reduced →
      ((s M.toRaw).Dom ↔ ¬ IndexCoding.AlmostEntropic M)

/-- Equivalence between `NonAlmostEntropicNotRE` (on reduced finite matroids) and the
negation of `IndexCoding.NonAlmostEntropicSemidecidable` (on all finite matroids). -/
theorem nonAlmostEntropicNotRE_iff_not_semidecidable :
    NonAlmostEntropicNotRE ↔ ¬ IndexCoding.NonAlmostEntropicSemidecidable := by
  rw [IndexCoding.nonAlmostEntropicSemidecidable_iff_reduced]
  rfl

/-- **Conditional Kupavskii–Terekhov §6 Frontier Implication**: if non-almost-entropicness
of reduced finite matroids is not recursively enumerable, then noiseless unit-edge DAG
symmetric capacity has no computable dyadic approximation scheme. (Conditional on
`NonAlmostEntropicNotRE`; does not establish unconditional noiseless DAG hardness.) -/
theorem dagNumericalUncomputable_of_nonAlmostEntropicNotRE
    {cap : ∀ {v : ℕ}, DAGNetwork v → ℝ}
    (hmat : MatroidToDAGContract cap)
    (hnotre : NonAlmostEntropicNotRE) :
    DAGNumericalUncomputableFor cap := by
  obtain ⟨rawDagOfMatroid, hrawComp, hmatSpec⟩ := hmat
  rintro ⟨f, hf, hfspec⟩
  exact hnotre (rePred_not_almostEntropic_of_dagOracle (cap := @cap)
    rawDagOfMatroid hrawComp hmatSpec f hf hfspec)

/-- Amplified Kupavskii–Terekhov §6 Frontier Theorem: combining `MatroidToDAGContract`
with `DAGPowContract`, `NonAlmostEntropicNotRE` implies fixed-error
`DAGCapacityUncomputableFor cap` for EVERY additive error `ε > 0`. -/
theorem dagCapacityUncomputable_of_nonAlmostEntropicNotRE
    {cap : ∀ {v : ℕ}, DAGNetwork v → ℝ}
    (hmat : MatroidToDAGContract cap)
    (hpow : DAGPowContract cap)
    (hnn : ∀ {v : ℕ} (G : DAGNetwork v), 0 ≤ cap G)
    (hnotre : NonAlmostEntropicNotRE) :
    DAGCapacityUncomputableFor cap :=
  dagCapacityUncomputable_of_numerical hpow hnn
    (dagNumericalUncomputable_of_nonAlmostEntropicNotRE hmat hnotre)

/-! ## Section 7: Discharged Index-to-DAG Transfers (via `NetworkCoding.IndexToDAG`) -/

/-- Discharged vanishing-error `IndexToDAGContract` from `NetworkCoding.IndexToDAG`. -/
theorem indexToDAGContract :
    IndexToDAGContract SymmetricNetCapacity IndexCoding.BroadcastRate :=
  ⟨@dagOfIndex, rawDagOfIndex, computable_rawDagOfIndex,
    fun I k => rawDagOfIndex_spec I k,
    fun I k hv => symmetricNetCapacity_dagOfIndex_le_one I k hv,
    fun I k hv hk hkle => symmetricNetCapacity_dagOfIndex_of_le I k hv hk hkle⟩

/-- Discharged zero-error `IndexToDAGContract` from `NetworkCoding.IndexToDAG`. -/
theorem zeroErrorIndexToDAGContract :
    IndexToDAGContract ZeroErrorSymmetricNetCapacity IndexCoding.ZeroErrorBroadcastRate :=
  ⟨@dagOfIndex, rawDagOfIndex, computable_rawDagOfIndex,
    fun I k => rawDagOfIndex_spec I k,
    fun I k hv => zeroErrorSymmetricNetCapacity_dagOfIndex_le_one I k hv,
    fun I k hv hk hkle => zeroErrorSymmetricNetCapacity_dagOfIndex_of_le I k hv hk hkle⟩

/-- Unconditional vanishing-error threshold transfer: index-coding threshold undecidability
implies unit-edge multiple-unicast DAG threshold undecidability. -/
theorem dag_threshold_undecidable_of_indexThresholdUndecidable
    (hundec : IndexCoding.IndexThresholdUndecidable) :
    DAGThresholdUndecidable :=
  dagThresholdUndecidable_of_indexToDAG indexToDAGContract
    (fun I => indexBroadcastRate_zero I false) hundec

/-- Unconditional zero-error threshold transfer. -/
theorem zeroError_dag_threshold_undecidable_of_indexThresholdUndecidable
    (hundec : IndexCoding.ZeroErrorIndexThresholdUndecidable) :
    ZeroErrorDAGThresholdUndecidable :=
  dagThresholdUndecidable_of_indexToDAG zeroErrorIndexToDAGContract
    (fun I => indexBroadcastRate_zero I true) hundec

/-- Unconditional vanishing-error numerical transfer (`k = 1` gadget). -/
theorem dag_numerical_uncomputable_of_indexNumericalUncomputable
    (hnum : IndexCoding.IndexNumericalUncomputable) :
    DAGNumericalUncomputable :=
  dagNumericalUncomputable_of_indexToDAG indexToDAGContract
    (fun I hv => ⟨IndexDAG.one_le_rate I false hv, IndexDAG.rate_le_card I false⟩)
    (fun I => indexBroadcastRate_zero I false) hnum

/-- Unconditional zero-error numerical transfer (`k = 1` gadget). -/
theorem zeroError_dag_numerical_uncomputable_of_indexNumericalUncomputable
    (hnum : IndexCoding.ZeroErrorIndexNumericalUncomputable) :
    ZeroErrorDAGNumericalUncomputable :=
  dagNumericalUncomputable_of_indexToDAG zeroErrorIndexToDAGContract
    (fun I hv => ⟨IndexDAG.one_le_rate I true hv, IndexDAG.rate_le_card I true⟩)
    (fun I => indexBroadcastRate_zero I true) hnum

/-! ## Section 8: Unconditional Noisy Diamond Theorems (from `DiamondSaturation` + `K2.MainTheorem`) -/

/-- Discharged `DiamondSaturationContract` from `NetworkCoding.DiamondSaturation`. -/
theorem diamondSaturationContract : DiamondSaturationContract :=
  fun W c1 c2 hc1 hc2 => diamond_saturation W c1 c2 hc1 hc2

/-- **100% Unconditional Diamond Saturation Undecidability** (ZERO extra axioms). -/
theorem diamond_saturation_undecidable : DiamondSaturationUndecidable :=
  diamondSaturationUndecidable_of_saturation diamondSaturationContract

/-- **100% Unconditional Diamond Numerical Uncomputability** (ZERO extra axioms). -/
theorem diamond_numerical_uncomputable : DiamondNumericalUncomputable :=
  diamondNumericalUncomputable_of_saturation diamondSaturationContract

/-- **100% Unconditional Impossibility of a Dyadic Diamond Approximation Scheme**
(dyadic alias `NoDiamondApproximationScheme := DiamondNumericalUncomputable`, ZERO extra
axioms; see `no_diamond_rational_approximation_scheme` for the equivalent signed-rational
`1 / (k + 1)` formulation on typed `PrimitiveDiamondNet`). -/
theorem no_diamond_approximation_scheme : NoDiamondApproximationScheme :=
  diamond_numerical_uncomputable

/-- **100% Unconditional Impossibility of a Signed-Rational Diamond Approximation Scheme**
(ZERO extra axioms, via `diamondNumericalUncomputable_iff_no_rational_scheme`):
no computable scheme `f : PrimitiveDiamondNet → ℕ → RawEstimate` approximates
`DiamondCapacity D` within `1 / (k + 1)` on typed primitive diamond networks. -/
theorem no_diamond_rational_approximation_scheme :
    ¬ ∃ f : PrimitiveDiamondNet → ℕ → RawEstimate, Computable₂ f ∧
      ∀ (D : PrimitiveDiamondNet) (k : ℕ),
        |estimateValue (f D k) - DiamondCapacity D| ≤ 1 / ((k : ℝ) + 1) :=
  diamondNumericalUncomputable_iff_no_rational_scheme.mp diamond_numerical_uncomputable

/-- Independent proof of unconditional `DiamondNumericalUncomputable` via
`DiamondRelay.diamond_numerical_uncomputable_by_cut_search` (`DiamondOracle.re_not_cutFeasible`
+ `diamond_not_cutFeasible_not_re` from `K2.K2_sum_capacity_uncomputable`, ZERO extra axioms). -/
theorem diamond_numerical_uncomputable_via_cutSearch : DiamondNumericalUncomputable :=
  diamond_numerical_uncomputable_by_cut_search

/-- **100% Unconditional Integer-Budget Diamond Numerical Uncomputability**
(ZERO extra axioms, via §6 grid refinement + denominator clearing):
even restricted to integer-budget primitive diamond networks (`c1, c2 ∈ ℕ`),
no computable dyadic approximation scheme exists. -/
theorem diamond_numerical_uncomputable_on_intBudgets :
    ¬ ∃ f : RawDiamond → ℕ → ℕ, Computable₂ f ∧
      ∀ D : PrimitiveDiamondNet, IsIntBudgetDiamond D → ∀ p : ℕ,
        |(f D.toRaw p : ℝ) / (2 : ℝ) ^ p - DiamondCapacity D| ≤ (1 : ℝ) / (2 : ℝ) ^ p :=
  diamondNumericalUncomputable_on_intBudgets_by_gridRefine

/-- **100% Unconditional Integer-Budget Fixed-Error Diamond Uncomputability**
(ZERO extra axioms): for every fixed `ε > 0`, no computable estimator achieves additive
error `≤ ε` even restricted to integer-budget primitive diamond networks (`c1, c2 ∈ ℕ`). -/
theorem diamond_capacity_uncomputable_on_intBudgets :
    ∀ ε : ℝ, 0 < ε →
      ¬ ∃ f : RawDiamond → RawEstimate, Computable f ∧
        ∀ D : PrimitiveDiamondNet, IsIntBudgetDiamond D →
          |estimateValue (f D.toRaw) - DiamondCapacity D| ≤ ε :=
  diamondCapacityUncomputable_on_intBudgets_by_gridRefine

/-- Discharged `DiamondPowContract` from `NetworkCoding.GapBridge`. -/
theorem diamondPowContract : DiamondPowContract :=
  ⟨diamondPow, rawDiamondPow, computable₂_rawDiamondPow, fun D k hk =>
    ⟨rawDiamondPow_toRaw D k, diamondCapacity_pow D k hk⟩⟩

/-- **100% Unconditional Fixed-Error Noisy Diamond Capacity Uncomputability**
(ZERO extra axioms): for EVERY fixed additive error `ε > 0`, no computable algorithm
approximates `DiamondCapacity D` uniformly within `ε` on all primitive diamond networks. -/
theorem diamond_capacity_uncomputable : DiamondCapacityUncomputable :=
  diamond_fixed_error_uncomputable

/-- Independent proof of unconditional `DiamondCapacityUncomputable` via
`DiamondSaturation` + `GapBridge.diamondPow` amplification (ZERO extra axioms). -/
theorem diamond_capacity_uncomputable_via_pow : DiamondCapacityUncomputable :=
  diamondCapacityUncomputable_of_saturation diamondSaturationContract diamondPowContract

/-- Third independent proof of unconditional `DiamondCapacityUncomputable` via
`channel-bridges.md` §6 grid refinement + outer-code lower certificates + `diamondPow`
amplification (ZERO extra axioms). -/
theorem diamond_capacity_uncomputable_via_gridRefine : DiamondCapacityUncomputable :=
  diamondCapacityUncomputable_by_gridRefine

/-- **100% Unconditional Partial-Recursive Diamond Saturation Undecidability**:
even a partial-recursive algorithm halting only on valid raw diamonds cannot decide
`DiamondCapacity D = c1 + c2`. -/
theorem diamond_saturation_undecidable_not_partrec :
    ¬ ∃ d : RawDiamond →. Bool, Partrec d ∧ ∀ D : PrimitiveDiamondNet,
      ∃ b ∈ d D.toRaw, b = true ↔ DiamondCapacity D = (D.c1 : ℝ) + (D.c2 : ℝ) :=
  diamond_saturation_undecidable.not_partrec

/-- **100% Unconditional Partial-Recursive Diamond Numerical Uncomputability**:
even a partial-recursive dyadic oracle halting only on valid raw diamonds cannot exist. -/
theorem diamond_numerical_uncomputable_not_partrec :
    ¬ ∃ f : RawDiamond → ℕ →. ℕ, Partrec₂ f ∧ ∀ (D : PrimitiveDiamondNet) (p : ℕ),
      ∃ x ∈ f D.toRaw p, |(x : ℝ) / 2 ^ p - DiamondCapacity D| ≤ (1 : ℝ) / 2 ^ p :=
  diamond_numerical_uncomputable.not_partrec

/-- **100% Unconditional Partial-Recursive Fixed-Error Diamond Uncomputability**:
for every fixed `ε > 0`, no partial-recursive estimator halting on valid raw diamonds
achieves additive error `≤ ε`. -/
theorem diamond_capacity_uncomputable_not_partrec (ε : ℝ) (hε : 0 < ε) :
    ¬ ∃ f : RawDiamond →. RawEstimate, Partrec f ∧ ∀ D : PrimitiveDiamondNet,
      ∃ q ∈ f D.toRaw, |estimateValue q - DiamondCapacity D| ≤ ε :=
  diamond_capacity_uncomputable.not_partrec ε hε

/-- **100% Unconditional Impossibility of a Computable Alphabet-Indexed Diamond Family**
(ZERO extra axioms): no computable family of programs indexed by `(D.a, D.b, D.c)` can
approximate `DiamondCapacity D` within any fixed additive error `ε > 0`. -/
theorem no_computable_diamond_alphabet_algorithm_family :
    NoComputableDiamondAlphabetAlgorithmFamily :=
  noComputableDiamondAlphabetAlgorithmFamily_of_uncomputable diamond_capacity_uncomputable

/-- **Decidable Finite-Code Witness Characterization of `DiamondCutFeasible`** (from
`NetworkCoding.Defs`): `DiamondCutFeasible D` holds iff for every `p` there is an `N`
beyond which every blocklength `n ≥ N` admits a finite `DiamondCode` passing the exact
integer-power / rational-error predicate `C.CutWitness p`. -/
theorem diamond_cut_witness_iff (D : PrimitiveDiamondNet) :
    DiamondCutFeasible D ↔ ∀ p : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ∃ (M A B : ℕ) (C : DiamondCode D n M A B), C.CutWitness p :=
  diamondCutFeasible_iff D

/-- **100% Unconditional Equal-Link Diamond Saturation Undecidability** (ZERO extra
axioms, combining `DiamondBalance.privateWires_diagonal`, `DiamondSaturation`, and
`DiamondRelay.no_cut_filter`): even restricted to product first hops with two equal
positive integer link budgets `(c, c)` (`0 < c`), no partial-recursive algorithm can
halt on every such instance and decide `DiamondCapacity (natDiamond W (c, c)) = c + c`.
Together with `diamond_fixed_error_uncomputable_on_equal_links` and
`diamond_numerical_uncomputable_on_equal_links` (from `NetworkCoding.DiamondRelay`),
saturation, dyadic approximation, and fixed-error estimation all fail unconditionally
on equal positive integer links. -/
theorem diamond_saturation_undecidable_on_equal_links :
    ¬ ∃ d : RawDiamond →. Bool, Partrec d ∧ ∀ W c, 0 < c →
      ∃ b ∈ d (Diamond.natDiamond W (c, c)).toRaw,
        b = true ↔ DiamondCapacity (Diamond.natDiamond W (c, c)) = (c : ℝ) + (c : ℝ) := by
  rintro ⟨d, hd, h⟩
  let V (W : K2.RationalDMBC) (p : ℕ × ℕ) := Diamond.privateWires W (p.2 + 1) (p.1 + 1)
  let b (p : ℕ × ℕ) := p.1 + p.2 + 1
  let input (W : K2.RationalDMBC) (p : ℕ × ℕ) := (V W p, (b p, b p))
  have hi : Computable₂ input := by
    have hy : Computable (fun t : K2.RationalDMBC × ℕ × ℕ => t.2.1) :=
      Computable.fst.comp Computable.snd
    have hz : Computable (fun t : K2.RationalDMBC × ℕ × ℕ => t.2.2) :=
      Computable.snd.comp Computable.snd
    have hb := Primrec.succ.to_comp.comp (Primrec.nat_add.to_comp.comp hy hz)
    have hv := Diamond.computable_privateWires.comp Computable.fst
      ((Primrec.succ.to_comp.comp hz).pair (Primrec.succ.to_comp.comp hy))
    exact (hv.pair (hb.pair hb)).to₂
  have halts (W : K2.RationalDMBC) (p : ℕ × ℕ) :
      ∃ res ∈ d (Diamond.natDiamond (V W p) (b p, b p)).toRaw,
        res = true ↔
          DiamondCapacity (Diamond.natDiamond (V W p) (b p, b p)) =
            (b p : ℝ) + (b p : ℝ) :=
    h (V W p) (b p) (Nat.succ_pos _)
  choose test hmem hiff using halts
  have htest : Computable₂ test :=
    (hd.comp (Diamond.primrec_natDiamond_raw.to_comp.comp
      (Computable.fst.comp hi) (Computable.snd.comp hi))).of_eq_tot fun t => hmem t.1 t.2
  have heq (W : K2.RationalDMBC) (p : ℕ × ℕ) :
      test W p = true ↔ DiamondCapacity (Diamond.natDiamond W p) = (p.1 : ℝ) + (p.2 : ℝ) := by
    rw [hiff W p, Diamond.nat_saturation, Diamond.nat_saturation]
    have hdiag := Diamond.privateWires_diagonal W p 0
    simp only [sub_zero, max_eq_right (Nat.cast_nonneg _)] at hdiag
    simpa only [V, b] using hdiag
  refine Diamond.no_cut_filter test htest (fun W p => (heq W p).mpr) ?_
  intro W p hp
  rw [(heq W p).mp hp]
  exact le_add_of_nonneg_right (Diamond.slack_pos W zero_lt_one).le

/-! `DiamondRelay` already exports both results in `NetworkCoding`. Check the
promise signatures here: the machine need only halt on strictly positive dyadic
product channels with equal positive integer link budgets. -/
example (ε : ℝ) :
    ¬ ∃ f : RawDiamond →. RawEstimate, Partrec f ∧
      ∀ W, Diamond.PositiveDyadic W → ∀ c, 0 < c →
        ∃ q ∈ f (Diamond.natDiamond W (c, c)).toRaw,
          |estimateValue q - DiamondCapacity (Diamond.natDiamond W (c, c))| ≤ ε :=
  diamond_fixed_error_uncomputable_on_positive_dyadic ε

example :
    ¬ ∃ f : RawDiamond → ℕ →. ℕ, Partrec₂ f ∧
      ∀ W, Diamond.PositiveDyadic W → ∀ c, 0 < c → ∀ m : ℕ,
        ∃ a ∈ f (Diamond.natDiamond W (c, c)).toRaw m,
          |(a : ℝ) / 2 ^ m - DiamondCapacity (Diamond.natDiamond W (c, c))| ≤
            1 / (2 : ℝ) ^ m :=
  diamond_numerical_uncomputable_on_positive_dyadic

/-! ## Section 9: Unconditional Matroid-to-DAG Unit-Capacity & Quantitative Sandwich Theorems -/

/-- **100% Unconditional Matroid-to-DAG Unit-Capacity Equivalence (vanishing error)**:
the symmetric multiple-unicast capacity of the unit-edge DAG gadget built from the circuit
index-coding graph of a reduced finite matroid `M` equals `1` if and only if `M` is almost
entropic. -/
theorem dag_unit_capacity_iff_almostEntropic {m : ℕ} (M : IndexCoding.FiniteMatroid m)
    (hM : M.Reduced) :
    SymmetricNetCapacity (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) = 1 ↔
      IndexCoding.AlmostEntropic M := by
  have hk : 0 < IndexCoding.circuitK M := IndexCoding.circuitK_pos M hM
  have hle : (IndexCoding.circuitK M : ℝ) ≤
      IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) :=
    IndexCoding.circuitK_le_broadcastRate M hM
  rw [(dagOfIndex_unit_iff (IndexCoding.circuitGraph M) (IndexCoding.circuitK M) hk hle).1]
  exact IndexCoding.beta_eq_circuitK_iff_almostEntropic M hM

/-- **100% Unconditional Matroid-to-DAG Unit-Capacity Equivalence (zero error)**. -/
theorem zeroError_dag_unit_capacity_iff_almostEntropic {m : ℕ} (M : IndexCoding.FiniteMatroid m)
    (hM : M.Reduced) :
    ZeroErrorSymmetricNetCapacity
        (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) = 1 ↔
      IndexCoding.AlmostEntropic M := by
  have hk : 0 < IndexCoding.circuitK M := IndexCoding.circuitK_pos M hM
  have hle : (IndexCoding.circuitK M : ℝ) ≤
      IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) :=
    IndexCoding.circuitK_le_broadcastRate M hM
  rw [(dagOfIndex_unit_iff (IndexCoding.circuitGraph M) (IndexCoding.circuitK M) hk hle).2]
  exact IndexCoding.beta_eq_circuitK_iff_almostEntropic M hM

/-- **100% Unconditional Quantitative Matroid-to-DAG Capacity Gap Sandwich**:
for every reduced finite matroid `M`, the capacity deficit `1 - C_net(G_M)` satisfies
`(d / m) / β(I_M) ≤ 1 - C_net(G_M) ≤ ((r + 1 + 2a) d / (1 + d)) / β(I_M)`,
and vanishes iff `M` is almost entropic. -/
theorem dag_quantitative_sandwich {m : ℕ} (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced) :
    let G := dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)
    let β := IndexCoding.BroadcastRate (IndexCoding.circuitGraph M)
    let d := M.entropyDistance
    (d / (m : ℝ)) / β ≤ 1 - SymmetricNetCapacity G ∧
      1 - SymmetricNetCapacity G ≤
        (((M.rank Finset.univ : ℝ) + 1 + 2 * (IndexCoding.incidenceCount M : ℝ)) * d /
          (1 + d)) / β := by
  intro G β d
  have hk : 0 < IndexCoding.circuitK M := IndexCoding.circuitK_pos M hM
  have hv : 0 < m + IndexCoding.incidenceCount M :=
    lt_of_lt_of_le hk (by
      have := IndexCoding.circuitK_add_circuitD M hM
      omega)
  have hle : (IndexCoding.circuitK M : ℝ) ≤ β := IndexCoding.circuitK_le_broadcastRate M hM
  have hβ_pos : 0 < β := lt_of_lt_of_le (Nat.cast_pos.mpr hk) hle
  have hcap : SymmetricNetCapacity G = (IndexCoding.circuitK M : ℝ) / β :=
    symmetricNetCapacity_dagOfIndex_of_le (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)
      hv hk hle
  have hdef : 1 - SymmetricNetCapacity G = (β - (IndexCoding.circuitK M : ℝ)) / β := by
    rw [hcap]
    field_simp [hβ_pos.ne']
  obtain ⟨hlo, heq, hhi⟩ := IndexCoding.quantitative_sandwich M hM
  rw [hdef]
  exact ⟨div_le_div_of_nonneg_right hlo hβ_pos.le,
    div_le_div_of_nonneg_right (heq.trans_le hhi) hβ_pos.le⟩

/-! ## Section 10: Effective Matroid-to-DAG Reduction, Promise Transfers, & Discharged §6 Frontier -/

/-- Discharged vanishing-error `DAGPowContract` from `NetworkCoding.GapBridge`. -/
theorem dagPowContract : DAGPowContract SymmetricNetCapacity :=
  ⟨@dagPow, rawDagPow, computable₂_rawDagPow, fun G e k hk =>
    ⟨⟨_, dagPowEquiv G e k, rawDagPow_toRaw G e k⟩, symmetricNetCapacity_dagPow G k hk⟩⟩

/-- Discharged zero-error `DAGPowContract` from `NetworkCoding.GapBridge`. -/
theorem zeroErrorDagPowContract : DAGPowContract ZeroErrorSymmetricNetCapacity :=
  ⟨@dagPow, rawDagPow, computable₂_rawDagPow, fun G e k hk =>
    ⟨⟨_, dagPowEquiv G e k, rawDagPow_toRaw G e k⟩, zeroErrorSymmetricNetCapacity_dagPow G k hk⟩⟩

/-- Discharged vanishing-error fixed-error DAG upgrade from dyadic numerical uncomputability. -/
theorem dag_capacity_uncomputable_of_numerical
    (hnum : DAGNumericalUncomputable) : DAGCapacityUncomputable :=
  dagCapacityUncomputable_of_numerical dagPowContract symmetricNetCapacity_nonneg hnum

/-- Discharged zero-error fixed-error DAG upgrade from dyadic numerical uncomputability. -/
theorem zeroError_dag_capacity_uncomputable_of_numerical
    (hnum : ZeroErrorDAGNumericalUncomputable) : ZeroErrorDAGCapacityUncomputable :=
  dagCapacityUncomputable_of_numerical zeroErrorDagPowContract
    zeroErrorSymmetricNetCapacity_nonneg hnum

/-- Index numerical uncomputability implies fixed-error DAG capacity uncomputability. -/
theorem dag_capacity_uncomputable_of_indexNumericalUncomputable
    (hnum : IndexCoding.IndexNumericalUncomputable) : DAGCapacityUncomputable :=
  dag_capacity_uncomputable_of_numerical
    (dag_numerical_uncomputable_of_indexNumericalUncomputable hnum)

/-- Zero-error index numerical uncomputability implies fixed-error zero-error DAG capacity
uncomputability. -/
theorem zeroError_dag_capacity_uncomputable_of_indexNumericalUncomputable
    (hnum : IndexCoding.ZeroErrorIndexNumericalUncomputable) : ZeroErrorDAGCapacityUncomputable :=
  zeroError_dag_capacity_uncomputable_of_numerical
    (zeroError_dag_numerical_uncomputable_of_indexNumericalUncomputable hnum)

/-- Promise threshold transfer: any `IndexToDAGContract` transports
`IndexPromiseThresholdUndecidableFor β` directly into `DAGPromiseThresholdUndecidableFor cap`. -/
theorem dagPromiseThresholdUndecidable_of_indexToDAG
    {cap : ∀ {v : ℕ}, DAGNetwork v → ℝ}
    {β : ∀ {v : ℕ}, IndexCoding.IndexInstance v → ℝ}
    (hred : IndexToDAGContract cap β)
    (hzero : ∀ I : IndexCoding.IndexInstance 0, β I = 0)
    (hundec : IndexCoding.IndexPromiseThresholdUndecidableFor β) :
    DAGPromiseThresholdUndecidableFor cap := by
  obtain ⟨dagOf, rawDagOf, hrawComp, hrawSpec, hle1, hcapEq⟩ := hred
  rintro ⟨d, hd, hdspec⟩
  apply hundec
  refine ⟨fun raw k => d (rawDagOf raw k), (hd.comp hrawComp).to₂, fun {v} I k hk hkle => ?_⟩
  have hv : 0 < v := by
    by_contra hv0
    have hvz : v = 0 := by omega
    subst hvz
    have hβ0 := hzero I
    have hk0 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    linarith
  obtain ⟨m, e, hraw⟩ := hrawSpec I k
  obtain ⟨b, hb_mem, hb_iff⟩ := hdspec (dagOf I k) e hv (hle1 I k hv)
  refine ⟨b, ?_, ?_⟩
  · dsimp only
    rwa [hraw]
  · rw [hb_iff, hcapEq I k hv hk hkle]
    have hβ_pos : 0 < β I := lt_of_lt_of_le (Nat.cast_pos.mpr hk) hkle
    rw [div_eq_one_iff_eq hβ_pos.ne', eq_comm]

/-- Discharged vanishing-error promise threshold transfer from index coding to DAGs. -/
theorem dag_promise_threshold_undecidable_of_indexPromiseThresholdUndecidable
    (hundec : IndexCoding.IndexPromiseThresholdUndecidable) :
    DAGPromiseThresholdUndecidable :=
  dagPromiseThresholdUndecidable_of_indexToDAG indexToDAGContract
    (fun I => indexBroadcastRate_zero I false) hundec

/-- Discharged zero-error promise threshold transfer from index coding to DAGs. -/
theorem zeroError_dag_promise_threshold_undecidable_of_indexPromiseThresholdUndecidable
    (hundec : IndexCoding.ZeroErrorIndexPromiseThresholdUndecidable) :
    ZeroErrorDAGPromiseThresholdUndecidable :=
  dagPromiseThresholdUndecidable_of_indexToDAG zeroErrorIndexToDAGContract
    (fun I => indexBroadcastRate_zero I true) hundec

/-- The raw-compiled `IndexCoding.explicitCircuitGraph N` is graph-isomorphic to
`IndexCoding.circuitGraph N`, so both broadcast rates coincide identically. -/
theorem explicitCircuitGraph_rates_eq {m' : ℕ} (N : IndexCoding.FiniteMatroid m') :
    IndexCoding.BroadcastRate (IndexCoding.explicitCircuitGraph N) =
        IndexCoding.BroadcastRate (IndexCoding.circuitGraph N) ∧
      IndexCoding.ZeroErrorBroadcastRate (IndexCoding.explicitCircuitGraph N) =
        IndexCoding.ZeroErrorBroadcastRate (IndexCoding.circuitGraph N) :=
  ⟨IndexCoding.explicitCircuitGraph_broadcastRate N,
    IndexCoding.explicitCircuitGraph_zeroErrorBroadcastRate N⟩

/-- Total computable compiler from raw finite matroid rank tables to raw unit-edge DAG
tables, composing `IndexCoding.rawMatroidToRawIndex` with `rawDagOfIndex`. -/
def rawMatroidToRawDAG (r : IndexCoding.RawMatroid) : RawDAG :=
  let p := IndexCoding.rawMatroidToRawIndex r
  rawDagOfIndex p.1 p.2

theorem computable_rawMatroidToRawDAG : Computable rawMatroidToRawDAG :=
  computable_rawDagOfIndex.comp
    (Computable.fst.comp IndexCoding.computable_rawMatroidToRawIndex)
    (Computable.snd.comp IndexCoding.computable_rawMatroidToRawIndex)

/-- Exact correctness of `rawMatroidToRawDAG` on **every** finite matroid `M` (whether
reduced or not, including empty core): produces a positive-user unit-edge DAG with
`C_net(G) = C_net⁰(G) ≤ 1` and `C_net(G) = 1 ↔ AlmostEntropic M`. -/
theorem rawMatroidToRawDAG_spec {m : ℕ} (M : IndexCoding.FiniteMatroid m) :
    ∃ (v nv : ℕ) (G : DAGNetwork v) (e : G.V ≃ Fin nv),
      0 < v ∧
      rawMatroidToRawDAG M.toRaw = G.toRaw e ∧
      SymmetricNetCapacity G ≤ 1 ∧
      ZeroErrorSymmetricNetCapacity G ≤ 1 ∧
      ZeroErrorSymmetricNetCapacity G = SymmetricNetCapacity G ∧
      (SymmetricNetCapacity G = 1 ↔ IndexCoding.AlmostEntropic M) ∧
      (ZeroErrorSymmetricNetCapacity G = 1 ↔ IndexCoding.AlmostEntropic M) := by
  rcases M.core.eq_empty_or_nonempty with hEmpty | hNonempty
  · have hrawIdx := IndexCoding.rawMatroidToRawIndex_empty_core M hEmpty
    have hraw : rawMatroidToRawDAG M.toRaw = rawDagOfIndex IndexCoding.trivialIndex.toRaw 1 := by
      simp [rawMatroidToRawDAG, hrawIdx]
    obtain ⟨nv, e, he⟩ := rawDagOfIndex_spec IndexCoding.trivialIndex 1
    have hβ : IndexCoding.BroadcastRate IndexCoding.trivialIndex = 1 := by
      rw [IndexCoding.broadcastRate_eq_sub_storageRate,
        IndexCoding.asymptoticStorageRate_trivialIndex]
      norm_num
    have hunit := dagOfIndex_unit_iff IndexCoding.trivialIndex 1 Nat.one_pos (by rw [hβ]; norm_num)
    have hcap1 : SymmetricNetCapacity (dagOfIndex IndexCoding.trivialIndex 1) = 1 :=
      hunit.1.mpr (by simpa using hβ)
    have hcap01 : ZeroErrorSymmetricNetCapacity (dagOfIndex IndexCoding.trivialIndex 1) = 1 :=
      hunit.2.mpr (by simpa using hβ)
    have hae : IndexCoding.AlmostEntropic M := M.almostEntropic_of_core_empty hEmpty
    refine ⟨1, nv, dagOfIndex IndexCoding.trivialIndex 1, e, Nat.one_pos, hraw.trans he,
      by rw [hcap1], by rw [hcap01], by rw [hcap1, hcap01],
      by simp [hcap1, hae], by simp [hcap01, hae]⟩
  · have hrawIdx := IndexCoding.rawMatroidToRawIndex_nonempty_core M hNonempty
    set N := M.restrictCore
    have hN : N.Reduced := M.reduced_restrictCore hNonempty
    have hk_eq : 2 * M.core.card - N.rank Finset.univ = IndexCoding.circuitK N := rfl
    have hraw : rawMatroidToRawDAG M.toRaw =
        rawDagOfIndex (IndexCoding.explicitCircuitGraph N).toRaw (IndexCoding.circuitK N) := by
      simp [rawMatroidToRawDAG, hrawIdx, N, hk_eq]
    obtain ⟨nv, e, he⟩ :=
      rawDagOfIndex_spec (IndexCoding.explicitCircuitGraph N) (IndexCoding.circuitK N)
    have hβeq : IndexCoding.BroadcastRate (IndexCoding.explicitCircuitGraph N) =
        IndexCoding.BroadcastRate (IndexCoding.circuitGraph N) :=
      (explicitCircuitGraph_rates_eq N).1
    have hk_pos : 0 < IndexCoding.circuitK N := IndexCoding.circuitK_pos N hN
    have hle : (IndexCoding.circuitK N : ℝ) ≤
        IndexCoding.BroadcastRate (IndexCoding.explicitCircuitGraph N) := by
      rw [hβeq]
      exact IndexCoding.circuitK_le_broadcastRate N hN
    have hv : 0 < M.core.card + (IndexCoding.rawIncList M.core.card N.toRaw.2).length :=
      lt_of_lt_of_le hN.pos (Nat.le_add_right _ _)
    have hunit := dagOfIndex_unit_iff (IndexCoding.explicitCircuitGraph N)
      (IndexCoding.circuitK N) hk_pos hle
    have hiffN : IndexCoding.BroadcastRate (IndexCoding.explicitCircuitGraph N) =
        (IndexCoding.circuitK N : ℝ) ↔ IndexCoding.AlmostEntropic M := by
      rw [hβeq, IndexCoding.beta_eq_circuitK_iff_almostEntropic N hN,
        ← M.almostEntropic_iff_restrictCore]
    refine ⟨M.core.card + (IndexCoding.rawIncList M.core.card N.toRaw.2).length, nv,
      dagOfIndex (IndexCoding.explicitCircuitGraph N) (IndexCoding.circuitK N), e, hv,
      hraw.trans he,
      symmetricNetCapacity_dagOfIndex_le_one _ _ hv,
      zeroErrorSymmetricNetCapacity_dagOfIndex_le_one _ _ hv,
      dagOfIndex_error_conventions _ _ hv hk_pos,
      hunit.1.trans hiffN,
      hunit.2.trans hiffN⟩

/-- Discharged vanishing-error `MatroidToDAGContract`. -/
theorem matroidToDAGContract : MatroidToDAGContract SymmetricNetCapacity :=
  ⟨rawMatroidToRawDAG, computable_rawMatroidToRawDAG, fun M _ => by
    obtain ⟨v, nv, G, e, hv, hraw, hle1, _, _, hiff, _⟩ := rawMatroidToRawDAG_spec M
    exact ⟨v, nv, G, e, hv, hraw, hle1, hiff⟩⟩

/-- Discharged zero-error `MatroidToDAGContract`. -/
theorem zeroErrorMatroidToDAGContract : MatroidToDAGContract ZeroErrorSymmetricNetCapacity :=
  ⟨rawMatroidToRawDAG, computable_rawMatroidToRawDAG, fun M _ => by
    obtain ⟨v, nv, G, e, hv, hraw, _, hle1, _, _, hiff⟩ := rawMatroidToRawDAG_spec M
    exact ⟨v, nv, G, e, hv, hraw, hle1, hiff⟩⟩

/-- **Effective Matroid-to-DAG Threshold Reduction (implication from
`AlmostEntropicUndecidable`, vanishing error)**: if almost-entropicness of finite
matroids is undecidable (Yashfe's theorem), then deciding whether a unit-edge
multiple-unicast DAG has symmetric capacity `1` (under the promise `C_net ≤ 1`)
is undecidable. (Implication from `AlmostEntropicUndecidable`; does not by itself
prove unconditional noiseless DAG hardness.) -/
theorem dag_threshold_undecidable_of_almostEntropicUndecidable
    (hundec : IndexCoding.AlmostEntropicUndecidable) :
    DAGThresholdUndecidable := by
  rintro ⟨d, hd, hdspec⟩
  apply hundec
  refine ⟨fun r => d (rawMatroidToRawDAG r), hd.comp computable_rawMatroidToRawDAG, fun M => ?_⟩
  obtain ⟨v, nv, G, e, hv, hraw, hle1, _, _, hiff, _⟩ := rawMatroidToRawDAG_spec M
  dsimp only
  rw [hraw]
  exact (hdspec G e hv hle1).trans hiff

/-- **Effective Matroid-to-DAG Threshold Reduction (implication from
`AlmostEntropicUndecidable`, zero error)**. -/
theorem zeroError_dag_threshold_undecidable_of_almostEntropicUndecidable
    (hundec : IndexCoding.AlmostEntropicUndecidable) :
    ZeroErrorDAGThresholdUndecidable := by
  rintro ⟨d, hd, hdspec⟩
  apply hundec
  refine ⟨fun r => d (rawMatroidToRawDAG r), hd.comp computable_rawMatroidToRawDAG, fun M => ?_⟩
  obtain ⟨v, nv, G, e, hv, hraw, _, hle1, _, _, hiff⟩ := rawMatroidToRawDAG_spec M
  dsimp only
  rw [hraw]
  exact (hdspec G e hv hle1).trans hiff

/-- **Effective Matroid-to-DAG Promise Threshold Reduction (implication from
`AlmostEntropicUndecidable`, vanishing error)**: even a partial-recursive decider that
may diverge off `{C_net(G) ≤ 1}` would decide `AlmostEntropic` on all finite matroids. -/
theorem dag_promise_threshold_undecidable_of_almostEntropicUndecidable
    (hundec : IndexCoding.AlmostEntropicUndecidable) :
    DAGPromiseThresholdUndecidable :=
  dagPromiseThresholdUndecidable_iff.mpr
    (dag_threshold_undecidable_of_almostEntropicUndecidable hundec)

/-- **Effective Matroid-to-DAG Promise Threshold Reduction (implication from
`AlmostEntropicUndecidable`, zero error)**. -/
theorem zeroError_dag_promise_threshold_undecidable_of_almostEntropicUndecidable
    (hundec : IndexCoding.AlmostEntropicUndecidable) :
    ZeroErrorDAGPromiseThresholdUndecidable :=
  zeroErrorDAGPromiseThresholdUndecidable_iff.mpr
    (zeroError_dag_threshold_undecidable_of_almostEntropicUndecidable hundec)

/-- **Conditional Kupavskii–Terekhov §6 Frontier Implication (vanishing error, dyadic)**:
conditional on `NonAlmostEntropicNotRE` (refutation of Kupavskii–Terekhov Conj. 10.2),
noiseless unit-edge DAG symmetric capacity has no computable dyadic approximation scheme.
Does not establish unconditional noiseless DAG numerical uncomputability. -/
theorem dag_numerical_uncomputable_of_nonAlmostEntropicNotRE
    (hnotre : NonAlmostEntropicNotRE) : DAGNumericalUncomputable :=
  dagNumericalUncomputable_of_nonAlmostEntropicNotRE matroidToDAGContract hnotre

/-- **Conditional Kupavskii–Terekhov §6 Frontier Implication (zero error, dyadic)**. -/
theorem zeroError_dag_numerical_uncomputable_of_nonAlmostEntropicNotRE
    (hnotre : NonAlmostEntropicNotRE) : ZeroErrorDAGNumericalUncomputable :=
  dagNumericalUncomputable_of_nonAlmostEntropicNotRE zeroErrorMatroidToDAGContract hnotre

/-- **Conditional Amplified Kupavskii–Terekhov §6 Frontier Implication (vanishing error,
fixed `ε`)**: conditional on `NonAlmostEntropicNotRE`, fixed-error `DAGCapacityUncomputable`
holds for every `ε > 0`. -/
theorem dag_capacity_uncomputable_of_nonAlmostEntropicNotRE
    (hnotre : NonAlmostEntropicNotRE) : DAGCapacityUncomputable :=
  dagCapacityUncomputable_of_nonAlmostEntropicNotRE matroidToDAGContract dagPowContract
    symmetricNetCapacity_nonneg hnotre

/-- **Conditional Amplified Kupavskii–Terekhov §6 Frontier Implication (zero error,
fixed `ε`)**. -/
theorem zeroError_dag_capacity_uncomputable_of_nonAlmostEntropicNotRE
    (hnotre : NonAlmostEntropicNotRE) : ZeroErrorDAGCapacityUncomputable :=
  dagCapacityUncomputable_of_nonAlmostEntropicNotRE zeroErrorMatroidToDAGContract
    zeroErrorDagPowContract zeroErrorSymmetricNetCapacity_nonneg hnotre

/-- Partial-recursive variant of the conditional vanishing-error fixed-error §6 implication. -/
theorem dag_capacity_uncomputable_not_partrec_of_nonAlmostEntropicNotRE
    (hnotre : NonAlmostEntropicNotRE) (ε : ℝ) (hε : 0 < ε) :
    ¬ ∃ f : RawDAG →. RawEstimate, Partrec f ∧
      ∀ {v m : ℕ} (G : DAGNetwork v) (e : G.V ≃ Fin m), 0 < v →
        ∃ q ∈ f (G.toRaw e), |estimateValue q - SymmetricNetCapacity G| ≤ ε :=
  (dag_capacity_uncomputable_of_nonAlmostEntropicNotRE hnotre).not_partrec ε hε

/-- Partial-recursive variant of the conditional zero-error fixed-error §6 implication. -/
theorem zeroError_dag_capacity_uncomputable_not_partrec_of_nonAlmostEntropicNotRE
    (hnotre : NonAlmostEntropicNotRE) (ε : ℝ) (hε : 0 < ε) :
    ¬ ∃ f : RawDAG →. RawEstimate, Partrec f ∧
      ∀ {v m : ℕ} (G : DAGNetwork v) (e : G.V ≃ Fin m), 0 < v →
        ∃ q ∈ f (G.toRaw e), |estimateValue q - ZeroErrorSymmetricNetCapacity G| ≤ ε :=
  (zeroError_dag_capacity_uncomputable_of_nonAlmostEntropicNotRE hnotre).not_partrec ε hε

private theorem rePred_pullback {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {toRaw : α → β} (he : ∀ a, Encodable.encode a = Encodable.encode (toRaw a))
    (d0 : α) {f : γ → β} (hf : Computable f)
    {P : α → Prop} (hre : REPred P) :
    ∃ s : γ →. Unit, Partrec s ∧ ∀ c (a : α), f c = toRaw a → ((s c).Dom ↔ P a) := by
  let dec : γ → Option α := fun c => Encodable.decode (Encodable.encode (f c))
  have hdec : Computable dec := Computable.decode.comp (Computable.encode.comp hf)
  let toValid : γ → α := fun c => Option.casesOn (dec c) d0 id
  have htoValid : Computable toValid :=
    hdec.option_casesOn (Computable.const d0) Computable.snd.to₂
  refine ⟨fun c => Part.assert (P (toValid c)) fun _ => Part.some (), hre.comp htoValid, ?_⟩
  intro c a hfa
  have htv : toValid c = a := by
    simp only [toValid, dec, hfa, ← he, Encodable.encodek, id]
  dsimp only
  rw [htv]
  exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, trivial⟩⟩

/-- **Conditional Non-RE Unit-Feasibility Implication (vanishing and zero error)**:
conditional on `NonAlmostEntropicNotRE`, the set of validated unit-edge DAG tables on which
unit symmetric rate is infeasible (`¬ DAGUnitFeasible z r`) is not recursively enumerable.
(Implication from `NonAlmostEntropicNotRE`; no general-DAG converse is proved or claimed.) -/
theorem dag_not_unitFeasible_not_re_of_nonAlmostEntropicNotRE
    (hnotre : NonAlmostEntropicNotRE) (z : Bool) :
    ¬ REPred (fun r : RawDAGNetwork => ¬ DAGUnitFeasible z r) := by
  intro hre
  obtain ⟨nv0, e0, _⟩ := rawDagOfIndex_spec IndexCoding.trivialIndex 1
  have hd0 : Nonempty RawDAGNetwork :=
    ⟨⟨(dagOfIndex IndexCoding.trivialIndex 1).toRaw e0,
      (dagOfIndex IndexCoding.trivialIndex 1).isValid_toRaw e0⟩⟩
  obtain ⟨d0⟩ := hd0
  obtain ⟨s, hs, hdom⟩ := rePred_pullback (α := RawDAGNetwork) (β := RawDAG)
    (toRaw := Subtype.val) (fun _ => rfl) d0 computable_rawMatroidToRawDAG hre
  apply hnotre
  refine ⟨s, hs, fun {m} M _ => ?_⟩
  obtain ⟨v, nv, G, e, hv, hraw, hle1, hle01, _, hiff, hiff0⟩ := rawMatroidToRawDAG_spec M
  let rM : RawDAGNetwork := ⟨G.toRaw e, G.isValid_toRaw e⟩
  rw [hdom M.toRaw rM hraw]
  apply not_congr
  have he := DAGNetwork.toRaw_ofValidRaw rM
  rw [DAGUnitFeasible, and_iff_right (show 0 < rM.val.1 from hv)]
  have hf : NetAchievableWithError (DAGNetwork.ofValidRaw rM) z 1 ↔
      NetAchievableWithError G z 1 :=
    ⟨fun h => h.of_toRaw_eq he, fun h => h.of_toRaw_eq he.symm⟩
  rw [hf, netAchievableWithError_iff G hv, and_iff_right zero_le_one]
  cases z
  · exact ⟨fun h => hiff.mp (le_antisymm hle1 h), fun h => (hiff.mpr h).ge⟩
  · exact ⟨fun h => hiff0.mp (le_antisymm hle01 h), fun h => (hiff0.mpr h).ge⟩

/-- **Conditional Signed-Rational `1 / (k + 1)` Non-Approximation Implication (vanishing error)**
on validated DAG tables (`RawDAGNetwork`), via `DAGNumericalUncomputableFor.iff_no_rational_scheme`. -/
theorem dag_no_rational_approximation_scheme_of_nonAlmostEntropicNotRE
    (hnotre : NonAlmostEntropicNotRE) :
    ¬ ∃ f : RawDAGNetwork → ℕ → RawEstimate, Computable₂ f ∧
      ∀ {v m : ℕ} (G : DAGNetwork v) (e : G.V ≃ Fin m), 0 < v → ∀ k : ℕ,
        |estimateValue (f ⟨G.toRaw e, G.isValid_toRaw e⟩ k) - SymmetricNetCapacity G| ≤
          1 / ((k : ℝ) + 1) :=
  (DAGNumericalUncomputableFor.iff_no_rational_scheme
    (fun G => symmetricNetCapacity_nonneg G)).mp
    (dag_numerical_uncomputable_of_nonAlmostEntropicNotRE hnotre)

/-- **Conditional Signed-Rational `1 / (k + 1)` Non-Approximation Implication (zero error)**
on validated DAG tables (`RawDAGNetwork`). -/
theorem zeroError_dag_no_rational_approximation_scheme_of_nonAlmostEntropicNotRE
    (hnotre : NonAlmostEntropicNotRE) :
    ¬ ∃ f : RawDAGNetwork → ℕ → RawEstimate, Computable₂ f ∧
      ∀ {v m : ℕ} (G : DAGNetwork v) (e : G.V ≃ Fin m), 0 < v → ∀ k : ℕ,
        |estimateValue (f ⟨G.toRaw e, G.isValid_toRaw e⟩ k) - ZeroErrorSymmetricNetCapacity G| ≤
          1 / ((k : ℝ) + 1) :=
  (DAGNumericalUncomputableFor.iff_no_rational_scheme
    (fun G => zeroErrorSymmetricNetCapacity_nonneg G)).mp
    (zeroError_dag_numerical_uncomputable_of_nonAlmostEntropicNotRE hnotre)

/-- **Conditional DAG Numerical Uncomputability from `AlmostEntropicUndecidable` +
DAG-Level Computable Threshold Gap (vanishing error)** (via `DAGThresholdUndecidableFor.numerical_of_gap`).
Explicitly requires a **computable** gap exponent `g : RawDAG → ℕ` (not merely positive
instance-dependent separation). -/
theorem dag_numerical_uncomputable_of_computable_gap
    (hundec : IndexCoding.AlmostEntropicUndecidable)
    {g : RawDAG → ℕ} (hg : Computable g)
    (hgap : ∀ {v m : ℕ} (G : DAGNetwork v) (e : G.V ≃ Fin m), 0 < v →
      SymmetricNetCapacity G < 1 →
      SymmetricNetCapacity G + 1 / (2 : ℝ) ^ g (G.toRaw e) ≤ 1) :
    DAGNumericalUncomputable :=
  (dag_threshold_undecidable_of_almostEntropicUndecidable hundec).numerical_of_gap hg hgap

/-- **Zero-error counterpart of `dag_numerical_uncomputable_of_computable_gap`**. -/
theorem zeroError_dag_numerical_uncomputable_of_computable_gap
    (hundec : IndexCoding.AlmostEntropicUndecidable)
    {g : RawDAG → ℕ} (hg : Computable g)
    (hgap : ∀ {v m : ℕ} (G : DAGNetwork v) (e : G.V ≃ Fin m), 0 < v →
      ZeroErrorSymmetricNetCapacity G < 1 →
      ZeroErrorSymmetricNetCapacity G + 1 / (2 : ℝ) ^ g (G.toRaw e) ≤ 1) :
    ZeroErrorDAGNumericalUncomputable :=
  (zeroError_dag_threshold_undecidable_of_almostEntropicUndecidable hundec).numerical_of_gap
    hg hgap

/-- **Amplified Fixed-Error DAG Uncomputability from `AlmostEntropicUndecidable` +
DAG-Level Computable Threshold Gap (vanishing error, every `ε > 0`)**. -/
theorem dag_capacity_uncomputable_of_computable_gap
    (hundec : IndexCoding.AlmostEntropicUndecidable)
    {g : RawDAG → ℕ} (hg : Computable g)
    (hgap : ∀ {v m : ℕ} (G : DAGNetwork v) (e : G.V ≃ Fin m), 0 < v →
      SymmetricNetCapacity G < 1 →
      SymmetricNetCapacity G + 1 / (2 : ℝ) ^ g (G.toRaw e) ≤ 1) :
    DAGCapacityUncomputable :=
  dag_capacity_uncomputable_of_numerical
    (dag_numerical_uncomputable_of_computable_gap hundec hg hgap)

/-- **Amplified Fixed-Error Zero-Error DAG Uncomputability from `AlmostEntropicUndecidable` +
DAG-Level Computable Threshold Gap (every `ε > 0`)**. -/
theorem zeroError_dag_capacity_uncomputable_of_computable_gap
    (hundec : IndexCoding.AlmostEntropicUndecidable)
    {g : RawDAG → ℕ} (hg : Computable g)
    (hgap : ∀ {v m : ℕ} (G : DAGNetwork v) (e : G.V ≃ Fin m), 0 < v →
      ZeroErrorSymmetricNetCapacity G < 1 →
      ZeroErrorSymmetricNetCapacity G + 1 / (2 : ℝ) ^ g (G.toRaw e) ≤ 1) :
    ZeroErrorDAGCapacityUncomputable :=
  zeroError_dag_capacity_uncomputable_of_numerical
    (zeroError_dag_numerical_uncomputable_of_computable_gap hundec hg hgap)

/-- **Conditional DAG Numerical Uncomputability from `AlmostEntropicUndecidable` +
Computable Matroid Entropy-Distance Gap (vanishing error)** (requiring neither a
general-DAG gap nor `KTCriterion` / `KTTheorem10_3`, while explicitly requiring a
**computable** gap exponent `g : RawMatroid → ℕ` on non-almost-entropic reduced matroids). -/
theorem dag_numerical_uncomputable_of_computable_matroid_entropyDistance_gap
    (hundec : IndexCoding.AlmostEntropicUndecidable)
    {g : IndexCoding.RawMatroid → ℕ} (hg : Computable g)
    (hgap : ∀ {m : ℕ} (M : IndexCoding.FiniteMatroid m), M.Reduced →
      ¬ IndexCoding.AlmostEntropic M →
      1 / (2 : ℝ) ^ g M.toRaw ≤ M.entropyDistance) :
    DAGNumericalUncomputable :=
  dag_numerical_uncomputable_of_nonAlmostEntropicNotRE
    (nonAlmostEntropicNotRE_iff_not_semidecidable.mpr
      (IndexCoding.not_nonAlmostEntropicSemidecidable_of_computable_entropyDistance_gap
        hundec hg hgap))

/-- **Zero-error counterpart of
`dag_numerical_uncomputable_of_computable_matroid_entropyDistance_gap`**. -/
theorem zeroError_dag_numerical_uncomputable_of_computable_matroid_entropyDistance_gap
    (hundec : IndexCoding.AlmostEntropicUndecidable)
    {g : IndexCoding.RawMatroid → ℕ} (hg : Computable g)
    (hgap : ∀ {m : ℕ} (M : IndexCoding.FiniteMatroid m), M.Reduced →
      ¬ IndexCoding.AlmostEntropic M →
      1 / (2 : ℝ) ^ g M.toRaw ≤ M.entropyDistance) :
    ZeroErrorDAGNumericalUncomputable :=
  zeroError_dag_numerical_uncomputable_of_nonAlmostEntropicNotRE
    (nonAlmostEntropicNotRE_iff_not_semidecidable.mpr
      (IndexCoding.not_nonAlmostEntropicSemidecidable_of_computable_entropyDistance_gap
        hundec hg hgap))

/-- **Amplified Fixed-Error DAG Uncomputability from `AlmostEntropicUndecidable` +
Computable Matroid Entropy-Distance Gap (vanishing error, every `ε > 0`)**. -/
theorem dag_capacity_uncomputable_of_computable_matroid_entropyDistance_gap
    (hundec : IndexCoding.AlmostEntropicUndecidable)
    {g : IndexCoding.RawMatroid → ℕ} (hg : Computable g)
    (hgap : ∀ {m : ℕ} (M : IndexCoding.FiniteMatroid m), M.Reduced →
      ¬ IndexCoding.AlmostEntropic M →
      1 / (2 : ℝ) ^ g M.toRaw ≤ M.entropyDistance) :
    DAGCapacityUncomputable :=
  dag_capacity_uncomputable_of_numerical
    (dag_numerical_uncomputable_of_computable_matroid_entropyDistance_gap hundec hg hgap)

/-- **Amplified Fixed-Error Zero-Error DAG Uncomputability from `AlmostEntropicUndecidable` +
Computable Matroid Entropy-Distance Gap (every `ε > 0`)**. -/
theorem zeroError_dag_capacity_uncomputable_of_computable_matroid_entropyDistance_gap
    (hundec : IndexCoding.AlmostEntropicUndecidable)
    {g : IndexCoding.RawMatroid → ℕ} (hg : Computable g)
    (hgap : ∀ {m : ℕ} (M : IndexCoding.FiniteMatroid m), M.Reduced →
      ¬ IndexCoding.AlmostEntropic M →
      1 / (2 : ℝ) ^ g M.toRaw ≤ M.entropyDistance) :
    ZeroErrorDAGCapacityUncomputable :=
  zeroError_dag_capacity_uncomputable_of_numerical
    (zeroError_dag_numerical_uncomputable_of_computable_matroid_entropyDistance_gap hundec hg hgap)

/-- **Amplified Fixed-Error DAG Uncomputability from `AlmostEntropicUndecidable` +
Computable Matroid-DAG Deficit Gap (both error conventions, every `ε > 0`)**:
via the universal dimension-free comparison `(1 - C_net(G_M)) / 2 ≤ M.entropyDistance`,
any computable lower bound `2 ^ (-g M.toRaw) ≤ 1 - C_net(G_M)` on non-almost-entropic
reduced matroids transfers to a computable entropy-distance gap `2 ^ (-(g M.toRaw + 1)) ≤ d`
and hence implies both `DAGCapacityUncomputable` and `ZeroErrorDAGCapacityUncomputable`. -/
theorem dag_capacity_uncomputable_of_computable_matroid_dag_gap
    (hundec : IndexCoding.AlmostEntropicUndecidable)
    {g : IndexCoding.RawMatroid → ℕ} (hg : Computable g)
    (hgap : ∀ {m : ℕ} (M : IndexCoding.FiniteMatroid m), M.Reduced →
      ¬ IndexCoding.AlmostEntropic M →
      1 / (2 : ℝ) ^ g M.toRaw ≤
        1 - SymmetricNetCapacity
          (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M))) :
    DAGCapacityUncomputable ∧ ZeroErrorDAGCapacityUncomputable := by
  have hg1 : Computable (fun r : IndexCoding.RawMatroid => g r + 1) :=
    Primrec.succ.to_comp.comp hg
  have hdist : ∀ {m : ℕ} (M : IndexCoding.FiniteMatroid m), M.Reduced →
      ¬ IndexCoding.AlmostEntropic M →
      1 / (2 : ℝ) ^ (g M.toRaw + 1) ≤ M.entropyDistance := by
    intro m M hM hnotAE
    have h1 := hgap M hM hnotAE
    have h2 : (1 - SymmetricNetCapacity
        (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M))) / 2 ≤
        M.entropyDistance :=
      (dagOfIndex_circuit_entropyDistance_equiv M hM false).1
    have hpow : 1 / (2 : ℝ) ^ (g M.toRaw + 1) = (1 / (2 : ℝ) ^ g M.toRaw) / 2 := by
      rw [pow_succ, div_div]
    rw [hpow]
    exact (div_le_div_of_nonneg_right h1 (by norm_num)).trans h2
  exact ⟨dag_capacity_uncomputable_of_computable_matroid_entropyDistance_gap hundec hg1 hdist,
    zeroError_dag_capacity_uncomputable_of_computable_matroid_entropyDistance_gap hundec hg1 hdist⟩

/-! ## Section 11: Sharpened Quantitative DAG Sandwiches & Finite-Block Strong Converses -/

/-- **Incidence-Free Quantitative DAG Capacity Deficit Sandwich (6-conjunct view)**:
for every reduced finite matroid `M` on `m` elements (with splitter gadget
`G_M = dagOfIndex (circuitGraph M) (circuitK M)`, where `0 < k ≤ β` gives `C = k / β`),
for both vanishing and zero error (`z = false / true`):
- `2 d / (k + 2 d) ≤ 1 - C ≤ (k + 1) d / (k + d)` (depends only on `k = 2m - r` and `d`,
  free of `a` and `β`);
- `(1 - C) / 2 ≤ d` and `1 - C ≤ 2 d` (universal, dimension-free upper comparisons);
- `d ≤ m * (1 - C)` and `d / m ≤ 1 - C` (lower comparisons carry a `1 / m` ground-size loss).
See `dag_quantitative_sandwich_incidence_free` (and `GapBridge.dagOfIndex_circuit_entropyDistance_equiv`)
for the full 8-conjunct version that also includes `(k / (k + 1)) * (1 - C) ≤ d` and
`1 - C ≤ (1 + 1 / k) * d`. No computable positive lower bound on `d` is assumed or inferred. -/
theorem dag_quantitative_sandwich_dimension_free {m : ℕ} (M : IndexCoding.FiniteMatroid m)
    (hM : M.Reduced) (z : Bool) :
    let G := dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)
    let C := sSup {r | NetAchievableWithError G z r}
    let k : ℝ := IndexCoding.circuitK M
    let d : ℝ := M.entropyDistance
    2 * d / (k + 2 * d) ≤ 1 - C ∧
      1 - C ≤ (k + 1) * d / (k + d) ∧
      (1 - C) / 2 ≤ d ∧
      d ≤ (m : ℝ) * (1 - C) ∧
      d / (m : ℝ) ≤ 1 - C ∧
      1 - C ≤ 2 * d := by
  intro G C k d
  obtain ⟨hlo, hhi⟩ := dagOfIndex_circuit_gap M hM z
  obtain ⟨h1, _, h3, h4, _, h6⟩ := dagOfIndex_circuit_entropyDistance_equiv M hM z
  exact ⟨hlo, hhi, h1, h3, h4, h6⟩

/-- **Full 8-Conjunct Incidence-Free Quantitative DAG Capacity Deficit Sandwich**:
exposes every inequality from `dagOfIndex_circuit_gap` and
`dagOfIndex_circuit_entropyDistance_equiv`, including the `k / (k + 1)` and `1 + 1 / k`
intermediate comparisons alongside the universal `(1 - C) / 2 ≤ d` / `1 - C ≤ 2 d` bounds
and the `1 / m` lower comparisons `d ≤ m * (1 - C)` / `d / m ≤ 1 - C`. -/
theorem dag_quantitative_sandwich_incidence_free {m : ℕ} (M : IndexCoding.FiniteMatroid m)
    (hM : M.Reduced) (z : Bool) :
    let G := dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)
    let C := sSup {r | NetAchievableWithError G z r}
    let k : ℝ := IndexCoding.circuitK M
    let d : ℝ := M.entropyDistance
    2 * d / (k + 2 * d) ≤ 1 - C ∧
      1 - C ≤ (k + 1) * d / (k + d) ∧
      (1 - C) / 2 ≤ d ∧
      (k / (k + 1)) * (1 - C) ≤ d ∧
      d ≤ (m : ℝ) * (1 - C) ∧
      d / (m : ℝ) ≤ 1 - C ∧
      1 - C ≤ (1 + 1 / k) * d ∧
      1 - C ≤ 2 * d := by
  intro G C k d
  obtain ⟨hlo, hhi⟩ := dagOfIndex_circuit_gap M hM z
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := dagOfIndex_circuit_entropyDistance_equiv M hM z
  exact ⟨hlo, hhi, h1, h2, h3, h4, h5, h6⟩

/-- **Sharpened Linear-in-`m` Quantitative Matroid-to-DAG Capacity Sandwich**
(eliminating the potentially exponential circuit incidence count `a` and improving the
lower denominator from `m` to the nullity `m - r`):
`(d / (m - r)) / β ≤ 1 - C_net(G_M) = 1 - C_net⁰(G_M) ≤ ((r + 1 + 2 m) d / (1 + d)) / β`. -/
theorem dag_quantitative_sandwich_linear {m : ℕ} (M : IndexCoding.FiniteMatroid m)
    (hM : M.Reduced) :
    let G := dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)
    let β := IndexCoding.BroadcastRate (IndexCoding.circuitGraph M)
    let d := M.entropyDistance
    (d / ((m : ℝ) - (M.rank Finset.univ : ℝ))) / β ≤ 1 - SymmetricNetCapacity G ∧
      1 - SymmetricNetCapacity G ≤
        (((M.rank Finset.univ : ℝ) + 1 + 2 * (m : ℝ)) * d / (1 + d)) / β ∧
      ZeroErrorSymmetricNetCapacity G = SymmetricNetCapacity G := by
  intro G β d
  have hk : 0 < IndexCoding.circuitK M := IndexCoding.circuitK_pos M hM
  have hle : (IndexCoding.circuitK M : ℝ) ≤ β := IndexCoding.circuitK_le_broadcastRate M hM
  have hβ_pos : 0 < β := lt_of_lt_of_le (Nat.cast_pos.mpr hk) hle
  obtain ⟨hcap, hcap0⟩ := dagOfIndex_circuit_capacities M hM
  have hdef : 1 - SymmetricNetCapacity G = (β - (IndexCoding.circuitK M : ℝ)) / β :=
    one_sub_netCap_eq hβ_pos hcap
  obtain ⟨hlo, heq, hhi⟩ := IndexCoding.quantitative_sandwich_linear M hM
  rw [hdef]
  exact ⟨div_le_div_of_nonneg_right hlo hβ_pos.le,
    div_le_div_of_nonneg_right (heq.trans_le hhi) hβ_pos.le,
    hcap0.trans hcap.symm⟩

/-- **Incidence-Free Quantitative DAG Capacity Deficit Bounds (one `β`-free lower bound
and two `β`-dependent comparisons)**:
for every reduced finite matroid `M`,
`d / (2 m (m - r)) ≤ 1 - C_net(G_M)` (free of `β` and `a`), together with the two
`β`-dependent comparisons
`(β * (1 - C_net(G_M))) / (β + 1) ≤ d ≤ (m - r) * (β * (1 - C_net(G_M)))`. -/
theorem dag_quantitative_sandwich_sharp {m : ℕ} (M : IndexCoding.FiniteMatroid m)
    (hM : M.Reduced) :
    let G := dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)
    let β := IndexCoding.BroadcastRate (IndexCoding.circuitGraph M)
    let d := M.entropyDistance
    d / (2 * (m : ℝ) * ((m : ℝ) - (M.rank Finset.univ : ℝ))) ≤ 1 - SymmetricNetCapacity G ∧
      (β * (1 - SymmetricNetCapacity G)) / (β + 1) ≤ d ∧
      d ≤ ((m : ℝ) - (M.rank Finset.univ : ℝ)) * (β * (1 - SymmetricNetCapacity G)) := by
  intro G β d
  have hk : 0 < IndexCoding.circuitK M := IndexCoding.circuitK_pos M hM
  have hle : (IndexCoding.circuitK M : ℝ) ≤ β := IndexCoding.circuitK_le_broadcastRate M hM
  have hβ_pos : 0 < β := lt_of_lt_of_le (Nat.cast_pos.mpr hk) hle
  have hβ_le : β ≤ 2 * (m : ℝ) := IndexCoding.broadcastRate_le_two_mul_groundSize M hM
  have hmr_pos : (0 : ℝ) < (m : ℝ) - (M.rank Finset.univ : ℝ) := by
    have := IndexCoding.rank_lt_groundSize M hM
    exact sub_pos.mpr (Nat.cast_lt.mpr this)
  obtain ⟨hcap, _⟩ := dagOfIndex_circuit_capacities M hM
  have hdef : 1 - SymmetricNetCapacity G = (β - (IndexCoding.circuitK M : ℝ)) / β :=
    one_sub_netCap_eq hβ_pos hcap
  have hmul_def : β * (1 - SymmetricNetCapacity G) = β - (IndexCoding.circuitK M : ℝ) := by
    rw [hdef, mul_div_cancel₀ _ hβ_pos.ne']
  obtain ⟨hsharp_lo, hsharp_hi⟩ := IndexCoding.sharp_quantitative_sandwich M hM
  have hlo1 : d / ((m : ℝ) - (M.rank Finset.univ : ℝ)) ≤ β - (IndexCoding.circuitK M : ℝ) :=
    IndexCoding.broadcastRate_nullity_lower_bound M hM
  have hfree : d / (2 * (m : ℝ) * ((m : ℝ) - (M.rank Finset.univ : ℝ))) ≤
      1 - SymmetricNetCapacity G := by
    rw [hdef]
    have hrew : d / (2 * (m : ℝ) * ((m : ℝ) - (M.rank Finset.univ : ℝ))) =
        (d / ((m : ℝ) - (M.rank Finset.univ : ℝ))) / (2 * (m : ℝ)) := by
      rw [div_div, mul_comm (2 * (m : ℝ))]
    rw [hrew]
    calc (d / ((m : ℝ) - (M.rank Finset.univ : ℝ))) / (2 * (m : ℝ))
        ≤ (d / ((m : ℝ) - (M.rank Finset.univ : ℝ))) / β :=
          div_le_div_of_nonneg_left (div_nonneg M.entropyDistance_nonneg hmr_pos.le) hβ_pos hβ_le
      _ ≤ (β - (IndexCoding.circuitK M : ℝ)) / β :=
          div_le_div_of_nonneg_right hlo1 hβ_pos.le
  rw [hmul_def]
  exact ⟨hfree, hsharp_lo, hsharp_hi⟩

/-- **Dimension-Free Finite-Block Strong Converse on `G_M`**:
every `(t, n)` block code on `G_M` with `0 < t` and `n ≤ t` (symmetric rate `t / n ≥ 1`
whenever `n > 0`) has average joint success probability at most
`2 ^ (-(2 * M.entropyDistance) * t)`, completely independent of `m` and `a`.
(No effective lower bound on `d` is assumed.) -/
theorem dag_unit_rate_success_le_dimension_free {m t n : ℕ} (M : IndexCoding.FiniteMatroid m)
    (hM : M.Reduced)
    (C : MultiUnicastCode (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) t n)
    (ht : 0 < t) (hn : n ≤ t) :
    1 - C.avgError ≤ (2 : ℝ) ^ (-(2 * M.entropyDistance) * (t : ℝ)) :=
  dagOfIndex_circuit_success_le M hM C ht hn

/-- **Finite-Block Strong Converse on `G_M` (Nullity Bound)**:
every `(t, n)` block code on `G_M` with `0 < t` and `n ≤ t` (symmetric rate `t / n ≥ 1`
whenever `n > 0`) has average joint success probability at most `2 ^ (-(d / (m - r)) * t)`. -/
theorem dag_unit_rate_success_le_of_nullity {m t n : ℕ} (M : IndexCoding.FiniteMatroid m)
    (hM : M.Reduced)
    (C : MultiUnicastCode (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) t n)
    (ht : 0 < t) (hn : n ≤ t) :
    1 - C.avgError ≤
      (2 : ℝ) ^ (-(M.entropyDistance / ((m : ℝ) - (M.rank Finset.univ : ℝ))) * (t : ℝ)) := by
  apply IndexDAG.success_le_of_gap C ht
  have hrate : (IndexCoding.circuitK M : ℝ) * (n : ℝ) / (t : ℝ) ≤ (IndexCoding.circuitK M : ℝ) :=
    (div_le_iff₀ (Nat.cast_pos.mpr ht)).mpr
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (Nat.cast_nonneg _))
  linarith [IndexCoding.broadcastRate_nullity_lower_bound M hM]

/-- **Finite-Block Strong Converse on `G_M` (Independent-Cover Bound)**:
if `M` is covered by `q + 1` independent sets, every `(t, n)` block code on `G_M` with
`0 < t` and `n ≤ t` (symmetric rate `t / n ≥ 1` whenever `n > 0`) has average joint
success probability at most `2 ^ (-(d / q) * t)`. -/
theorem dag_unit_rate_success_le_of_cover {m q t n : ℕ} (M : IndexCoding.FiniteMatroid m)
    (hM : M.Reduced)
    (F : Fin (q + 1) → Finset (Fin m)) (hF : ∀ i, M.Indep (F i))
    (hcover : ∀ e, ∃ i, e ∈ F i)
    (C : MultiUnicastCode (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) t n)
    (ht : 0 < t) (hn : n ≤ t) :
    1 - C.avgError ≤ (2 : ℝ) ^ (-(M.entropyDistance / (q : ℝ)) * (t : ℝ)) :=
  dagOfIndex_circuit_success_le_of_cover M hM F hF hcover C ht hn

/-- **Matched-Width Strong-Converse Success Exponent Equivalence on `G_M`**:
for the circuit splitter gadget `G_M`, `AlmostEntropic M` holds iff the matched-width
joint-success exponent `-log₂(optimalNetSuccess G_M t t) / t` tends to `0`.
(Zero success exponent does not imply finite exact solvability at fixed `t`.) -/
theorem dag_almostEntropic_iff_successExponent {m : ℕ} (M : IndexCoding.FiniteMatroid m)
    (hM : M.Reduced) :
    IndexCoding.AlmostEntropic M ↔
      Filter.Tendsto
        (fun t =>
          -Real.logb 2 (IndexDAG.optimalNetSuccess (IndexCoding.circuitGraph M)
            (IndexCoding.circuitK M) t t) / (t : ℝ))
        Filter.atTop (nhds 0) := by
  have hv : 0 < m + IndexCoding.incidenceCount M :=
    lt_of_lt_of_le hM.pos (Nat.le_add_right _ _)
  rw [← dag_unit_capacity_iff_almostEntropic M hM]
  exact IndexDAG.unit_iff_successExponent (IndexCoding.circuitGraph M)
    (IndexCoding.circuitK M) false hv

/-- **Asymptotic Zero-Error Achievability Below Unit Rate for Almost-Entropic Matroids**:
if `M` is reduced and almost entropic, then for every `0 < r < 1`, the circuit splitter
DAG `G_M` admits zero-error `(⌈r * n⌉, n)` block codes for all sufficiently large `n`.
(Strict slack `r < 1` is required; this does not assert finite exact solvability at `r = 1`.) -/
theorem dag_eventually_zeroError_of_almostEntropic {m : ℕ} (M : IndexCoding.FiniteMatroid m)
    (hM : M.Reduced) (hae : IndexCoding.AlmostEntropic M) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ C : MultiUnicastCode
        (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) ⌈r * n⌉₊ n,
        C.ZeroError := by
  have hk : (0 : ℝ) < (IndexCoding.circuitK M : ℝ) :=
    Nat.cast_pos.mpr (IndexCoding.circuitK_pos M hM)
  have hβ : IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) =
      (IndexCoding.circuitK M : ℝ) :=
    (IndexCoding.beta_eq_circuitK_iff_almostEntropic M hM).mpr hae
  apply IndexDAG.eventually_zeroError (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)
    hr0 hr1.le
  rw [hβ]
  nlinarith

/-- **Finite-Block Bottleneck-Cut Fiber Deficit & Mutual-Information Bounds on `G_M`**:
for every `(t, n)` block code `C` on `G_M` with `0 < t` and `n ≤ t` (symmetric rate
`t / n ≥ 1` whenever `n > 0`) and joint success probability at least `q > 0`, there is a
bottleneck-cut fiber `u : IndexCoding.Bits (circuitK M * n)` whose successful tuple set
`S = C.successSet.filter (fun x => IndexDAG.cut C x = u)` is nonempty, satisfies
`2 * d ≤ (circuitD M - S_∞) ≤ storageDeficit M S ≤ -log₂(q) / t`, and witnesses the
mutual-information lower bound
`rank(A) + rank(B) - rank(A ∪ B) - storageDeficit M S ≤ I_S(mains A ; mains B)`
for every `A, B ⊆ Fin m`. -/
theorem dag_unit_rate_fiber_deficit_bounds {m t n : ℕ} (M : IndexCoding.FiniteMatroid m)
    (hM : M.Reduced)
    (C : MultiUnicastCode (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) t n)
    (ht : 0 < t) (hn : n ≤ t) {q : ℝ} (hq : 0 < q) (hs : q ≤ 1 - C.avgError) :
    ∃ u : IndexCoding.Bits (IndexCoding.circuitK M * n),
      let S := C.successSet.filter fun x => IndexDAG.cut C x = u
      S.Nonempty ∧
      2 * M.entropyDistance ≤ IndexCoding.storageDeficit M S ∧
      (IndexCoding.circuitD M : ℝ) - IndexCoding.AsymptoticStorageRate (IndexCoding.circuitGraph M) ≤
        IndexCoding.storageDeficit M S ∧
      IndexCoding.storageDeficit M S ≤ -Real.logb 2 q / (t : ℝ) ∧
      ∀ A B : Finset (Fin m),
        (M.rank A : ℝ) + M.rank B - M.rank (A ∪ B) - IndexCoding.storageDeficit M S ≤
          IndexCoding.storageMutualInfo S (IndexCoding.mains M A) (IndexCoding.mains M B) := by
  have hs' : q ≤ 1 - (IndexDAG.toIndex C).avgError := by
    rwa [IndexDAG.toIndex_avgError]
  obtain ⟨u, hne, hlo, hhi⟩ := (IndexDAG.toIndex C).exists_fiber_deficit_bounds hM ht hq hs'
  have hS_eq : ((IndexDAG.toIndex C).successSet.filter fun x => (IndexDAG.toIndex C).enc x = u) =
      (C.successSet.filter fun x => IndexDAG.cut C x = u) := by
    simp only [IndexDAG.toIndex_successSet]
    rfl
  have hS : IndexCoding.StorageSet (IndexCoding.circuitGraph M)
      (C.successSet.filter fun x => IndexDAG.cut C x = u) :=
    hS_eq ▸ (IndexDAG.toIndex C).storage_fiber u
  rw [hS_eq] at hne hlo hhi
  have ht' : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hupper : (((IndexCoding.circuitK M * n : ℕ) : ℝ) - Real.logb 2 q) / (t : ℝ) -
      (IndexCoding.circuitK M : ℝ) ≤ -Real.logb 2 q / (t : ℝ) := by
    have hkn : ((IndexCoding.circuitK M * n : ℕ) : ℝ) ≤
        (IndexCoding.circuitK M : ℝ) * (t : ℝ) := by
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (Nat.cast_nonneg _)
    have hdiv : (((IndexCoding.circuitK M * n : ℕ) : ℝ) - Real.logb 2 q) / (t : ℝ) ≤
        ((IndexCoding.circuitK M : ℝ) * (t : ℝ) - Real.logb 2 q) / (t : ℝ) :=
      div_le_div_of_nonneg_right (sub_le_sub_right hkn _) ht'.le
    have hsimp : ((IndexCoding.circuitK M : ℝ) * (t : ℝ) - Real.logb 2 q) / (t : ℝ) -
        (IndexCoding.circuitK M : ℝ) = -Real.logb 2 q / (t : ℝ) := by
      field_simp [ht'.ne']
      ring
    linarith
  refine ⟨u, hne, IndexCoding.two_mul_entropyDistance_le_storageDeficit hM hS hne ht, hlo,
    hhi.trans hupper, fun A B => IndexCoding.storage_rank_mutualInfo_lower hM hS hne ht A B⟩

/-- **Amplified Matroid-to-DAG Equivalence (`dagPow G_M t`)**:
for every `t > 0`, `C_net(dagPow G_M t) = t ↔ AlmostEntropic M` under both error conventions. -/
theorem dagPow_dag_unit_capacity_iff_almostEntropic {m : ℕ} (M : IndexCoding.FiniteMatroid m)
    (hM : M.Reduced) (t : ℕ) (ht : 0 < t) :
    (SymmetricNetCapacity
        (dagPow (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) t) = (t : ℝ) ↔
      IndexCoding.AlmostEntropic M) ∧
    (ZeroErrorSymmetricNetCapacity
        (dagPow (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) t) = (t : ℝ) ↔
      IndexCoding.AlmostEntropic M) :=
  dagPow_dagOfIndex_circuit_unit_iff M hM t ht

/-- **Amplified Matched-Width Success Exponent Characterization on `dagPow G_M b`**:
for every reduced finite matroid `M` and `b > 0`, the matched-width `(b * t, t)`
optimal joint-success exponent on `dagPow G_M b` converges to
`E = b * (β(I_M) - k) ≥ 2 * b * M.entropyDistance`, and `E = 0 ↔ AlmostEntropic M`. -/
theorem dagPow_dag_almostEntropic_iff_successExponent {m : ℕ}
    (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced) (b : ℕ) (hb : 0 < b) :
    let G := dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)
    let E : ℝ := (b : ℝ) *
      (IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) - (IndexCoding.circuitK M : ℝ))
    Filter.Tendsto
      (fun t : ℕ =>
        -Real.logb 2 (⨆ C : MultiUnicastCode (dagPow G b) (b * t) t, 1 - C.avgError) / (t : ℝ))
      Filter.atTop (nhds E) ∧
    2 * (b : ℝ) * M.entropyDistance ≤ E ∧
    (E = 0 ↔ IndexCoding.AlmostEntropic M) :=
  dagPow_dagOfIndex_circuit_tendsto_successExponent M hM b hb

/-- **Decidable Finite-Code Witness Characterization of Unit-Rate DAG Feasibility**:
`NetAchievableWithError G z 1` holds iff for every `p` there exists a finite block code
with `p ≤ n` satisfying the exact integer-arithmetic predicate `C.UnitWitness z p`. -/
theorem dag_unit_witness_iff {v : ℕ} (G : DAGNetwork v) (z : Bool) :
    NetAchievableWithError G z 1 ↔ ∀ p : ℕ, ∃ (t n : ℕ) (C : MultiUnicastCode G t n),
      p ≤ n ∧ C.UnitWitness z p :=
  netAchievable_unit_iff G z

/-- **Exact Groupcast Matroid Storage Identity for `G_M`** (eliminating both `β(I_M)` and
the auxiliary circuit-incidence count `a`): for every reduced finite matroid `M` and both
error conventions `z : Bool`, `C = k / (k + (r(M) - γ_G(M)))`,
`1 - C = (r(M) - γ_G(M)) / (k + (r(M) - γ_G(M)))`, and `C = 1 ↔ γ_G(M) = r(M)`. -/
theorem dag_groupcast_identity {m : ℕ} (M : IndexCoding.FiniteMatroid m)
    (hM : M.Reduced) (z : Bool) :
    let G := dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)
    let C := sSup {r | NetAchievableWithError G z r}
    let k : ℝ := IndexCoding.circuitK M
    let gGap : ℝ := (M.rank Finset.univ : ℝ) - IndexCoding.CircuitAsymptoticStorageRate M
    C = k / (k + gGap) ∧
      1 - C = gGap / (k + gGap) ∧
      (C = 1 ↔ IndexCoding.CircuitAsymptoticStorageRate M = (M.rank Finset.univ : ℝ)) :=
  dagOfIndex_circuit_groupcast_identity M hM z

/-- **Amplified Groupcast Capacity Deficit on `dagPow G_M b`**:
`b - C_net(dagPow G_M b) = b * (r(M) - γ_G(M)) / (k + (r(M) - γ_G(M)))`, with
`C_net(dagPow G_M b) = b ↔ γ_G(M) = r(M)`. -/
theorem dagPow_dag_groupcast_gap {m : ℕ} (M : IndexCoding.FiniteMatroid m)
    (hM : M.Reduced) (z : Bool) (b : ℕ) (hb : 0 < b) :
    let G := dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)
    let C := sSup {r | NetAchievableWithError (dagPow G b) z r}
    let k : ℝ := IndexCoding.circuitK M
    let gGap : ℝ := (M.rank Finset.univ : ℝ) - IndexCoding.CircuitAsymptoticStorageRate M
    (b : ℝ) - C = (b : ℝ) * gGap / (k + gGap) ∧
      (C = (b : ℝ) ↔ IndexCoding.CircuitAsymptoticStorageRate M = (M.rank Finset.univ : ℝ)) :=
  dagPow_dagOfIndex_circuit_groupcast_gap M hM z b hb

/-- **Amplified Zero-Error Achievability Below `b` on `dagPow G_M b` for Almost-Entropic
Matroids**: for any reduced almost-entropic `M`, `b > 0`, and `0 < r < b`, all sufficiently
large `n` admit a zero-error `(⌈r * n⌉₊, n)` code on `dagPow G_M b`. -/
theorem dagPow_dag_eventually_zeroError_of_almostEntropic
    {m : ℕ} (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced)
    (hAE : IndexCoding.AlmostEntropic M) (b : ℕ) (hb : 0 < b)
    {r : ℝ} (hr : 0 < r) (hrb : r < (b : ℝ)) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ C : MultiUnicastCode
          (dagPow (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) b)
          ⌈r * (n : ℝ)⌉₊ n, C.ZeroError :=
  dagPow_dagOfIndex_circuit_eventually_zeroError_of_almostEntropic M hM hAE b hb hr hrb

/-- **Finite-Block Matroid Rank-Profile Extraction from an Amplified DAG Code**:
any `(t, n)` code `C` on `dagPow G_M b` (`0 < t`) achieving joint success probability
`≥ q > 0` yields a normalized finite-block entropy profile (almost entropic,
`h ∈ entropyCone m`, obtained as the uniform successful-fiber main entropy divided by `t`)
with `dist M.rankProfile h ≤ (m - r(M)) * (((k * (b * n) : ℝ) - log₂ q) / t - k)`. -/
theorem dagPow_dag_exists_entropyProfile_of_code
    {m b t n : ℕ} (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced)
    (C : MultiUnicastCode
      (dagPow (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) b) t n)
    (ht : 0 < t) {q : ℝ} (hq : 0 < q) (hs : q ≤ 1 - C.avgError) :
    ∃ h ∈ IndexCoding.entropyCone m,
      dist M.rankProfile h ≤
        ((m : ℝ) - (M.rank Finset.univ : ℝ)) *
          ((((IndexCoding.circuitK M * (b * n) : ℕ) : ℝ) - Real.logb 2 q) / (t : ℝ) -
            (IndexCoding.circuitK M : ℝ)) :=
  dagPow_dagOfIndex_circuit_exists_entropyProfile_of_code M hM C ht hq hs

/-- **Matched-Width Finite-Block Matroid Entropy-Distance Bound on `dagPow G_M b`**:
any matched-width `(b * n, n)` code `C` on `dagPow G_M b` (`0 < b`, `0 < n`) achieving joint
success probability `≥ q > 0` satisfies
`M.entropyDistance ≤ (m - r(M)) * (-log₂ q / (b * n))`. -/
theorem dagPow_dag_entropyDistance_le_of_matched_code
    {m b n : ℕ} (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced)
    (C : MultiUnicastCode
      (dagPow (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) b) (b * n) n)
    (hb : 0 < b) (hn : 0 < n) {q : ℝ} (hq : 0 < q) (hs : q ≤ 1 - C.avgError) :
    M.entropyDistance ≤
      ((m : ℝ) - (M.rank Finset.univ : ℝ)) * (-Real.logb 2 q / ((b * n : ℕ) : ℝ)) :=
  dagPow_dagOfIndex_circuit_entropyDistance_le_of_matched_code M hM C hb hn hq hs

/-- **Exact Integer Storage-Witness Characterization of Unit Capacity on `dagOfIndex I k`**
(from `NetworkCoding.IndexToDAG`): for any `0 < k ≤ β(I)` and either error convention `z`,
`C_net(dagOfIndex I k) = 1` iff for every precision `p` there exists a finite blocklength
`t > 0` satisfying the exact integer-power inequality
`2 ^ (t * v * 2 ^ p) < storageMax I t ^ (2 ^ p) * 2 ^ (t * (k * 2 ^ p + 1))`. -/
theorem dag_unit_capacity_iff_forall_storage_witness {v : ℕ} (I : IndexCoding.IndexInstance v)
    (k : ℕ) (hk : 0 < k) (hle : (k : ℝ) ≤ IndexCoding.BroadcastRate I) (z : Bool) :
    sSup {R | NetAchievableWithError (dagOfIndex I k) z R} = 1 ↔
      ∀ p : ℕ, ∃ t : ℕ, 0 < t ∧
        2 ^ (t * v * 2 ^ p) <
          IndexCoding.storageMax I t ^ (2 ^ p) * 2 ^ (t * (k * 2 ^ p + 1)) :=
  dagOfIndex_unit_iff_forall_storage_witness I k z hk hle

/-- **Flat-Width Sharpened Quantitative DAG Capacity Deficit Lower Bounds**
(bridging `IndexCoding.broadcastRate_flatWidth_lower_bound` into `DAGNetwork`):
for every reduced finite matroid `M` (with flat-width bound `w = M.flatWidthBound ≥ 1`)
and either error convention `z : Bool`, on `G_M = dagOfIndex (circuitGraph M) (circuitK M)`:
1. `(2 w - 1) * d ≤ (w - 1) * (β * (1 - C))` (multiplicative bound for all reduced `M`,
   including `w = 1`), and
2. `((2 w - 1) * d) / ((w - 1) * k + (2 w - 1) * d) ≤ 1 - C` (`β`-free fractional bound for
   `w ≥ 2`; at the degenerate `w = 1, d = 0` endpoint such as reduced `U(1, 2)`, Lean's
   totalized division evaluates `0 / 0 = 0 ≤ 1 - C`; strictly sharper than
   `2 d / (k + 2 d)` whenever `d > 0` and `w ≥ 2`). -/
theorem dag_flatWidth_gap_lower_bound {m : ℕ} (M : IndexCoding.FiniteMatroid m)
    (hM : M.Reduced) (z : Bool) :
    let G := dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)
    let C := sSup {r | NetAchievableWithError G z r}
    let β := IndexCoding.BroadcastRate (IndexCoding.circuitGraph M)
    let k : ℝ := IndexCoding.circuitK M
    let w : ℝ := M.flatWidthBound
    let d : ℝ := M.entropyDistance
    (2 * w - 1) * d ≤ (w - 1) * (β * (1 - C)) ∧
      ((2 * w - 1) * d) / ((w - 1) * k + (2 * w - 1) * d) ≤ 1 - C := by
  intro G C β k w d
  have hk_pos : 0 < k := Nat.cast_pos.mpr (IndexCoding.circuitK_pos M hM)
  have hle : k ≤ β := IndexCoding.circuitK_le_broadcastRate M hM
  have hβ_pos : 0 < β := lt_of_lt_of_le hk_pos hle
  have hC : C = k / β := by
    cases z
    · exact (dagOfIndex_circuit_capacities M hM).1
    · exact (dagOfIndex_circuit_capacities M hM).2
  have hdef : 1 - C = (β - k) / β := one_sub_netCap_eq hβ_pos hC
  have hmul : β * (1 - C) = β - k := by
    rw [hdef, mul_div_cancel₀ _ hβ_pos.ne']
  have hfw : (2 * w - 1) * d ≤ (w - 1) * (β - k) :=
    IndexCoding.broadcastRate_flatWidth_lower_bound M hM
  refine ⟨by rwa [hmul], ?_⟩
  have hw1 : (1 : ℝ) ≤ w := Nat.one_le_cast.mpr M.flatWidthBound_pos
  have hd_nn : 0 ≤ d := M.entropyDistance_nonneg
  have hden_nn : 0 ≤ (w - 1) * k + (2 * w - 1) * d := by nlinarith
  rcases eq_or_lt_of_le hden_nn with hden0 | hden_pos
  · rw [← hden0, div_zero, hdef]
    exact div_nonneg (sub_nonneg.mpr hle) hβ_pos.le
  · rw [hdef, div_le_div_iff₀ hden_pos hβ_pos]
    have hsub : (2 * w - 1) * d * k ≤ (w - 1) * (β - k) * k :=
      mul_le_mul_of_nonneg_right hfw hk_pos.le
    nlinarith

/-- **Strict Universal `2 d / (k + 2 d)` Deficit Lower Bound Whenever `C_net(G_M) < 1`**:
for every reduced non-almost-entropic matroid `M` (equivalently `C < 1`), the flat-width
correction makes the universal `2 d / (k + 2 d) ≤ 1 - C` bound a strict inequality from below:
`2 * d / (k + 2 * d) < 1 - C`. (No sharpness statement is claimed.) -/
theorem dag_strict_two_mul_gap_of_lt_one {m : ℕ} (M : IndexCoding.FiniteMatroid m)
    (hM : M.Reduced) (z : Bool)
    (hlt : sSup {r | NetAchievableWithError
      (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) z r} < 1) :
    let G := dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)
    let C := sSup {r | NetAchievableWithError G z r}
    let k : ℝ := IndexCoding.circuitK M
    let d : ℝ := M.entropyDistance
    2 * d / (k + 2 * d) < 1 - C := by
  intro G C k d
  have hk_pos : 0 < k := Nat.cast_pos.mpr (IndexCoding.circuitK_pos M hM)
  have hle : k ≤ IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) :=
    IndexCoding.circuitK_le_broadcastRate M hM
  have hβ_pos : 0 < IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) :=
    lt_of_lt_of_le hk_pos hle
  have hC : C = k / IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) := by
    cases z
    · exact (dagOfIndex_circuit_capacities M hM).1
    · exact (dagOfIndex_circuit_capacities M hM).2
  have hdef : 1 - C = (IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) - k) /
      IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) := one_sub_netCap_eq hβ_pos hC
  have hβ_gt : k < IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) := by
    by_contra h
    have heq : IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) = k :=
      le_antisymm (not_lt.mp h) hle
    change C < 1 at hlt
    rw [hC, heq, div_self hk_pos.ne'] at hlt
    exact lt_irrefl 1 hlt
  have hγ_lt : IndexCoding.AsymptoticStorageRate (IndexCoding.circuitGraph M) <
      (IndexCoding.circuitD M : ℝ) := by
    have hsand := (IndexCoding.broadcastRate_lower_sandwich M hM).2
    linarith
  have hstrict : 2 * d < IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) - k := by
    rw [(IndexCoding.broadcastRate_lower_sandwich M hM).2]
    exact IndexCoding.two_mul_entropyDistance_lt_deficit M hM hγ_lt
  have hden_pos : 0 < k + 2 * d := by linarith [M.entropyDistance_nonneg]
  rw [hdef, div_lt_div_iff₀ hden_pos hβ_pos]
  nlinarith

/-- **Flat-Width Sharpened Finite-Block Strong Converse on `G_M`**:
when `1 < M.flatWidthBound`, every `(t, n)` code `C` on `G_M` with `0 < t` and `n ≤ t`
(symmetric rate `t / n ≥ 1` whenever `n > 0`) has average joint success probability at most
`2 ^ (-(((2 w - 1) / (w - 1)) * d) * t)`, weakly improving the universal exponent `2 d`, and
strictly improving it whenever `d > 0` (at `d = 0`, e.g., reduced `U(2, 3)` with `w = 3`,
both exponents vanish). -/
theorem dag_unit_rate_success_le_of_flatWidth {m t n : ℕ} (M : IndexCoding.FiniteMatroid m)
    (hM : M.Reduced) (hw : 1 < M.flatWidthBound)
    (C : MultiUnicastCode (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) t n)
    (ht : 0 < t) (hn : n ≤ t) :
    1 - C.avgError ≤
      (2 : ℝ) ^ (-(((2 * (M.flatWidthBound : ℝ) - 1) / ((M.flatWidthBound : ℝ) - 1)) *
        M.entropyDistance) * (t : ℝ)) := by
  apply IndexDAG.success_le_of_gap C ht
  have hrate : (IndexCoding.circuitK M : ℝ) * (n : ℝ) / (t : ℝ) ≤ (IndexCoding.circuitK M : ℝ) :=
    (div_le_iff₀ (Nat.cast_pos.mpr ht)).mpr
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (Nat.cast_nonneg _))
  have hw_pos : (0 : ℝ) < (M.flatWidthBound : ℝ) - 1 :=
    sub_pos.mpr (by exact_mod_cast hw)
  have hfw := IndexCoding.broadcastRate_flatWidth_lower_bound M hM
  have hdiv : ((2 * (M.flatWidthBound : ℝ) - 1) / ((M.flatWidthBound : ℝ) - 1)) *
      M.entropyDistance ≤
      IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) - (IndexCoding.circuitK M : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hw_pos]
    simpa only [mul_comm] using hfw
  linarith

/-- **Single-Fiber Finite-Block Rank, Submodularity (CMI), & Flat-Width Stability on `G_M`**
(bridging `IndexCoding.storage_rank_dist_le`, `IndexCoding.storage_rank_submod_dist_le`,
and `IndexCoding.flatWidth_mul_entropyDistance_le_storageDeficit` onto the raw-cut fiber):
for every `(t, n)` block code `C` on `G_M` with `0 < t` and `n ≤ t` (symmetric rate
`t / n ≥ 1` whenever `n > 0`) and joint success probability `≥ q > 0`, a single nonempty
bottleneck-cut fiber `S = C.successSet.filter (fun x => IndexDAG.cut C x = u)` simultaneously
witnesses:
1. flat-width lower bound `(2 w - 1) d ≤ (w - 1) * storageDeficit M S`,
2. finite-block upper bound `storageDeficit M S ≤ -log₂ q / t`,
3. full `ℓ_∞` rank-profile approximation `dist M.rankProfile h_S ≤ (m - r(M)) * storageDeficit M S`,
4. two-sided submodularity / CMI stability
   `|I_S(mains A ; mains B | mains (A ∩ B)) - (r(A) + r(B) - r(A ∪ B) - r(A ∩ B))| ≤ storageDeficit M S`
   for every `A, B ⊆ Fin m`. -/
theorem dag_unit_rate_fiber_rank_and_submod_stability {m t n : ℕ}
    (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced)
    (C : MultiUnicastCode (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) t n)
    (ht : 0 < t) (hn : n ≤ t) {q : ℝ} (hq : 0 < q) (hs : q ≤ 1 - C.avgError) :
    ∃ u : IndexCoding.Bits (IndexCoding.circuitK M * n),
      let S := C.successSet.filter fun x => IndexDAG.cut C x = u
      S.Nonempty ∧
      (2 * (M.flatWidthBound : ℝ) - 1) * M.entropyDistance ≤
        ((M.flatWidthBound : ℝ) - 1) * IndexCoding.storageDeficit M S ∧
      IndexCoding.storageDeficit M S ≤ -Real.logb 2 q / (t : ℝ) ∧
      dist M.rankProfile (fun W => IndexCoding.storageEntropy S (IndexCoding.mains M W)) ≤
        ((m : ℝ) - (M.rank Finset.univ : ℝ)) * IndexCoding.storageDeficit M S ∧
      ∀ A B : Finset (Fin m),
        |IndexCoding.storageMutualInfo S (IndexCoding.mains M A) (IndexCoding.mains M B) -
            IndexCoding.storageEntropy S (IndexCoding.mains M (A ∩ B)) -
            ((M.rank A : ℝ) + M.rank B - M.rank (A ∪ B) - M.rank (A ∩ B))| ≤
          IndexCoding.storageDeficit M S := by
  have hs' : q ≤ 1 - (IndexDAG.toIndex C).avgError := by
    rwa [IndexDAG.toIndex_avgError]
  obtain ⟨u, hne, _, hhi⟩ := (IndexDAG.toIndex C).exists_fiber_deficit_bounds hM ht hq hs'
  have hS_eq : ((IndexDAG.toIndex C).successSet.filter fun x => (IndexDAG.toIndex C).enc x = u) =
      (C.successSet.filter fun x => IndexDAG.cut C x = u) := by
    simp only [IndexDAG.toIndex_successSet]
    rfl
  have hS : IndexCoding.StorageSet (IndexCoding.circuitGraph M)
      (C.successSet.filter fun x => IndexDAG.cut C x = u) :=
    hS_eq ▸ (IndexDAG.toIndex C).storage_fiber u
  rw [hS_eq] at hne hhi
  have ht' : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hupper : (((IndexCoding.circuitK M * n : ℕ) : ℝ) - Real.logb 2 q) / (t : ℝ) -
      (IndexCoding.circuitK M : ℝ) ≤ -Real.logb 2 q / (t : ℝ) := by
    have hkn : ((IndexCoding.circuitK M * n : ℕ) : ℝ) ≤
        (IndexCoding.circuitK M : ℝ) * (t : ℝ) := by
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (Nat.cast_nonneg _)
    have hdiv : (((IndexCoding.circuitK M * n : ℕ) : ℝ) - Real.logb 2 q) / (t : ℝ) ≤
        ((IndexCoding.circuitK M : ℝ) * (t : ℝ) - Real.logb 2 q) / (t : ℝ) :=
      div_le_div_of_nonneg_right (sub_le_sub_right hkn _) ht'.le
    have hsimp : ((IndexCoding.circuitK M : ℝ) * (t : ℝ) - Real.logb 2 q) / (t : ℝ) -
        (IndexCoding.circuitK M : ℝ) = -Real.logb 2 q / (t : ℝ) := by
      field_simp [ht'.ne']
      ring
    linarith
  exact ⟨u, hne, IndexCoding.flatWidth_mul_entropyDistance_le_storageDeficit hM hS hne ht,
    hhi.trans hupper, IndexCoding.storage_rank_dist_le hM hS hne ht,
    fun A B => IndexCoding.storage_rank_submod_dist_le hM hS hne ht A B⟩

/-- **Flat-Lattice Closure-System Growth Characterization of `G_M` Capacity**
(bridging `IndexCoding.circuitAsymptoticStorageRate_eq_of_agreementMax` and
`dagOfIndex_circuit_groupcast_identity`): if the `q`-ary agreement growth exponent of the
lattice of flats `M.flats` converges to `L`, then
`C_net(G_M) = k / (k + (r(M) - L))`, `1 - C_net(G_M) = (r(M) - L) / (k + (r(M) - L))`,
and `C_net(G_M) = 1 ↔ L = r(M)`. -/
theorem dag_circuit_capacity_eq_of_flat_agreementMax {m : ℕ}
    (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced) (z : Bool) {L : ℝ}
    (hL : Filter.Tendsto
      (fun q : ℕ => Real.logb 2 (IndexCoding.agreementMax M.flats q) / Real.logb 2 q)
      Filter.atTop (nhds L)) :
    let G := dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)
    let C := sSup {r | NetAchievableWithError G z r}
    let k : ℝ := IndexCoding.circuitK M
    let gGap : ℝ := (M.rank Finset.univ : ℝ) - L
    C = k / (k + gGap) ∧
      1 - C = gGap / (k + gGap) ∧
      (C = 1 ↔ L = (M.rank Finset.univ : ℝ)) := by
  have heq : IndexCoding.CircuitAsymptoticStorageRate M = L :=
    IndexCoding.circuitAsymptoticStorageRate_eq_of_agreementMax M hM hL
  simpa only [heq] using dag_groupcast_identity M hM z

/-- **Strict Finite-Block Storage Certificate → Exact Matched-Width Zero-Error Codes on
`dagPow (dagOfIndex I k) b`** (from `NetworkCoding.GapBridge`):
a single nonempty `StorageSet I S` at blocklength `t > 0` with `v - log₂ |S| / t < k`
yields exact zero-error matched-width `(b * (m * t), m * t)` codes on `dagPow (dagOfIndex I k) b`
for all sufficiently large `m`. -/
theorem dagPow_dag_eventually_zeroError_matched_of_storageSet
    {v t : ℕ} {I : IndexCoding.IndexInstance v} {S : Finset (IndexCoding.Tuples v t)}
    (hS : IndexCoding.StorageSet I S) (hne : S.Nonempty) (ht : 0 < t)
    (k b : ℕ) (hb : 0 < b) (hslack : (v : ℝ) - Real.logb 2 S.card / (t : ℝ) < (k : ℝ)) :
    ∀ᶠ m : ℕ in Filter.atTop,
      ∃ C : MultiUnicastCode (dagPow (dagOfIndex I k) b) (b * (m * t)) (m * t), C.ZeroError :=
  dagPow_dagOfIndex_eventually_zeroError_matched_of_storageSet hS hne ht k b hb hslack

/-- **Quantitative Amplified Zero-Error Achievability on `dagPow G_M b` from Matroid
Entropy Distance** (from `NetworkCoding.GapBridge`). -/
theorem dagPow_dag_eventually_zeroError_of_entropyDistance
    {m : ℕ} (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced) (b : ℕ) (hb : 0 < b)
    {r : ℝ} (hr : 0 < r)
    (hcut : r * ((IndexCoding.circuitK M : ℝ) +
        ((M.rank Finset.univ : ℝ) + 1 + 2 * (m : ℝ)) * M.entropyDistance /
          (1 + M.entropyDistance)) < (b : ℝ) * (IndexCoding.circuitK M : ℝ)) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ C : MultiUnicastCode
          (dagPow (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) b)
          ⌈r * (n : ℝ)⌉₊ n, C.ZeroError :=
  dagPow_dagOfIndex_circuit_eventually_zeroError_of_entropyDistance M hM b hb hr hcut

/-- **Exact Finite-Width Zero-Error Perfection on `G_M` ↔ Full Groupcast Main Storage**:
at any fixed matched blocklength `t`, `G_M` admits a zero-error `(t, t)` block code if and
only if the matroid groupcast storage maximum reaches `2 ^ (t * r(M))`. -/
theorem dag_circuit_zeroError_iff_circuitStorageMax {m : ℕ}
    (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced) (t : ℕ) :
    (∃ C : MultiUnicastCode
        (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) t t, C.ZeroError) ↔
      IndexCoding.circuitStorageMax M t = 2 ^ (t * M.rank Finset.univ) := by
  have hv : 0 < m + IndexCoding.incidenceCount M :=
    hM.pos.trans_le (Nat.le_add_right _ _)
  rw [IndexDAG.zeroError_block_iff _ _ _ _ hv, and_iff_right le_rfl,
    IndexCoding.zeroError_circuitK_iff_circuitStorageMax M hM t]

/-- **Simultaneous Sibling-Removal Density Bound on Matched-Width `G_M` Optimal Success**
(bridging `exists_circuit_mains_of_optimalSuccess` and `optimalNetSuccess_matched`):
whenever `ρ ≥ 1` satisfies `|A| ≤ ρ * r(A)` for every subset `A ⊆ Fin m`, the missing main
basis-word fraction at matched width `t` satisfies
`1 - circuitStorageMax M t / 2 ^ (t * r(M)) ≤ (1 + ρ) * (1 - optimalNetSuccess G_M t t)`. -/
theorem dag_circuit_storageMax_of_optimalNetSuccess {m : ℕ}
    (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced) (t : ℕ)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (hd : ∀ A : Finset (Fin m), (A.card : ℝ) ≤ ρ * M.rank A) :
    1 - (IndexCoding.circuitStorageMax M t : ℝ) / 2 ^ (t * M.rank Finset.univ) ≤
      (1 + ρ) * (1 - IndexDAG.optimalNetSuccess (IndexCoding.circuitGraph M)
        (IndexCoding.circuitK M) t t) := by
  obtain ⟨Z, hZ, hz⟩ := IndexCoding.exists_circuit_mains_of_optimalSuccess M hM t hρ hd
  rw [IndexDAG.optimalNetSuccess_matched]
  have hcard : (Z.card : ℝ) ≤ (IndexCoding.circuitStorageMax M t : ℝ) :=
    Nat.cast_le.mpr hZ.card_le
  have hdiv : (Z.card : ℝ) / (2 : ℝ) ^ (t * M.rank Finset.univ) ≤
      (IndexCoding.circuitStorageMax M t : ℝ) / (2 : ℝ) ^ (t * M.rank Finset.univ) :=
    div_le_div_of_nonneg_right hcard (by positivity)
  linarith

/-- **Same-Width Finite-Block Zero-Error Perfection from Small Average Error on `G_M`**
(bridging `IndexCode.exists_circuit_mains_of_small_error` with `IndexDAG.toIndex`
and `zeroError_block_iff`): if a matched-width `(t, t)` block code `C` on `G_M` satisfies
`(m - r(M) + 2) * C.avgError < 2 ^ (-(t * r(M)))`, then `G_M` admits an **exact zero-error**
`(t, t)` block code at that **same** width `t` (and `circuitStorageMax M t = 2 ^ (t * r(M))`).
*Scope note*: the error threshold decays exponentially with `t`, so this is a finite-width
exact-perfection stability theorem and does **not** supply an asymptotic NO-gap. -/
theorem dag_circuit_zeroError_of_small_error {m t : ℕ}
    (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced)
    (C : MultiUnicastCode
      (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) t t)
    (he : ((m : ℝ) - M.rank Finset.univ + 2) * C.avgError <
      1 / 2 ^ (t * M.rank Finset.univ)) :
    (∃ C' : MultiUnicastCode
        (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) t t,
        C'.ZeroError) ∧
      IndexCoding.circuitStorageMax M t = 2 ^ (t * M.rank Finset.univ) := by
  have he' : ((m : ℝ) - M.rank Finset.univ + 2) * (IndexDAG.toIndex C).avgError <
      1 / 2 ^ (t * M.rank Finset.univ) := by
    rwa [IndexDAG.toIndex_avgError]
  obtain ⟨Z, hZ, hcard⟩ := (IndexDAG.toIndex C).exists_circuit_mains_of_small_error hM he'
  have hfull : IndexCoding.circuitStorageMax M t = 2 ^ (t * M.rank Finset.univ) :=
    le_antisymm (IndexCoding.circuitStorageMax_le_pow_rank M t) (hcard ▸ hZ.card_le)
  exact ⟨(dag_circuit_zeroError_iff_circuitStorageMax M hM t).mpr hfull, hfull⟩

/-- **General Finite-Block Strong Converse on `dagOfIndex I k`** (from `NetworkCoding.IndexToDAG`):
for every nonempty index instance `I` (`v > 0`), lane count `k`, error convention `z`, and
any `(t, n)` block code `C` on `dagOfIndex I k`,
`1 - C.avgError ≤ 2 ^ ((C_net(dagOfIndex I k) * n - t) * β(I))`. -/
theorem dag_success_le_capacity {v t n : ℕ} {I : IndexCoding.IndexInstance v} {k : ℕ}
    (hv : 0 < v) (z : Bool) (C : MultiUnicastCode (dagOfIndex I k) t n) :
    1 - C.avgError ≤ (2 : ℝ) ^
      ((sSup {R | NetAchievableWithError (dagOfIndex I k) z R} * (n : ℝ) - (t : ℝ)) *
        IndexCoding.BroadcastRate I) :=
  IndexDAG.success_le_capacity hv z C

/-- **Polymatroidal Outer Bound on `dagOfIndex I k` Symmetric Capacity**
(bridging `polymatroidBroadcastBound_le_broadcastRate` into `DAGNetwork`):
for every nonempty index instance `I` (`v > 0`), lane count `k`, and either error convention `z`,
`C_net(dagOfIndex I k) ≤ min 1 (k / β_PM(I))`. -/
theorem dag_capacity_le_polymatroid_bound {v : ℕ} (I : IndexCoding.IndexInstance v)
    (k : ℕ) (z : Bool) (hv : 0 < v) :
    sSup {R | NetAchievableWithError (dagOfIndex I k) z R} ≤
      min 1 ((k : ℝ) / IndexCoding.polymatroidBroadcastBound I) := by
  rw [IndexDAG.capacity_eq_min I k z hv]
  have hsing : I.IsAcyclic {⟨0, hv⟩} := by
    intro W hW hne
    obtain ⟨i, hiW⟩ := hne
    have hi0 : i = ⟨0, hv⟩ := Finset.mem_singleton.mp (hW hiW)
    refine ⟨i, hiW, Finset.disjoint_left.mpr fun j hj hjW => ?_⟩
    have hj0 : j = ⟨0, hv⟩ := Finset.mem_singleton.mp (hW hjW)
    rw [hi0, hj0] at hj
    exact I.no_self _ hj
  have hpm_pos : (0 : ℝ) < IndexCoding.polymatroidBroadcastBound I := by
    have h1 := IndexCoding.card_le_polymatroidBroadcastBound_of_isAcyclic I hsing
    simp only [Finset.card_singleton, Nat.cast_one] at h1
    linarith
  exact min_le_min le_rfl
    (div_le_div_of_nonneg_left (Nat.cast_nonneg k) hpm_pos
      (IndexCoding.polymatroidBroadcastBound_le_broadcastRate I))

/-- **MAIS Outer Bound on `dagOfIndex I k` Symmetric Capacity**
(bridging `card_le_polymatroidBroadcastBound_of_isAcyclic` into `DAGNetwork`):
for every nonempty acyclic subset `A` of `I`, lane count `k`, and either error convention `z`,
`C_net(dagOfIndex I k) ≤ min 1 (k / |A|)`. -/
theorem dag_capacity_le_mais_bound {v : ℕ} (I : IndexCoding.IndexInstance v)
    (k : ℕ) (z : Bool) {A : Finset (Fin v)} (hA : I.IsAcyclic A) (hne : A.Nonempty) :
    sSup {R | NetAchievableWithError (dagOfIndex I k) z R} ≤
      min 1 ((k : ℝ) / (A.card : ℝ)) := by
  have hv : 0 < v := by
    obtain ⟨i, _⟩ := hne
    exact (Nat.zero_le i.val).trans_lt i.isLt
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
  exact (dag_capacity_le_polymatroid_bound I k z hv).trans
    (min_le_min le_rfl
      (div_le_div_of_nonneg_left (Nat.cast_nonneg k) hA_pos
        (IndexCoding.card_le_polymatroidBroadcastBound_of_isAcyclic I hA)))

/-- **Closure-System Invariance of `dagOfIndex I k` Symmetric Capacity**
(bridging `indexEntropicFeasible_eq_of_closedSets_eq` into `DAGNetwork`):
if `I₁, I₂ : IndexInstance v` (`0 < v`) have the same closed-set family
(`I₁.closedSets = I₂.closedSets`), then `dagOfIndex I₁ k` and `dagOfIndex I₂ k` have
identical symmetric network capacities under both vanishing and zero error for every `k`. -/
theorem dag_capacity_eq_of_closedSets_eq {v : ℕ} {I₁ I₂ : IndexCoding.IndexInstance v}
    (hcl : I₁.closedSets = I₂.closedSets) (k : ℕ) (z : Bool) (hv : 0 < v) :
    sSup {R | NetAchievableWithError (dagOfIndex I₁ k) z R} =
      sSup {R | NetAchievableWithError (dagOfIndex I₂ k) z R} := by
  rw [IndexDAG.capacity_eq_min I₁ k z hv, IndexDAG.capacity_eq_min I₂ k z hv,
    IndexCoding.broadcastRate_eq_sInf_entropicFeasible I₁,
    IndexCoding.broadcastRate_eq_sInf_entropicFeasible I₂,
    IndexCoding.indexEntropicFeasible_eq_of_closedSets_eq hcl]

/-- **Exact Unit Capacity on `G_M` for Small / Low-Rank / Low-Corank Matroids**
(bridging `almostEntropic_of_rank_le_two`, `almostEntropic_of_corank_le_one`, and
`almostEntropic_of_card_le_four` into `DAGNetwork`):
every reduced matroid `M` with `r(M) ≤ 2`, or `m ≤ r(M) + 1` (corank `≤ 1`), or `m ≤ 4`
attains both `SymmetricNetCapacity G_M = 1` and `ZeroErrorSymmetricNetCapacity G_M = 1`. -/
theorem dag_circuit_unit_capacity_of_small_matroid {m : ℕ}
    (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced)
    (hsmall : M.rank Finset.univ ≤ 2 ∨ m ≤ M.rank Finset.univ + 1 ∨ m ≤ 4) :
    SymmetricNetCapacity
        (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) = 1 ∧
      ZeroErrorSymmetricNetCapacity
        (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) = 1 := by
  have hAE : IndexCoding.AlmostEntropic M := by
    rcases hsmall with hr | hc | hm
    · exact IndexCoding.almostEntropic_of_rank_le_two M hr
    · exact IndexCoding.almostEntropic_of_corank_le_one M hc
    · exact IndexCoding.almostEntropic_of_card_le_four M hm
  exact ⟨(dag_unit_capacity_iff_almostEntropic M hM).mpr hAE,
    (zeroError_dag_unit_capacity_iff_almostEntropic M hM).mpr hAE⟩

end NetworkCoding
