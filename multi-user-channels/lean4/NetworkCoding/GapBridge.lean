module

public import IndexCoding.Defs
public import IndexCoding.MainTheorem
public import IndexCoding.TypeAchievability
public import K2.Defs
public import K2.MainTheorem
public import NetworkCoding.BroadcastLowerCert
public import NetworkCoding.Defs
public import NetworkCoding.DiamondSaturation
public import NetworkCoding.IndexToDAG

@[expose] public section

/-!
# Parallel-Copy Amplification, §6 Grid Refinement, and Quantitative Gap Bridge

This module implements four amplification and bridge deliverables in `namespace NetworkCoding`:

1. **DAG parallel-copy amplification**: `dagPow G k` subdivides every edge of a
   simple unit-edge DAG into `k` disjoint length-2 paths, multiplying both
   `SymmetricNetCapacity` and `ZeroErrorSymmetricNetCapacity` by `k`, together
   with executable `DecidableEq`/`DecidableRel` instances (unlocking
   `MultiUnicastCode.instFintype`), `DyadicGapTest` scaling, a primitive-recursive
   raw-table compiler `rawDagPow`, and fixed-error amplification.
2. **Diamond parallel-copy amplification**: `diamondPow D k` groups `k` channel
   uses with scaled link budgets `(k * c1, k * c2)`, proving
   `DiamondCapacity (diamondPow D k) = k * DiamondCapacity D`, rational-to-integer
   budget clearing, equal-link, positive-dyadic, `DyadicGapTest`, and cut-feasibility
   invariance, a primitive-recursive raw-table compiler `rawDiamondPow`, and
   fixed-error amplification (`DiamondNumericalUncomputable → DiamondCapacityUncomputable`).
3. **§6 Grid-refinement (`DiamondOracle → BroadcastSumOracle`)**: pure computable
   reduction without real-equality testing combining exact integer-inequality grid
   discarding with any lower-bound certificate enumerator to contradict
   `K2.no_sum_capacity_approximation_scheme`.
4. **Quantitative `IndexCoding → NetworkCoding` gap bridge**: exact transfer
   identities for `C_net = min 1 (k / β)`, two-sided matroid & flat-width sandwiches
   and min-rank transfers into `1 - C_net`, finite-block error & explicit cut-fiber
   submodularity/CMI stability transfer, simultaneous sibling removal and finite-block
   small-error-to-zero-error collapse, matroid-minor superadditive deficit laws and
   exact small/low-rank attainment (`r ≤ 2`, `m - r ≤ 1`, `m ≤ 4`), general MAIS,
   polymatroidal LP outer bounds, and closure-system invariance, matched zero-error /
   flat-lattice equivalences, variational entropic & closure-growth formulas,
   groupcast-to-DAG zero-error amplification, §6 semidecision of non-almost-entropic
   matroids, and computable-gap conditional DAG uncomputability bridges.

All theorems depend solely on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace NetworkCoding

open scoped Classical

set_option synthInstance.maxSize 1536

/-! ## Shared Rounding & Computability Helpers -/

private lemma abs_roundDiv_sub_le' (a b : ℕ) (hb : 0 < b) :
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

private lemma clamped_estimate_error' (q : RawEstimate) {target ε : ℝ}
    (ht : 0 ≤ target) (herr : |estimateValue q - target| ≤ ε) :
    |(if q.1 then (0 : ℝ) else (q.2.1 : ℝ) / ((q.2.2 : ℝ) + 1)) - target| ≤ ε := by
  cases hsign : q.1
  · simpa [estimateValue, hsign] using herr
  · simp only [estimateValue, hsign, ↓reduceIte] at herr ⊢
    have hx : 0 ≤ (q.2.1 : ℝ) / ((q.2.2 : ℝ) + 1) := by positivity
    rw [abs_le] at herr ⊢
    constructor <;> linarith

private lemma primrec_nat_pow : Primrec₂ (fun a b : ℕ => a ^ b) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

private lemma computable_all_range' {α : Type*} [Primcodable α]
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

/-! ## Part 1: DAG Parallel-Copy Amplification -/

section DAGAmplification

variable {v : ℕ}

/-- Edge relation for the `k`-parallel subdivision of a simple DAG `G`.
Each original edge `(u, w)` is replaced by `k` internally disjoint length-2 paths
`inl u → inr (u, w, r) → inl w` for `r : Fin k`. -/
def dagPowEdge (G : DAGNetwork v) (k : ℕ) :
    (G.V ⊕ (G.V × G.V × Fin k)) → (G.V ⊕ (G.V × G.V × Fin k)) → Prop
  | Sum.inl a, Sum.inr (u, w, _) => a = u ∧ G.Edge u w
  | Sum.inr (u, w, _), Sum.inl b => w = b ∧ G.Edge u w
  | _, _ => False

/-- `k`-copy parallel amplification of a unit-edge simple DAG `G`.
Preserves simplicity (no parallel edges) and acyclicity via `level (inl u) = 2 * G.level u`,
`level (inr (u, _, _)) = 2 * G.level u + 1`. -/
def dagPow (G : DAGNetwork v) (k : ℕ) : DAGNetwork v where
  V := G.V ⊕ (G.V × G.V × Fin k)
  fintype := inferInstance
  src i := Sum.inl (G.src i)
  sink i := Sum.inl (G.sink i)
  src_injective := fun _ _ h => G.src_injective (Sum.inl.inj h)
  sink_injective := fun _ _ h => G.sink_injective (Sum.inl.inj h)
  src_ne_sink := fun i j h => G.src_ne_sink i j (Sum.inl.inj h)
  Edge := dagPowEdge G k
  level
    | Sum.inl u => 2 * G.level u
    | Sum.inr (u, _, _) => 2 * G.level u + 1
  acyclic := by
    intro a b h
    cases a with
    | inl u =>
      cases b with
      | inl w => cases h
      | inr p =>
        rcases p with ⟨u', w', r⟩
        rcases h with ⟨rfl, _⟩
        dsimp only
        omega
    | inr p =>
      rcases p with ⟨u', w', r⟩
      cases b with
      | inl b =>
        rcases h with ⟨rfl, hE⟩
        have hlt := G.acyclic u' w' hE
        dsimp only
        omega
      | inr q => cases h
  no_in_src := by
    intro i a h
    cases a with
    | inl u => cases h
    | inr p =>
      rcases p with ⟨u', w', r⟩
      rcases h with ⟨hw, hE⟩
      subst hw
      exact G.no_in_src i u' hE
  no_out_sink := by
    intro i b h
    cases b with
    | inl w => cases h
    | inr p =>
      rcases p with ⟨u', w', r⟩
      rcases h with ⟨hu, hE⟩
      subst hu
      exact G.no_out_sink i w' hE

/-- Constructive vertex equality on `dagPow G k` whenever `G.V` has `DecidableEq`
(avoiding `Classical.propDecidable`). -/
instance instDecidableEqDagPowV {v : ℕ} (G : DAGNetwork v) [hV : DecidableEq G.V] (k : ℕ) :
    DecidableEq (dagPow G k).V :=
  @instDecidableEqSum G.V (G.V × G.V × Fin k) hV
    (@instDecidableEqProd G.V (G.V × Fin k) hV
      (@instDecidableEqProd G.V (Fin k) hV (instDecidableEqFin k)))

/-- Constructive edge decidability on `dagPow G k` whenever `G` has `DecidableEq G.V` and
`DecidableRel G.Edge` (unlocking `MultiUnicastCode.instFintype` on `dagPow (dagOfIndex I k) b`). -/
instance instDecidableRelDagPowEdge {v : ℕ} (G : DAGNetwork v) [hV : DecidableEq G.V]
    [hE : DecidableRel G.Edge] (k : ℕ) : DecidableRel (dagPow G k).Edge
  | Sum.inl _, Sum.inl _ => isFalse id
  | Sum.inl a, Sum.inr (u, w, _) => @instDecidableAnd (a = u) (G.Edge u w) (hV a u) (hE u w)
  | Sum.inr (u, w, _), Sum.inl b => @instDecidableAnd (w = b) (G.Edge u w) (hV w b) (hE u w)
  | Sum.inr _, Sum.inr _ => isFalse id

/-- **Multiplicative scaling of `DyadicGapTest`**: any dyadic gap test `d` for `b * x`
(`0 < b`) immediately yields a dyadic gap test `(k, p) ↦ d (b * k, p)` for `x`. -/
theorem dyadicGapTest_of_mul_pos {b : ℕ} (hb : 0 < b) {x : ℝ} {d : ℕ × ℕ →. Bool}
    (hd : DyadicGapTest d ((b : ℝ) * x)) :
    DyadicGapTest (fun t => d (b * t.1, t.2)) x := by
  intro k p
  have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := Nat.one_le_cast.mpr hb
  have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  constructor
  · intro hlo
    apply (hd (b * k) p).1
    have hmul := mul_le_mul_of_nonneg_left hlo hb_nn
    simpa [Nat.cast_mul, mul_div_assoc] using hmul
  · intro hhi
    apply (hd (b * k) p).2
    have hmul := mul_le_mul_of_nonneg_left hhi hb_nn
    have hstep : (((b * k : ℕ) : ℝ) + 1) / (2 : ℝ) ^ p ≤
        (b : ℝ) * (((k : ℝ) + 1) / (2 : ℝ) ^ p) := by
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ h2p.le
      push_cast
      nlinarith
    exact hstep.trans hmul

/-- **Parallel-copy scaling of `DyadicGapTest` on `dagPow`**: if `cap (dagPow G b) = b * cap G`
for `0 < b`, any dyadic gap test for `cap (dagPow G b)` reduces to one for `cap G`. -/
theorem dagPow_dyadicGapTest {cap : ∀ {v : ℕ}, DAGNetwork v → ℝ}
    {v : ℕ} (G : DAGNetwork v) {b : ℕ} (hb : 0 < b)
    (hpow : cap (dagPow G b) = (b : ℝ) * cap G) {d : ℕ × ℕ →. Bool}
    (hd : DyadicGapTest d (cap (dagPow G b))) :
    DyadicGapTest (fun t => d (b * t.1, t.2)) (cap G) :=
  dyadicGapTest_of_mul_pos hb (hpow ▸ hd)

/-- Splitting a `(k * t)`-bit message tuple into `k` independent `t`-bit slices. -/
def sliceMsgs (v k t : ℕ) : NetMsgs v (k * t) ≃ (Fin k → NetMsgs v t) where
  toFun x r i j := x i (finProdFinEquiv (r, j))
  invFun y i idx := y (finProdFinEquiv.symm idx).1 i (finProdFinEquiv.symm idx).2
  left_inv x := by
    funext i idx
    exact congrArg (x i) (finProdFinEquiv.apply_symm_apply idx)
  right_inv y := by
    funext r i j
    simp [Equiv.symm_apply_apply]

/-- Running `k` independent copies of a code `C : MultiUnicastCode G t n` on the `k`
parallel subdivisions of `dagPow G k`. -/
def dagPowCodeOfSlices (G : DAGNetwork v) (k t n : ℕ) (C : MultiUnicastCode G t n) :
    MultiUnicastCode (dagPow G k) (k * t) n where
  edge
    | Sum.inl _, Sum.inr (u, w, r), x => C.edge u w (sliceMsgs v k t x r)
    | Sum.inr (u, w, r), Sum.inl _, x => C.edge u w (sliceMsgs v k t x r)
    | _, _, _ => 0
  out i x idx :=
    C.out i (sliceMsgs v k t x (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2
  edge_local := by
    intro a b hE x y hsrc hin
    cases a with
    | inl u =>
      cases b with
      | inl w => cases hE
      | inr p =>
        rcases p with ⟨u', w', r⟩
        rcases hE with ⟨rfl, hG⟩
        refine C.edge_local u w' hG _ _ ?_ ?_
        · intro i hi
          have hx : x i = y i := hsrc i (congrArg Sum.inl hi)
          funext j
          simp [sliceMsgs, hx]
        · intro p hp
          have hEdge : (dagPow G k).Edge (Sum.inr (p, u, r)) (Sum.inl u) := ⟨rfl, hp⟩
          simpa using hin (Sum.inr (p, u, r)) hEdge
    | inr p =>
      rcases p with ⟨u', w', r⟩
      cases b with
      | inl b =>
        rcases hE with ⟨rfl, hG⟩
        have hEdge : (dagPow G k).Edge (Sum.inl u') (Sum.inr (u', w', r)) := ⟨rfl, hG⟩
        simpa using hin (Sum.inl u') hEdge
      | inr q => cases hE
  out_local := by
    intro i x y hin
    funext idx
    set r := (finProdFinEquiv.symm idx).1
    set j := (finProdFinEquiv.symm idx).2
    have hout : C.out i (sliceMsgs v k t x r) = C.out i (sliceMsgs v k t y r) := by
      refine C.out_local i _ _ fun p hp => ?_
      have hEdge : (dagPow G k).Edge (Sum.inr (p, G.sink i, r)) (Sum.inl (G.sink i)) :=
        ⟨rfl, hp⟩
      simpa [dagPow] using hin (Sum.inr (p, G.sink i, r)) hEdge
    exact congrFun hout j

private lemma dagPowCodeOfSlices_success_iff (G : DAGNetwork v) (k t n : ℕ)
    (C : MultiUnicastCode G t n) (x : NetMsgs v (k * t)) :
    (dagPowCodeOfSlices G k t n C).Success x ↔
      ∀ r : Fin k, C.Success (sliceMsgs v k t x r) := by
  constructor
  · intro h r i
    funext j
    have hi := congrFun (h i) (finProdFinEquiv (r, j))
    dsimp only [dagPowCodeOfSlices, sliceMsgs, Equiv.coe_fn_mk] at hi ⊢
    rw [finProdFinEquiv.symm_apply_apply] at hi
    exact hi
  · intro h i
    funext idx
    have hi := congrFun (h (finProdFinEquiv.symm idx).1 i) (finProdFinEquiv.symm idx).2
    dsimp only [dagPowCodeOfSlices, sliceMsgs, Equiv.coe_fn_mk] at hi ⊢
    rw [finProdFinEquiv.apply_symm_apply] at hi
    exact hi

private lemma dagPowCodeOfSlices_zeroError (G : DAGNetwork v) (k t n : ℕ)
    (C : MultiUnicastCode G t n) (hC : C.ZeroError) :
    (dagPowCodeOfSlices G k t n C).ZeroError :=
  fun x => (dagPowCodeOfSlices_success_iff G k t n C x).mpr fun _ => hC _

private lemma dagPowCodeOfSlices_avgError_le (G : DAGNetwork v) (k t n : ℕ)
    (C : MultiUnicastCode G t n) :
    (dagPowCodeOfSlices G k t n C).avgError ≤ (k : ℝ) * C.avgError := by
  set C' := dagPowCodeOfSlices G k t n C
  let F : Finset (Fin k → NetMsgs v t) := Fintype.piFinset (fun _ : Fin k => C.successSet)
  have hcard : C'.successSet.card = C.successSet.card ^ k := by
    have hmap : C'.successSet.card = F.card := by
      refine Finset.card_bij (fun x _ => sliceMsgs v k t x) ?_ ?_ ?_
      · intro x hx
        rw [Fintype.mem_piFinset]
        intro r
        exact C.mem_successSet.mpr
          ((dagPowCodeOfSlices_success_iff G k t n C x).mp (C'.mem_successSet.mp hx) r)
      · intro x _ y _ hxy
        exact (sliceMsgs v k t).injective hxy
      · intro y hy
        refine ⟨(sliceMsgs v k t).symm y, ?_, (sliceMsgs v k t).apply_symm_apply y⟩
        rw [C'.mem_successSet, dagPowCodeOfSlices_success_iff]
        intro r
        rw [(sliceMsgs v k t).apply_symm_apply]
        exact C.mem_successSet.mp ((Fintype.mem_piFinset.mp hy) r)
    rw [hmap, Fintype.card_piFinset]
    simp
  have hsucc : 1 - C'.avgError = (1 - C.avgError) ^ k := by
    unfold MultiUnicastCode.avgError
    rw [sub_sub_cancel, sub_sub_cancel, hcard, Nat.cast_pow, div_pow, ← pow_mul]
    congr 2
    ring
  have hbern : 1 - (k : ℝ) * C.avgError ≤ (1 - C.avgError) ^ k := by
    have h1 : (-2 : ℝ) ≤ -C.avgError := by linarith [C.avgError_le_one]
    have h := one_add_mul_le_pow h1 k
    simpa [sub_eq_add_neg, mul_neg] using h
  linarith

/-- Flattening a code on `dagPow G k` with edge blocklength `n` into a code on `G`
with edge blocklength `k * n`, preserving `out` (and hence `ZeroError` and `avgError`)
identically. -/
def flattenDagPowCode (G : DAGNetwork v) (k t n : ℕ)
    (C : MultiUnicastCode (dagPow G k) t n) :
    MultiUnicastCode G t (k * n) where
  edge u w x idx :=
    C.edge (Sum.inr (u, w, (finProdFinEquiv.symm idx).1)) (Sum.inl w) x
      (finProdFinEquiv.symm idx).2
  out := C.out
  edge_local := by
    intro u w hG x y hsrc hin
    funext idx
    set r := (finProdFinEquiv.symm idx).1
    set j := (finProdFinEquiv.symm idx).2
    have hfirst : C.edge (Sum.inl u) (Sum.inr (u, w, r)) x =
        C.edge (Sum.inl u) (Sum.inr (u, w, r)) y := by
      refine C.edge_local (Sum.inl u) (Sum.inr (u, w, r)) ⟨rfl, hG⟩ x y ?_ ?_
      · intro i hi
        exact hsrc i (Sum.inl.inj hi)
      · intro pred hpred
        cases pred with
        | inl _ => cases hpred
        | inr p =>
          rcases p with ⟨u', w', r'⟩
          rcases hpred with ⟨rfl, hG'⟩
          funext j'
          have h := congrFun (hin u' hG') (finProdFinEquiv (r', j'))
          simpa [Equiv.symm_apply_apply] using h
    have hsecond : C.edge (Sum.inr (u, w, r)) (Sum.inl w) x =
        C.edge (Sum.inr (u, w, r)) (Sum.inl w) y := by
      refine C.edge_local (Sum.inr (u, w, r)) (Sum.inl w) ⟨rfl, hG⟩ x y ?_ ?_
      · intro i hi
        cases hi
      · intro pred hpred
        cases pred with
        | inl a =>
          rcases hpred with ⟨rfl, _⟩
          exact hfirst
        | inr _ => cases hpred
    exact congrFun hsecond j
  out_local := by
    intro i x y hin
    refine C.out_local i x y fun pred hpred => ?_
    cases pred with
    | inl _ => cases hpred
    | inr p =>
      rcases p with ⟨u', w', r'⟩
      rcases hpred with ⟨rfl, hG'⟩
      funext j'
      have h := congrFun (hin u' hG') (finProdFinEquiv (r', j'))
      simpa [dagPow, Equiv.symm_apply_apply] using h

theorem flattenDagPowCode_successSet (G : DAGNetwork v) (k t n : ℕ)
    (C : MultiUnicastCode (dagPow G k) t n) :
    (flattenDagPowCode G k t n C).successSet = C.successSet := rfl

theorem flattenDagPowCode_avgError (G : DAGNetwork v) (k t n : ℕ)
    (C : MultiUnicastCode (dagPow G k) t n) :
    (flattenDagPowCode G k t n C).avgError = C.avgError := rfl

theorem flattenDagPowCode_zeroError (G : DAGNetwork v) (k t n : ℕ)
    (C : MultiUnicastCode (dagPow G k) t n) :
    (flattenDagPowCode G k t n C).ZeroError ↔ C.ZeroError := Iff.rfl

/-- Grouping a code on `G` with edge blocklength `k * n` into a code on `dagPow G k`
with edge blocklength `n` by splitting each `(k * n)`-bit edge word across the `k`
parallel length-2 paths, preserving `out` (and hence `successSet`, `avgError`, and
`ZeroError`) identically. Exact inverse to `flattenDagPowCode` on achievable error sets. -/
def groupDagPowCode (G : DAGNetwork v) (k t n : ℕ)
    (C : MultiUnicastCode G t (k * n)) :
    MultiUnicastCode (dagPow G k) t n where
  edge a b x j :=
    match a, b with
    | Sum.inl u, Sum.inr (_, w, r) => C.edge u w x (finProdFinEquiv (r, j))
    | Sum.inr (u, w, r), Sum.inl _ => C.edge u w x (finProdFinEquiv (r, j))
    | _, _ => 0
  out := C.out
  edge_local := by
    intro a b hE x y hsrc hin
    cases a with
    | inl u =>
      cases b with
      | inl _ => cases hE
      | inr p =>
        rcases p with ⟨u', w, r⟩
        rcases hE with ⟨rfl, hG⟩
        have hC : C.edge u w x = C.edge u w y := by
          refine C.edge_local u w hG x y ?_ ?_
          · intro i hi
            exact hsrc i (congrArg Sum.inl hi)
          · intro pred hpred
            funext idx
            have h := congrFun
              (hin (Sum.inr (pred, u, (finProdFinEquiv.symm idx).1)) ⟨rfl, hpred⟩)
              (finProdFinEquiv.symm idx).2
            change C.edge pred u x (finProdFinEquiv
                ((finProdFinEquiv.symm idx).1, (finProdFinEquiv.symm idx).2)) =
              C.edge pred u y (finProdFinEquiv
                ((finProdFinEquiv.symm idx).1, (finProdFinEquiv.symm idx).2)) at h
            rwa [Prod.mk.eta, Equiv.apply_symm_apply] at h
        funext j
        exact congrFun hC (finProdFinEquiv (r, j))
    | inr p =>
      cases b with
      | inl w =>
        rcases p with ⟨u, w', r⟩
        rcases hE with ⟨rfl, hG⟩
        exact hin (Sum.inl u) ⟨rfl, hG⟩
      | inr _ => cases hE
  out_local := by
    intro i x y hin
    refine C.out_local i x y fun pred hpred => ?_
    funext idx
    have h := congrFun
      (hin (Sum.inr (pred, G.sink i, (finProdFinEquiv.symm idx).1)) ⟨rfl, hpred⟩)
      (finProdFinEquiv.symm idx).2
    change C.edge pred (G.sink i) x (finProdFinEquiv
        ((finProdFinEquiv.symm idx).1, (finProdFinEquiv.symm idx).2)) =
      C.edge pred (G.sink i) y (finProdFinEquiv
        ((finProdFinEquiv.symm idx).1, (finProdFinEquiv.symm idx).2)) at h
    rwa [Prod.mk.eta, Equiv.apply_symm_apply] at h

theorem groupDagPowCode_successSet (G : DAGNetwork v) (k t n : ℕ)
    (C : MultiUnicastCode G t (k * n)) :
    (groupDagPowCode G k t n C).successSet = C.successSet := rfl

theorem groupDagPowCode_avgError (G : DAGNetwork v) (k t n : ℕ)
    (C : MultiUnicastCode G t (k * n)) :
    (groupDagPowCode G k t n C).avgError = C.avgError := rfl

theorem groupDagPowCode_zeroError (G : DAGNetwork v) (k t n : ℕ)
    (C : MultiUnicastCode G t (k * n)) :
    (groupDagPowCode G k t n C).ZeroError ↔ C.ZeroError := Iff.rfl

/-- Exact finite-block joint-success-count equivalence between `dagPow G k` at
blocklength `(t, n)` and `G` at blocklength `(t, k * n)`. -/
theorem dagPow_block_success_card_iff (G : DAGNetwork v) (k t n s : ℕ) :
    (∃ C : MultiUnicastCode (dagPow G k) t n, s ≤ C.successSet.card) ↔
      ∃ C : MultiUnicastCode G t (k * n), s ≤ C.successSet.card :=
  ⟨fun ⟨C, hC⟩ => ⟨flattenDagPowCode G k t n C, hC⟩,
   fun ⟨C, hC⟩ => ⟨groupDagPowCode G k t n C, hC⟩⟩

/-- Exact finite-block average-error equivalence between `dagPow G k` at `(t, n)`
and `G` at `(t, k * n)`. -/
theorem dagPow_block_avgError_iff (G : DAGNetwork v) (k t n : ℕ) (ε : ℝ) :
    (∃ C : MultiUnicastCode (dagPow G k) t n, C.avgError ≤ ε) ↔
      ∃ C : MultiUnicastCode G t (k * n), C.avgError ≤ ε :=
  ⟨fun ⟨C, hC⟩ => ⟨flattenDagPowCode G k t n C, hC⟩,
   fun ⟨C, hC⟩ => ⟨groupDagPowCode G k t n C, hC⟩⟩

/-- Exact finite-block zero-error equivalence between `dagPow G k` at `(t, n)`
and `G` at `(t, k * n)`. -/
theorem dagPow_block_zeroError_iff (G : DAGNetwork v) (k t n : ℕ) :
    (∃ C : MultiUnicastCode (dagPow G k) t n, C.ZeroError) ↔
      ∃ C : MultiUnicastCode G t (k * n), C.ZeroError :=
  ⟨fun ⟨C, hC⟩ => ⟨flattenDagPowCode G k t n C, hC⟩,
   fun ⟨C, hC⟩ => ⟨groupDagPowCode G k t n C, hC⟩⟩

/-- Exact equality of achievable joint-success probability sets between
`dagPow G k` at `(t, n)` and `G` at `(t, k * n)`. -/
theorem dagPow_range_success_eq (G : DAGNetwork v) (k t n : ℕ) :
    (Set.range fun C : MultiUnicastCode (dagPow G k) t n => 1 - C.avgError) =
      (Set.range fun C : MultiUnicastCode G t (k * n) => 1 - C.avgError) := by
  ext p
  constructor
  · rintro ⟨C, rfl⟩
    exact ⟨flattenDagPowCode G k t n C, rfl⟩
  · rintro ⟨C, rfl⟩
    exact ⟨groupDagPowCode G k t n C, rfl⟩

/-- Exact equality of optimal finite-block joint success probability between
`dagPow G k` at `(t, n)` and `G` at `(t, k * n)`. -/
theorem dagPow_optimalSuccess_eq (G : DAGNetwork v) (k t n : ℕ) :
    (⨆ C : MultiUnicastCode (dagPow G k) t n, 1 - C.avgError) =
      (⨆ C : MultiUnicastCode G t (k * n), 1 - C.avgError) := by
  simp only [iSup, dagPow_range_success_eq]

/-- Exact achievability scaling for `dagPow G k` under both vanishing-error (`false`)
and zero-error (`true`) conventions. -/
theorem netAchievableWithError_dagPow_iff (G : DAGNetwork v) (z : Bool) (k : ℕ) (hk : 0 < k)
    (R : ℝ) :
    NetAchievableWithError (dagPow G k) z R ↔ NetAchievableWithError G z (R / (k : ℝ)) := by
  have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  constructor
  · rintro ⟨hR0, hach⟩
    refine ⟨div_nonneg hR0 hk_r.le, fun ε hε N => ?_⟩
    set δ : ℝ := min ε ((k : ℝ) * ε)
    have hδ : 0 < δ := lt_min hε (mul_pos hk_r hε)
    obtain ⟨t, n, C, hn, hN, hrate, herr⟩ := hach δ hδ N
    refine ⟨t, k * n, flattenDagPowCode G k t n C, Nat.mul_pos hk hn, ?_, ?_, ?_⟩
    · calc N ≤ n := hN
        _ = 1 * n := (one_mul n).symm
        _ ≤ k * n := Nat.mul_le_mul_right n hk
    · have hrate' : R - (k : ℝ) * ε ≤ (t : ℝ) / (n : ℝ) :=
        le_trans (sub_le_sub_left (min_le_right _ _) R) hrate
      have hdiv := div_le_div_of_nonneg_right hrate' hk_r.le
      have hlhs : (R - (k : ℝ) * ε) / (k : ℝ) = R / (k : ℝ) - ε := by
        field_simp [hk_r.ne']
      have hrhs : ((t : ℝ) / (n : ℝ)) / (k : ℝ) = (t : ℝ) / ((k * n : ℕ) : ℝ) := by
        push_cast; field_simp
      linarith
    · cases z
      · simp only [Bool.false_eq_true, ↓reduceIte] at herr ⊢
        rw [flattenDagPowCode_avgError]
        exact herr.trans (min_le_left _ _)
      · simp only [↓reduceIte] at herr ⊢
        exact (flattenDagPowCode_zeroError G k t n C).mpr herr
  · rintro ⟨hRk0, hach⟩
    have hR0 : 0 ≤ R := by
      have := mul_nonneg hk_r.le hRk0
      rwa [mul_div_cancel₀ R hk_r.ne'] at this
    refine ⟨hR0, fun ε hε N => ?_⟩
    obtain ⟨t, n, C, hn, hN, hrate, herr⟩ := hach (ε / (k : ℝ)) (div_pos hε hk_r) N
    refine ⟨k * t, n, dagPowCodeOfSlices G k t n C, hn, hN, ?_, ?_⟩
    · have hmul := mul_le_mul_of_nonneg_left hrate hk_r.le
      have hlhs : (k : ℝ) * (R / (k : ℝ) - ε / (k : ℝ)) = R - ε := by
        field_simp [hk_r.ne']
      have hrhs : (k : ℝ) * ((t : ℝ) / (n : ℝ)) = ((k * t : ℕ) : ℝ) / (n : ℝ) := by
        push_cast; ring
      linarith
    · cases z
      · simp only [Bool.false_eq_true, ↓reduceIte] at herr ⊢
        calc (dagPowCodeOfSlices G k t n C).avgError
            ≤ (k : ℝ) * C.avgError := dagPowCodeOfSlices_avgError_le G k t n C
          _ ≤ (k : ℝ) * (ε / (k : ℝ)) := mul_le_mul_of_nonneg_left herr hk_r.le
          _ = ε := mul_div_cancel₀ ε hk_r.ne'
      · simp only [↓reduceIte] at herr ⊢
        exact dagPowCodeOfSlices_zeroError G k t n C herr

private lemma sSup_netAchievable_v_zero (G : DAGNetwork 0) (z : Bool) :
    sSup {R : ℝ | NetAchievableWithError G z R} = 0 := by
  have hall : ∀ R : ℝ, 0 ≤ R → NetAchievableWithError G z R := by
    intro R hR
    refine ⟨hR, fun ε hε N => ?_⟩
    set n : ℕ := N + 1
    set t : ℕ := Nat.ceil (R * (n : ℝ))
    let C : MultiUnicastCode G t n :=
      { edge := fun _ _ _ => 0
        out := fun i => i.elim0
        edge_local := fun _ _ _ _ _ _ _ => rfl
        out_local := fun i => i.elim0 }
    have hz : C.ZeroError := fun _ i => i.elim0
    refine ⟨t, n, C, Nat.succ_pos N, Nat.le_succ N, ?_, ?_⟩
    · have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
      have hRt : R ≤ (t : ℝ) / (n : ℝ) := (le_div_iff₀ hn_r).mpr (Nat.le_ceil _)
      linarith
    · cases z
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [C.avgError_eq_zero_iff.mpr hz]
        exact hε.le
      · exact hz
  have hnot_bdd : ¬ BddAbove {R : ℝ | NetAchievableWithError G z R} := by
    rintro ⟨B, hB⟩
    have hmem : NetAchievableWithError G z (max 0 B + 1) :=
      hall _ (by positivity)
    have hle := hB hmem
    have : B ≤ max 0 B := le_max_right _ _
    linarith
  exact Real.sSup_of_not_bddAbove hnot_bdd

private lemma sSup_netAchievable_dagPow (G : DAGNetwork v) (z : Bool) (k : ℕ) (hk : 0 < k) :
    sSup {R : ℝ | NetAchievableWithError (dagPow G k) z R} =
      (k : ℝ) * sSup {R : ℝ | NetAchievableWithError G z R} := by
  by_cases hv0 : v = 0
  · subst hv0
    rw [sSup_netAchievable_v_zero, sSup_netAchievable_v_zero, mul_zero]
  · have hv : 0 < v := Nat.pos_of_ne_zero hv0
    have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hneG : ({R : ℝ | NetAchievableWithError G z R}).Nonempty :=
      ⟨0, zero_netAchievable G z⟩
    have hneP : ({R : ℝ | NetAchievableWithError (dagPow G k) z R}).Nonempty :=
      ⟨0, zero_netAchievable (dagPow G k) z⟩
    have hbddG := netAchievable_bddAbove G hv z
    have hbddP := netAchievable_bddAbove (dagPow G k) hv z
    apply le_antisymm
    · refine csSup_le hneP fun R hR => ?_
      have hRk : NetAchievableWithError G z (R / (k : ℝ)) :=
        (netAchievableWithError_dagPow_iff G z k hk R).mp hR
      have hle := le_csSup hbddG hRk
      have hmul := mul_le_mul_of_nonneg_left hle hk_r.le
      rwa [mul_div_cancel₀ R hk_r.ne'] at hmul
    · rw [← le_div_iff₀' hk_r]
      refine csSup_le hneG fun R hR => ?_
      rw [le_div_iff₀' hk_r]
      have hRP : NetAchievableWithError (dagPow G k) z ((k : ℝ) * R) :=
        (netAchievableWithError_dagPow_iff G z k hk ((k : ℝ) * R)).mpr (by
          rwa [mul_div_cancel_left₀ R hk_r.ne'])
      exact le_csSup hbddP hRP

/-- **DAG Parallel-Copy Amplification (Vanishing Error)**:
`C_net(G^{\otimes k}) = k * C_net(G)` for every `k > 0`. -/
theorem symmetricNetCapacity_dagPow (G : DAGNetwork v) (k : ℕ) (hk : 0 < k) :
    SymmetricNetCapacity (dagPow G k) = (k : ℝ) * SymmetricNetCapacity G :=
  sSup_netAchievable_dagPow G false k hk

/-- **DAG Parallel-Copy Amplification (Zero Error)**:
`C_{net,0}(G^{\otimes k}) = k * C_{net,0}(G)` for every `k > 0`. -/
theorem zeroErrorSymmetricNetCapacity_dagPow (G : DAGNetwork v) (k : ℕ) (hk : 0 < k) :
    ZeroErrorSymmetricNetCapacity (dagPow G k) = (k : ℝ) * ZeroErrorSymmetricNetCapacity G :=
  sSup_netAchievable_dagPow G true k hk

/-- Iterated DAG parallel-copy amplification (vanishing error):
`C_net((G^{\otimes a})^{\otimes b}) = (a * b) * C_net(G)`. -/
theorem symmetricNetCapacity_dagPow_dagPow (G : DAGNetwork v) (a b : ℕ)
    (ha : 0 < a) (hb : 0 < b) :
    SymmetricNetCapacity (dagPow (dagPow G a) b) = ((a * b : ℕ) : ℝ) * SymmetricNetCapacity G := by
  rw [symmetricNetCapacity_dagPow _ b hb, symmetricNetCapacity_dagPow _ a ha]
  push_cast; ring

/-- Iterated DAG parallel-copy amplification (zero error):
`C_{net,0}((G^{\otimes a})^{\otimes b}) = (a * b) * C_{net,0}(G)`. -/
theorem zeroErrorSymmetricNetCapacity_dagPow_dagPow (G : DAGNetwork v) (a b : ℕ)
    (ha : 0 < a) (hb : 0 < b) :
    ZeroErrorSymmetricNetCapacity (dagPow (dagPow G a) b) =
      ((a * b : ℕ) : ℝ) * ZeroErrorSymmetricNetCapacity G := by
  rw [zeroErrorSymmetricNetCapacity_dagPow _ b hb, zeroErrorSymmetricNetCapacity_dagPow _ a ha]
  push_cast; ring

/-- Canonical vertex numbering for `(dagPow G k).V` induced by any labelling
`e : G.V ≃ Fin m`: original vertices occupy `0 .. m - 1`, and subdivision vertex
`(u, w, r)` occupies `m + ((e u) * m + (e w)) * k + r`. -/
def dagPowEquiv {m : ℕ} (G : DAGNetwork v) (e : G.V ≃ Fin m) (k : ℕ) :
    (dagPow G k).V ≃ Fin (m + m * m * k) :=
  (e.sumCongr
    (((Equiv.prodAssoc G.V G.V (Fin k)).symm.trans
      (((e.prodCongr e).trans finProdFinEquiv).prodCongr (Equiv.refl (Fin k)))).trans
      finProdFinEquiv)).trans finSumFinEquiv

/-- Primitive-recursive raw-table compiler for `dagPow G k`. -/
def rawDagPow (raw : RawDAG) (k : ℕ) : RawDAG :=
  let v := raw.1
  let m := raw.2.1
  let terms := raw.2.2.1
  let adj := raw.2.2.2
  let m' := m + m * m * k
  let adj' : List Bool :=
    (List.range (m' * m')).map fun idx =>
      let p := idx / m'
      let q := idx % m'
      if p < m ∧ m ≤ q then
        let t := (q - m) / k
        let u := t / m
        let w := t % m
        decide (p = u) && adj.getD (u * m + w) false
      else if m ≤ p ∧ q < m then
        let t := (p - m) / k
        let u := t / m
        let w := t % m
        decide (w = q) && adj.getD (u * m + w) false
      else
        false
  (v, m', terms, adj')

theorem primrec₂_rawDagPow : Primrec₂ rawDagPow := by
  have hv : Primrec (fun s : RawDAG × ℕ => s.1.1) := Primrec.fst.comp Primrec.fst
  have hm : Primrec (fun s : RawDAG × ℕ => s.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hterms : Primrec (fun s : RawDAG × ℕ => s.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hadj : Primrec (fun s : RawDAG × ℕ => s.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hk : Primrec (fun s : RawDAG × ℕ => s.2) := Primrec.snd
  have hm' : Primrec (fun s : RawDAG × ℕ => s.1.2.1 + s.1.2.1 * s.1.2.1 * s.2) :=
    Primrec.nat_add.comp hm (Primrec.nat_mul.comp (Primrec.nat_mul.comp hm hm) hk)
  have hrange : Primrec (fun s : RawDAG × ℕ =>
      List.range ((s.1.2.1 + s.1.2.1 * s.1.2.1 * s.2) *
        (s.1.2.1 + s.1.2.1 * s.1.2.1 * s.2))) :=
    Primrec.list_range.comp (Primrec.nat_mul.comp hm' hm')
  have hstep : Primrec (fun x : (RawDAG × ℕ) × ℕ =>
      let m := x.1.1.2.1
      let adj := x.1.1.2.2.2
      let k := x.1.2
      let m' := m + m * m * k
      let p := x.2 / m'
      let q := x.2 % m'
      if p < m ∧ m ≤ q then
        let t := (q - m) / k
        let u := t / m
        let w := t % m
        decide (p = u) && adj.getD (u * m + w) false
      else if m ≤ p ∧ q < m then
        let t := (p - m) / k
        let u := t / m
        let w := t % m
        decide (w = q) && adj.getD (u * m + w) false
      else
        false) := by
    have pfst : Primrec (fun x : (RawDAG × ℕ) × ℕ => x.1) := Primrec.fst
    have pm := hm.comp pfst
    have padj := hadj.comp pfst
    have pk := hk.comp pfst
    have pm' := hm'.comp pfst
    have pidx : Primrec (fun x : (RawDAG × ℕ) × ℕ => x.2) := Primrec.snd
    have pp := Primrec.nat_div.comp pidx pm'
    have pq := Primrec.nat_mod.comp pidx pm'
    have hcond1 : PrimrecPred (fun x : (RawDAG × ℕ) × ℕ =>
        let m := x.1.1.2.1
        let m' := m + m * m * x.1.2
        x.2 / m' < m ∧ m ≤ x.2 % m') :=
      (Primrec.nat_lt.comp pp pm).and (Primrec.nat_le.comp pm pq)
    have hcond2 : PrimrecPred (fun x : (RawDAG × ℕ) × ℕ =>
        let m := x.1.1.2.1
        let m' := m + m * m * x.1.2
        m ≤ x.2 / m' ∧ x.2 % m' < m) :=
      (Primrec.nat_le.comp pm pp).and (Primrec.nat_lt.comp pq pm)
    have pt1 := Primrec.nat_div.comp (Primrec.nat_sub.comp pq pm) pk
    have pu1 := Primrec.nat_div.comp pt1 pm
    have pw1 := Primrec.nat_mod.comp pt1 pm
    have hbranch1 := Primrec.and.comp (Primrec.eq.comp pp pu1).decide
      ((Primrec.list_getD false).comp padj
        (Primrec.nat_add.comp (Primrec.nat_mul.comp pu1 pm) pw1))
    have pt2 := Primrec.nat_div.comp (Primrec.nat_sub.comp pp pm) pk
    have pu2 := Primrec.nat_div.comp pt2 pm
    have pw2 := Primrec.nat_mod.comp pt2 pm
    have hbranch2 := Primrec.and.comp (Primrec.eq.comp pw2 pq).decide
      ((Primrec.list_getD false).comp padj
        (Primrec.nat_add.comp (Primrec.nat_mul.comp pu2 pm) pw2))
    exact Primrec.ite hcond1 hbranch1 (Primrec.ite hcond2 hbranch2 (Primrec.const false))
  have hadj' := Primrec.list_map hrange hstep.to₂
  exact (hv.pair (hm'.pair (hterms.pair hadj'))).to₂

theorem computable₂_rawDagPow : Computable₂ rawDagPow :=
  primrec₂_rawDagPow.to_comp

private lemma dagPowEquiv_symm_inl {m : ℕ} (G : DAGNetwork v) (e : G.V ≃ Fin m) (k : ℕ)
    (a : Fin (m + m * m * k)) (ha : a.val < m) :
    (dagPowEquiv G e k).symm a = Sum.inl (e.symm ⟨a.val, ha⟩) := by
  apply (dagPowEquiv G e k).injective
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  change a.val = (finSumFinEquiv (Sum.inl (e (e.symm ⟨a.val, ha⟩)))).val
  rw [Equiv.apply_symm_apply]
  rfl

private lemma dagPowEquiv_symm_inr {m : ℕ} (G : DAGNetwork v) (e : G.V ≃ Fin m) (k : ℕ)
    (a : Fin (m + m * m * k)) (ha : m ≤ a.val) :
    ∃ (u w : G.V) (r : Fin k),
      (dagPowEquiv G e k).symm a = Sum.inr (u, w, r) ∧
      (e u).val = ((a.val - m) / k) / m ∧
      (e w).val = ((a.val - m) / k) % m := by
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    have := a.isLt
    simp at this
    omega
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    subst hm_eq
    have := a.isLt
    simp at this
  have hsub : a.val - m < m * m * k := by omega
  let d : Fin (m * m * k) := ⟨a.val - m, hsub⟩
  let dr := finProdFinEquiv.symm d
  let uw := finProdFinEquiv.symm dr.1
  refine ⟨e.symm uw.1, e.symm uw.2, dr.2, ?_, ?_, ?_⟩
  · apply (dagPowEquiv G e k).injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    change a.val = (finSumFinEquiv (Sum.inr
      (finProdFinEquiv (finProdFinEquiv (e (e.symm uw.1), e (e.symm uw.2)), dr.2)))).val
    simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_right, Fin.val_natAdd]
    have h1 : finProdFinEquiv (uw.1, uw.2) = dr.1 := Equiv.apply_symm_apply _ _
    have h2 : finProdFinEquiv (dr.1, dr.2) = d := Equiv.apply_symm_apply _ _
    rw [h1, h2]
    dsimp only [d]
    omega
  · simp only [Equiv.apply_symm_apply]
    have hdr1 : dr.1.val = (a.val - m) / k := by
      simp [dr, finProdFinEquiv_symm_apply, Fin.divNat, d]
    change (finProdFinEquiv.symm dr.1).1.val = ((a.val - m) / k) / m
    simp [finProdFinEquiv_symm_apply, Fin.divNat, hdr1]
  · simp only [Equiv.apply_symm_apply]
    have hdr1 : dr.1.val = (a.val - m) / k := by
      simp [dr, finProdFinEquiv_symm_apply, Fin.divNat, d]
    change (finProdFinEquiv.symm dr.1).2.val = ((a.val - m) / k) % m
    simp [finProdFinEquiv_symm_apply, Fin.modNat, hdr1]

/-- Exact bit-for-bit agreement between `rawDagPow (G.toRaw e) k` and
`(dagPow G k).toRaw (dagPowEquiv G e k)` for every `G`, `e`, and `k`. -/
theorem rawDagPow_toRaw {m : ℕ} (G : DAGNetwork v) (e : G.V ≃ Fin m) (k : ℕ) :
    rawDagPow (G.toRaw e) k = (dagPow G k).toRaw (dagPowEquiv G e k) := by
  classical
  unfold rawDagPow DAGNetwork.toRaw
  dsimp only
  set m' := m + m * m * k
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
  · apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_ofFn, dagPow]
    rfl
  · apply List.ext_getElem (by simp)
    intro idx h1 h2
    have hidx : idx < m' * m' := by simpa [m'] using h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    set pq := finProdFinEquiv.symm (⟨idx, hidx⟩ : Fin (m' * m'))
    have hp_val : pq.1.val = idx / m' := by
      simp [pq, finProdFinEquiv_symm_apply, Fin.divNat]
    have hq_val : pq.2.val = idx % m' := by
      simp [pq, finProdFinEquiv_symm_apply, Fin.modNat]
    have hadj_get : ∀ (u w : G.V),
        (List.ofFn fun a : Fin (m * m) =>
          let ij := finProdFinEquiv.symm a
          decide (G.Edge (e.symm ij.1) (e.symm ij.2))).getD
          ((e u).val * m + (e w).val) false = decide (G.Edge u w) := by
      intro u w
      have hlt : (e u).val * m + (e w).val < m * m := by
        have h := (finProdFinEquiv (e u, e w)).isLt
        simpa [finProdFinEquiv, mul_comm, add_comm] using h
      rw [List.getD_eq_getElem _ _ (by simpa using hlt)]
      simp only [List.getElem_ofFn]
      have hfin : (⟨(e u).val * m + (e w).val, hlt⟩ : Fin (m * m)) =
          finProdFinEquiv (e u, e w) := by
        apply Fin.ext
        simp [finProdFinEquiv]
        ring
      rw [hfin, Equiv.symm_apply_apply]
      simp
    rw [← hp_val, ← hq_val]
    by_cases h1c : pq.1.val < m ∧ m ≤ pq.2.val
    · simp only [h1c.1, h1c.2, and_self, ↓reduceIte]
      have hsym1 := dagPowEquiv_symm_inl G e k pq.1 h1c.1
      obtain ⟨u, w, r, hsym2, hu, hw⟩ := dagPowEquiv_symm_inr G e k pq.2 h1c.2
      rw [← hu, ← hw, hadj_get u w, hsym1, hsym2]
      have heq_iff : (pq.1.val = (e u).val) ↔ (e.symm ⟨pq.1.val, h1c.1⟩ = u) := by
        constructor
        · intro h; apply e.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext h
        · intro h; rw [← h, Equiv.apply_symm_apply]
      rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
      simp only [dagPow, dagPowEdge, heq_iff]
    · simp only [h1c, ↓reduceIte]
      by_cases h2c : m ≤ pq.1.val ∧ pq.2.val < m
      · simp only [h2c.1, h2c.2, and_self, ↓reduceIte]
        obtain ⟨u, w, r, hsym1, hu, hw⟩ := dagPowEquiv_symm_inr G e k pq.1 h2c.1
        have hsym2 := dagPowEquiv_symm_inl G e k pq.2 h2c.2
        rw [← hu, ← hw, hadj_get u w, hsym1, hsym2]
        have heq_iff : ((e w).val = pq.2.val) ↔ (w = e.symm ⟨pq.2.val, h2c.2⟩) := by
          constructor
          · intro h; apply e.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext h
          · intro h; rw [h, Equiv.apply_symm_apply]
        rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
        simp only [dagPow, dagPowEdge, heq_iff]
      · simp only [h2c, ↓reduceIte]
        have hcase : (pq.1.val < m ∧ pq.2.val < m) ∨ (m ≤ pq.1.val ∧ m ≤ pq.2.val) := by omega
        rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [dagPowEquiv_symm_inl G e k pq.1 h1, dagPowEquiv_symm_inl G e k pq.2 h2]
          rw [Bool.eq_iff_iff, decide_eq_true_eq]
          simp [dagPow, dagPowEdge]
        · obtain ⟨u1, w1, r1, hsym1, _, _⟩ := dagPowEquiv_symm_inr G e k pq.1 h1
          obtain ⟨u2, w2, r2, hsym2, _, _⟩ := dagPowEquiv_symm_inr G e k pq.2 h2
          rw [hsym1, hsym2]
          rw [Bool.eq_iff_iff, decide_eq_true_eq]
          simp [dagPow, dagPowEdge]

/-- Constructive fixed-error to dyadic-oracle amplification for DAG networks via
`dagPow` and `rawDagPow`: any computable estimator `f` achieving fixed additive error
`ε > 0` for a nonnegative `dagPow`-scaling capacity `cap` yields a computable dyadic
approximation scheme `g`. -/
theorem dagNumericalOracle_of_fixedError_amp
    {cap : ∀ {v : ℕ}, DAGNetwork v → ℝ}
    (hnn : ∀ {v : ℕ} (G : DAGNetwork v), 0 ≤ cap G)
    (hpow : ∀ {v : ℕ} (G : DAGNetwork v) (k : ℕ), 0 < k → cap (dagPow G k) = (k : ℝ) * cap G)
    {ε : ℝ} (_hε : 0 < ε)
    (f : RawDAG → RawEstimate) (hf : Computable f)
    (hfspec : ∀ {v m : ℕ} (G : DAGNetwork v) (e : G.V ≃ Fin m), 0 < v →
      |estimateValue (f (G.toRaw e)) - cap G| ≤ ε) :
    ∃ g : RawDAG → ℕ → ℕ, Computable₂ g ∧
      ∀ {v m : ℕ} (G : DAGNetwork v) (e : G.V ≃ Fin m), 0 < v → ∀ p : ℕ,
        |(g (G.toRaw e) p : ℝ) / (2 : ℝ) ^ p - cap G| ≤ (1 : ℝ) / (2 : ℝ) ^ p := by
  set K : ℕ := Nat.ceil (2 * ε) + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  have hK_ge : 2 * ε ≤ (K : ℝ) := by
    have := Nat.le_ceil (2 * ε)
    push_cast [K]; linarith
  let g : RawDAG → ℕ → ℕ := fun raw p =>
    let q := f (rawDagPow raw (K * 2 ^ p))
    if q.1 then 0 else (2 * q.2.1 + K * (q.2.2 + 1)) / (2 * (K * (q.2.2 + 1)))
  have hg_comp : Computable₂ g := by
    have hk2 : Computable (fun t : RawDAG × ℕ => K * 2 ^ t.2) :=
      Primrec.nat_mul.to_comp.comp (Computable.const K)
        (primrec_nat_pow.to_comp.comp (Computable.const 2) Computable.snd)
    have hq : Computable (fun t : RawDAG × ℕ => f (rawDagPow t.1 (K * 2 ^ t.2))) :=
      hf.comp (computable₂_rawDagPow.comp Computable.fst hk2)
    have hq1 := Computable.fst.comp hq
    have hqa := Computable.fst.comp (Computable.snd.comp hq)
    have hqb := Primrec.succ.to_comp.comp (Computable.snd.comp (Computable.snd.comp hq))
    have hKb := Primrec.nat_mul.to_comp.comp (Computable.const K) hqb
    have hnum_c := Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) hqa) hKb
    have hden_c := Primrec.nat_mul.to_comp.comp (Computable.const 2) hKb
    have hdiv_c := Primrec.nat_div.to_comp.comp hnum_c hden_c
    have hite := Computable.cond hq1 (Computable.const 0) hdiv_c
    exact (Computable.of_eq hite (g := fun t : RawDAG × ℕ => g t.1 t.2) fun t => by
      dsimp only [g]
      cases h : (f (rawDagPow t.1 (K * 2 ^ t.2))).1 <;> simp).to₂
  refine ⟨g, hg_comp, fun {v m} G e hv p => ?_⟩
  have hk_pos : 0 < K * 2 ^ p := Nat.mul_pos hK_pos (by positivity)
  have hraw_eq := rawDagPow_toRaw G e (K * 2 ^ p)
  have hcap_eq := hpow G (K * 2 ^ p) hk_pos
  set q := f (rawDagPow (G.toRaw e) (K * 2 ^ p))
  have herr_q : |estimateValue q - ((K * 2 ^ p : ℕ) : ℝ) * cap G| ≤ ε := by
    have h := hfspec (dagPow G (K * 2 ^ p)) (dagPowEquiv G e (K * 2 ^ p)) hv
    rwa [← hraw_eq, hcap_eq] at h
  have hclamp := clamped_estimate_error' q
    (mul_nonneg (Nat.cast_nonneg _) (hnn G)) herr_q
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
      have h := abs_roundDiv_sub_le' q.2.1 (K * (q.2.2 + 1)) hKb_pos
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

/-- Fixed-error upgrade for DAG networks via `dagPow` and `rawDagPow`:
any `DAGNumericalUncomputableFor cap` with `cap (dagPow G k) = k * cap G` and `0 ≤ cap G`
implies `DAGCapacityUncomputableFor cap` for every fixed additive error `ε > 0`. -/
theorem dagCapacityUncomputable_of_numerical_amp
    {cap : ∀ {v : ℕ}, DAGNetwork v → ℝ}
    (hnn : ∀ {v : ℕ} (G : DAGNetwork v), 0 ≤ cap G)
    (hpow : ∀ {v : ℕ} (G : DAGNetwork v) (k : ℕ), 0 < k → cap (dagPow G k) = (k : ℝ) * cap G)
    (hnum : DAGNumericalUncomputableFor cap) :
    DAGCapacityUncomputableFor cap := by
  intro ε hε ⟨f, hf, hfspec⟩
  exact hnum (dagNumericalOracle_of_fixedError_amp hnn hpow hε f hf hfspec)

theorem vanishingDAGCapacityUncomputable_of_numerical_amp
    (hnum : DAGNumericalUncomputable) : DAGCapacityUncomputable :=
  dagCapacityUncomputable_of_numerical_amp symmetricNetCapacity_nonneg
    (fun G k hk => symmetricNetCapacity_dagPow G k hk) hnum

theorem zeroErrorDAGCapacityUncomputable_of_numerical_amp
    (hnum : ZeroErrorDAGNumericalUncomputable) : ZeroErrorDAGCapacityUncomputable :=
  dagCapacityUncomputable_of_numerical_amp zeroErrorSymmetricNetCapacity_nonneg
    (fun G k hk => zeroErrorSymmetricNetCapacity_dagPow G k hk) hnum

/-- `rawDagPow` preserves raw DAG validity (`IsValidRawDAG`). -/
theorem rawDagPow_valid {r : RawDAG} (hr : IsValidRawDAG r) (k : ℕ) :
    IsValidRawDAG (rawDagPow r k) := by
  obtain ⟨G, e, hr_eq⟩ := (isValidRawDAG_iff r).mp hr
  rw [← hr_eq, rawDagPow_toRaw G e k]
  exact (dagPow G k).isValid_toRaw (dagPowEquiv G e k)

/-- **Exact Equivalence Between Fixed-Error and Dyadic DAG Uncomputability**:
for any nonnegative DAG capacity scaling linearly under `dagPow`, fixed-additive-error
uncomputability and dyadic numerical uncomputability are equivalent. -/
theorem dagCapacityUncomputable_iff_numerical_amp
    {cap : ∀ {v : ℕ}, DAGNetwork v → ℝ}
    (hnn : ∀ {v : ℕ} (G : DAGNetwork v), 0 ≤ cap G)
    (hpow : ∀ {v : ℕ} (G : DAGNetwork v) (k : ℕ), 0 < k → cap (dagPow G k) = (k : ℝ) * cap G) :
    DAGCapacityUncomputableFor cap ↔ DAGNumericalUncomputableFor cap := by
  refine ⟨fun hcap ⟨f, hf, hfspec⟩ => ?_, dagCapacityUncomputable_of_numerical_amp hnn hpow⟩
  refine hcap 1 zero_lt_one ⟨fun raw => (false, f raw 0, 0), ?_, fun G e hv => ?_⟩
  · exact (Computable.const false).pair
      ((hf.comp Computable.id (Computable.const 0)).pair (Computable.const 0))
  · simpa [estimateValue] using hfspec G e hv 0

theorem vanishingDAGCapacityUncomputable_iff_numerical :
    DAGCapacityUncomputable ↔ DAGNumericalUncomputable :=
  dagCapacityUncomputable_iff_numerical_amp symmetricNetCapacity_nonneg
    (fun G k hk => symmetricNetCapacity_dagPow G k hk)

theorem zeroErrorDAGCapacityUncomputable_iff_numerical :
    ZeroErrorDAGCapacityUncomputable ↔ ZeroErrorDAGNumericalUncomputable :=
  dagCapacityUncomputable_iff_numerical_amp zeroErrorSymmetricNetCapacity_nonneg
    (fun G k hk => zeroErrorSymmetricNetCapacity_dagPow G k hk)

/-- Parallel-copy amplification commutes cleanly with unit-sink capping
(`DAGNetwork.withUnitSinks`): `C_net((withUnitSinks G)^{\otimes k}) = min k (k * C_net(G))`. -/
theorem dagPow_withUnitSinks_capacity {v : ℕ} (G : DAGNetwork v) (hv : 0 < v) (z : Bool)
    (k : ℕ) (hk : 0 < k) :
    sSup {R | NetAchievableWithError (dagPow G.withUnitSinks k) z R} =
      min (k : ℝ) ((k : ℝ) * sSup {R | NetAchievableWithError G z R}) := by
  have hpow : sSup {R | NetAchievableWithError (dagPow G.withUnitSinks k) z R} =
      (k : ℝ) * sSup {R | NetAchievableWithError G.withUnitSinks z R} := by
    cases z
    · exact symmetricNetCapacity_dagPow G.withUnitSinks k hk
    · exact zeroErrorSymmetricNetCapacity_dagPow G.withUnitSinks k hk
  rw [hpow, G.capacity_withUnitSinks hv z, mul_min_of_nonneg _ _ (Nat.cast_nonneg k), mul_one]

end DAGAmplification

/-! ## Part 2: Primitive Diamond Parallel-Copy Amplification -/

section DiamondAmplification

/-- Little-endian base-`d` digit extraction (`i`-th digit of `n`). -/
def decodeDigit (d n i : ℕ) : ℕ := (n / d ^ i) % d

def encodeDigitsNat (d : ℕ) : ∀ {k : ℕ}, (Fin k → Fin d) → ℕ
  | 0, _ => 0
  | _ + 1, f => (f 0).val + d * encodeDigitsNat d (fun j => f j.succ)

lemma encodeDigitsNat_lt (d : ℕ) (hd : 0 < d) :
    ∀ {k : ℕ} (f : Fin k → Fin d), encodeDigitsNat d f < d ^ k
  | 0, _ => by simp [encodeDigitsNat]
  | k + 1, f => by
    have hrec := encodeDigitsNat_lt d hd (fun j => f j.succ)
    have h0 := (f 0).isLt
    change (f 0).val + d * encodeDigitsNat d (fun j => f j.succ) < d ^ (k + 1)
    calc (f 0).val + d * encodeDigitsNat d (fun j => f j.succ)
        < d + d * encodeDigitsNat d (fun j => f j.succ) := by omega
      _ = d * (encodeDigitsNat d (fun j => f j.succ) + 1) := by ring
      _ ≤ d * d ^ k := Nat.mul_le_mul_left d hrec
      _ = d ^ (k + 1) := by rw [pow_succ, mul_comm]

lemma decodeDigit_encodeDigitsNat (d : ℕ) (hd : 0 < d) :
    ∀ {k : ℕ} (f : Fin k → Fin d) (i : Fin k),
      decodeDigit d (encodeDigitsNat d f) i.val = (f i).val
  | 0, _, i => i.elim0
  | k + 1, f, i => by
    refine Fin.cases ?_ ?_ i
    · simp only [decodeDigit, encodeDigitsNat, Fin.val_zero, pow_zero, Nat.div_one]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f 0).isLt]
    · intro j
      simp only [decodeDigit, encodeDigitsNat, Fin.val_succ]
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hd,
        Nat.div_eq_of_lt (f 0).isLt, zero_add]
      exact decodeDigit_encodeDigitsNat d hd (fun t => f t.succ) j

lemma encodeDigitsNat_decodeDigit (d : ℕ) (hd : 0 < d) :
    ∀ {k : ℕ} (n : ℕ), n < d ^ k →
      encodeDigitsNat d (fun i : Fin k => ⟨decodeDigit d n i.val, Nat.mod_lt _ hd⟩) = n
  | 0, n, hn => by
    simp only [pow_zero] at hn
    simp [encodeDigitsNat]; omega
  | k + 1, n, hn => by
    have hdiv_lt : n / d < d ^ k := by
      rw [Nat.div_lt_iff_lt_mul hd]
      rwa [pow_succ] at hn
    have hrec := encodeDigitsNat_decodeDigit d hd (n / d) hdiv_lt
    simp only [encodeDigitsNat, Fin.val_zero, Fin.val_succ, decodeDigit, pow_zero, Nat.div_one]
    have hstep : (fun j : Fin k => (⟨(n / d ^ (j.val + 1)) % d, Nat.mod_lt _ hd⟩ : Fin d)) =
        (fun j : Fin k => ⟨decodeDigit d (n / d) j.val, Nat.mod_lt _ hd⟩) := by
      funext j
      apply Fin.ext
      simp [decodeDigit, pow_succ', ← Nat.div_div_eq_div_mul]
    rw [hstep, hrec, Nat.mod_add_div]

/-- Explicit base-`d` bijection `Fin (d ^ k) ≃ (Fin k → Fin d)` whose forward map
is `decodeDigit`. -/
def digitsEquiv (d k : ℕ) (hd : 0 < d) : Fin (d ^ k) ≃ (Fin k → Fin d) where
  toFun n i := ⟨decodeDigit d n.val i.val, Nat.mod_lt _ hd⟩
  invFun f := ⟨encodeDigitsNat d f, encodeDigitsNat_lt d hd f⟩
  left_inv n := Fin.ext (encodeDigitsNat_decodeDigit d hd n.val n.isLt)
  right_inv f := by
    funext i
    exact Fin.ext (decodeDigit_encodeDigitsNat d hd f i)

/-- `k`-use grouped primitive diamond network `D^{\otimes k}` with channel law
`W^{\otimes k}` and scaled link budgets `(k * c1, k * c2)`. -/
def diamondPow (D : PrimitiveDiamondNet) (k : ℕ) : PrimitiveDiamondNet where
  a := D.a ^ k
  b := D.b ^ k
  c := D.c ^ k
  a_pos := pow_pos D.a_pos k
  b_pos := pow_pos D.b_pos k
  c_pos := pow_pos D.c_pos k
  W x y z :=
    ∏ i : Fin k, D.W
      (digitsEquiv D.a k D.a_pos x i)
      (digitsEquiv D.b k D.b_pos y i)
      (digitsEquiv D.c k D.c_pos z i)
  W_nonneg x y z := Finset.prod_nonneg fun i _ => D.W_nonneg _ _ _
  W_sum_one x := by
    let ex := digitsEquiv D.a k D.a_pos x
    rw [← Equiv.sum_comp (digitsEquiv D.b k D.b_pos).symm]
    have hinner : ∀ y : Fin k → Fin D.b,
        (∑ z : Fin (D.c ^ k), ∏ i : Fin k, D.W (ex i) (y i)
          (digitsEquiv D.c k D.c_pos z i)) =
        ∏ i : Fin k, ∑ z : Fin D.c, D.W (ex i) (y i) z := by
      intro y
      rw [← Equiv.sum_comp (digitsEquiv D.c k D.c_pos).symm]
      have hrew : ∀ z : Fin k → Fin D.c,
          (∏ i : Fin k, D.W (ex i) (y i) (digitsEquiv D.c k D.c_pos ((digitsEquiv D.c k D.c_pos).symm z) i)) =
          ∏ i : Fin k, D.W (ex i) (y i) (z i) := fun z =>
        Finset.prod_congr rfl fun i _ => by rw [Equiv.apply_symm_apply]
      simp_rw [hrew]
      exact (Fintype.prod_sum (κ := fun _ : Fin k => Fin D.c)
        (fun i z => D.W (ex i) (y i) z)).symm
    have houter : ∀ y : Fin k → Fin D.b,
        (∑ z : Fin (D.c ^ k), ∏ i : Fin k,
          D.W (digitsEquiv D.a k D.a_pos x i)
            (digitsEquiv D.b k D.b_pos ((digitsEquiv D.b k D.b_pos).symm y) i)
            (digitsEquiv D.c k D.c_pos z i)) =
        ∏ i : Fin k, ∑ z : Fin D.c, D.W (ex i) (y i) z := fun y => by
      have hrew : ∀ z : Fin (D.c ^ k),
          (∏ i : Fin k, D.W (digitsEquiv D.a k D.a_pos x i)
            (digitsEquiv D.b k D.b_pos ((digitsEquiv D.b k D.b_pos).symm y) i)
            (digitsEquiv D.c k D.c_pos z i)) =
          ∏ i : Fin k, D.W (ex i) (y i) (digitsEquiv D.c k D.c_pos z i) := fun z =>
        Finset.prod_congr rfl fun i _ => by rw [Equiv.apply_symm_apply]
      simp_rw [hrew]
      exact hinner y
    simp_rw [houter]
    rw [← Fintype.prod_sum (κ := fun _ : Fin k => Fin D.b)
      (fun i y => ∑ z : Fin D.c, D.W (ex i) y z)]
    exact Finset.prod_eq_one fun i _ => D.W_sum_one (ex i)
  c1 := (k : ℚ) * D.c1
  c2 := (k : ℚ) * D.c2
  c1_nonneg := mul_nonneg (Nat.cast_nonneg k) D.c1_nonneg
  c2_nonneg := mul_nonneg (Nat.cast_nonneg k) D.c2_nonneg

/-- Bijection between `n`-letter words over `Fin (d ^ k)` and `(n * k)`-letter words
over `Fin d`. -/
private def groupWord (d k n : ℕ) (hd : 0 < d) :
    (Fin n → Fin (d ^ k)) ≃ (Fin (n * k) → Fin d) where
  toFun w idx := digitsEquiv d k hd (w (finProdFinEquiv.symm idx).1) (finProdFinEquiv.symm idx).2
  invFun w t := (digitsEquiv d k hd).symm (fun i => w (finProdFinEquiv (t, i)))
  left_inv w := by
    funext t
    apply (digitsEquiv d k hd).injective
    rw [Equiv.apply_symm_apply]
    funext i
    simp [Equiv.symm_apply_apply]
  right_inv w := by
    funext idx
    change digitsEquiv d k hd
      ((digitsEquiv d k hd).symm (fun i => w (finProdFinEquiv ((finProdFinEquiv.symm idx).1, i))))
      (finProdFinEquiv.symm idx).2 = w idx
    rw [Equiv.apply_symm_apply]
    exact congrArg w (finProdFinEquiv.apply_symm_apply idx)

private lemma diamondPow_blockProb (D : PrimitiveDiamondNet) (k n : ℕ)
    (x : Fin n → Fin (D.a ^ k)) (y : Fin n → Fin (D.b ^ k)) (z : Fin n → Fin (D.c ^ k)) :
    (diamondPow D k).blockProb x y z =
      D.blockProb (groupWord D.a k n D.a_pos x)
        (groupWord D.b k n D.b_pos y) (groupWord D.c k n D.c_pos z) := by
  unfold PrimitiveDiamondNet.blockProb diamondPow
  simp only [Rat.cast_prod]
  rw [← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun t _ => Finset.prod_congr rfl fun i _ => ?_
  dsimp only [groupWord, Equiv.coe_fn_mk]
  rw [finProdFinEquiv.symm_apply_apply]

/-- Translating a code on `diamondPow D k` at blocklength `n` into a code on `D` at
blocklength `n * k` with identical `avgError`. -/
private def flattenDiamondPowCode (D : PrimitiveDiamondNet) (k n M A B : ℕ)
    (C : DiamondCode (diamondPow D k) n M A B) : DiamondCode D (n * k) M A B where
  enc m := groupWord D.a k n D.a_pos (C.enc m)
  relay1 y := C.relay1 ((groupWord D.b k n D.b_pos).symm y)
  relay2 z := C.relay2 ((groupWord D.c k n D.c_pos).symm z)
  dec := C.dec

private lemma flattenDiamondPowCode_avgError (D : PrimitiveDiamondNet) (k n M A B : ℕ)
    (C : DiamondCode (diamondPow D k) n M A B) :
    (flattenDiamondPowCode D k n M A B C).avgError = C.avgError := by
  unfold DiamondCode.avgError DiamondCode.avgSuccess
  congr 2
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold DiamondCode.successProb
  rw [← Equiv.sum_comp (groupWord D.b k n D.b_pos)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Equiv.sum_comp (groupWord D.c k n D.c_pos)]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [flattenDiamondPowCode, Equiv.symm_apply_apply]
  exact if_congr Iff.rfl (diamondPow_blockProb D k n (C.enc m) y z).symm rfl

/-- Translating a code on `D` at blocklength `n * k` into a code on `diamondPow D k` at
blocklength `n` with identical `avgError`. -/
private def groupDiamondPowCode (D : PrimitiveDiamondNet) (k n M A B : ℕ)
    (C : DiamondCode D (n * k) M A B) : DiamondCode (diamondPow D k) n M A B where
  enc m := (groupWord D.a k n D.a_pos).symm (C.enc m)
  relay1 y := C.relay1 (groupWord D.b k n D.b_pos y)
  relay2 z := C.relay2 (groupWord D.c k n D.c_pos z)
  dec := C.dec

private lemma groupDiamondPowCode_avgError (D : PrimitiveDiamondNet) (k n M A B : ℕ)
    (C : DiamondCode D (n * k) M A B) :
    (groupDiamondPowCode D k n M A B C).avgError = C.avgError := by
  unfold DiamondCode.avgError DiamondCode.avgSuccess
  congr 2
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold DiamondCode.successProb
  symm
  rw [← Equiv.sum_comp (groupWord D.b k n D.b_pos)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Equiv.sum_comp (groupWord D.c k n D.c_pos)]
  refine Finset.sum_congr rfl fun z _ => ?_
  dsimp only [groupDiamondPowCode]
  rw [diamondPow_blockProb, Equiv.apply_symm_apply]
  rfl

/-- Splitting a word of length `n` at `m ≤ n` into prefix of length `m` and suffix
of length `n - m`. -/
def splitWord {α : Type*} {m n : ℕ} (h : m ≤ n) :
    (Fin n → α) ≃ (Fin m → α) × (Fin (n - m) → α) where
  toFun w :=
    (fun i => w (i.castLE h),
     fun j => w ⟨m + j.val, by omega⟩)
  invFun p i :=
    if hi : i.val < m then p.1 ⟨i.val, hi⟩
    else p.2 ⟨i.val - m, by omega⟩
  left_inv w := by
    funext i
    by_cases hi : i.val < m
    · simp [hi]
    · simp only [hi, ↓reduceDIte]
      congr 1
      apply Fin.ext
      simp; omega
  right_inv p := by
    rcases p with ⟨p1, p2⟩
    apply Prod.ext
    · funext i
      simp [i.isLt]
    · funext j
      have hge : ¬ (m + j.val < m) := by omega
      simp [hge]

/-- Padding a `DiamondCode D m M A B` to blocklength `n ≥ m` by ignoring the last
`n - m` channel uses, preserving `avgError` identically. -/
def padDiamondCode {D : PrimitiveDiamondNet} {m n M A B : ℕ} (h : m ≤ n)
    (C : DiamondCode D m M A B) : DiamondCode D n M A B where
  enc msg := (splitWord h).symm (C.enc msg, fun _ => ⟨0, D.a_pos⟩)
  relay1 y := C.relay1 ((splitWord h y).1)
  relay2 z := C.relay2 ((splitWord h z).1)
  dec := C.dec

private lemma blockProb_splitWord (D : PrimitiveDiamondNet) {m n : ℕ} (h : m ≤ n)
    (x : Fin n → Fin D.a) (y : Fin n → Fin D.b) (z : Fin n → Fin D.c) :
    D.blockProb x y z =
      D.blockProb (splitWord h x).1 (splitWord h y).1 (splitWord h z).1 *
      D.blockProb (splitWord h x).2 (splitWord h y).2 (splitWord h z).2 := by
  unfold PrimitiveDiamondNet.blockProb
  let e : Fin m ⊕ Fin (n - m) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))
  rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_) (Finset.prod_congr rfl fun j _ => ?_)
  · have he : e (Sum.inl i) = i.castLE h := by
      apply Fin.ext; simp [e, finSumFinEquiv]
    simp [splitWord, he]
  · have he : e (Sum.inr j) = ⟨m + j.val, by omega⟩ := by
      apply Fin.ext; simp [e, finSumFinEquiv]
    simp [splitWord, he]

theorem padDiamondCode_avgError {D : PrimitiveDiamondNet} {m n M A B : ℕ} (h : m ≤ n)
    (C : DiamondCode D m M A B) :
    (padDiamondCode h C).avgError = C.avgError := by
  unfold DiamondCode.avgError DiamondCode.avgSuccess
  congr 2
  refine Finset.sum_congr rfl fun msg _ => ?_
  unfold DiamondCode.successProb
  rw [← Equiv.sum_comp (splitWord h).symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y1 _ => ?_
  have hinner : ∀ y2 : Fin (n - m) → Fin D.b,
      (∑ z : Fin n → Fin D.c,
        if (padDiamondCode h C).dec ((padDiamondCode h C).relay1 ((splitWord h).symm (y1, y2)))
            ((padDiamondCode h C).relay2 z) = msg
        then D.blockProb ((padDiamondCode h C).enc msg) ((splitWord h).symm (y1, y2)) z
        else 0) =
      (∑ z1 : Fin m → Fin D.c,
        if C.dec (C.relay1 y1) (C.relay2 z1) = msg
        then D.blockProb (C.enc msg) y1 z1 else 0) *
      (∑ z2 : Fin (n - m) → Fin D.c,
        D.blockProb (fun _ => ⟨0, D.a_pos⟩) y2 z2) := by
    intro y2
    rw [← Equiv.sum_comp (splitWord h).symm, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z1 _ => ?_
    simp only [padDiamondCode, Equiv.apply_symm_apply]
    by_cases hdec : C.dec (C.relay1 y1) (C.relay2 z1) = msg
    · simp only [hdec, ↓reduceIte]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z2 _ => ?_
      rw [blockProb_splitWord D h]
      simp [Equiv.apply_symm_apply]
    · simp [hdec]
  simp_rw [hinner]
  rw [← Finset.mul_sum, D.sum_blockProb, mul_one]

/-- Exact achievability scaling for `diamondPow D k`:
`R` is achievable on `D^{\otimes k}` iff `R / k` is achievable on `D`. -/
theorem diamondAchievable_pow_iff (D : PrimitiveDiamondNet) (k : ℕ) (hk : 0 < k) (R : ℝ) :
    DiamondAchievable (diamondPow D k) R ↔ DiamondAchievable D (R / (k : ℝ)) := by
  have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  constructor
  · intro hach
    have hR0 : 0 ≤ R := hach.1
    have hR_le : R ≤ ((k : ℝ) * (D.c1 : ℝ) + (k : ℝ) * (D.c2 : ℝ)) := by
      simpa [diamondPow] using hach.le_sum
    refine ⟨div_nonneg hR0 hk_r.le, fun ε hε => ?_⟩
    set δ : ℝ := min (ε / 2) ((k : ℝ) * ε / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (mul_pos hk_r hε))
    obtain ⟨N₀, hN₀⟩ := hach.2 δ hδ
    set N₁ : ℕ := Nat.ceil (2 * (R + 1) / ε) + 1
    refine ⟨max (k * (N₀ + 1)) N₁, fun n hn _ => ?_⟩
    have hn_ge1 : k * (N₀ + 1) ≤ n := le_trans (le_max_left _ _) hn
    have hn_ge2 : N₁ ≤ n := le_trans (le_max_right _ _) hn
    set q : ℕ := n / k
    have hq_ge : N₀ + 1 ≤ q := (Nat.le_div_iff_mul_le hk).mpr (by rwa [mul_comm])
    have hq_pos : 0 < q := by omega
    have hqN₀ : N₀ ≤ q := by omega
    obtain ⟨M, A, B, C, hM, hA, hB, ha, hb, hrate, herr⟩ := hN₀ q hqN₀ hq_pos
    have hqk_le : q * k ≤ n := Nat.div_mul_le_self n k
    let C' : DiamondCode D n M A B := padDiamondCode hqk_le (flattenDiamondPowCode D k q M A B C)
    have hqk_r : ((q * k : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hqk_le
    refine ⟨M, A, B, C', hM, hA, hB, ?_, ?_, ?_, ?_⟩
    · have ha' : Real.logb 2 (A : ℝ) ≤ ((q * k : ℕ) : ℝ) * (D.c1 : ℝ) := by
        simpa [diamondPow, Nat.cast_mul, mul_assoc] using ha
      exact ha'.trans (mul_le_mul_of_nonneg_right hqk_r (Rat.cast_nonneg.mpr D.c1_nonneg))
    · have hb' : Real.logb 2 (B : ℝ) ≤ ((q * k : ℕ) : ℝ) * (D.c2 : ℝ) := by
        simpa [diamondPow, Nat.cast_mul, mul_assoc] using hb
      exact hb'.trans (mul_le_mul_of_nonneg_right hqk_r (Rat.cast_nonneg.mpr D.c2_nonneg))
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have : 0 < n := lt_of_lt_of_le (Nat.mul_pos hk (Nat.succ_pos N₀)) hn_ge1
        exact Nat.cast_pos.mpr this
      by_cases hsmall : R ≤ (k : ℝ) * ε
      · have hlhs : R / (k : ℝ) - ε ≤ 0 := by
          rw [sub_nonpos, div_le_iff₀ hk_r]; linarith
        have hlog_nn : 0 ≤ Real.logb 2 (M : ℝ) :=
          Real.logb_nonneg (by norm_num) (by exact_mod_cast hM)
        exact hlhs.trans (div_nonneg hlog_nn hn_pos.le)
      · push Not at hsmall
        have hRδ_pos : 0 < R - δ := by
          have : δ ≤ (k : ℝ) * ε / 2 := min_le_right _ _
          linarith
        have hq_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
        have hlogM : (R - δ) * (q : ℝ) ≤ Real.logb 2 (M : ℝ) :=
          (le_div_iff₀ hq_r).mp hrate
        have hlt_add : n < q * k + k := by
          have h := Nat.lt_div_mul_add (a := n) hk
          simpa [q, mul_comm] using h
        have hqk_ge : (n : ℝ) - (k : ℝ) ≤ (q : ℝ) * (k : ℝ) := by
          have h : (n : ℝ) < (q : ℝ) * (k : ℝ) + (k : ℝ) := by exact_mod_cast hlt_add
          linarith
        have hq_div_n : 1 / (k : ℝ) - 1 / (n : ℝ) ≤ (q : ℝ) / (n : ℝ) := by
          rw [div_sub_div _ _ hk_r.ne' hn_pos.ne', one_mul, mul_one,
            div_le_div_iff₀ (mul_pos hk_r hn_pos) hn_pos]
          nlinarith
        have hR_div_n : R / (n : ℝ) ≤ ε / 2 := by
          have hN1_r : 2 * (R + 1) / ε ≤ (n : ℝ) := by
            have h1 : 2 * (R + 1) / ε ≤ (Nat.ceil (2 * (R + 1) / ε) : ℝ) := Nat.le_ceil _
            have h2 : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
            dsimp only [N₁] at h2
            push_cast at h2
            linarith
          have hmul := mul_le_mul_of_nonneg_right hN1_r hε.le
          rw [div_mul_cancel₀ _ hε.ne'] at hmul
          rw [div_le_iff₀ hn_pos]
          linarith
        have hδ_k : δ / (k : ℝ) ≤ ε / 2 := by
          rw [div_le_iff₀ hk_r]
          have : δ ≤ (k : ℝ) * ε / 2 := min_le_right _ _
          linarith
        calc R / (k : ℝ) - ε
            ≤ R / (k : ℝ) - δ / (k : ℝ) - R / (n : ℝ) := by linarith
          _ ≤ R / (k : ℝ) - δ / (k : ℝ) - (R - δ) / (n : ℝ) := by
              have : (R - δ) / (n : ℝ) ≤ R / (n : ℝ) :=
                div_le_div_of_nonneg_right (by linarith) hn_pos.le
              linarith
          _ = (R - δ) * (1 / (k : ℝ) - 1 / (n : ℝ)) := by field_simp [hk_r.ne', hn_pos.ne']
          _ ≤ (R - δ) * ((q : ℝ) / (n : ℝ)) := mul_le_mul_of_nonneg_left hq_div_n hRδ_pos.le
          _ = ((R - δ) * (q : ℝ)) / (n : ℝ) := by ring
          _ ≤ Real.logb 2 (M : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right hlogM hn_pos.le
    · rw [padDiamondCode_avgError, flattenDiamondPowCode_avgError]
      exact herr.trans ((min_le_left _ _).trans (by linarith))
  · rintro ⟨hRk0, hach⟩
    have hR0 : 0 ≤ R := by
      have := mul_nonneg hk_r.le hRk0
      rwa [mul_div_cancel₀ R hk_r.ne'] at this
    refine ⟨hR0, fun ε hε => ?_⟩
    set δ : ℝ := min ε (ε / (k : ℝ))
    have hδ : 0 < δ := lt_min hε (div_pos hε hk_r)
    obtain ⟨N₀, hN₀⟩ := hach δ hδ
    refine ⟨N₀, fun n hn hn_pos => ?_⟩
    have hnk_ge : N₀ ≤ n * k :=
      le_trans hn (by simpa using Nat.mul_le_mul_left n hk)
    obtain ⟨M, A, B, C, hM, hA, hB, ha, hb, hrate, herr⟩ :=
      hN₀ (n * k) hnk_ge (Nat.mul_pos hn_pos hk)
    refine ⟨M, A, B, groupDiamondPowCode D k n M A B C, hM, hA, hB, ?_, ?_, ?_, ?_⟩
    · simpa [diamondPow, Nat.cast_mul, mul_assoc] using ha
    · simpa [diamondPow, Nat.cast_mul, mul_assoc] using hb
    · have hmul := mul_le_mul_of_nonneg_left hrate hk_r.le
      have hδk : (k : ℝ) * δ ≤ ε := by
        have := mul_le_mul_of_nonneg_left (min_le_right ε (ε / (k : ℝ))) hk_r.le
        rwa [mul_div_cancel₀ ε hk_r.ne'] at this
      have hlhs : (k : ℝ) * (R / (k : ℝ) - δ) = R - (k : ℝ) * δ := by
        field_simp [hk_r.ne']
      have hrhs : (k : ℝ) * (Real.logb 2 (M : ℝ) / ((n * k : ℕ) : ℝ)) =
          Real.logb 2 (M : ℝ) / (n : ℝ) := by
        push_cast; field_simp [hk_r.ne']
      linarith
    · rw [groupDiamondPowCode_avgError]
      exact herr.trans (min_le_left _ _)

/-- **Diamond Parallel-Copy Amplification**:
`D_{W^{\otimes k}}(k c_1, k c_2) = k * D_W(c_1, c_2)` for every `k > 0`. -/
theorem diamondCapacity_pow (D : PrimitiveDiamondNet) (k : ℕ) (hk : 0 < k) :
    DiamondCapacity (diamondPow D k) = (k : ℝ) * DiamondCapacity D := by
  have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hneD : ({R : ℝ | DiamondAchievable D R}).Nonempty := ⟨0, zero_diamondAchievable D⟩
  have hneP : ({R : ℝ | DiamondAchievable (diamondPow D k) R}).Nonempty :=
    ⟨0, zero_diamondAchievable (diamondPow D k)⟩
  have hbddD : BddAbove {R : ℝ | DiamondAchievable D R} :=
    ⟨(D.c1 : ℝ) + (D.c2 : ℝ), fun _ h => h.le_sum⟩
  have hbddP : BddAbove {R : ℝ | DiamondAchievable (diamondPow D k) R} :=
    ⟨((diamondPow D k).c1 : ℝ) + ((diamondPow D k).c2 : ℝ), fun _ h => h.le_sum⟩
  apply le_antisymm
  · refine csSup_le hneP fun R hR => ?_
    have hRk := (diamondAchievable_pow_iff D k hk R).mp hR
    have hmul := mul_le_mul_of_nonneg_left (le_csSup hbddD hRk) hk_r.le
    rwa [mul_div_cancel₀ R hk_r.ne'] at hmul
  · rw [← le_div_iff₀' hk_r]
    refine csSup_le hneD fun R hR => ?_
    rw [le_div_iff₀' hk_r]
    have hRP := (diamondAchievable_pow_iff D k hk ((k : ℝ) * R)).mpr (by
      rwa [mul_div_cancel_left₀ R hk_r.ne'])
    exact le_csSup hbddP hRP

/-- **Rational-to-Integer Link-Budget Clearing** (§6 of `channel-bridges.md`):
grouping `k = c1.den * c2.den` uses turns arbitrary nonnegative rational budgets
into integer link budgets while multiplying capacity by `k`. -/
theorem diamondPow_integer_budgets (D : PrimitiveDiamondNet) :
    ∃ (k c1' c2' : ℕ), 0 < k ∧
      (diamondPow D k).c1 = (c1' : ℚ) ∧
      (diamondPow D k).c2 = (c2' : ℚ) ∧
      DiamondCapacity (diamondPow D k) = (k : ℝ) * DiamondCapacity D := by
  let k : ℕ := D.c1.den * D.c2.den
  have hk : 0 < k := Nat.mul_pos D.c1.den_pos D.c2.den_pos
  let c1' : ℕ := D.c1.num.toNat * D.c2.den
  let c2' : ℕ := D.c2.num.toNat * D.c1.den
  refine ⟨k, c1', c2', hk, ?_, ?_, diamondCapacity_pow D k hk⟩
  · change (k : ℚ) * D.c1 = (c1' : ℚ)
    have h1 := nonnegRatPair_div D.c1_nonneg
    dsimp only [nonnegRatPair] at h1
    rw [← h1]
    have hd1 : (D.c1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr D.c1.den_pos.ne'
    dsimp only [k, c1']
    push_cast
    field_simp [hd1]
  · change (k : ℚ) * D.c2 = (c2' : ℚ)
    have h2 := nonnegRatPair_div D.c2_nonneg
    dsimp only [nonnegRatPair] at h2
    rw [← h2]
    have hd2 : (D.c2.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr D.c2.den_pos.ne'
    dsimp only [k, c2']
    push_cast
    field_simp [hd2]

def mulFracPair (p q : ℕ × ℕ) : ℕ × ℕ :=
  (p.1 * q.1, p.2 * q.2)

/-- Primitive-recursive raw-table compiler for `diamondPow D k`. -/
def rawDiamondPow (r : RawDiamond) (k : ℕ) : RawDiamond :=
  let a := r.1.1
  let b := r.1.2.1
  let c := r.1.2.2.1
  let l := r.1.2.2.2
  let c1 := r.2.1
  let c2 := r.2.2
  let a' := a ^ k
  let b' := b ^ k
  let c' := c ^ k
  let table : List (ℕ × ℕ) :=
    (List.range (a' * (b' * c'))).map fun idx =>
      let x := idx / (b' * c')
      let yz := idx % (b' * c')
      let y := yz / c'
      let z := yz % c'
      let prodPair := (List.range k).foldl (fun acc i =>
        let xi := (x / a ^ i) % a
        let yi := (y / b ^ i) % b
        let zi := (z / c ^ i) % c
        let p := l.getD (xi * (b * c) + yi * c + zi) (0, 1)
        mulFracPair acc p) (1, 1)
      K2.reduceFrac prodPair
  ((a', b', c', table),
    K2.reduceFrac (k * c1.1, c1.2),
    K2.reduceFrac (k * c2.1, c2.2))

private lemma primrec_list_foldl' {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {l : α → List β} {z : α → γ} {f : α → γ → β → γ}
    (hl : Primrec l) (hz : Primrec z)
    (hf : Primrec (fun p : α × γ × β => f p.1 p.2.1 p.2.2)) :
    Primrec (fun a => (l a).foldl (f a) (z a)) := by
  have hrev : Primrec (fun a => (l a).reverse) := Primrec.list_reverse.comp hl
  have hstep : Primrec₂ (fun a (p : β × γ) => f a p.2 p.1) :=
    (hf.comp (Primrec.fst.pair ((Primrec.snd.comp Primrec.snd).pair
      (Primrec.fst.comp Primrec.snd)))).to₂
  have hfoldr := Primrec.list_foldr hrev hz hstep
  refine hfoldr.of_eq fun a => ?_
  rw [List.foldr_reverse]

theorem primrec₂_rawDiamondPow : Primrec₂ rawDiamondPow := by
  have ha : Primrec (fun s : RawDiamond × ℕ => s.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hb : Primrec (fun s : RawDiamond × ℕ => s.1.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hc : Primrec (fun s : RawDiamond × ℕ => s.1.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  have hl : Primrec (fun s : RawDiamond × ℕ => s.1.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  have hc1 : Primrec (fun s : RawDiamond × ℕ => s.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hc2 : Primrec (fun s : RawDiamond × ℕ => s.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hk : Primrec (fun s : RawDiamond × ℕ => s.2) := Primrec.snd
  have ha' := primrec_nat_pow.comp ha hk
  have hb' := primrec_nat_pow.comp hb hk
  have hc' := primrec_nat_pow.comp hc hk
  have hrange := Primrec.list_range.comp
    (Primrec.nat_mul.comp ha' (Primrec.nat_mul.comp hb' hc'))
  have hstep : Primrec (fun q : (RawDiamond × ℕ) × ℕ =>
      let r := q.1.1
      let k := q.1.2
      let a := r.1.1
      let b := r.1.2.1
      let c := r.1.2.2.1
      let l := r.1.2.2.2
      let b' := b ^ k
      let c' := c ^ k
      let x := q.2 / (b' * c')
      let yz := q.2 % (b' * c')
      let y := yz / c'
      let z := yz % c'
      K2.reduceFrac ((List.range k).foldl (fun acc i =>
        let xi := (x / a ^ i) % a
        let yi := (y / b ^ i) % b
        let zi := (z / c ^ i) % c
        let p := l.getD (xi * (b * c) + yi * c + zi) (0, 1)
        mulFracPair acc p) (1, 1))) := by
    have hfold := primrec_list_foldl'
      (l := fun q : (RawDiamond × ℕ) × ℕ => List.range q.1.2)
      (z := fun _ : (RawDiamond × ℕ) × ℕ => (1, 1))
      (f := fun q acc i =>
        let r := q.1.1
        let k := q.1.2
        let a := r.1.1
        let b := r.1.2.1
        let c := r.1.2.2.1
        let l := r.1.2.2.2
        let b' := b ^ k
        let c' := c ^ k
        let x := q.2 / (b' * c')
        let yz := q.2 % (b' * c')
        let y := yz / c'
        let z := yz % c'
        let xi := (x / a ^ i) % a
        let yi := (y / b ^ i) % b
        let zi := (z / c ^ i) % c
        let p := l.getD (xi * (b * c) + yi * c + zi) (0, 1)
        mulFracPair acc p)
      (Primrec.list_range.comp (hk.comp Primrec.fst))
      (Primrec.const (1, 1))
      (by
        have pq : Primrec (fun t : ((RawDiamond × ℕ) × ℕ) × (ℕ × ℕ) × ℕ => t.1) := Primrec.fst
        have psnd : Primrec (fun t : ((RawDiamond × ℕ) × ℕ) × (ℕ × ℕ) × ℕ => t.2) := Primrec.snd
        have ps := Primrec.fst.comp pq
        have pidx := Primrec.snd.comp pq
        have pacc := Primrec.fst.comp psnd
        have pi := Primrec.snd.comp psnd
        have pa := ha.comp ps
        have pb := hb.comp ps
        have pc := hc.comp ps
        have pl := hl.comp ps
        have pb' := hb'.comp ps
        have pc' := hc'.comp ps
        have pb'c' := Primrec.nat_mul.comp pb' pc'
        have px := Primrec.nat_div.comp pidx pb'c'
        have pyz := Primrec.nat_mod.comp pidx pb'c'
        have py := Primrec.nat_div.comp pyz pc'
        have pz := Primrec.nat_mod.comp pyz pc'
        have pxi := Primrec.nat_mod.comp (Primrec.nat_div.comp px (primrec_nat_pow.comp pa pi)) pa
        have pyi := Primrec.nat_mod.comp (Primrec.nat_div.comp py (primrec_nat_pow.comp pb pi)) pb
        have pzi := Primrec.nat_mod.comp (Primrec.nat_div.comp pz (primrec_nat_pow.comp pc pi)) pc
        have pbc := Primrec.nat_mul.comp pb pc
        have pentry := Primrec.nat_add.comp
          (Primrec.nat_add.comp (Primrec.nat_mul.comp pxi pbc) (Primrec.nat_mul.comp pyi pc)) pzi
        have pp := (Primrec.list_getD (0, 1)).comp pl pentry
        exact (Primrec.nat_mul.comp (Primrec.fst.comp pacc) (Primrec.fst.comp pp)).pair
          (Primrec.nat_mul.comp (Primrec.snd.comp pacc) (Primrec.snd.comp pp)))
    exact K2.primrec_reduceFrac.comp hfold
  have htable := Primrec.list_map hrange hstep.to₂
  have hc1' := K2.primrec_reduceFrac.comp
    ((Primrec.nat_mul.comp hk (Primrec.fst.comp hc1)).pair (Primrec.snd.comp hc1))
  have hc2' := K2.primrec_reduceFrac.comp
    ((Primrec.nat_mul.comp hk (Primrec.fst.comp hc2)).pair (Primrec.snd.comp hc2))
  exact ((ha'.pair (hb'.pair (hc'.pair htable))).pair (hc1'.pair hc2')).to₂

theorem computable₂_rawDiamondPow : Computable₂ rawDiamondPow :=
  primrec₂_rawDiamondPow.to_comp

private lemma foldl_mulFracPair_val (g : ℕ → ℕ × ℕ) (k : ℕ)
    (hden : ∀ i < k, 0 < (g i).2) :
    0 < ((List.range k).foldl (fun acc i => mulFracPair acc (g i)) (1, 1)).2 ∧
    ((((List.range k).foldl (fun acc i => mulFracPair acc (g i)) (1, 1)).1 : ℚ) /
      (((List.range k).foldl (fun acc i => mulFracPair acc (g i)) (1, 1)).2 : ℚ)) =
    ∏ i : Fin k, ((g i.val).1 : ℚ) / ((g i.val).2 : ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨hd_ih, hv_ih⟩ := ih fun i hi => hden i (Nat.lt_succ_of_lt hi)
    have hdk : 0 < (g k).2 := hden k (Nat.lt_succ_self k)
    refine ⟨Nat.mul_pos hd_ih hdk, ?_⟩
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← hv_ih]
    simp only [mulFracPair, Nat.cast_mul]
    rw [mul_div_mul_comm]

/-- Exact bit-for-bit equality `rawDiamondPow D.toRaw k = (diamondPow D k).toRaw`. -/
theorem rawDiamondPow_toRaw (D : PrimitiveDiamondNet) (k : ℕ) :
    rawDiamondPow D.toRaw k = (diamondPow D k).toRaw := by
  unfold rawDiamondPow PrimitiveDiamondNet.toRaw diamondPow
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))) (Prod.ext ?_ ?_)
  · apply List.ext_getElem (by simp)
    intro idx h1 h2
    have hidx : idx < D.a ^ k * (D.b ^ k * D.c ^ k) := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    set xyz := finProdFinEquiv.symm (⟨idx, hidx⟩ : Fin (D.a ^ k * (D.b ^ k * D.c ^ k)))
    set yz := finProdFinEquiv.symm xyz.2
    have hx_val : xyz.1.val = idx / (D.b ^ k * D.c ^ k) := by
      simp [xyz, finProdFinEquiv_symm_apply, Fin.divNat]
    have hyz_val : xyz.2.val = idx % (D.b ^ k * D.c ^ k) := by
      simp [xyz, finProdFinEquiv_symm_apply, Fin.modNat]
    have hy_val : yz.1.val = (idx % (D.b ^ k * D.c ^ k)) / D.c ^ k := by
      simp [yz, finProdFinEquiv_symm_apply, Fin.divNat, hyz_val]
    have hz_val : yz.2.val = (idx % (D.b ^ k * D.c ^ k)) % D.c ^ k := by
      simp [yz, finProdFinEquiv_symm_apply, Fin.modNat, hyz_val]
    set l := List.ofFn fun a : Fin (D.a * (D.b * D.c)) =>
      let u := finProdFinEquiv.symm a
      let vw := finProdFinEquiv.symm u.2
      nonnegRatPair (D.W u.1 vw.1 vw.2)
    have hget : ∀ (x' : Fin D.a) (y' : Fin D.b) (z' : Fin D.c),
        l.getD (x'.val * (D.b * D.c) + y'.val * D.c + z'.val) (0, 1) =
          nonnegRatPair (D.W x' y' z') := by
      intro x' y' z'
      have hval : (finProdFinEquiv (x', finProdFinEquiv (y', z'))).val =
          x'.val * (D.b * D.c) + y'.val * D.c + z'.val := by
        simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
        ring
      have hlt : x'.val * (D.b * D.c) + y'.val * D.c + z'.val < D.a * (D.b * D.c) := by
        rw [← hval]; exact (finProdFinEquiv (x', finProdFinEquiv (y', z'))).isLt
      rw [List.getD_eq_getElem _ _ (by simpa [l] using hlt)]
      simp only [l, List.getElem_ofFn]
      have hfin : (⟨x'.val * (D.b * D.c) + y'.val * D.c + z'.val, hlt⟩ :
          Fin (D.a * (D.b * D.c))) = finProdFinEquiv (x', finProdFinEquiv (y', z')) :=
        Fin.ext hval.symm
      rw [hfin, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    let g : ℕ → ℕ × ℕ := fun i =>
      let xi := (idx / (D.b ^ k * D.c ^ k) / D.a ^ i) % D.a
      let yi := (idx % (D.b ^ k * D.c ^ k) / D.c ^ k / D.b ^ i) % D.b
      let zi := (idx % (D.b ^ k * D.c ^ k) % D.c ^ k / D.c ^ i) % D.c
      l.getD (xi * (D.b * D.c) + yi * D.c + zi) (0, 1)
    have hg_eq : ∀ i : Fin k,
        g i.val = nonnegRatPair (D.W
          (digitsEquiv D.a k D.a_pos xyz.1 i)
          (digitsEquiv D.b k D.b_pos yz.1 i)
          (digitsEquiv D.c k D.c_pos yz.2 i)) := by
      intro i
      dsimp only [g]
      rw [← hx_val, ← hy_val, ← hz_val]
      exact hget (digitsEquiv D.a k D.a_pos xyz.1 i)
        (digitsEquiv D.b k D.b_pos yz.1 i)
        (digitsEquiv D.c k D.c_pos yz.2 i)
    have hden : ∀ i < k, 0 < (g i).2 := by
      intro i hi
      rw [hg_eq ⟨i, hi⟩]
      exact (D.W _ _ _).den_pos
    obtain ⟨hfold_den, hfold_val⟩ := foldl_mulFracPair_val g k hden
    change K2.reduceFrac ((List.range k).foldl (fun acc i => mulFracPair acc (g i)) (1, 1)) = _
    rw [K2.reduceFrac_eq_ratToPair _ _ hfold_den, hfold_val]
    have hprod_eq : (∏ i : Fin k, ((g i.val).1 : ℚ) / ((g i.val).2 : ℚ)) =
        ∏ i : Fin k, D.W (digitsEquiv D.a k D.a_pos xyz.1 i)
          (digitsEquiv D.b k D.b_pos yz.1 i) (digitsEquiv D.c k D.c_pos yz.2 i) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hg_eq i]
      exact nonnegRatPair_div (D.W_nonneg _ _ _)
    rw [hprod_eq]
    rfl
  · change K2.reduceFrac (k * (nonnegRatPair D.c1).1, (nonnegRatPair D.c1).2) =
      nonnegRatPair ((k : ℚ) * D.c1)
    have hden1 : 0 < (nonnegRatPair D.c1).2 := D.c1.den_pos
    rw [K2.reduceFrac_eq_ratToPair _ _ hden1]
    have hc1 : (((k * (nonnegRatPair D.c1).1 : ℕ) : ℚ) / ((nonnegRatPair D.c1).2 : ℚ)) =
        (k : ℚ) * D.c1 := by
      push_cast
      rw [mul_div_assoc, nonnegRatPair_div D.c1_nonneg]
    rw [hc1]; rfl
  · change K2.reduceFrac (k * (nonnegRatPair D.c2).1, (nonnegRatPair D.c2).2) =
      nonnegRatPair ((k : ℚ) * D.c2)
    have hden2 : 0 < (nonnegRatPair D.c2).2 := D.c2.den_pos
    rw [K2.reduceFrac_eq_ratToPair _ _ hden2]
    have hc2 : (((k * (nonnegRatPair D.c2).1 : ℕ) : ℚ) / ((nonnegRatPair D.c2).2 : ℚ)) =
        (k : ℚ) * D.c2 := by
      push_cast
      rw [mul_div_assoc, nonnegRatPair_div D.c2_nonneg]
    rw [hc2]; rfl

/-- **Diamond Fixed-Error Amplification**:
Upgrades `DiamondNumericalUncomputable` (`NoDiamondApproximationScheme`) to full
fixed-additive-error `DiamondCapacityUncomputable` via `diamondPow` and `rawDiamondPow`. -/
theorem diamondCapacityUncomputable_of_numerical_amp
    (hnum : DiamondNumericalUncomputable) : DiamondCapacityUncomputable := by
  intro ε hε ⟨f, hf, hfspec⟩
  set K : ℕ := Nat.ceil (2 * ε) + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  have hK_ge : 2 * ε ≤ (K : ℝ) := by
    have := Nat.le_ceil (2 * ε)
    push_cast [K]; linarith
  let g : RawDiamond → ℕ → ℕ := fun raw m =>
    let q := f (rawDiamondPow raw (K * 2 ^ m))
    if q.1 then 0 else (2 * q.2.1 + K * (q.2.2 + 1)) / (2 * (K * (q.2.2 + 1)))
  have hg_comp : Computable₂ g := by
    have hk2 : Computable (fun p : RawDiamond × ℕ => K * 2 ^ p.2) :=
      Primrec.nat_mul.to_comp.comp (Computable.const K)
        (primrec_nat_pow.to_comp.comp (Computable.const 2) Computable.snd)
    have hq : Computable (fun p : RawDiamond × ℕ => f (rawDiamondPow p.1 (K * 2 ^ p.2))) :=
      hf.comp (computable₂_rawDiamondPow.comp Computable.fst hk2)
    have hq1 := Computable.fst.comp hq
    have hqa := Computable.fst.comp (Computable.snd.comp hq)
    have hqb := Primrec.succ.to_comp.comp (Computable.snd.comp (Computable.snd.comp hq))
    have hKb := Primrec.nat_mul.to_comp.comp (Computable.const K) hqb
    have hnum_c := Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) hqa) hKb
    have hden_c := Primrec.nat_mul.to_comp.comp (Computable.const 2) hKb
    have hdiv_c := Primrec.nat_div.to_comp.comp hnum_c hden_c
    have hite := Computable.cond hq1 (Computable.const 0) hdiv_c
    exact (Computable.of_eq hite (g := fun p : RawDiamond × ℕ => g p.1 p.2) fun p => by
      dsimp only [g]
      cases h : (f (rawDiamondPow p.1 (K * 2 ^ p.2))).1 <;> simp).to₂
  apply hnum
  refine ⟨g, hg_comp, fun D m => ?_⟩
  have hk_pos : 0 < K * 2 ^ m := Nat.mul_pos hK_pos (by positivity)
  have hraw_eq := rawDiamondPow_toRaw D (K * 2 ^ m)
  have hcap_eq := diamondCapacity_pow D (K * 2 ^ m) hk_pos
  set q := f (rawDiamondPow D.toRaw (K * 2 ^ m))
  have herr_q : |estimateValue q - ((K * 2 ^ m : ℕ) : ℝ) * DiamondCapacity D| ≤ ε := by
    have h := hfspec (diamondPow D (K * 2 ^ m))
    rwa [← hraw_eq, hcap_eq] at h
  have hclamp := clamped_estimate_error' q
    (mul_nonneg (Nat.cast_nonneg _) (diamondCapacity_nonneg D)) herr_q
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
      have h := abs_roundDiv_sub_le' q.2.1 (K * (q.2.2 + 1)) hKb_pos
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

/-- Iterated diamond parallel-copy amplification:
`D_{(W^{\otimes a})^{\otimes b}}((a b) c_1, (a b) c_2) = (a * b) * D_W(c_1, c_2)`. -/
theorem diamondCapacity_pow_pow (D : PrimitiveDiamondNet) (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    DiamondCapacity (diamondPow (diamondPow D a) b) = ((a * b : ℕ) : ℝ) * DiamondCapacity D := by
  rw [diamondCapacity_pow _ b hb, diamondCapacity_pow _ a ha]
  push_cast; ring

/-- Predicate asserting that both relay-to-destination link budgets are natural-number
integers (`c1, c2 ∈ ℕ`). -/
def IsIntBudgetDiamond (D : PrimitiveDiamondNet) : Prop :=
  ∃ n1 n2 : ℕ, D.c1 = (n1 : ℚ) ∧ D.c2 = (n2 : ℚ)

theorem diamondPow_preserves_intBudgets (D : PrimitiveDiamondNet) (k : ℕ)
    (hD : IsIntBudgetDiamond D) :
    IsIntBudgetDiamond (diamondPow D k) := by
  rcases hD with ⟨n1, n2, h1, h2⟩
  refine ⟨k * n1, k * n2, ?_, ?_⟩
  · change (k : ℚ) * D.c1 = ((k * n1 : ℕ) : ℚ)
    rw [h1]; push_cast; ring
  · change (k : ℚ) * D.c2 = ((k * n2 : ℕ) : ℚ)
    rw [h2]; push_cast; ring

theorem diamondPow_clearDenom_isIntBudget (D : PrimitiveDiamondNet) :
    IsIntBudgetDiamond (diamondPow D (D.c1.den * D.c2.den)) := by
  refine ⟨D.c1.num.toNat * D.c2.den, D.c2.num.toNat * D.c1.den, ?_, ?_⟩
  · change ((D.c1.den * D.c2.den : ℕ) : ℚ) * D.c1 = ((D.c1.num.toNat * D.c2.den : ℕ) : ℚ)
    have h1 : (D.c1.num.toNat : ℚ) / (D.c1.den : ℚ) = D.c1 := nonnegRatPair_div D.c1_nonneg
    have hd1 : (D.c1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr D.c1.den_pos.ne'
    calc ((D.c1.den * D.c2.den : ℕ) : ℚ) * D.c1
        = ((D.c1.den * D.c2.den : ℕ) : ℚ) * ((D.c1.num.toNat : ℚ) / (D.c1.den : ℚ)) := by rw [h1]
      _ = ((D.c1.num.toNat * D.c2.den : ℕ) : ℚ) := by push_cast; field_simp [hd1]
  · change ((D.c1.den * D.c2.den : ℕ) : ℚ) * D.c2 = ((D.c2.num.toNat * D.c1.den : ℕ) : ℚ)
    have h2 : (D.c2.num.toNat : ℚ) / (D.c2.den : ℚ) = D.c2 := nonnegRatPair_div D.c2_nonneg
    have hd2 : (D.c2.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr D.c2.den_pos.ne'
    calc ((D.c1.den * D.c2.den : ℕ) : ℚ) * D.c2
        = ((D.c1.den * D.c2.den : ℕ) : ℚ) * ((D.c2.num.toNat : ℚ) / (D.c2.den : ℚ)) := by rw [h2]
      _ = ((D.c2.num.toNat * D.c1.den : ℕ) : ℚ) := by push_cast; field_simp [hd2]

/-- Primitive-recursive denominator-clearing factor `max 1 (d1 * d2)` extracted from a
raw diamond encoding. -/
def clearDenomFactor (r : RawDiamond) : ℕ :=
  let m := r.2.1.2 * r.2.2.2
  if m = 0 then 1 else m

theorem primrec_clearDenomFactor : Primrec clearDenomFactor := by
  have hd1 : Primrec (fun r : RawDiamond => r.2.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hd2 : Primrec (fun r : RawDiamond => r.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hm : Primrec (fun r : RawDiamond => r.2.1.2 * r.2.2.2) :=
    Primrec.nat_mul.comp hd1 hd2
  exact Primrec.ite (Primrec.eq.comp hm (Primrec.const 0)) (Primrec.const 1) hm

theorem clearDenomFactor_toRaw (D : PrimitiveDiamondNet) :
    clearDenomFactor D.toRaw = D.c1.den * D.c2.den := by
  have hpos : 0 < D.c1.den * D.c2.den := Nat.mul_pos D.c1.den_pos D.c2.den_pos
  change (if D.c1.den * D.c2.den = 0 then 1 else D.c1.den * D.c2.den) = D.c1.den * D.c2.den
  simp [hpos.ne']

/-- Primitive-recursive compiler clearing rational link-budget denominators into
integer link budgets via `rawDiamondPow`. -/
def rawDiamondClearDenom (r : RawDiamond) : RawDiamond :=
  rawDiamondPow r (clearDenomFactor r)

theorem primrec_rawDiamondClearDenom : Primrec rawDiamondClearDenom :=
  primrec₂_rawDiamondPow.comp Primrec.id primrec_clearDenomFactor

theorem computable_rawDiamondClearDenom : Computable rawDiamondClearDenom :=
  primrec_rawDiamondClearDenom.to_comp

theorem rawDiamondClearDenom_toRaw (D : PrimitiveDiamondNet) :
    rawDiamondClearDenom D.toRaw = (diamondPow D (D.c1.den * D.c2.den)).toRaw := by
  simp only [rawDiamondClearDenom, clearDenomFactor_toRaw, rawDiamondPow_toRaw]

/-- **Rational-to-Integer Budget Reduction for Diamond Oracles** (`channel-bridges.md` §6):
any computable dyadic estimator `f` accurate solely on integer-budget primitive diamonds
yields a full `DiamondOracle` accurate on all rational-budget primitive diamonds via
`rawDiamondClearDenom` and nearest-integer rounding. -/
theorem diamondOracle_of_intBudgetDiamondOracle
    {f : RawDiamond → ℕ → ℕ} (hf : Computable₂ f)
    (hfspec : ∀ D : PrimitiveDiamondNet, IsIntBudgetDiamond D → ∀ p : ℕ,
      |(f D.toRaw p : ℝ) / (2 : ℝ) ^ p - DiamondCapacity D| ≤ (1 : ℝ) / (2 : ℝ) ^ p) :
    ∃ g : RawDiamond → ℕ → ℕ, DiamondOracle g := by
  let g : RawDiamond → ℕ → ℕ := fun raw p =>
    let M := clearDenomFactor raw
    let a := f (rawDiamondClearDenom raw) (p + 1)
    (2 * a + 2 * M) / (2 * (2 * M))
  have hg_comp : Computable₂ g := by
    have hM : Computable (fun t : RawDiamond × ℕ => clearDenomFactor t.1) :=
      primrec_clearDenomFactor.to_comp.comp Computable.fst
    have ha : Computable (fun t : RawDiamond × ℕ => f (rawDiamondClearDenom t.1) (t.2 + 1)) :=
      hf.comp (computable_rawDiamondClearDenom.comp Computable.fst)
        (Primrec.succ.to_comp.comp Computable.snd)
    have h2M := Primrec.nat_mul.to_comp.comp (Computable.const 2) hM
    have hnum := Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) ha) h2M
    have hden := Primrec.nat_mul.to_comp.comp (Computable.const 2) h2M
    exact (Primrec.nat_div.to_comp.comp hnum hden).to₂
  refine ⟨g, hg_comp, fun D p => ?_⟩
  set M : ℕ := D.c1.den * D.c2.den
  have hM_pos : 0 < M := Nat.mul_pos D.c1.den_pos D.c2.den_pos
  have hM_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
  have h2p_r : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  set D' := diamondPow D M
  set a : ℕ := f D'.toRaw (p + 1)
  have herr_a : |(a : ℝ) / (2 : ℝ) ^ (p + 1) - (M : ℝ) * DiamondCapacity D| ≤
      (1 : ℝ) / (2 : ℝ) ^ (p + 1) := by
    have h := hfspec D' (diamondPow_clearDenom_isIntBudget D) (p + 1)
    rwa [diamondCapacity_pow D M hM_pos] at h
  have hdivM : |(a : ℝ) / ((2 * M : ℕ) : ℝ) / (2 : ℝ) ^ p - DiamondCapacity D| ≤
      (1 : ℝ) / (2 : ℝ) ^ (p + 1) := by
    have hrew : (a : ℝ) / ((2 * M : ℕ) : ℝ) / (2 : ℝ) ^ p - DiamondCapacity D =
        ((a : ℝ) / (2 : ℝ) ^ (p + 1) - (M : ℝ) * DiamondCapacity D) / (M : ℝ) := by
      push_cast [pow_succ]; field_simp [hM_r.ne', h2p_r.ne']
    rw [hrew, abs_div, abs_of_pos hM_r, div_le_iff₀ hM_r]
    calc |(a : ℝ) / (2 : ℝ) ^ (p + 1) - (M : ℝ) * DiamondCapacity D|
        ≤ (1 : ℝ) / (2 : ℝ) ^ (p + 1) := herr_a
      _ = (1 : ℝ) / (2 : ℝ) ^ (p + 1) * 1 := (mul_one _).symm
      _ ≤ (1 : ℝ) / (2 : ℝ) ^ (p + 1) * (M : ℝ) :=
          mul_le_mul_of_nonneg_left hM_ge1 (by positivity)
  have hg_eq : g D.toRaw p = (2 * a + 2 * M) / (2 * (2 * M)) := by
    simp only [g, clearDenomFactor_toRaw, rawDiamondClearDenom_toRaw, M, D', a]
  have hround : |(g D.toRaw p : ℝ) / (2 : ℝ) ^ p -
      (a : ℝ) / ((2 * M : ℕ) : ℝ) / (2 : ℝ) ^ p| ≤ (1 : ℝ) / (2 : ℝ) ^ (p + 1) := by
    rw [hg_eq]
    have h1 := abs_roundDiv_sub_le' a (2 * M) (Nat.mul_pos (by decide) hM_pos)
    have hrew : ((2 * a + 2 * M) / (2 * (2 * M)) : ℕ) / (2 : ℝ) ^ p -
        (a : ℝ) / ((2 * M : ℕ) : ℝ) / (2 : ℝ) ^ p =
        (((2 * a + 2 * M) / (2 * (2 * M)) : ℕ) - (a : ℝ) / ((2 * M : ℕ) : ℝ)) / (2 : ℝ) ^ p := by
      rw [sub_div]
    rw [hrew, abs_div, abs_of_pos h2p_r]
    calc |(((2 * a + 2 * M) / (2 * (2 * M)) : ℕ) : ℝ) - (a : ℝ) / ((2 * M : ℕ) : ℝ)| / (2 : ℝ) ^ p
        ≤ (1 / 2) / (2 : ℝ) ^ p := div_le_div_of_nonneg_right h1 h2p_r.le
      _ = (1 : ℝ) / (2 : ℝ) ^ (p + 1) := by rw [pow_succ]; ring
  calc |(g D.toRaw p : ℝ) / (2 : ℝ) ^ p - DiamondCapacity D|
      = |((g D.toRaw p : ℝ) / (2 : ℝ) ^ p - (a : ℝ) / ((2 * M : ℕ) : ℝ) / (2 : ℝ) ^ p) +
          ((a : ℝ) / ((2 * M : ℕ) : ℝ) / (2 : ℝ) ^ p - DiamondCapacity D)| := by ring_nf
    _ ≤ |(g D.toRaw p : ℝ) / (2 : ℝ) ^ p - (a : ℝ) / ((2 * M : ℕ) : ℝ) / (2 : ℝ) ^ p| +
          |(a : ℝ) / ((2 * M : ℕ) : ℝ) / (2 : ℝ) ^ p - DiamondCapacity D| := abs_add_le _ _
    _ ≤ (1 : ℝ) / (2 : ℝ) ^ (p + 1) + (1 : ℝ) / (2 : ℝ) ^ (p + 1) := add_le_add hround hdivM
    _ = (1 : ℝ) / (2 : ℝ) ^ p := by rw [pow_succ]; ring

/-- Fixed-error amplification restricted to integer-budget diamonds: any computable
fixed-error estimator accurate solely on `IsIntBudgetDiamond` instances amplifies
(via `diamondPow`, which preserves integer budgets) into a full `DiamondOracle`. -/
theorem diamondOracle_of_fixedError_intBudget
    {ε : ℝ} (_hε : 0 < ε)
    {f : RawDiamond → RawEstimate} (hf : Computable f)
    (hfspec : ∀ D : PrimitiveDiamondNet, IsIntBudgetDiamond D →
      |estimateValue (f D.toRaw) - DiamondCapacity D| ≤ ε) :
    ∃ g : RawDiamond → ℕ → ℕ, DiamondOracle g := by
  set K : ℕ := Nat.ceil (2 * ε) + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  have hK_ge : 2 * ε ≤ (K : ℝ) := by
    have := Nat.le_ceil (2 * ε)
    push_cast [K]; linarith
  let h : RawDiamond → ℕ → ℕ := fun raw m =>
    let q := f (rawDiamondPow raw (K * 2 ^ m))
    if q.1 then 0 else (2 * q.2.1 + K * (q.2.2 + 1)) / (2 * (K * (q.2.2 + 1)))
  have hh_comp : Computable₂ h := by
    have hk2 : Computable (fun p : RawDiamond × ℕ => K * 2 ^ p.2) :=
      Primrec.nat_mul.to_comp.comp (Computable.const K)
        (primrec_nat_pow.to_comp.comp (Computable.const 2) Computable.snd)
    have hq : Computable (fun p : RawDiamond × ℕ => f (rawDiamondPow p.1 (K * 2 ^ p.2))) :=
      hf.comp (computable₂_rawDiamondPow.comp Computable.fst hk2)
    have hq1 := Computable.fst.comp hq
    have hqa := Computable.fst.comp (Computable.snd.comp hq)
    have hqb := Primrec.succ.to_comp.comp (Computable.snd.comp (Computable.snd.comp hq))
    have hKb := Primrec.nat_mul.to_comp.comp (Computable.const K) hqb
    have hnum_c := Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) hqa) hKb
    have hden_c := Primrec.nat_mul.to_comp.comp (Computable.const 2) hKb
    have hdiv_c := Primrec.nat_div.to_comp.comp hnum_c hden_c
    have hite := Computable.cond hq1 (Computable.const 0) hdiv_c
    exact (Computable.of_eq hite (g := fun p : RawDiamond × ℕ => h p.1 p.2) fun p => by
      dsimp only [h]
      cases hsign : (f (rawDiamondPow p.1 (K * 2 ^ p.2))).1 <;> simp).to₂
  refine diamondOracle_of_intBudgetDiamondOracle hh_comp fun D hD m => ?_
  have hk_pos : 0 < K * 2 ^ m := Nat.mul_pos hK_pos (by positivity)
  have hraw_eq := rawDiamondPow_toRaw D (K * 2 ^ m)
  have hcap_eq := diamondCapacity_pow D (K * 2 ^ m) hk_pos
  set q := f (rawDiamondPow D.toRaw (K * 2 ^ m))
  have herr_q : |estimateValue q - ((K * 2 ^ m : ℕ) : ℝ) * DiamondCapacity D| ≤ ε := by
    have h1 := hfspec (diamondPow D (K * 2 ^ m)) (diamondPow_preserves_intBudgets D _ hD)
    rwa [← hraw_eq, hcap_eq] at h1
  have hclamp := clamped_estimate_error' q
    (mul_nonneg (Nat.cast_nonneg _) (diamondCapacity_nonneg D)) herr_q
  set u : ℝ := if q.1 then 0 else (q.2.1 : ℝ) / ((q.2.2 : ℝ) + 1)
  have hK_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
  have h2m_r : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hdivK : |u / (K : ℝ) - (2 : ℝ) ^ m * DiamondCapacity D| ≤ 1 / 2 := by
    have heq : u / (K : ℝ) - (2 : ℝ) ^ m * DiamondCapacity D =
        (u - ((K * 2 ^ m : ℕ) : ℝ) * DiamondCapacity D) / (K : ℝ) := by
      push_cast; field_simp
    rw [heq, abs_div, abs_of_pos hK_r, div_le_iff₀ hK_r]
    linarith
  have hround : |(h D.toRaw m : ℝ) - u / (K : ℝ)| ≤ 1 / 2 := by
    dsimp only [h, u]
    cases hsign : q.1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hKb_pos : 0 < K * (q.2.2 + 1) := Nat.mul_pos hK_pos (Nat.succ_pos _)
      have h1 := abs_roundDiv_sub_le' q.2.1 (K * (q.2.2 + 1)) hKb_pos
      have hrew : (q.2.1 : ℝ) / ((K * (q.2.2 + 1) : ℕ) : ℝ) =
          (q.2.1 : ℝ) / ((q.2.2 : ℝ) + 1) / (K : ℝ) := by
        push_cast; field_simp
      rwa [hrew] at h1
    · simp
  have htri : |(h D.toRaw m : ℝ) - (2 : ℝ) ^ m * DiamondCapacity D| ≤ 1 := by
    calc |(h D.toRaw m : ℝ) - (2 : ℝ) ^ m * DiamondCapacity D|
        = |((h D.toRaw m : ℝ) - u / (K : ℝ)) +
            (u / (K : ℝ) - (2 : ℝ) ^ m * DiamondCapacity D)| := by ring_nf
      _ ≤ |(h D.toRaw m : ℝ) - u / (K : ℝ)| +
            |u / (K : ℝ) - (2 : ℝ) ^ m * DiamondCapacity D| := abs_add_le _ _
      _ ≤ 1 / 2 + 1 / 2 := add_le_add hround hdivK
      _ = 1 := by norm_num
  have hrew2 : (h D.toRaw m : ℝ) / (2 : ℝ) ^ m - DiamondCapacity D =
      ((h D.toRaw m : ℝ) - (2 : ℝ) ^ m * DiamondCapacity D) / (2 : ℝ) ^ m := by
    field_simp
  rw [hrew2, abs_div, abs_of_pos h2m_r]
  exact div_le_div_of_nonneg_right htri h2m_r.le

/-- Exact finite-block average-error equivalence between blocklength-`n` codes on
`diamondPow D k` and blocklength-`(n * k)` codes on `D`. -/
theorem diamondPow_block_avgError_iff (D : PrimitiveDiamondNet) (k n M A B : ℕ) (ε : ℝ) :
    (∃ C : DiamondCode (diamondPow D k) n M A B, C.avgError ≤ ε) ↔
    (∃ C : DiamondCode D (n * k) M A B, C.avgError ≤ ε) := by
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨flattenDiamondPowCode D k n M A B C, by rwa [flattenDiamondPowCode_avgError]⟩
  · rintro ⟨C, hC⟩
    exact ⟨groupDiamondPowCode D k n M A B C, by rwa [groupDiamondPowCode_avgError]⟩

/-- `rawDiamondPow` preserves raw diamond validity (`IsValidRawDiamond`). -/
theorem rawDiamondPow_valid {r : RawDiamond} (hr : IsValidRawDiamond r) (k : ℕ) :
    IsValidRawDiamond (rawDiamondPow r k) := by
  obtain ⟨D, rfl⟩ := (isValidRawDiamond_iff r).mp hr
  rw [rawDiamondPow_toRaw D k]
  exact (diamondPow D k).isValid_toRaw

/-- `rawDiamondClearDenom` preserves raw diamond validity (`IsValidRawDiamond`). -/
theorem rawDiamondClearDenom_valid {r : RawDiamond} (hr : IsValidRawDiamond r) :
    IsValidRawDiamond (rawDiamondClearDenom r) := by
  obtain ⟨D, rfl⟩ := (isValidRawDiamond_iff r).mp hr
  rw [rawDiamondClearDenom_toRaw D]
  exact (diamondPow D (D.c1.den * D.c2.den)).isValid_toRaw

/-- **Exact Equivalence Between Fixed-Error and Dyadic Diamond Uncomputability**
via `diamondPow` parallel-copy amplification. -/
theorem diamondCapacityUncomputable_iff_numerical_amp :
    DiamondCapacityUncomputable ↔ DiamondNumericalUncomputable := by
  refine ⟨fun hcap ⟨f, hf, hfspec⟩ => ?_, diamondCapacityUncomputable_of_numerical_amp⟩
  refine hcap 1 zero_lt_one ⟨fun raw => (false, f raw 0, 0), ?_, fun D => ?_⟩
  · exact (Computable.const false).pair
      ((hf.comp Computable.id (Computable.const 0)).pair (Computable.const 0))
  · simpa [estimateValue] using hfspec D 0

/-- A primitive diamond network has **product-form first hop** if its broadcast channel
`W(y, z | x)` factors as the product of its two marginals `W_Y(y | x) * W_Z(z | x)`. -/
def IsProductDiamond (D : PrimitiveDiamondNet) : Prop :=
  ∀ (x : Fin D.a) (y : Fin D.b) (z : Fin D.c),
    D.W x y z = (∑ z' : Fin D.c, D.W x y z') * (∑ y' : Fin D.b, D.W x y' z)

/-- Parallel-copy amplification `diamondPow D k` preserves product-form first hops
for every `k : ℕ`. -/
theorem diamondPow_preserves_product (D : PrimitiveDiamondNet) (k : ℕ)
    (hD : IsProductDiamond D) : IsProductDiamond (diamondPow D k) := by
  dsimp only [IsProductDiamond, diamondPow]
  intro x y z
  let ex := digitsEquiv D.a k D.a_pos x
  let ey := digitsEquiv D.b k D.b_pos y
  let ez := digitsEquiv D.c k D.c_pos z
  have hsumZ : (∑ z' : Fin (D.c ^ k),
        ∏ i : Fin k, D.W (ex i) (ey i) (digitsEquiv D.c k D.c_pos z' i)) =
      ∏ i : Fin k, ∑ z' : Fin D.c, D.W (ex i) (ey i) z' := by
    rw [← Equiv.sum_comp (digitsEquiv D.c k D.c_pos).symm]
    simp_rw [Equiv.apply_symm_apply]
    exact (Fintype.prod_sum (κ := fun _ : Fin k => Fin D.c)
      (fun i z' => D.W (ex i) (ey i) z')).symm
  have hsumY : (∑ y' : Fin (D.b ^ k),
        ∏ i : Fin k, D.W (ex i) (digitsEquiv D.b k D.b_pos y' i) (ez i)) =
      ∏ i : Fin k, ∑ y' : Fin D.b, D.W (ex i) y' (ez i) := by
    rw [← Equiv.sum_comp (digitsEquiv D.b k D.b_pos).symm]
    simp_rw [Equiv.apply_symm_apply]
    exact (Fintype.prod_sum (κ := fun _ : Fin k => Fin D.b)
      (fun i y' => D.W (ex i) y' (ez i))).symm
  change (∏ i : Fin k, D.W (ex i) (ey i) (ez i)) =
    (∑ z' : Fin (D.c ^ k), ∏ i : Fin k, D.W (ex i) (ey i) (digitsEquiv D.c k D.c_pos z' i)) *
    (∑ y' : Fin (D.b ^ k), ∏ i : Fin k, D.W (ex i) (digitsEquiv D.b k D.b_pos y' i) (ez i))
  rw [hsumZ, hsumY, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => hD (ex i) (ey i) (ez i)

/-- Clearing rational link-budget denominators via `diamondPow D (c1.den * c2.den)`
simultaneously preserves product-form first hops and produces integer link budgets. -/
theorem diamondPow_clearDenom_isProduct_and_intBudget (D : PrimitiveDiamondNet)
    (hD : IsProductDiamond D) :
    IsProductDiamond (diamondPow D (D.c1.den * D.c2.den)) ∧
      IsIntBudgetDiamond (diamondPow D (D.c1.den * D.c2.den)) :=
  ⟨diamondPow_preserves_product D _ hD, diamondPow_clearDenom_isIntBudget D⟩

/-- Partial-recursive rational-to-integer budget reduction restricted to product diamonds:
any `Partrec₂` dyadic estimator halting and accurate solely on integer-budget product
diamonds yields a `Partrec₂` dyadic estimator halting and accurate on all rational-budget
product diamonds via `rawDiamondClearDenom`. -/
theorem partrec_diamondOracle_on_products_of_intBudgetProducts
    {f : RawDiamond → ℕ →. ℕ} (hf : Partrec₂ f)
    (hfspec : ∀ D : PrimitiveDiamondNet, IsProductDiamond D → IsIntBudgetDiamond D → ∀ p : ℕ,
      ∃ a ∈ f D.toRaw p, |(a : ℝ) / (2 : ℝ) ^ p - DiamondCapacity D| ≤ (1 : ℝ) / (2 : ℝ) ^ p) :
    ∃ g : RawDiamond → ℕ →. ℕ, Partrec₂ g ∧
      ∀ D : PrimitiveDiamondNet, IsProductDiamond D → ∀ p : ℕ,
        ∃ x ∈ g D.toRaw p, |(x : ℝ) / (2 : ℝ) ^ p - DiamondCapacity D| ≤ (1 : ℝ) / (2 : ℝ) ^ p := by
  let post : RawDiamond → ℕ → ℕ := fun raw a =>
    let M := clearDenomFactor raw
    (2 * a + 2 * M) / (2 * (2 * M))
  let g : RawDiamond → ℕ →. ℕ := fun raw p =>
    (f (rawDiamondClearDenom raw) (p + 1)).map (post raw)
  have hg_pr : Partrec₂ g := by
    have hcall : Partrec (fun t : RawDiamond × ℕ => f (rawDiamondClearDenom t.1) (t.2 + 1)) :=
      hf.comp (computable_rawDiamondClearDenom.comp Computable.fst)
        (Primrec.succ.to_comp.comp Computable.snd)
    have hpost : Computable₂ (fun (t : RawDiamond × ℕ) (a : ℕ) => post t.1 a) := by
      have hM : Computable (fun s : (RawDiamond × ℕ) × ℕ => clearDenomFactor s.1.1) :=
        primrec_clearDenomFactor.to_comp.comp (Computable.fst.comp Computable.fst)
      have ha : Computable (fun s : (RawDiamond × ℕ) × ℕ => s.2) := Computable.snd
      have h2M := Primrec.nat_mul.to_comp.comp (Computable.const 2) hM
      have hnum := Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 2) ha) h2M
      have hden := Primrec.nat_mul.to_comp.comp (Computable.const 2) h2M
      exact (Primrec.nat_div.to_comp.comp hnum hden).to₂
    exact Partrec.of_eq (Partrec.map hcall hpost) fun ⟨_, _⟩ => rfl
  refine ⟨g, hg_pr, fun D hD p => ?_⟩
  set M : ℕ := D.c1.den * D.c2.den
  have hM_pos : 0 < M := Nat.mul_pos D.c1.den_pos D.c2.den_pos
  have hM_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
  have h2p_r : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  set D' := diamondPow D M
  obtain ⟨hD'prod, hD'int⟩ := diamondPow_clearDenom_isProduct_and_intBudget D hD
  obtain ⟨a, ha_mem, ha_err⟩ := hfspec D' hD'prod hD'int (p + 1)
  rw [diamondCapacity_pow D M hM_pos] at ha_err
  refine ⟨post D.toRaw a, ?_, ?_⟩
  · dsimp only [g]
    rw [rawDiamondClearDenom_toRaw]
    exact Part.mem_map (post D.toRaw) ha_mem
  · have hdivM : |(a : ℝ) / ((2 * M : ℕ) : ℝ) / (2 : ℝ) ^ p - DiamondCapacity D| ≤
        (1 : ℝ) / (2 : ℝ) ^ (p + 1) := by
      have hrew : (a : ℝ) / ((2 * M : ℕ) : ℝ) / (2 : ℝ) ^ p - DiamondCapacity D =
          ((a : ℝ) / (2 : ℝ) ^ (p + 1) - (M : ℝ) * DiamondCapacity D) / (M : ℝ) := by
        push_cast [pow_succ]; field_simp [hM_r.ne', h2p_r.ne']
      rw [hrew, abs_div, abs_of_pos hM_r, div_le_iff₀ hM_r]
      calc |(a : ℝ) / (2 : ℝ) ^ (p + 1) - (M : ℝ) * DiamondCapacity D|
          ≤ (1 : ℝ) / (2 : ℝ) ^ (p + 1) := ha_err
        _ = (1 : ℝ) / (2 : ℝ) ^ (p + 1) * 1 := (mul_one _).symm
        _ ≤ (1 : ℝ) / (2 : ℝ) ^ (p + 1) * (M : ℝ) :=
            mul_le_mul_of_nonneg_left hM_ge1 (by positivity)
    have hpost_eq : post D.toRaw a = (2 * a + 2 * M) / (2 * (2 * M)) := by
      simp only [post, clearDenomFactor_toRaw, M]
    have hround : |(post D.toRaw a : ℝ) / (2 : ℝ) ^ p -
        (a : ℝ) / ((2 * M : ℕ) : ℝ) / (2 : ℝ) ^ p| ≤ (1 : ℝ) / (2 : ℝ) ^ (p + 1) := by
      rw [hpost_eq]
      have h1 := abs_roundDiv_sub_le' a (2 * M) (Nat.mul_pos (by decide) hM_pos)
      have hrew : ((2 * a + 2 * M) / (2 * (2 * M)) : ℕ) / (2 : ℝ) ^ p -
          (a : ℝ) / ((2 * M : ℕ) : ℝ) / (2 : ℝ) ^ p =
          (((2 * a + 2 * M) / (2 * (2 * M)) : ℕ) - (a : ℝ) / ((2 * M : ℕ) : ℝ)) / (2 : ℝ) ^ p := by
        rw [sub_div]
      rw [hrew, abs_div, abs_of_pos h2p_r]
      calc |(((2 * a + 2 * M) / (2 * (2 * M)) : ℕ) : ℝ) - (a : ℝ) / ((2 * M : ℕ) : ℝ)| /
              (2 : ℝ) ^ p
          ≤ (1 / 2) / (2 : ℝ) ^ p := div_le_div_of_nonneg_right h1 h2p_r.le
        _ = (1 : ℝ) / (2 : ℝ) ^ (p + 1) := by rw [pow_succ]; ring
    calc |(post D.toRaw a : ℝ) / (2 : ℝ) ^ p - DiamondCapacity D|
        = |((post D.toRaw a : ℝ) / (2 : ℝ) ^ p -
              (a : ℝ) / ((2 * M : ℕ) : ℝ) / (2 : ℝ) ^ p) +
            ((a : ℝ) / ((2 * M : ℕ) : ℝ) / (2 : ℝ) ^ p - DiamondCapacity D)| := by ring_nf
      _ ≤ |(post D.toRaw a : ℝ) / (2 : ℝ) ^ p -
              (a : ℝ) / ((2 * M : ℕ) : ℝ) / (2 : ℝ) ^ p| +
            |(a : ℝ) / ((2 * M : ℕ) : ℝ) / (2 : ℝ) ^ p - DiamondCapacity D| := abs_add_le _ _
      _ ≤ (1 : ℝ) / (2 : ℝ) ^ (p + 1) + (1 : ℝ) / (2 : ℝ) ^ (p + 1) := add_le_add hround hdivM
      _ = (1 : ℝ) / (2 : ℝ) ^ p := by rw [pow_succ]; ring

/-- Partial-recursive fixed-error amplification restricted to integer-budget product diamonds:
any `Partrec` fixed-error (`ε > 0`) estimator halting and accurate solely on
`IsProductDiamond D ∧ IsIntBudgetDiamond D` amplifies via `diamondPow` and
`rawDiamondClearDenom` into a `Partrec₂` dyadic oracle halting on all rational-budget
product diamonds. -/
theorem partrec_diamondOracle_on_products_of_fixedError_intBudgetProducts
    {ε : ℝ} (_hε : 0 < ε)
    {f : RawDiamond →. RawEstimate} (hf : Partrec f)
    (hfspec : ∀ D : PrimitiveDiamondNet, IsProductDiamond D → IsIntBudgetDiamond D →
      ∃ q ∈ f D.toRaw, |estimateValue q - DiamondCapacity D| ≤ ε) :
    ∃ g : RawDiamond → ℕ →. ℕ, Partrec₂ g ∧
      ∀ D : PrimitiveDiamondNet, IsProductDiamond D → ∀ p : ℕ,
        ∃ x ∈ g D.toRaw p, |(x : ℝ) / (2 : ℝ) ^ p - DiamondCapacity D| ≤ (1 : ℝ) / (2 : ℝ) ^ p := by
  set K : ℕ := Nat.ceil (2 * ε) + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  have hK_ge : 2 * ε ≤ (K : ℝ) := by
    have := Nat.le_ceil (2 * ε)
    push_cast [K]; linarith
  let roundEst : RawEstimate → ℕ := fun q =>
    if q.1 then 0 else (2 * q.2.1 + K * (q.2.2 + 1)) / (2 * (K * (q.2.2 + 1)))
  have hround_c : Computable roundEst := by
    have hq1 : Computable (fun q : RawEstimate => q.1) := Computable.fst
    have hqa : Computable (fun q : RawEstimate => q.2.1) := Computable.fst.comp Computable.snd
    have hqb : Computable (fun q : RawEstimate => q.2.2 + 1) :=
      Primrec.succ.to_comp.comp (Computable.snd.comp Computable.snd)
    have hKb := Primrec.nat_mul.to_comp.comp (Computable.const K) hqb
    have hnum_c := Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) hqa) hKb
    have hden_c := Primrec.nat_mul.to_comp.comp (Computable.const 2) hKb
    have hdiv_c := Primrec.nat_div.to_comp.comp hnum_c hden_c
    have hite := Computable.cond hq1 (Computable.const 0) hdiv_c
    exact Computable.of_eq hite fun q => by
      dsimp only [roundEst]
      cases hsign : q.1 <;> simp
  let h : RawDiamond → ℕ →. ℕ := fun raw m =>
    (f (rawDiamondPow raw (K * 2 ^ m))).map roundEst
  have hh_pr : Partrec₂ h := by
    have hk2 : Computable (fun p : RawDiamond × ℕ => K * 2 ^ p.2) :=
      Primrec.nat_mul.to_comp.comp (Computable.const K)
        (primrec_nat_pow.to_comp.comp (Computable.const 2) Computable.snd)
    have hcall : Partrec (fun p : RawDiamond × ℕ => f (rawDiamondPow p.1 (K * 2 ^ p.2))) :=
      hf.comp (computable₂_rawDiamondPow.comp Computable.fst hk2)
    have hpost : Computable₂ (fun (_ : RawDiamond × ℕ) (q : RawEstimate) => roundEst q) :=
      (hround_c.comp Computable.snd).to₂
    exact Partrec.of_eq (Partrec.map hcall hpost) fun ⟨_, _⟩ => rfl
  refine partrec_diamondOracle_on_products_of_intBudgetProducts hh_pr fun D hDprod hDint m => ?_
  have hk_pos : 0 < K * 2 ^ m := Nat.mul_pos hK_pos (by positivity)
  have hraw_eq := rawDiamondPow_toRaw D (K * 2 ^ m)
  have hcap_eq := diamondCapacity_pow D (K * 2 ^ m) hk_pos
  obtain ⟨q, hq_mem, hq_err⟩ := hfspec (diamondPow D (K * 2 ^ m))
    (diamondPow_preserves_product D _ hDprod) (diamondPow_preserves_intBudgets D _ hDint)
  rw [hcap_eq] at hq_err
  refine ⟨roundEst q, ?_, ?_⟩
  · dsimp only [h]
    rw [hraw_eq]
    exact Part.mem_map roundEst hq_mem
  · have hclamp := clamped_estimate_error' q
      (mul_nonneg (Nat.cast_nonneg _) (diamondCapacity_nonneg D)) hq_err
    set u : ℝ := if q.1 then 0 else (q.2.1 : ℝ) / ((q.2.2 : ℝ) + 1)
    have hK_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
    have h2m_r : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hdivK : |u / (K : ℝ) - (2 : ℝ) ^ m * DiamondCapacity D| ≤ 1 / 2 := by
      have heq : u / (K : ℝ) - (2 : ℝ) ^ m * DiamondCapacity D =
          (u - ((K * 2 ^ m : ℕ) : ℝ) * DiamondCapacity D) / (K : ℝ) := by
        push_cast; field_simp
      rw [heq, abs_div, abs_of_pos hK_r, div_le_iff₀ hK_r]
      linarith
    have hround : |(roundEst q : ℝ) - u / (K : ℝ)| ≤ 1 / 2 := by
      dsimp only [roundEst, u]
      cases hsign : q.1
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hKb_pos : 0 < K * (q.2.2 + 1) := Nat.mul_pos hK_pos (Nat.succ_pos _)
        have h1 := abs_roundDiv_sub_le' q.2.1 (K * (q.2.2 + 1)) hKb_pos
        have hrew : (q.2.1 : ℝ) / ((K * (q.2.2 + 1) : ℕ) : ℝ) =
            (q.2.1 : ℝ) / ((q.2.2 : ℝ) + 1) / (K : ℝ) := by
          push_cast; field_simp
        rwa [hrew] at h1
      · simp
    have htri : |(roundEst q : ℝ) - (2 : ℝ) ^ m * DiamondCapacity D| ≤ 1 := by
      calc |(roundEst q : ℝ) - (2 : ℝ) ^ m * DiamondCapacity D|
          = |((roundEst q : ℝ) - u / (K : ℝ)) +
              (u / (K : ℝ) - (2 : ℝ) ^ m * DiamondCapacity D)| := by ring_nf
        _ ≤ |(roundEst q : ℝ) - u / (K : ℝ)| +
              |u / (K : ℝ) - (2 : ℝ) ^ m * DiamondCapacity D| := abs_add_le _ _
        _ ≤ 1 / 2 + 1 / 2 := add_le_add hround hdivK
        _ = 1 := by norm_num
    have hrew2 : (roundEst q : ℝ) / (2 : ℝ) ^ m - DiamondCapacity D =
        ((roundEst q : ℝ) - (2 : ℝ) ^ m * DiamondCapacity D) / (2 : ℝ) ^ m := by
      field_simp
    rw [hrew2, abs_div, abs_of_pos h2m_r]
    exact div_le_div_of_nonneg_right htri h2m_r.le

/-- **Parallel-copy invariance of cut-bound feasibility (`DiamondCutFeasible`)**:
for any `k > 0`, the `k`-copy product diamond `diamondPow D k` attains its relay
cut bound `(k * c1) + (k * c2)` if and only if `D` attains `c1 + c2`. -/
theorem diamondPow_cutFeasible_iff (D : PrimitiveDiamondNet) (k : ℕ) (hk : 0 < k) :
    DiamondCutFeasible (diamondPow D k) ↔ DiamondCutFeasible D := by
  rw [DiamondCutFeasible, DiamondCutFeasible,
    ← diamond_saturated_iff_achievable, ← diamond_saturated_iff_achievable,
    diamondCapacity_pow D k hk]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hsum : ((diamondPow D k).c1 : ℝ) + ((diamondPow D k).c2 : ℝ) =
      (k : ℝ) * ((D.c1 : ℝ) + (D.c2 : ℝ)) := by
    simp only [diamondPow, Rat.cast_mul, Rat.cast_natCast]
    ring
  rw [hsum]
  exact mul_right_inj' hk_ne

/-- A primitive diamond network has equal relay-to-destination link budgets (`c1 = c2`). -/
def IsEqualLinkDiamond (D : PrimitiveDiamondNet) : Prop :=
  D.c1 = D.c2

/-- Parallel-copy amplification `diamondPow D k` preserves equal relay link budgets. -/
theorem diamondPow_preserves_equalLinks (D : PrimitiveDiamondNet) (k : ℕ)
    (hD : IsEqualLinkDiamond D) : IsEqualLinkDiamond (diamondPow D k) := by
  simp only [IsEqualLinkDiamond, diamondPow]
  rw [hD]

/-- Clearing rational link-budget denominators via `diamondPow D (c1.den * c2.den)`
simultaneously preserves product-form first hops, preserves equal link budgets, and
produces integer link budgets. -/
theorem diamondPow_clearDenom_isEqualLink_product_intBudget (D : PrimitiveDiamondNet)
    (hP : IsProductDiamond D) (hE : IsEqualLinkDiamond D) :
    IsProductDiamond (diamondPow D (D.c1.den * D.c2.den)) ∧
      IsIntBudgetDiamond (diamondPow D (D.c1.den * D.c2.den)) ∧
      IsEqualLinkDiamond (diamondPow D (D.c1.den * D.c2.den)) :=
  ⟨diamondPow_preserves_product D _ hP,
   diamondPow_clearDenom_isIntBudget D,
   diamondPow_preserves_equalLinks D _ hE⟩

/-- Partial-recursive rational-to-integer budget reduction restricted to equal-link product
diamonds: any `Partrec₂` dyadic estimator halting and accurate solely on equal-link
integer-budget product diamonds lifts via `rawDiamondClearDenom` to all rational-budget
equal-link product diamonds. -/
theorem partrec_diamondOracle_on_equalLinkProducts_of_intBudgetEqualLinkProducts
    {f : RawDiamond → ℕ →. ℕ} (hf : Partrec₂ f)
    (hfspec : ∀ D : PrimitiveDiamondNet, IsProductDiamond D → IsIntBudgetDiamond D →
      IsEqualLinkDiamond D → ∀ p : ℕ,
      ∃ a ∈ f D.toRaw p, |(a : ℝ) / (2 : ℝ) ^ p - DiamondCapacity D| ≤ (1 : ℝ) / (2 : ℝ) ^ p) :
    ∃ g : RawDiamond → ℕ →. ℕ, Partrec₂ g ∧
      ∀ D : PrimitiveDiamondNet, IsProductDiamond D → IsEqualLinkDiamond D → ∀ p : ℕ,
        ∃ x ∈ g D.toRaw p, |(x : ℝ) / (2 : ℝ) ^ p - DiamondCapacity D| ≤ (1 : ℝ) / (2 : ℝ) ^ p := by
  let post : RawDiamond → ℕ → ℕ := fun raw a =>
    let M := clearDenomFactor raw
    (2 * a + 2 * M) / (2 * (2 * M))
  let g : RawDiamond → ℕ →. ℕ := fun raw p =>
    (f (rawDiamondClearDenom raw) (p + 1)).map (post raw)
  have hg_pr : Partrec₂ g := by
    have hcall : Partrec (fun t : RawDiamond × ℕ => f (rawDiamondClearDenom t.1) (t.2 + 1)) :=
      hf.comp (computable_rawDiamondClearDenom.comp Computable.fst)
        (Primrec.succ.to_comp.comp Computable.snd)
    have hpost : Computable₂ (fun (t : RawDiamond × ℕ) (a : ℕ) => post t.1 a) := by
      have hM : Computable (fun s : (RawDiamond × ℕ) × ℕ => clearDenomFactor s.1.1) :=
        primrec_clearDenomFactor.to_comp.comp (Computable.fst.comp Computable.fst)
      have ha : Computable (fun s : (RawDiamond × ℕ) × ℕ => s.2) := Computable.snd
      have h2M := Primrec.nat_mul.to_comp.comp (Computable.const 2) hM
      have hnum := Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 2) ha) h2M
      have hden := Primrec.nat_mul.to_comp.comp (Computable.const 2) h2M
      exact (Primrec.nat_div.to_comp.comp hnum hden).to₂
    exact Partrec.of_eq (Partrec.map hcall hpost) fun ⟨_, _⟩ => rfl
  refine ⟨g, hg_pr, fun D hDprod hDeq p => ?_⟩
  set M : ℕ := D.c1.den * D.c2.den
  have hM_pos : 0 < M := Nat.mul_pos D.c1.den_pos D.c2.den_pos
  have hM_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
  have h2p_r : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  set D' := diamondPow D M
  obtain ⟨hD'prod, hD'int, hD'eq⟩ :=
    diamondPow_clearDenom_isEqualLink_product_intBudget D hDprod hDeq
  obtain ⟨a, ha_mem, ha_err⟩ := hfspec D' hD'prod hD'int hD'eq (p + 1)
  rw [diamondCapacity_pow D M hM_pos] at ha_err
  refine ⟨post D.toRaw a, ?_, ?_⟩
  · dsimp only [g]
    rw [rawDiamondClearDenom_toRaw]
    exact Part.mem_map (post D.toRaw) ha_mem
  · have hdivM : |(a : ℝ) / ((2 * M : ℕ) : ℝ) / (2 : ℝ) ^ p - DiamondCapacity D| ≤
        (1 : ℝ) / (2 : ℝ) ^ (p + 1) := by
      have hrew : (a : ℝ) / ((2 * M : ℕ) : ℝ) / (2 : ℝ) ^ p - DiamondCapacity D =
          ((a : ℝ) / (2 : ℝ) ^ (p + 1) - (M : ℝ) * DiamondCapacity D) / (M : ℝ) := by
        push_cast [pow_succ]; field_simp [hM_r.ne', h2p_r.ne']
      rw [hrew, abs_div, abs_of_pos hM_r, div_le_iff₀ hM_r]
      calc |(a : ℝ) / (2 : ℝ) ^ (p + 1) - (M : ℝ) * DiamondCapacity D|
          ≤ (1 : ℝ) / (2 : ℝ) ^ (p + 1) := ha_err
        _ = (1 : ℝ) / (2 : ℝ) ^ (p + 1) * 1 := (mul_one _).symm
        _ ≤ (1 : ℝ) / (2 : ℝ) ^ (p + 1) * (M : ℝ) :=
            mul_le_mul_of_nonneg_left hM_ge1 (by positivity)
    have hpost_eq : post D.toRaw a = (2 * a + 2 * M) / (2 * (2 * M)) := by
      simp only [post, clearDenomFactor_toRaw, M]
    have hround : |(post D.toRaw a : ℝ) / (2 : ℝ) ^ p -
        (a : ℝ) / ((2 * M : ℕ) : ℝ) / (2 : ℝ) ^ p| ≤ (1 : ℝ) / (2 : ℝ) ^ (p + 1) := by
      rw [hpost_eq]
      have h1 := abs_roundDiv_sub_le' a (2 * M) (Nat.mul_pos (by decide) hM_pos)
      have hrew : ((2 * a + 2 * M) / (2 * (2 * M)) : ℕ) / (2 : ℝ) ^ p -
          (a : ℝ) / ((2 * M : ℕ) : ℝ) / (2 : ℝ) ^ p =
          (((2 * a + 2 * M) / (2 * (2 * M)) : ℕ) - (a : ℝ) / ((2 * M : ℕ) : ℝ)) / (2 : ℝ) ^ p := by
        rw [sub_div]
      rw [hrew, abs_div, abs_of_pos h2p_r]
      calc |(((2 * a + 2 * M) / (2 * (2 * M)) : ℕ) : ℝ) - (a : ℝ) / ((2 * M : ℕ) : ℝ)| /
              (2 : ℝ) ^ p
          ≤ (1 / 2) / (2 : ℝ) ^ p := div_le_div_of_nonneg_right h1 h2p_r.le
        _ = (1 : ℝ) / (2 : ℝ) ^ (p + 1) := by rw [pow_succ]; ring
    calc |(post D.toRaw a : ℝ) / (2 : ℝ) ^ p - DiamondCapacity D|
        = |((post D.toRaw a : ℝ) / (2 : ℝ) ^ p -
              (a : ℝ) / ((2 * M : ℕ) : ℝ) / (2 : ℝ) ^ p) +
            ((a : ℝ) / ((2 * M : ℕ) : ℝ) / (2 : ℝ) ^ p - DiamondCapacity D)| := by ring_nf
      _ ≤ |(post D.toRaw a : ℝ) / (2 : ℝ) ^ p -
              (a : ℝ) / ((2 * M : ℕ) : ℝ) / (2 : ℝ) ^ p| +
            |(a : ℝ) / ((2 * M : ℕ) : ℝ) / (2 : ℝ) ^ p - DiamondCapacity D| := abs_add_le _ _
      _ ≤ (1 : ℝ) / (2 : ℝ) ^ (p + 1) + (1 : ℝ) / (2 : ℝ) ^ (p + 1) := add_le_add hround hdivM
      _ = (1 : ℝ) / (2 : ℝ) ^ p := by rw [pow_succ]; ring

/-- Partial-recursive fixed-error amplification restricted to equal-link integer-budget
product diamonds: any `Partrec` fixed-error (`ε > 0`) estimator halting and accurate solely
on `IsProductDiamond D ∧ IsIntBudgetDiamond D ∧ IsEqualLinkDiamond D` amplifies via
`diamondPow` and `rawDiamondClearDenom` into a `Partrec₂` dyadic oracle halting on all
rational-budget equal-link product diamonds. -/
theorem partrec_diamondOracle_on_equalLinkProducts_of_fixedError_intBudgetEqualLinkProducts
    {ε : ℝ} (_hε : 0 < ε)
    {f : RawDiamond →. RawEstimate} (hf : Partrec f)
    (hfspec : ∀ D : PrimitiveDiamondNet, IsProductDiamond D → IsIntBudgetDiamond D →
      IsEqualLinkDiamond D → ∃ q ∈ f D.toRaw, |estimateValue q - DiamondCapacity D| ≤ ε) :
    ∃ g : RawDiamond → ℕ →. ℕ, Partrec₂ g ∧
      ∀ D : PrimitiveDiamondNet, IsProductDiamond D → IsEqualLinkDiamond D → ∀ p : ℕ,
        ∃ x ∈ g D.toRaw p, |(x : ℝ) / (2 : ℝ) ^ p - DiamondCapacity D| ≤ (1 : ℝ) / (2 : ℝ) ^ p := by
  set K : ℕ := Nat.ceil (2 * ε) + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  have hK_ge : 2 * ε ≤ (K : ℝ) := by
    have := Nat.le_ceil (2 * ε)
    push_cast [K]; linarith
  let roundEst : RawEstimate → ℕ := fun q =>
    if q.1 then 0 else (2 * q.2.1 + K * (q.2.2 + 1)) / (2 * (K * (q.2.2 + 1)))
  have hround_c : Computable roundEst := by
    have hq1 : Computable (fun q : RawEstimate => q.1) := Computable.fst
    have hqa : Computable (fun q : RawEstimate => q.2.1) := Computable.fst.comp Computable.snd
    have hqb : Computable (fun q : RawEstimate => q.2.2 + 1) :=
      Primrec.succ.to_comp.comp (Computable.snd.comp Computable.snd)
    have hKb := Primrec.nat_mul.to_comp.comp (Computable.const K) hqb
    have hnum_c := Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) hqa) hKb
    have hden_c := Primrec.nat_mul.to_comp.comp (Computable.const 2) hKb
    have hdiv_c := Primrec.nat_div.to_comp.comp hnum_c hden_c
    have hite := Computable.cond hq1 (Computable.const 0) hdiv_c
    exact Computable.of_eq hite fun q => by
      dsimp only [roundEst]
      cases hsign : q.1 <;> simp
  let h : RawDiamond → ℕ →. ℕ := fun raw m =>
    (f (rawDiamondPow raw (K * 2 ^ m))).map roundEst
  have hh_pr : Partrec₂ h := by
    have hk2 : Computable (fun p : RawDiamond × ℕ => K * 2 ^ p.2) :=
      Primrec.nat_mul.to_comp.comp (Computable.const K)
        (primrec_nat_pow.to_comp.comp (Computable.const 2) Computable.snd)
    have hcall : Partrec (fun p : RawDiamond × ℕ => f (rawDiamondPow p.1 (K * 2 ^ p.2))) :=
      hf.comp (computable₂_rawDiamondPow.comp Computable.fst hk2)
    have hpost : Computable₂ (fun (_ : RawDiamond × ℕ) (q : RawEstimate) => roundEst q) :=
      (hround_c.comp Computable.snd).to₂
    exact Partrec.of_eq (Partrec.map hcall hpost) fun ⟨_, _⟩ => rfl
  refine partrec_diamondOracle_on_equalLinkProducts_of_intBudgetEqualLinkProducts hh_pr
    fun D hDprod hDint hDeq m => ?_
  have hk_pos : 0 < K * 2 ^ m := Nat.mul_pos hK_pos (by positivity)
  have hraw_eq := rawDiamondPow_toRaw D (K * 2 ^ m)
  have hcap_eq := diamondCapacity_pow D (K * 2 ^ m) hk_pos
  obtain ⟨q, hq_mem, hq_err⟩ := hfspec (diamondPow D (K * 2 ^ m))
    (diamondPow_preserves_product D _ hDprod) (diamondPow_preserves_intBudgets D _ hDint)
    (diamondPow_preserves_equalLinks D _ hDeq)
  rw [hcap_eq] at hq_err
  refine ⟨roundEst q, ?_, ?_⟩
  · dsimp only [h]
    rw [hraw_eq]
    exact Part.mem_map roundEst hq_mem
  · have hclamp := clamped_estimate_error' q
      (mul_nonneg (Nat.cast_nonneg _) (diamondCapacity_nonneg D)) hq_err
    set u : ℝ := if q.1 then 0 else (q.2.1 : ℝ) / ((q.2.2 : ℝ) + 1)
    have hK_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
    have h2m_r : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hdivK : |u / (K : ℝ) - (2 : ℝ) ^ m * DiamondCapacity D| ≤ 1 / 2 := by
      have heq : u / (K : ℝ) - (2 : ℝ) ^ m * DiamondCapacity D =
          (u - ((K * 2 ^ m : ℕ) : ℝ) * DiamondCapacity D) / (K : ℝ) := by
        push_cast; field_simp
      rw [heq, abs_div, abs_of_pos hK_r, div_le_iff₀ hK_r]
      linarith
    have hround : |(roundEst q : ℝ) - u / (K : ℝ)| ≤ 1 / 2 := by
      dsimp only [roundEst, u]
      cases hsign : q.1
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hKb_pos : 0 < K * (q.2.2 + 1) := Nat.mul_pos hK_pos (Nat.succ_pos _)
        have h1 := abs_roundDiv_sub_le' q.2.1 (K * (q.2.2 + 1)) hKb_pos
        have hrew : (q.2.1 : ℝ) / ((K * (q.2.2 + 1) : ℕ) : ℝ) =
            (q.2.1 : ℝ) / ((q.2.2 : ℝ) + 1) / (K : ℝ) := by
          push_cast; field_simp
        rwa [hrew] at h1
      · simp
    have htri : |(roundEst q : ℝ) - (2 : ℝ) ^ m * DiamondCapacity D| ≤ 1 := by
      calc |(roundEst q : ℝ) - (2 : ℝ) ^ m * DiamondCapacity D|
          = |((roundEst q : ℝ) - u / (K : ℝ)) +
              (u / (K : ℝ) - (2 : ℝ) ^ m * DiamondCapacity D)| := by ring_nf
        _ ≤ |(roundEst q : ℝ) - u / (K : ℝ)| +
              |u / (K : ℝ) - (2 : ℝ) ^ m * DiamondCapacity D| := abs_add_le _ _
        _ ≤ 1 / 2 + 1 / 2 := add_le_add hround hdivK
        _ = 1 := by norm_num
    have hrew2 : (roundEst q : ℝ) / (2 : ℝ) ^ m - DiamondCapacity D =
        ((roundEst q : ℝ) - (2 : ℝ) ^ m * DiamondCapacity D) / (2 : ℝ) ^ m := by
      field_simp
    rw [hrew2, abs_div, abs_of_pos h2m_r]
    exact div_le_div_of_nonneg_right htri h2m_r.le

/-- **Parallel-copy scaling of `DyadicGapTest` on `diamondPow`**: for `0 < b`, any dyadic gap
test for `DiamondCapacity (diamondPow D b)` directly yields one for `DiamondCapacity D`. -/
theorem diamondPow_dyadicGapTest (D : PrimitiveDiamondNet) {b : ℕ} (hb : 0 < b)
    {d : ℕ × ℕ →. Bool} (hd : DyadicGapTest d (DiamondCapacity (diamondPow D b))) :
    DyadicGapTest (fun t => d (b * t.1, t.2)) (DiamondCapacity D) :=
  dyadicGapTest_of_mul_pos hb ((diamondCapacity_pow D b hb) ▸ hd)

/-- A primitive diamond network has strictly positive dyadic first-hop transition
probabilities on a common power-of-`2` denominator `2^k` (matching `Diamond.PositiveDyadic.joint`). -/
def IsPositiveDyadicDiamond (D : PrimitiveDiamondNet) : Prop :=
  ∃ k : ℕ, ∀ x y z, ∃ m : ℕ, 0 < m ∧ D.W x y z = (m : ℚ) / (2 : ℚ) ^ k

/-- Parallel-copy amplification `diamondPow D r` preserves strictly positive dyadic
first-hop transition probabilities (multiplying the common exponent `k` by `r`). -/
theorem diamondPow_preserves_positiveDyadic (D : PrimitiveDiamondNet) (r : ℕ)
    (hD : IsPositiveDyadicDiamond D) : IsPositiveDyadicDiamond (diamondPow D r) := by
  rcases hD with ⟨k, hk⟩
  refine ⟨k * r, fun x y z => ?_⟩
  choose m hm_pos hm_eq using fun i : Fin r =>
    hk (digitsEquiv D.a r D.a_pos x i) (digitsEquiv D.b r D.b_pos y i)
      (digitsEquiv D.c r D.c_pos z i)
  refine ⟨∏ i : Fin r, m i, Finset.prod_pos fun i _ => hm_pos i, ?_⟩
  change (∏ i : Fin r, D.W _ _ _) = ((∏ i : Fin r, m i : ℕ) : ℚ) / (2 : ℚ) ^ (k * r)
  simp_rw [hm_eq]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul, Nat.cast_prod]

/-- Clearing rational link-budget denominators via `diamondPow D (c1.den * c2.den)`
simultaneously preserves product-form first hops, equal link budgets, and strictly positive
dyadic transition probabilities, while producing integer link budgets. -/
theorem diamondPow_clearDenom_isPositiveDyadic_equalLink_product_intBudget
    (D : PrimitiveDiamondNet)
    (hP : IsProductDiamond D) (hE : IsEqualLinkDiamond D) (hPos : IsPositiveDyadicDiamond D) :
    IsProductDiamond (diamondPow D (D.c1.den * D.c2.den)) ∧
      IsIntBudgetDiamond (diamondPow D (D.c1.den * D.c2.den)) ∧
      IsEqualLinkDiamond (diamondPow D (D.c1.den * D.c2.den)) ∧
      IsPositiveDyadicDiamond (diamondPow D (D.c1.den * D.c2.den)) :=
  ⟨diamondPow_preserves_product D _ hP,
   diamondPow_clearDenom_isIntBudget D,
   diamondPow_preserves_equalLinks D _ hE,
   diamondPow_preserves_positiveDyadic D _ hPos⟩

/-- Partial-recursive rational-to-integer budget reduction restricted to positive-dyadic
equal-link product diamonds: any `Partrec₂` dyadic estimator halting and accurate solely on
positive-dyadic equal-link integer-budget product diamonds lifts via `rawDiamondClearDenom`
to all rational-budget positive-dyadic equal-link product diamonds. -/
theorem partrec_diamondOracle_on_positiveDyadicEqualLinkProducts_of_intBudget
    {f : RawDiamond → ℕ →. ℕ} (hf : Partrec₂ f)
    (hfspec : ∀ D : PrimitiveDiamondNet, IsProductDiamond D → IsIntBudgetDiamond D →
      IsEqualLinkDiamond D → IsPositiveDyadicDiamond D → ∀ p : ℕ,
      ∃ a ∈ f D.toRaw p, |(a : ℝ) / (2 : ℝ) ^ p - DiamondCapacity D| ≤ (1 : ℝ) / (2 : ℝ) ^ p) :
    ∃ g : RawDiamond → ℕ →. ℕ, Partrec₂ g ∧
      ∀ D : PrimitiveDiamondNet, IsProductDiamond D → IsEqualLinkDiamond D →
        IsPositiveDyadicDiamond D → ∀ p : ℕ,
        ∃ x ∈ g D.toRaw p, |(x : ℝ) / (2 : ℝ) ^ p - DiamondCapacity D| ≤ (1 : ℝ) / (2 : ℝ) ^ p := by
  let post : RawDiamond → ℕ → ℕ := fun raw a =>
    let M := clearDenomFactor raw
    (2 * a + 2 * M) / (2 * (2 * M))
  let g : RawDiamond → ℕ →. ℕ := fun raw p =>
    (f (rawDiamondClearDenom raw) (p + 1)).map (post raw)
  have hg_pr : Partrec₂ g := by
    have hcall : Partrec (fun t : RawDiamond × ℕ => f (rawDiamondClearDenom t.1) (t.2 + 1)) :=
      hf.comp (computable_rawDiamondClearDenom.comp Computable.fst)
        (Primrec.succ.to_comp.comp Computable.snd)
    have hpost : Computable₂ (fun (t : RawDiamond × ℕ) (a : ℕ) => post t.1 a) := by
      have hM : Computable (fun s : (RawDiamond × ℕ) × ℕ => clearDenomFactor s.1.1) :=
        primrec_clearDenomFactor.to_comp.comp (Computable.fst.comp Computable.fst)
      have ha : Computable (fun s : (RawDiamond × ℕ) × ℕ => s.2) := Computable.snd
      have h2M := Primrec.nat_mul.to_comp.comp (Computable.const 2) hM
      have hnum := Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 2) ha) h2M
      have hden := Primrec.nat_mul.to_comp.comp (Computable.const 2) h2M
      exact (Primrec.nat_div.to_comp.comp hnum hden).to₂
    exact Partrec.of_eq (Partrec.map hcall hpost) fun ⟨_, _⟩ => rfl
  refine ⟨g, hg_pr, fun D hDprod hDeq hDpos p => ?_⟩
  set M : ℕ := D.c1.den * D.c2.den
  have hM_pos : 0 < M := Nat.mul_pos D.c1.den_pos D.c2.den_pos
  have hM_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
  have h2p_r : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  set D' := diamondPow D M
  obtain ⟨hD'prod, hD'int, hD'eq, hD'pos⟩ :=
    diamondPow_clearDenom_isPositiveDyadic_equalLink_product_intBudget D hDprod hDeq hDpos
  obtain ⟨a, ha_mem, ha_err⟩ := hfspec D' hD'prod hD'int hD'eq hD'pos (p + 1)
  rw [diamondCapacity_pow D M hM_pos] at ha_err
  refine ⟨post D.toRaw a, ?_, ?_⟩
  · dsimp only [g]
    rw [rawDiamondClearDenom_toRaw]
    exact Part.mem_map (post D.toRaw) ha_mem
  · have hdivM : |(a : ℝ) / ((2 * M : ℕ) : ℝ) / (2 : ℝ) ^ p - DiamondCapacity D| ≤
        (1 : ℝ) / (2 : ℝ) ^ (p + 1) := by
      have hrew : (a : ℝ) / ((2 * M : ℕ) : ℝ) / (2 : ℝ) ^ p - DiamondCapacity D =
          ((a : ℝ) / (2 : ℝ) ^ (p + 1) - (M : ℝ) * DiamondCapacity D) / (M : ℝ) := by
        push_cast [pow_succ]; field_simp [hM_r.ne', h2p_r.ne']
      rw [hrew, abs_div, abs_of_pos hM_r, div_le_iff₀ hM_r]
      calc |(a : ℝ) / (2 : ℝ) ^ (p + 1) - (M : ℝ) * DiamondCapacity D|
          ≤ (1 : ℝ) / (2 : ℝ) ^ (p + 1) := ha_err
        _ = (1 : ℝ) / (2 : ℝ) ^ (p + 1) * 1 := (mul_one _).symm
        _ ≤ (1 : ℝ) / (2 : ℝ) ^ (p + 1) * (M : ℝ) :=
            mul_le_mul_of_nonneg_left hM_ge1 (by positivity)
    have hpost_eq : post D.toRaw a = (2 * a + 2 * M) / (2 * (2 * M)) := by
      simp only [post, clearDenomFactor_toRaw, M]
    have hround : |(post D.toRaw a : ℝ) / (2 : ℝ) ^ p -
        (a : ℝ) / ((2 * M : ℕ) : ℝ) / (2 : ℝ) ^ p| ≤ (1 : ℝ) / (2 : ℝ) ^ (p + 1) := by
      rw [hpost_eq]
      have h1 := abs_roundDiv_sub_le' a (2 * M) (Nat.mul_pos (by decide) hM_pos)
      have hrew : ((2 * a + 2 * M) / (2 * (2 * M)) : ℕ) / (2 : ℝ) ^ p -
          (a : ℝ) / ((2 * M : ℕ) : ℝ) / (2 : ℝ) ^ p =
          (((2 * a + 2 * M) / (2 * (2 * M)) : ℕ) - (a : ℝ) / ((2 * M : ℕ) : ℝ)) / (2 : ℝ) ^ p := by
        rw [sub_div]
      rw [hrew, abs_div, abs_of_pos h2p_r]
      calc |(((2 * a + 2 * M) / (2 * (2 * M)) : ℕ) : ℝ) - (a : ℝ) / ((2 * M : ℕ) : ℝ)| /
              (2 : ℝ) ^ p
          ≤ (1 / 2) / (2 : ℝ) ^ p := div_le_div_of_nonneg_right h1 h2p_r.le
        _ = (1 : ℝ) / (2 : ℝ) ^ (p + 1) := by rw [pow_succ]; ring
    calc |(post D.toRaw a : ℝ) / (2 : ℝ) ^ p - DiamondCapacity D|
        = |((post D.toRaw a : ℝ) / (2 : ℝ) ^ p -
              (a : ℝ) / ((2 * M : ℕ) : ℝ) / (2 : ℝ) ^ p) +
            ((a : ℝ) / ((2 * M : ℕ) : ℝ) / (2 : ℝ) ^ p - DiamondCapacity D)| := by ring_nf
      _ ≤ |(post D.toRaw a : ℝ) / (2 : ℝ) ^ p -
              (a : ℝ) / ((2 * M : ℕ) : ℝ) / (2 : ℝ) ^ p| +
            |(a : ℝ) / ((2 * M : ℕ) : ℝ) / (2 : ℝ) ^ p - DiamondCapacity D| := abs_add_le _ _
      _ ≤ (1 : ℝ) / (2 : ℝ) ^ (p + 1) + (1 : ℝ) / (2 : ℝ) ^ (p + 1) := add_le_add hround hdivM
      _ = (1 : ℝ) / (2 : ℝ) ^ p := by rw [pow_succ]; ring

/-- Partial-recursive fixed-error amplification restricted to positive-dyadic equal-link
integer-budget product diamonds: any `Partrec` fixed-error (`ε > 0`) estimator halting and
accurate solely on `IsProductDiamond D ∧ IsIntBudgetDiamond D ∧ IsEqualLinkDiamond D ∧
IsPositiveDyadicDiamond D` amplifies via `diamondPow` and `rawDiamondClearDenom` into a
`Partrec₂` dyadic oracle halting on all rational-budget positive-dyadic equal-link product
diamonds. -/
theorem partrec_diamondOracle_on_positiveDyadicEqualLinkProducts_of_fixedError
    {ε : ℝ} (_hε : 0 < ε)
    {f : RawDiamond →. RawEstimate} (hf : Partrec f)
    (hfspec : ∀ D : PrimitiveDiamondNet, IsProductDiamond D → IsIntBudgetDiamond D →
      IsEqualLinkDiamond D → IsPositiveDyadicDiamond D →
      ∃ q ∈ f D.toRaw, |estimateValue q - DiamondCapacity D| ≤ ε) :
    ∃ g : RawDiamond → ℕ →. ℕ, Partrec₂ g ∧
      ∀ D : PrimitiveDiamondNet, IsProductDiamond D → IsEqualLinkDiamond D →
        IsPositiveDyadicDiamond D → ∀ p : ℕ,
        ∃ x ∈ g D.toRaw p, |(x : ℝ) / (2 : ℝ) ^ p - DiamondCapacity D| ≤ (1 : ℝ) / (2 : ℝ) ^ p := by
  set K : ℕ := Nat.ceil (2 * ε) + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  have hK_ge : 2 * ε ≤ (K : ℝ) := by
    have := Nat.le_ceil (2 * ε)
    push_cast [K]; linarith
  let roundEst : RawEstimate → ℕ := fun q =>
    if q.1 then 0 else (2 * q.2.1 + K * (q.2.2 + 1)) / (2 * (K * (q.2.2 + 1)))
  have hround_c : Computable roundEst := by
    have hq1 : Computable (fun q : RawEstimate => q.1) := Computable.fst
    have hqa : Computable (fun q : RawEstimate => q.2.1) := Computable.fst.comp Computable.snd
    have hqb : Computable (fun q : RawEstimate => q.2.2 + 1) :=
      Primrec.succ.to_comp.comp (Computable.snd.comp Computable.snd)
    have hKb := Primrec.nat_mul.to_comp.comp (Computable.const K) hqb
    have hnum_c := Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) hqa) hKb
    have hden_c := Primrec.nat_mul.to_comp.comp (Computable.const 2) hKb
    have hdiv_c := Primrec.nat_div.to_comp.comp hnum_c hden_c
    have hite := Computable.cond hq1 (Computable.const 0) hdiv_c
    exact Computable.of_eq hite fun q => by
      dsimp only [roundEst]
      cases hsign : q.1 <;> simp
  let h : RawDiamond → ℕ →. ℕ := fun raw m =>
    (f (rawDiamondPow raw (K * 2 ^ m))).map roundEst
  have hh_pr : Partrec₂ h := by
    have hk2 : Computable (fun p : RawDiamond × ℕ => K * 2 ^ p.2) :=
      Primrec.nat_mul.to_comp.comp (Computable.const K)
        (primrec_nat_pow.to_comp.comp (Computable.const 2) Computable.snd)
    have hcall : Partrec (fun p : RawDiamond × ℕ => f (rawDiamondPow p.1 (K * 2 ^ p.2))) :=
      hf.comp (computable₂_rawDiamondPow.comp Computable.fst hk2)
    have hpost : Computable₂ (fun (_ : RawDiamond × ℕ) (q : RawEstimate) => roundEst q) :=
      (hround_c.comp Computable.snd).to₂
    exact Partrec.of_eq (Partrec.map hcall hpost) fun ⟨_, _⟩ => rfl
  refine partrec_diamondOracle_on_positiveDyadicEqualLinkProducts_of_intBudget hh_pr
    fun D hDprod hDint hDeq hDpos m => ?_
  have hk_pos : 0 < K * 2 ^ m := Nat.mul_pos hK_pos (by positivity)
  have hraw_eq := rawDiamondPow_toRaw D (K * 2 ^ m)
  have hcap_eq := diamondCapacity_pow D (K * 2 ^ m) hk_pos
  obtain ⟨q, hq_mem, hq_err⟩ := hfspec (diamondPow D (K * 2 ^ m))
    (diamondPow_preserves_product D _ hDprod) (diamondPow_preserves_intBudgets D _ hDint)
    (diamondPow_preserves_equalLinks D _ hDeq) (diamondPow_preserves_positiveDyadic D _ hDpos)
  rw [hcap_eq] at hq_err
  refine ⟨roundEst q, ?_, ?_⟩
  · dsimp only [h]
    rw [hraw_eq]
    exact Part.mem_map roundEst hq_mem
  · have hclamp := clamped_estimate_error' q
      (mul_nonneg (Nat.cast_nonneg _) (diamondCapacity_nonneg D)) hq_err
    set u : ℝ := if q.1 then 0 else (q.2.1 : ℝ) / ((q.2.2 : ℝ) + 1)
    have hK_r : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK_pos
    have h2m_r : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hdivK : |u / (K : ℝ) - (2 : ℝ) ^ m * DiamondCapacity D| ≤ 1 / 2 := by
      have heq : u / (K : ℝ) - (2 : ℝ) ^ m * DiamondCapacity D =
          (u - ((K * 2 ^ m : ℕ) : ℝ) * DiamondCapacity D) / (K : ℝ) := by
        push_cast; field_simp
      rw [heq, abs_div, abs_of_pos hK_r, div_le_iff₀ hK_r]
      linarith
    have hround : |(roundEst q : ℝ) - u / (K : ℝ)| ≤ 1 / 2 := by
      dsimp only [roundEst, u]
      cases hsign : q.1
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hKb_pos : 0 < K * (q.2.2 + 1) := Nat.mul_pos hK_pos (Nat.succ_pos _)
        have h1 := abs_roundDiv_sub_le' q.2.1 (K * (q.2.2 + 1)) hKb_pos
        have hrew : (q.2.1 : ℝ) / ((K * (q.2.2 + 1) : ℕ) : ℝ) =
            (q.2.1 : ℝ) / ((q.2.2 : ℝ) + 1) / (K : ℝ) := by
          push_cast; field_simp
        rwa [hrew] at h1
      · simp
    have htri : |(roundEst q : ℝ) - (2 : ℝ) ^ m * DiamondCapacity D| ≤ 1 := by
      calc |(roundEst q : ℝ) - (2 : ℝ) ^ m * DiamondCapacity D|
          = |((roundEst q : ℝ) - u / (K : ℝ)) +
              (u / (K : ℝ) - (2 : ℝ) ^ m * DiamondCapacity D)| := by ring_nf
        _ ≤ |(roundEst q : ℝ) - u / (K : ℝ)| +
              |u / (K : ℝ) - (2 : ℝ) ^ m * DiamondCapacity D| := abs_add_le _ _
        _ ≤ 1 / 2 + 1 / 2 := add_le_add hround hdivK
        _ = 1 := by norm_num
    have hrew2 : (roundEst q : ℝ) / (2 : ℝ) ^ m - DiamondCapacity D =
        ((roundEst q : ℝ) - (2 : ℝ) ^ m * DiamondCapacity D) / (2 : ℝ) ^ m := by
      field_simp
    rw [hrew2, abs_div, abs_of_pos h2m_r]
    exact div_le_div_of_nonneg_right htri h2m_r.le

/-- Direct one-step rational-to-integer denominator clearing for `DyadicGapTest` on
positive-dyadic equal-link product diamonds (bridging `DyadicGapTest` with
`rawDiamondClearDenom` without passing through a full dyadic estimator). -/
theorem partrec_diamondGapTest_on_positiveDyadicEqualLinkProducts_of_intBudget
    {d : RawDiamond → ℕ × ℕ →. Bool} (hd : Partrec₂ d)
    (hdspec : ∀ D : PrimitiveDiamondNet, IsProductDiamond D → IsIntBudgetDiamond D →
      IsEqualLinkDiamond D → IsPositiveDyadicDiamond D →
      DyadicGapTest (d D.toRaw) (DiamondCapacity D)) :
    ∃ d' : RawDiamond → ℕ × ℕ →. Bool, Partrec₂ d' ∧
      ∀ D : PrimitiveDiamondNet, IsProductDiamond D → IsEqualLinkDiamond D →
        IsPositiveDyadicDiamond D →
        DyadicGapTest (d' D.toRaw) (DiamondCapacity D) := by
  let d' : RawDiamond → ℕ × ℕ →. Bool := fun raw t =>
    d (rawDiamondClearDenom raw) (clearDenomFactor raw * t.1, t.2)
  have hd'_pr : Partrec₂ d' := by
    have h1 : Computable (fun p : RawDiamond × ℕ × ℕ => rawDiamondClearDenom p.1) :=
      computable_rawDiamondClearDenom.comp Computable.fst
    have h2 : Computable (fun p : RawDiamond × ℕ × ℕ => (clearDenomFactor p.1 * p.2.1, p.2.2)) :=
      (Primrec.nat_mul.to_comp.comp
        (primrec_clearDenomFactor.to_comp.comp Computable.fst)
        (Computable.fst.comp Computable.snd)).pair (Computable.snd.comp Computable.snd)
    exact (hd.comp h1 h2).to₂
  refine ⟨d', hd'_pr, fun D hP hE hPos => ?_⟩
  set M : ℕ := D.c1.den * D.c2.den
  have hM_pos : 0 < M := Nat.mul_pos D.c1.den_pos D.c2.den_pos
  obtain ⟨hP', hI', hE', hPos'⟩ :=
    diamondPow_clearDenom_isPositiveDyadic_equalLink_product_intBudget D hP hE hPos
  have hgap := diamondPow_dyadicGapTest D hM_pos (hdspec (diamondPow D M) hP' hI' hE' hPos')
  simpa only [d', rawDiamondClearDenom_toRaw, clearDenomFactor_toRaw, M] using hgap

end DiamondAmplification

/-! ## Part 3: §6 Grid-Refinement Algorithm (`DiamondOracle → BroadcastSumOracle`) -/

section GridRefinement

/-- Product-form diamond network for a rational DMBC `W` and rational link budgets
`(c1, c2)`. Definitionally identical to `NetworkCoding.diamondOfDMBC` and
`NetworkCoding.productDiamond`. -/
def gridDiamondOfDMBC (W : K2.RationalDMBC) (c1 c2 : ℚ) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) :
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

/-- Primitive-recursive raw-table builder for `gridDiamondOfDMBC W (i / M) (j / M)`
with arbitrary rational link budgets `(i / M, j / M)`. -/
def rawGridDiamondOfRaw (raw : K2.RawDMBC) (c1 c2 : ℕ × ℕ) : RawDiamond :=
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
  ((a, b, c, table), K2.reduceFrac c1, K2.reduceFrac c2)

theorem primrec_rawGridDiamondOfRaw :
    Primrec (fun t : K2.RawDMBC × (ℕ × ℕ) × (ℕ × ℕ) =>
      rawGridDiamondOfRaw t.1 t.2.1 t.2.2) := by
  have ha : Primrec (fun t : K2.RawDMBC × (ℕ × ℕ) × (ℕ × ℕ) => t.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hb : Primrec (fun t : K2.RawDMBC × (ℕ × ℕ) × (ℕ × ℕ) => t.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hc : Primrec (fun t : K2.RawDMBC × (ℕ × ℕ) × (ℕ × ℕ) => t.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hlY : Primrec (fun t : K2.RawDMBC × (ℕ × ℕ) × (ℕ × ℕ) => t.1.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hlZ : Primrec (fun t : K2.RawDMBC × (ℕ × ℕ) × (ℕ × ℕ) => t.1.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hrange := Primrec.list_range.comp
    (Primrec.nat_mul.comp ha (Primrec.nat_mul.comp hb hc))
  have hstep : Primrec (fun p : (K2.RawDMBC × (ℕ × ℕ) × (ℕ × ℕ)) × ℕ =>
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
    have pfst : Primrec (fun p : (K2.RawDMBC × (ℕ × ℕ) × (ℕ × ℕ)) × ℕ => p.1) := Primrec.fst
    have pb := hb.comp pfst
    have pc := hc.comp pfst
    have plY := hlY.comp pfst
    have plZ := hlZ.comp pfst
    have pk : Primrec (fun p : (K2.RawDMBC × (ℕ × ℕ) × (ℕ × ℕ)) × ℕ => p.2) := Primrec.snd
    have pbc := Primrec.nat_mul.comp pb pc
    have px := Primrec.nat_div.comp pk pbc
    have pyz := Primrec.nat_mod.comp pk pbc
    have py := Primrec.nat_div.comp pyz pc
    have pz := Primrec.nat_mod.comp pyz pc
    have ppY := (Primrec.list_getD (0, 1)).comp plY
      (Primrec.nat_add.comp (Primrec.nat_mul.comp px pb) py)
    have ppZ := (Primrec.list_getD (0, 1)).comp plZ
      (Primrec.nat_add.comp (Primrec.nat_mul.comp px pc) pz)
    exact K2.primrec_reduceFrac.comp
      ((Primrec.nat_mul.comp (Primrec.fst.comp ppY) (Primrec.fst.comp ppZ)).pair
        (Primrec.nat_mul.comp (Primrec.snd.comp ppY) (Primrec.snd.comp ppZ)))
  have htable := Primrec.list_map hrange hstep.to₂
  have hsnd : Primrec (fun t : K2.RawDMBC × (ℕ × ℕ) × (ℕ × ℕ) => t.2) := Primrec.snd
  have hc1 := K2.primrec_reduceFrac.comp (Primrec.fst.comp hsnd)
  have hc2 := K2.primrec_reduceFrac.comp (Primrec.snd.comp hsnd)
  exact (ha.pair (hb.pair (hc.pair htable))).pair (hc1.pair hc2)

theorem rawGridDiamondOfRaw_toRaw (W : K2.RationalDMBC) (i j M : ℕ) (hM : 0 < M) :
    rawGridDiamondOfRaw W.toRaw (i, M) (j, M) =
      (gridDiamondOfDMBC W ((i : ℚ) / (M : ℚ)) ((j : ℚ) / (M : ℚ))
        (by positivity) (by positivity)).toRaw := by
  unfold rawGridDiamondOfRaw PrimitiveDiamondNet.toRaw gridDiamondOfDMBC
  simp only [K2.RationalDMBC.toRaw]
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))) (Prod.ext ?_ ?_)
  · apply List.ext_getElem (by simp)
    intro k hk1 hk2
    have hk : k < W.a * (W.b * W.c) := by simpa using hk1
    let kf : Fin (W.a * (W.b * W.c)) := ⟨k, hk⟩
    let xyz := finProdFinEquiv.symm kf
    let yz := finProdFinEquiv.symm xyz.2
    have hx_val : xyz.1.1 = k / (W.b * W.c) := by
      simp [xyz, finProdFinEquiv_symm_apply, Fin.divNat, kf]
    have hyz_val : xyz.2.1 = k % (W.b * W.c) := by
      simp [xyz, finProdFinEquiv_symm_apply, Fin.modNat, kf]
    have hy_val : yz.1.1 = (k % (W.b * W.c)) / W.c := by
      simp [yz, finProdFinEquiv_symm_apply, Fin.divNat, hyz_val]
    have hz_val : yz.2.1 = (k % (W.b * W.c)) % W.c := by
      simp [yz, finProdFinEquiv_symm_apply, Fin.modNat, hyz_val]
    have hidxY : (finProdFinEquiv (xyz.1, yz.1)).1 =
        (k / (W.b * W.c)) * W.b + (k % (W.b * W.c)) / W.c := by
      simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk, hx_val, hy_val]; ring
    have hidxZ : (finProdFinEquiv (xyz.1, yz.2)).1 =
        (k / (W.b * W.c)) * W.c + (k % (W.b * W.c)) % W.c := by
      simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk, hx_val, hz_val]; ring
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
    rw [K2.reduceFrac_eq_ratToPair _ _ (Nat.mul_pos hqY.1 hqZ.1)]
    have hprod : ((((K2.ratToPair (W.W_Y xyz.1 yz.1)).1 *
          (K2.ratToPair (W.W_Z xyz.1 yz.2)).1 : ℕ) : ℚ) /
        (((K2.ratToPair (W.W_Y xyz.1 yz.1)).2 *
          (K2.ratToPair (W.W_Z xyz.1 yz.2)).2 : ℕ) : ℚ)) =
        W.W_Y xyz.1 yz.1 * W.W_Z xyz.1 yz.2 := by
      push_cast
      rw [mul_div_mul_comm]
      have heqY : ((K2.ratToPair (W.W_Y xyz.1 yz.1)).1 : ℚ) /
          ((K2.ratToPair (W.W_Y xyz.1 yz.1)).2 : ℚ) = W.W_Y xyz.1 yz.1 :=
        nonnegRatPair_div (W.W_Y_nonneg _ _)
      have heqZ : ((K2.ratToPair (W.W_Z xyz.1 yz.2)).1 : ℚ) /
          ((K2.ratToPair (W.W_Z xyz.1 yz.2)).2 : ℚ) = W.W_Z xyz.1 yz.2 :=
        nonnegRatPair_div (W.W_Z_nonneg _ _)
      rw [heqY, heqZ]
    rw [hprod]; rfl
  · dsimp only; rw [K2.reduceFrac_eq_ratToPair _ _ hM]; rfl
  · dsimp only; rw [K2.reduceFrac_eq_ratToPair _ _ hM]; rfl

/-- Saturation characterization of the product-form primitive diamond network. -/
def DiamondSaturationProp : Prop :=
  ∀ (W : K2.RationalDMBC) (c1 c2 : ℚ) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2),
    DiamondCapacity (gridDiamondOfDMBC W c1 c2 hc1 hc2) = (c1 : ℝ) + (c2 : ℝ) ↔
      K2.InCapacityRegion W ((c1 : ℝ), (c2 : ℝ))

/-- A computable lower-bound certificate enumerator for `K2.SumCapacity W`
(Step 1 of `channel-bridges.md` §6: e.g. enumerating rational Marton trials or
finite-block broadcast codes). -/
def BroadcastLowerCertEnumerator (L : K2.RationalDMBC → ℕ → K2.RatRep) : Prop :=
  Computable₂ L ∧
  (∀ W s, 0 ≤ (L W s).toReal) ∧
  (∀ W s, (L W s).toReal ≤ K2.SumCapacity W) ∧
  (∀ W (r : ℝ), r < K2.SumCapacity W → ∃ s, r < (L W s).toReal)

private lemma logb_two_le_nat (n : ℕ) (hn : 0 < n) : Real.logb 2 (n : ℝ) ≤ (n : ℝ) := by
  have hlt : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
  have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (Nat.cast_pos.mpr hn) hlt.le
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hle

private lemma ratRep_nonneg_num_div (q : K2.RatRep) (hq : 0 ≤ q.toReal) :
    ((if q.neg then 0 else q.num : ℕ) : ℝ) / (q.den : ℝ) = q.toReal := by
  cases hn : q.neg
  · simp [K2.RatRep.toReal_of_false hn]
  · simp only [↓reduceIte, Nat.cast_zero, zero_div]
    rw [K2.RatRep.toReal_of_true hn] at hq ⊢
    have hnn : 0 ≤ (q.num : ℝ) / (q.den : ℝ) := by positivity
    linarith

/-- `gridDiamondOfDMBC` always has product-form first hop (`IsProductDiamond`). -/
theorem gridDiamondOfDMBC_isProduct (W : K2.RationalDMBC) (c1 c2 : ℚ)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) :
    IsProductDiamond (gridDiamondOfDMBC W c1 c2 hc1 hc2) := by
  dsimp only [IsProductDiamond, gridDiamondOfDMBC]
  intro x y z
  rw [← Finset.mul_sum, W.W_Z_sum_one x, mul_one, ← Finset.sum_mul, W.W_Y_sum_one x, one_mul]

/-- **Core §6 Grid-Refinement Algorithm on Product-Grid Queries**:
Given diamond saturation, any computable lower-bound certificate enumerator `L`, and any
`Computable₂` dyadic oracle `qF` queried solely on the product-form grid diamonds
`gridDiamondOfDMBC W (i / M) (j / M)` (`M > 0`), constructs a `Computable₂` rational
approximation scheme for `K2.SumCapacity` to precision `1 / (m + 1)` **without any
real-equality test**. -/
theorem broadcastSumApprox_of_gridQueryOracle
    (hsat : DiamondSaturationProp)
    {L : K2.RationalDMBC → ℕ → K2.RatRep} (hL : BroadcastLowerCertEnumerator L)
    {qF : (K2.RationalDMBC × ℕ × ℕ × ℕ) → ℕ → ℕ} (hqF_comp : Computable₂ qF)
    (hqF_spec : ∀ (W : K2.RationalDMBC) (i j M : ℕ) (hM : 0 < M) (p : ℕ),
      |(qF (W, i, j, M) p : ℝ) / (2 : ℝ) ^ p -
        DiamondCapacity (gridDiamondOfDMBC W ((i : ℚ) / (M : ℚ)) ((j : ℚ) / (M : ℚ))
          (by positivity) (by positivity))| ≤ (1 : ℝ) / (2 : ℝ) ^ p) :
    ∃ g : K2.RationalDMBC → ℕ → K2.RatRep,
      Computable₂ g ∧
      ∀ (W : K2.RationalDMBC) (m : ℕ),
        |(g W m).toReal - K2.SumCapacity W| ≤ 1 / ((m : ℝ) + 1) := by
  obtain ⟨hL_comp, hL_nn, hL_le, hL_compl⟩ := hL
  let mesh : (K2.RationalDMBC × ℕ) × ℕ → ℕ := fun x => 4 * (x.1.2 + 1)
  let cols : (K2.RationalDMBC × ℕ) × ℕ → ℕ := fun x => mesh x * x.1.1.c + 1
  let rows : (K2.RationalDMBC × ℕ) × ℕ → ℕ := fun x => mesh x * x.1.1.b + 1
  let gridSize : (K2.RationalDMBC × ℕ) × ℕ → ℕ := fun x => rows x * cols x
  let pointOk : ((K2.RationalDMBC × ℕ) × ℕ) → ℕ → Bool := fun x idx =>
    let W := x.1.1
    let M := mesh x
    let C := cols x
    let i := idx / C
    let j := idx % C
    let sUp := (Nat.unpair x.2).1
    let sLo := (Nat.unpair x.2).2
    let q := L W sLo
    let qNum := if q.neg then 0 else q.num
    let qDen := q.denPred + 1
    let discarded := decide ((qF (W, i, j, M) sUp + 1) * M < (i + j) * 2 ^ sUp)
    let withinGap := decide ((i + j + 2) * qDen ≤ qNum * M + 3 * qDen)
    discarded || withinGap
  have hW_c : Computable (fun x : (K2.RationalDMBC × ℕ) × ℕ => x.1.1) :=
    Computable.fst.comp Computable.fst
  have hm_c : Computable (fun x : (K2.RationalDMBC × ℕ) × ℕ => x.1.2) :=
    Computable.snd.comp Computable.fst
  have hs_c : Computable (fun x : (K2.RationalDMBC × ℕ) × ℕ => x.2) := Computable.snd
  have hWraw_c : Computable (fun x : (K2.RationalDMBC × ℕ) × ℕ => x.1.1.toRaw) :=
    K2.RationalDMBC.primrec_toRaw.to_comp.comp hW_c
  have hWb_c : Computable (fun x : (K2.RationalDMBC × ℕ) × ℕ => x.1.1.b) :=
    (Computable.fst.comp (Computable.snd.comp hWraw_c)).of_eq fun _ => rfl
  have hWc_c : Computable (fun x : (K2.RationalDMBC × ℕ) × ℕ => x.1.1.c) :=
    (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp hWraw_c))).of_eq fun _ => rfl
  have hmesh_c : Computable mesh :=
    Primrec.nat_mul.to_comp.comp (Computable.const 4) (Primrec.succ.to_comp.comp hm_c)
  have hcols_c : Computable cols :=
    Primrec.succ.to_comp.comp (Primrec.nat_mul.to_comp.comp hmesh_c hWc_c)
  have hrows_c : Computable rows :=
    Primrec.succ.to_comp.comp (Primrec.nat_mul.to_comp.comp hmesh_c hWb_c)
  have hgridSize_c : Computable gridSize :=
    Primrec.nat_mul.to_comp.comp hrows_c hcols_c
  have hpointOk_c : Computable₂ pointOk := by
    have px : Computable (fun t : ((K2.RationalDMBC × ℕ) × ℕ) × ℕ => t.1) := Computable.fst
    have pidx : Computable (fun t : ((K2.RationalDMBC × ℕ) × ℕ) × ℕ => t.2) := Computable.snd
    have pW := hW_c.comp px
    have pM := hmesh_c.comp px
    have pC := hcols_c.comp px
    have pi := Primrec.nat_div.to_comp.comp pidx pC
    have pj := Primrec.nat_mod.to_comp.comp pidx pC
    have punp := Primrec.unpair.to_comp.comp (hs_c.comp px)
    have psUp := Computable.fst.comp punp
    have psLo := Computable.snd.comp punp
    have pq := hL_comp.comp pW psLo
    have pqTriple : Computable (fun t : ((K2.RationalDMBC × ℕ) × ℕ) × ℕ =>
        K2.RatRep.equivTriple (L t.1.1.1 (Nat.unpair t.1.2).2)) :=
      Primrec.of_equiv.to_comp.comp pq
    have pqNeg := Computable.fst.comp pqTriple
    have pqNumRaw := Computable.fst.comp (Computable.snd.comp pqTriple)
    have pqDenPred := Computable.snd.comp (Computable.snd.comp pqTriple)
    have pqNum : Computable (fun t : ((K2.RationalDMBC × ℕ) × ℕ) × ℕ =>
        if (L t.1.1.1 (Nat.unpair t.1.2).2).neg then 0
        else (L t.1.1.1 (Nat.unpair t.1.2).2).num) :=
      (Computable.cond pqNeg (Computable.const 0) pqNumRaw).of_eq fun t => by
        dsimp only [pqNeg, pqNumRaw, pqTriple, K2.RatRep.equivTriple]
        cases h : (L t.1.1.1 (Nat.unpair t.1.2).2).neg <;> simp [h]
    have pqDen := Primrec.succ.to_comp.comp pqDenPred
    have pfval := hqF_comp.comp (pW.pair (pi.pair (pj.pair pM))) psUp
    have hdisc := Primrec.nat_lt.decide.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Primrec.succ.to_comp.comp pfval) pM)
      (Primrec.nat_mul.to_comp.comp (Primrec.nat_add.to_comp.comp pi pj)
        (primrec_nat_pow.to_comp.comp (Computable.const 2) psUp))
    have hgap := Primrec.nat_le.decide.to_comp.comp
      (Primrec.nat_mul.to_comp.comp
        (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp pi pj) (Computable.const 2))
        pqDen)
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp pqNum pM)
        (Primrec.nat_mul.to_comp.comp (Computable.const 3) pqDen))
    exact (Primrec.or.to_comp.comp hdisc hgap).to₂
  let stopBool : (K2.RationalDMBC × ℕ) → ℕ → Bool := fun p s =>
    (List.range (gridSize (p, s))).all (pointOk (p, s))
  have hstopBool_c : Computable (fun x : (K2.RationalDMBC × ℕ) × ℕ => stopBool x.1 x.2) :=
    computable_all_range' pointOk hpointOk_c gridSize hgridSize_c
  let searchP : (K2.RationalDMBC × ℕ) → ℕ →. Bool := fun p s => Part.some (stopBool p s)
  have hsearch : Partrec (fun p : K2.RationalDMBC × ℕ => Nat.rfind (searchP p)) :=
    Partrec.rfind (show Partrec₂ searchP from hstopBool_c.partrec.to₂)
  have htot : ∀ p : K2.RationalDMBC × ℕ, (Nat.rfind (searchP p)).Dom := by
    rintro ⟨W, m⟩
    rw [Nat.rfind_dom]
    set M : ℕ := 4 * (m + 1)
    have hM_pos : 0 < M := by omega
    have hM_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    obtain ⟨sLo, hsLo⟩ := hL_compl W (K2.SumCapacity W - 1 / (M : ℝ))
      (sub_lt_self _ (one_div_pos.mpr hM_r))
    let box : Finset (ℕ × ℕ) :=
      Finset.range (M * W.b + 1) ×ˢ Finset.range (M * W.c + 1)
    have hex_s : ∀ ij ∈ box, ∃ s : ℕ, ∀ s' ≥ s,
        ¬ K2.InCapacityRegion W (((ij.1 : ℝ) / (M : ℝ)), ((ij.2 : ℝ) / (M : ℝ))) →
        (qF (W, ij.1, ij.2, M) s' + 1) * M < (ij.1 + ij.2) * 2 ^ s' := by
      intro ij _
      by_cases hin : K2.InCapacityRegion W (((ij.1 : ℝ) / (M : ℝ)), ((ij.2 : ℝ) / (M : ℝ)))
      · exact ⟨0, fun _ _ hnot => (hnot hin).elim⟩
      · let c1 : ℚ := (ij.1 : ℚ) / (M : ℚ)
        let c2 : ℚ := (ij.2 : ℚ) / (M : ℚ)
        let D := gridDiamondOfDMBC W c1 c2 (by positivity) (by positivity)
        have hle := diamond_capacity_le_sum D
        have hne : DiamondCapacity D ≠ (c1 : ℝ) + (c2 : ℝ) := by
          intro heq
          have hin' := (hsat W c1 c2 (by positivity) (by positivity)).mp heq
          exact hin (by simpa [c1, c2] using hin')
        have hlt : DiamondCapacity D < (c1 : ℝ) + (c2 : ℝ) := lt_of_le_of_ne hle hne
        set δ : ℝ := (c1 : ℝ) + (c2 : ℝ) - DiamondCapacity D
        have hδ : 0 < δ := sub_pos.mpr hlt
        refine ⟨Nat.ceil (2 / δ) + 1, fun s' hs' _ => ?_⟩
        have h2s_gt : 2 / δ < (2 : ℝ) ^ s' := by
          have h1 : 2 / δ < (s' : ℝ) := by
            have hceil := Nat.le_ceil (2 / δ)
            have hs_r : ((Nat.ceil (2 / δ) + 1 : ℕ) : ℝ) ≤ (s' : ℝ) := by exact_mod_cast hs'
            push_cast at hs_r
            linarith
          have h2 : (s' : ℝ) < (2 : ℝ) ^ s' := by exact_mod_cast Nat.lt_two_pow_self (n := s')
          linarith
        have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ s' := by positivity
        have h2inv_lt : 2 / (2 : ℝ) ^ s' < δ := by
          rw [div_lt_iff₀ h2s_pos]
          have h := mul_lt_mul_of_pos_right h2s_gt hδ
          rw [div_mul_cancel₀ 2 hδ.ne'] at h
          linarith
        have happrox := hqF_spec W ij.1 ij.2 M hM_pos s'
        have hhi : (qF (W, ij.1, ij.2, M) s' : ℝ) / (2 : ℝ) ^ s' ≤
            DiamondCapacity D + 1 / (2 : ℝ) ^ s' := by
          linarith [(abs_le.mp happrox).2]
        have hstrict :
            ((qF (W, ij.1, ij.2, M) s' : ℝ) + 1) / (2 : ℝ) ^ s' <
              ((ij.1 : ℝ) + (ij.2 : ℝ)) / (M : ℝ) := by
          have hsum_eq : (c1 : ℝ) + (c2 : ℝ) = ((ij.1 : ℝ) + (ij.2 : ℝ)) / (M : ℝ) := by
            simp only [c1, c2, Rat.cast_div, Rat.cast_natCast]; ring
          have hadd :
              ((qF (W, ij.1, ij.2, M) s' : ℝ) + 1) / (2 : ℝ) ^ s' =
              (qF (W, ij.1, ij.2, M) s' : ℝ) / (2 : ℝ) ^ s' + 1 / (2 : ℝ) ^ s' := by ring
          have htwo : 1 / (2 : ℝ) ^ s' + 1 / (2 : ℝ) ^ s' = 2 / (2 : ℝ) ^ s' := by ring
          linarith
        have hmul : ((qF (W, ij.1, ij.2, M) s' + 1 : ℕ) : ℝ) * (M : ℝ) <
            ((ij.1 + ij.2 : ℕ) : ℝ) * (2 : ℝ) ^ s' := by
          have h := (div_lt_div_iff₀ h2s_pos hM_r).mp hstrict
          push_cast; linarith
        exact_mod_cast hmul
    choose sOf hsOf using hex_s
    let sUp : ℕ := box.sup (fun ij => if h : ij ∈ box then sOf ij h else 0)
    refine ⟨Nat.pair sUp sLo, ?_, fun _ => trivial⟩
    rw [show true ∈ searchP (W, m) (Nat.pair sUp sLo) ↔
      stopBool (W, m) (Nat.pair sUp sLo) = true by
      simp only [searchP, Part.mem_some_iff]
      exact eq_comm]
    rw [List.all_eq_true]
    intro idx hidx
    have hidx_lt : idx < (M * W.b + 1) * (M * W.c + 1) := by
      simpa [gridSize, rows, cols, mesh, M] using List.mem_range.mp hidx
    set C : ℕ := M * W.c + 1
    have hC_pos : 0 < C := Nat.succ_pos _
    set i : ℕ := idx / C
    set j : ℕ := idx % C
    have hi_lt : i < M * W.b + 1 := (Nat.div_lt_iff_lt_mul hC_pos).mpr hidx_lt
    have hj_lt : j < M * W.c + 1 := Nat.mod_lt idx hC_pos
    have hij_mem : (i, j) ∈ box :=
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi_lt, Finset.mem_range.mpr hj_lt⟩
    dsimp only [pointOk]
    simp only [Nat.unpair_pair, Bool.or_eq_true, decide_eq_true_eq]
    by_cases hin : K2.InCapacityRegion W (((i : ℝ) / (M : ℝ)), ((j : ℝ) / (M : ℝ)))
    · right
      have hsum_le : ((i : ℝ) / (M : ℝ)) + ((j : ℝ) / (M : ℝ)) ≤ K2.SumCapacity W :=
        K2.le_sumCapacity hin
      set q := L W sLo
      have hq_eq := ratRep_nonneg_num_div q (hL_nn W sLo)
      have hq_den_pos : (0 : ℝ) < (q.den : ℝ) := q.den_cast_pos
      have hreal : (((i + j + 2 : ℕ) : ℝ) / (M : ℝ)) ≤
          ((if q.neg then 0 else q.num : ℕ) : ℝ) / (q.den : ℝ) + 3 / (M : ℝ) := by
        rw [hq_eq]
        push_cast
        have : ((i : ℝ) + (j : ℝ) + 2) / (M : ℝ) =
            (i : ℝ) / (M : ℝ) + (j : ℝ) / (M : ℝ) + 2 / (M : ℝ) := by ring
        have h3 : 3 / (M : ℝ) = 2 / (M : ℝ) + 1 / (M : ℝ) := by ring
        linarith
      have hmul_r : ((i + j + 2 : ℕ) : ℝ) * (q.den : ℝ) ≤
          ((if q.neg then 0 else q.num : ℕ) : ℝ) * (M : ℝ) + 3 * (q.den : ℝ) := by
        have h := mul_le_mul_of_nonneg_right hreal (mul_pos hM_r hq_den_pos).le
        field_simp [hM_r.ne', hq_den_pos.ne'] at h
        linarith
      have hmul_nat : (i + j + 2) * (q.denPred + 1) ≤
          (if q.neg then 0 else q.num) * M + 3 * (q.denPred + 1) := by
        exact_mod_cast hmul_r
      simpa [mesh, cols, M, C, i, j, q] using hmul_nat
    · left
      have hs_le : sOf (i, j) hij_mem ≤ sUp := by
        have h := Finset.le_sup (f := fun ij => if h : ij ∈ box then sOf ij h else 0) hij_mem
        simpa [hij_mem] using h
      simpa [mesh, cols, M, C, i, j] using hsOf (i, j) hij_mem sUp hs_le hin
  let findS : K2.RationalDMBC × ℕ → ℕ := fun p => (Nat.rfind (searchP p)).get (htot p)
  have hfindS_c : Computable findS :=
    Partrec.of_eq_tot hsearch fun p => Part.get_mem (htot p)
  let g : K2.RationalDMBC → ℕ → K2.RatRep := fun W m => L W (Nat.unpair (findS (W, m))).2
  have hg_c : Computable₂ g :=
    (hL_comp.comp Computable.fst
      (Computable.snd.comp (Primrec.unpair.to_comp.comp hfindS_c))).to₂
  refine ⟨g, hg_c, fun W m => ?_⟩
  set M : ℕ := 4 * (m + 1)
  have hM_pos : 0 < M := by omega
  have hM_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  set sStar := findS (W, m)
  set sUp := (Nat.unpair sStar).1
  set sLo := (Nat.unpair sStar).2
  set q := L W sLo
  have hspec_true : stopBool (W, m) sStar = true := by
    simpa [searchP] using Nat.rfind_spec (Part.get_mem (htot (W, m)))
  have hall := List.all_eq_true.mp hspec_true
  have hsum_le : K2.SumCapacity W ≤ q.toReal + 3 / (M : ℝ) := by
    refine csSup_le (K2.sumCapacity_nonempty W) ?_
    rintro s ⟨⟨r1, r2⟩, hpair, rfl⟩
    have hr1_nn : 0 ≤ r1 := hpair.1
    have hr2_nn : 0 ≤ r2 := hpair.2.1
    have hr1_ub : r1 ≤ (W.b : ℝ) :=
      (K2.inCapacityRegion_le_logb_left hpair).trans (logb_two_le_nat W.b W.b_pos)
    have hr2_ub : r2 ≤ (W.c : ℝ) :=
      (K2.inCapacityRegion_le_logb_right hpair).trans (logb_two_le_nat W.c W.c_pos)
    set i : ℕ := Nat.floor (r1 * (M : ℝ))
    set j : ℕ := Nat.floor (r2 * (M : ℝ))
    have hi_le : i ≤ M * W.b := by
      have h : (i : ℝ) ≤ ((M * W.b : ℕ) : ℝ) := by
        calc (i : ℝ) ≤ r1 * (M : ℝ) := Nat.floor_le (mul_nonneg hr1_nn hM_r.le)
          _ ≤ (W.b : ℝ) * (M : ℝ) := mul_le_mul_of_nonneg_right hr1_ub hM_r.le
          _ = ((M * W.b : ℕ) : ℝ) := by push_cast; ring
      exact_mod_cast h
    have hj_le : j ≤ M * W.c := by
      have h : (j : ℝ) ≤ ((M * W.c : ℕ) : ℝ) := by
        calc (j : ℝ) ≤ r2 * (M : ℝ) := Nat.floor_le (mul_nonneg hr2_nn hM_r.le)
          _ ≤ (W.c : ℝ) * (M : ℝ) := mul_le_mul_of_nonneg_right hr2_ub hM_r.le
          _ = ((M * W.c : ℕ) : ℝ) := by push_cast; ring
      exact_mod_cast h
    have hi_div : (i : ℝ) / (M : ℝ) ≤ r1 :=
      (div_le_iff₀ hM_r).mpr (Nat.floor_le (mul_nonneg hr1_nn hM_r.le))
    have hj_div : (j : ℝ) / (M : ℝ) ≤ r2 :=
      (div_le_iff₀ hM_r).mpr (Nat.floor_le (mul_nonneg hr2_nn hM_r.le))
    have hij_in : K2.InCapacityRegion W (((i : ℝ) / (M : ℝ)), ((j : ℝ) / (M : ℝ))) :=
      K2.inCapacityRegion_downward hpair (by positivity) (by positivity) hi_div hj_div
    have hnot_disc : ¬ ((qF (W, i, j, M) sUp + 1) * M < (i + j) * 2 ^ sUp) := by
      intro hlt_nat
      let c1 : ℚ := (i : ℚ) / (M : ℚ)
      let c2 : ℚ := (j : ℚ) / (M : ℚ)
      let D := gridDiamondOfDMBC W c1 c2 (by positivity) (by positivity)
      have hsat_ij : DiamondCapacity D = (c1 : ℝ) + (c2 : ℝ) :=
        (hsat W c1 c2 (by positivity) (by positivity)).mpr (by simpa [c1, c2] using hij_in)
      have happrox := hqF_spec W i j M hM_pos sUp
      rw [hsat_ij] at happrox
      have hlo : (c1 : ℝ) + (c2 : ℝ) - 1 / (2 : ℝ) ^ sUp ≤
          (qF (W, i, j, M) sUp : ℝ) / (2 : ℝ) ^ sUp := by
        linarith [(abs_le.mp happrox).1]
      have h2s : (0 : ℝ) < (2 : ℝ) ^ sUp := by positivity
      have hge_r : ((i + j : ℕ) : ℝ) * (2 : ℝ) ^ sUp ≤
          ((qF (W, i, j, M) sUp + 1 : ℕ) : ℝ) * (M : ℝ) := by
        have hsum_eq : (c1 : ℝ) + (c2 : ℝ) = ((i : ℝ) + (j : ℝ)) / (M : ℝ) := by
          simp only [c1, c2, Rat.cast_div, Rat.cast_natCast]; ring
        rw [hsum_eq] at hlo
        have h := mul_le_mul_of_nonneg_right hlo (mul_pos hM_r h2s).le
        push_cast
        field_simp [hM_r.ne', h2s.ne'] at h
        linarith
      have hlt_r : ((qF (W, i, j, M) sUp + 1 : ℕ) : ℝ) * (M : ℝ) <
          ((i + j : ℕ) : ℝ) * (2 : ℝ) ^ sUp := by exact_mod_cast hlt_nat
      linarith
    set C : ℕ := M * W.c + 1
    have hC_pos : 0 < C := Nat.succ_pos _
    set idx : ℕ := i * C + j
    have hidx_lt : idx < gridSize ((W, m), sStar) := by
      change i * C + j < (M * W.b + 1) * C
      have hj_lt : j < C := Nat.lt_succ_of_le hj_le
      calc i * C + j < i * C + C := by omega
        _ = (i + 1) * C := by ring
        _ ≤ (M * W.b + 1) * C := Nat.mul_le_mul_right C (Nat.succ_le_succ hi_le)
    have hok := hall idx (List.mem_range.mpr hidx_lt)
    have hdiv_eq : idx / C = i := by
      dsimp only [idx]
      rw [mul_comm i C, Nat.mul_add_div hC_pos, Nat.div_eq_of_lt (Nat.lt_succ_of_le hj_le), add_zero]
    have hmod_eq : idx % C = j := by
      dsimp only [idx]
      rw [mul_comm i C, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hj_le)]
    dsimp only [pointOk] at hok
    simp only [mesh, cols, M, C, hdiv_eq, hmod_eq, Bool.or_eq_true, decide_eq_true_eq] at hok
    have hgap_nat : (i + j + 2) * (q.denPred + 1) ≤
        (if q.neg then 0 else q.num) * M + 3 * (q.denPred + 1) :=
      hok.resolve_left hnot_disc
    have hgap_r : ((i + j + 2 : ℕ) : ℝ) * (q.den : ℝ) ≤
        ((if q.neg then 0 else q.num : ℕ) : ℝ) * (M : ℝ) + 3 * (q.den : ℝ) := by
      exact_mod_cast hgap_nat
    have hq_eq := ratRep_nonneg_num_div q (hL_nn W sLo)
    have hq_den_pos : (0 : ℝ) < (q.den : ℝ) := q.den_cast_pos
    have hij_bound : ((i : ℝ) + (j : ℝ) + 2) / (M : ℝ) ≤ q.toReal + 3 / (M : ℝ) := by
      rw [← hq_eq, div_le_iff₀ hM_r]
      have hmul : ((i : ℝ) + (j : ℝ) + 2) * (q.den : ℝ) ≤
          (((if q.neg then 0 else q.num : ℕ) : ℝ) / (q.den : ℝ) + 3 / (M : ℝ)) * (M : ℝ) * (q.den : ℝ) := by
        have hrhs : (((if q.neg then 0 else q.num : ℕ) : ℝ) / (q.den : ℝ) + 3 / (M : ℝ)) * (M : ℝ) * (q.den : ℝ) =
            ((if q.neg then 0 else q.num : ℕ) : ℝ) * (M : ℝ) + 3 * (q.den : ℝ) := by
          field_simp [hM_r.ne', hq_den_pos.ne']
        rw [hrhs]
        push_cast at hgap_r ⊢
        linarith
      exact le_of_mul_le_mul_right hmul hq_den_pos
    have hr1_lt : r1 * (M : ℝ) < (i : ℝ) + 1 := Nat.lt_floor_add_one _
    have hr2_lt : r2 * (M : ℝ) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    have hr_sum : r1 + r2 < ((i : ℝ) + (j : ℝ) + 2) / (M : ℝ) := by
      rw [lt_div_iff₀ hM_r]; linarith
    linarith
  have hlo_le : q.toReal ≤ K2.SumCapacity W := hL_le W sLo
  have h3M : 3 / (M : ℝ) ≤ 1 / ((m : ℝ) + 1) := by
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [div_le_div_iff₀ hM_r hm1]
    dsimp only [M]
    push_cast
    linarith
  change |q.toReal - K2.SumCapacity W| ≤ 1 / ((m : ℝ) + 1)
  rw [abs_le]
  constructor <;> linarith

/-- **§6 Grid-Refinement Algorithm for Partial-Recursive Product-Diamond Oracles**:
Even a `Partrec₂` dyadic oracle halting and accurate solely on product-form primitive
diamonds (`IsProductDiamond D`) yields a total `Computable₂` rational approximation scheme
for `K2.SumCapacity` without any real-equality test. -/
theorem broadcastSumApprox_of_partrec_productDiamondOracle
    (hsat : DiamondSaturationProp)
    {L : K2.RationalDMBC → ℕ → K2.RatRep} (hL : BroadcastLowerCertEnumerator L)
    {f : RawDiamond → ℕ →. ℕ} (hf_pr : Partrec₂ f)
    (hf_spec : ∀ D : PrimitiveDiamondNet, IsProductDiamond D → ∀ p : ℕ,
      ∃ x ∈ f D.toRaw p, |(x : ℝ) / (2 : ℝ) ^ p - DiamondCapacity D| ≤ (1 : ℝ) / (2 : ℝ) ^ p) :
    ∃ g : K2.RationalDMBC → ℕ → K2.RatRep,
      Computable₂ g ∧
      ∀ (W : K2.RationalDMBC) (m : ℕ),
        |(g W m).toReal - K2.SumCapacity W| ≤ 1 / ((m : ℝ) + 1) := by
  let Mpos : ℕ → ℕ := fun M => if M = 0 then 1 else M
  have hMpos_pr : Primrec Mpos :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const 1) Primrec.id
  let qP : (K2.RationalDMBC × ℕ × ℕ × ℕ) × ℕ →. ℕ := fun t =>
    f (rawGridDiamondOfRaw t.1.1.toRaw (t.1.2.1, Mpos t.1.2.2.2) (t.1.2.2.1, Mpos t.1.2.2.2)) t.2
  have hqP_pr : Partrec qP := by
    have pWraw : Computable (fun t : (K2.RationalDMBC × ℕ × ℕ × ℕ) × ℕ => t.1.1.toRaw) :=
      K2.RationalDMBC.primrec_toRaw.to_comp.comp (Computable.fst.comp Computable.fst)
    have pi : Computable (fun t : (K2.RationalDMBC × ℕ × ℕ × ℕ) × ℕ => t.1.2.1) :=
      Computable.fst.comp (Computable.snd.comp Computable.fst)
    have pj : Computable (fun t : (K2.RationalDMBC × ℕ × ℕ × ℕ) × ℕ => t.1.2.2.1) :=
      Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.fst))
    have pM : Computable (fun t : (K2.RationalDMBC × ℕ × ℕ × ℕ) × ℕ => Mpos t.1.2.2.2) :=
      hMpos_pr.to_comp.comp
        (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))
    have praw := primrec_rawGridDiamondOfRaw.to_comp.comp
      (pWraw.pair ((pi.pair pM).pair (pj.pair pM)))
    exact hf_pr.comp praw Computable.snd
  have hqP_dom : ∀ t, (qP t).Dom := by
    rintro ⟨⟨W, i, j, M⟩, p⟩
    have hMp : 0 < Mpos M := by dsimp only [Mpos]; split_ifs <;> omega
    let D := gridDiamondOfDMBC W ((i : ℚ) / (Mpos M : ℚ)) ((j : ℚ) / (Mpos M : ℚ))
      (by positivity) (by positivity)
    obtain ⟨x, hx, _⟩ := hf_spec D (gridDiamondOfDMBC_isProduct W _ _ _ _) p
    dsimp only [qP]
    rw [rawGridDiamondOfRaw_toRaw W i j (Mpos M) hMp]
    exact Part.dom_iff_mem.mpr ⟨x, hx⟩
  let qF : (K2.RationalDMBC × ℕ × ℕ × ℕ) → ℕ → ℕ := fun u p => (qP (u, p)).get (hqP_dom (u, p))
  have hqF_c : Computable₂ qF :=
    (Partrec.of_eq_tot hqP_pr fun t => Part.get_mem (hqP_dom t)).to₂
  refine broadcastSumApprox_of_gridQueryOracle hsat hL hqF_c fun W i j M hM p => ?_
  let D := gridDiamondOfDMBC W ((i : ℚ) / (M : ℚ)) ((j : ℚ) / (M : ℚ))
    (by positivity) (by positivity)
  obtain ⟨x, hx, herr⟩ := hf_spec D (gridDiamondOfDMBC_isProduct W _ _ _ _) p
  have hMp : Mpos M = M := by simp [Mpos, hM.ne']
  have hmem : qF (W, i, j, M) p ∈ f D.toRaw p := by
    have hget : qF (W, i, j, M) p ∈ qP ((W, i, j, M), p) := Part.get_mem (hqP_dom ((W, i, j, M), p))
    dsimp only [qP] at hget
    rw [hMp, rawGridDiamondOfRaw_toRaw W i j M hM] at hget
    exact hget
  have heq : qF (W, i, j, M) p = x := Part.mem_unique hmem hx
  rwa [heq]

/-- **§6 Grid-Refinement Algorithm (`DiamondOracle → BroadcastSumOracle`)**:
Given diamond saturation, any computable lower-bound certificate enumerator `L`, and any
`DiamondOracle f`, constructs a `Computable₂` rational approximation scheme for
`K2.SumCapacity` to precision `1 / (m + 1)` **without any real-equality test**.

At precision parameter `m`, uses rational mesh `h = 1 / M` with `M = 4 * (m + 1)` over the
finite box `[0, W.b] × [0, W.c]`, discarding grid point `(i/M, j/M)` as soon as the exact
integer test `(f raw s + 1) * M < (i + j) * 2^s` holds, and halting via `Nat.rfind` as soon
as every surviving grid point satisfies `(i + j + 2) / M ≤ L(s') + 3 / M`. -/
theorem broadcastSumApprox_of_diamondOracle
    (hsat : DiamondSaturationProp)
    {L : K2.RationalDMBC → ℕ → K2.RatRep} (hL : BroadcastLowerCertEnumerator L)
    {f : RawDiamond → ℕ → ℕ} (hf : DiamondOracle f) :
    ∃ g : K2.RationalDMBC → ℕ → K2.RatRep,
      Computable₂ g ∧
      ∀ (W : K2.RationalDMBC) (m : ℕ),
        |(g W m).toReal - K2.SumCapacity W| ≤ 1 / ((m : ℝ) + 1) :=
  broadcastSumApprox_of_partrec_productDiamondOracle hsat hL hf.1.partrec.to₂
    fun D _ p => ⟨f D.toRaw p, Part.mem_some _, hf.2 D p⟩

/-- Contradicting `K2.no_sum_capacity_approximation_scheme` via §6 grid refinement
(without real-equality testing). -/
theorem diamondNumericalUncomputable_of_gridRefine
    (hsat : DiamondSaturationProp)
    {L : K2.RationalDMBC → ℕ → K2.RatRep} (hL : BroadcastLowerCertEnumerator L) :
    DiamondNumericalUncomputable := by
  rintro ⟨f, hf⟩
  exact K2.no_sum_capacity_approximation_scheme
    (broadcastSumApprox_of_diamondOracle hsat hL hf)

/-- Combining §6 grid refinement with Part 2 parallel-copy amplification yields full
fixed-additive-error `DiamondCapacityUncomputable`. -/
theorem diamondCapacityUncomputable_of_gridRefine
    (hsat : DiamondSaturationProp)
    {L : K2.RationalDMBC → ℕ → K2.RatRep} (hL : BroadcastLowerCertEnumerator L) :
    DiamondCapacityUncomputable :=
  diamondCapacityUncomputable_of_numerical_amp
    (diamondNumericalUncomputable_of_gridRefine hsat hL)

/-- Discharge `DiamondSaturationProp` unconditionally from `NetworkCoding.diamond_saturation`
(`gridDiamondOfDMBC` and `diamondOfDMBC` are definitionally equal). -/
theorem diamondSaturationProp_holds : DiamondSaturationProp :=
  fun W c1 c2 hc1 hc2 => diamond_saturation W c1 c2 hc1 hc2

/-- Discharge `BroadcastLowerCertEnumerator` unconditionally from `NetworkCoding.certSumLower`. -/
theorem broadcastLowerCertEnumerator_certSumLower :
    BroadcastLowerCertEnumerator certSumLower :=
  ⟨computable₂_certSumLower, certSumLower_nonneg, certSumLower_le_sumCapacity,
    fun W _ hr => exists_lt_certSumLower W hr⟩

/-- **Unconditional §6 Grid-Refinement Algorithm (`DiamondOracle → BroadcastSumOracle`)**:
Every dyadic `DiamondOracle` yields a computable `1/(m+1)`-approximation scheme for
`K2.SumCapacity`, without any real-equality test and with zero extra hypotheses. -/
theorem broadcastSumApprox_of_diamondOracle_uncond
    {f : RawDiamond → ℕ → ℕ} (hf : DiamondOracle f) :
    ∃ g : K2.RationalDMBC → ℕ → K2.RatRep,
      Computable₂ g ∧
      ∀ (W : K2.RationalDMBC) (m : ℕ),
        |(g W m).toReal - K2.SumCapacity W| ≤ 1 / ((m : ℝ) + 1) :=
  broadcastSumApprox_of_diamondOracle diamondSaturationProp_holds
    broadcastLowerCertEnumerator_certSumLower hf

/-- **Unconditional §6 Grid-Refinement Proof of `DiamondNumericalUncomputable`**:
Discharges both `DiamondSaturationProp` and `BroadcastLowerCertEnumerator` with
zero extra axioms. -/
theorem diamondNumericalUncomputable_by_gridRefine : DiamondNumericalUncomputable :=
  diamondNumericalUncomputable_of_gridRefine diamondSaturationProp_holds
    broadcastLowerCertEnumerator_certSumLower

/-- **Unconditional §6 Grid-Refinement + Amplification Proof of `DiamondCapacityUncomputable`**:
Combines unconditional §6 grid refinement with `diamondPow` parallel-copy amplification. -/
theorem diamondCapacityUncomputable_by_gridRefine : DiamondCapacityUncomputable :=
  diamondCapacityUncomputable_of_gridRefine diamondSaturationProp_holds
    broadcastLowerCertEnumerator_certSumLower

/-- **Unconditional §6 Grid-Refinement Using Only Integer-Budget Diamond Queries**:
Even a computable dyadic estimator accurate solely on integer-budget primitive diamonds
yields a computable `1/(m+1)`-approximation scheme for `K2.SumCapacity` (clearing rational
grid denominators via `rawDiamondClearDenom`). -/
theorem broadcastSumApprox_of_intBudgetDiamondOracle_uncond
    {f : RawDiamond → ℕ → ℕ} (hf : Computable₂ f)
    (hfspec : ∀ D : PrimitiveDiamondNet, IsIntBudgetDiamond D → ∀ p : ℕ,
      |(f D.toRaw p : ℝ) / (2 : ℝ) ^ p - DiamondCapacity D| ≤ (1 : ℝ) / (2 : ℝ) ^ p) :
    ∃ g : K2.RationalDMBC → ℕ → K2.RatRep,
      Computable₂ g ∧
      ∀ (W : K2.RationalDMBC) (m : ℕ),
        |(g W m).toReal - K2.SumCapacity W| ≤ 1 / ((m : ℝ) + 1) := by
  obtain ⟨h, hh⟩ := diamondOracle_of_intBudgetDiamondOracle hf hfspec
  exact broadcastSumApprox_of_diamondOracle_uncond hh

/-- **Unconditional Integer-Budget Diamond Numerical Uncomputability (via §6 Grid Refinement)**:
no computable dyadic approximation scheme exists even restricted to integer-budget
primitive diamond networks (`c1, c2 ∈ ℕ`). -/
theorem diamondNumericalUncomputable_on_intBudgets_by_gridRefine :
    ¬ ∃ f : RawDiamond → ℕ → ℕ, Computable₂ f ∧
      ∀ D : PrimitiveDiamondNet, IsIntBudgetDiamond D → ∀ p : ℕ,
        |(f D.toRaw p : ℝ) / (2 : ℝ) ^ p - DiamondCapacity D| ≤ (1 : ℝ) / (2 : ℝ) ^ p := by
  rintro ⟨f, hf, hfspec⟩
  obtain ⟨g, hg⟩ := diamondOracle_of_intBudgetDiamondOracle hf hfspec
  exact diamondNumericalUncomputable_by_gridRefine ⟨g, hg.1, hg.2⟩

/-- **Unconditional Integer-Budget Fixed-Error Diamond Uncomputability (via §6 Grid Refinement)**:
for every fixed `ε > 0`, no computable estimator achieves additive error `≤ ε` even when
restricted to integer-budget primitive diamond networks (`c1, c2 ∈ ℕ`). -/
theorem diamondCapacityUncomputable_on_intBudgets_by_gridRefine :
    ∀ ε : ℝ, 0 < ε →
      ¬ ∃ f : RawDiamond → RawEstimate, Computable f ∧
        ∀ D : PrimitiveDiamondNet, IsIntBudgetDiamond D →
          |estimateValue (f D.toRaw) - DiamondCapacity D| ≤ ε := by
  intro ε hε ⟨f, hf, hfspec⟩
  obtain ⟨g, hg⟩ := diamondOracle_of_fixedError_intBudget hε hf hfspec
  exact diamondNumericalUncomputable_by_gridRefine ⟨g, hg.1, hg.2⟩

/-- **Unconditional §6 Grid-Refinement Using Only Partial-Recursive Product-Diamond Queries**:
any `Partrec₂` dyadic oracle halting and accurate solely on product-form primitive diamonds
yields a total `Computable₂` `1 / (m + 1)`-approximation scheme for `K2.SumCapacity`. -/
theorem broadcastSumApprox_of_partrec_productDiamondOracle_uncond
    {f : RawDiamond → ℕ →. ℕ} (hf_pr : Partrec₂ f)
    (hf_spec : ∀ D : PrimitiveDiamondNet, IsProductDiamond D → ∀ p : ℕ,
      ∃ x ∈ f D.toRaw p, |(x : ℝ) / (2 : ℝ) ^ p - DiamondCapacity D| ≤ (1 : ℝ) / (2 : ℝ) ^ p) :
    ∃ g : K2.RationalDMBC → ℕ → K2.RatRep,
      Computable₂ g ∧
      ∀ (W : K2.RationalDMBC) (m : ℕ),
        |(g W m).toReal - K2.SumCapacity W| ≤ 1 / ((m : ℝ) + 1) :=
  broadcastSumApprox_of_partrec_productDiamondOracle diamondSaturationProp_holds
    broadcastLowerCertEnumerator_certSumLower hf_pr hf_spec

/-- **Unconditional §6 Grid-Refinement Using Only Integer-Budget Product-Diamond Queries**:
any `Partrec₂` dyadic oracle halting and accurate solely on integer-budget product diamonds
(`IsProductDiamond D ∧ IsIntBudgetDiamond D`) yields a total `Computable₂` approximation
scheme for `K2.SumCapacity` (clearing rational grid denominators via `rawDiamondClearDenom`,
which preserves product-form first hops). -/
theorem broadcastSumApprox_of_partrec_intBudgetProductOracle_uncond
    {f : RawDiamond → ℕ →. ℕ} (hf_pr : Partrec₂ f)
    (hf_spec : ∀ D : PrimitiveDiamondNet, IsProductDiamond D → IsIntBudgetDiamond D → ∀ p : ℕ,
      ∃ x ∈ f D.toRaw p, |(x : ℝ) / (2 : ℝ) ^ p - DiamondCapacity D| ≤ (1 : ℝ) / (2 : ℝ) ^ p) :
    ∃ g : K2.RationalDMBC → ℕ → K2.RatRep,
      Computable₂ g ∧
      ∀ (W : K2.RationalDMBC) (m : ℕ),
        |(g W m).toReal - K2.SumCapacity W| ≤ 1 / ((m : ℝ) + 1) := by
  obtain ⟨h, hh_pr, hh_spec⟩ :=
    partrec_diamondOracle_on_products_of_intBudgetProducts hf_pr hf_spec
  exact broadcastSumApprox_of_partrec_productDiamondOracle_uncond hh_pr hh_spec

/-- **Unconditional §6 Grid-Refinement Using Only a Partial-Recursive Fixed-Error Estimator
on Integer-Budget Product Diamonds**:
for any fixed `ε > 0`, any `Partrec` estimator halting and achieving additive error `≤ ε`
solely on `IsProductDiamond D ∧ IsIntBudgetDiamond D` yields a total `Computable₂`
`1 / (m + 1)`-approximation scheme for `K2.SumCapacity` without any real-equality test. -/
theorem broadcastSumApprox_of_partrec_fixedError_intBudgetProduct_uncond
    {ε : ℝ} (hε : 0 < ε)
    {f : RawDiamond →. RawEstimate} (hf_pr : Partrec f)
    (hf_spec : ∀ D : PrimitiveDiamondNet, IsProductDiamond D → IsIntBudgetDiamond D →
      ∃ q ∈ f D.toRaw, |estimateValue q - DiamondCapacity D| ≤ ε) :
    ∃ g : K2.RationalDMBC → ℕ → K2.RatRep,
      Computable₂ g ∧
      ∀ (W : K2.RationalDMBC) (m : ℕ),
        |(g W m).toReal - K2.SumCapacity W| ≤ 1 / ((m : ℝ) + 1) := by
  obtain ⟨h, hh_pr, hh_spec⟩ :=
    partrec_diamondOracle_on_products_of_fixedError_intBudgetProducts hε hf_pr hf_spec
  exact broadcastSumApprox_of_partrec_productDiamondOracle_uncond hh_pr hh_spec

/-- **Unconditional Partial-Recursive Integer-Budget Product-Diamond Numerical Uncomputability
(via §6 Grid Refinement)**: no `Partrec₂` dyadic oracle halting on integer-budget product
diamonds (`IsProductDiamond D ∧ IsIntBudgetDiamond D`) can exist. -/
theorem diamondNumericalUncomputable_on_intBudgetProducts_not_partrec_by_gridRefine :
    ¬ ∃ f : RawDiamond → ℕ →. ℕ, Partrec₂ f ∧
      ∀ D : PrimitiveDiamondNet, IsProductDiamond D → IsIntBudgetDiamond D → ∀ p : ℕ,
        ∃ x ∈ f D.toRaw p, |(x : ℝ) / (2 : ℝ) ^ p - DiamondCapacity D| ≤ (1 : ℝ) / (2 : ℝ) ^ p := by
  rintro ⟨f, hf_pr, hf_spec⟩
  exact K2.no_sum_capacity_approximation_scheme
    (broadcastSumApprox_of_partrec_intBudgetProductOracle_uncond hf_pr hf_spec)

/-- **Unconditional Partial-Recursive Integer-Budget Product-Diamond Fixed-Error Uncomputability
(via §6 Grid Refinement + `diamondPow` Amplification)**: for every fixed `ε > 0`, no `Partrec`
estimator halting on integer-budget product diamonds (`IsProductDiamond D ∧ IsIntBudgetDiamond D`)
can approximate `DiamondCapacity D` within additive error `ε`. -/
theorem diamondCapacityUncomputable_on_intBudgetProducts_not_partrec_by_gridRefine
    (ε : ℝ) (hε : 0 < ε) :
    ¬ ∃ f : RawDiamond →. RawEstimate, Partrec f ∧
      ∀ D : PrimitiveDiamondNet, IsProductDiamond D → IsIntBudgetDiamond D →
        ∃ q ∈ f D.toRaw, |estimateValue q - DiamondCapacity D| ≤ ε := by
  rintro ⟨f, hf_pr, hf_spec⟩
  exact K2.no_sum_capacity_approximation_scheme
    (broadcastSumApprox_of_partrec_fixedError_intBudgetProduct_uncond hε hf_pr hf_spec)

end GridRefinement

/-! ## Part 4: Quantitative `IndexCoding → NetworkCoding` Gap Bridge -/

section QuantitativeGapBridge

/-- Exact algebraic deficit identity: when `C_net = k / β` and `β > 0`,
`1 - C_net = (β - k) / β`. -/
theorem one_sub_netCap_eq {C_net k β : ℝ} (hβ : 0 < β) (hC : C_net = k / β) :
    1 - C_net = (β - k) / β := by
  rw [hC]
  field_simp [hβ.ne']

/-- Exact threshold characterization for `C_net = min 1 (k / β)` (`0 < β`):
unit capacity holds iff `β ≤ k`. -/
theorem netCap_eq_one_iff_beta_le_k {C_net k β : ℝ} (hβ : 0 < β)
    (hC : C_net = min 1 (k / β)) :
    C_net = 1 ↔ β ≤ k := by
  rw [hC, min_eq_left_iff, le_div_iff₀ hβ, one_mul]

/-- Under the promise `0 < k ≤ β`, unit capacity `C_net = 1` holds iff `β = k`. -/
theorem netCap_eq_one_iff_beta_eq_k {C_net k β : ℝ} (hk : 0 < k) (hkle : k ≤ β)
    (hC : C_net = min 1 (k / β)) :
    C_net = 1 ↔ β = k := by
  have hβ : 0 < β := lt_of_lt_of_le hk hkle
  rw [netCap_eq_one_iff_beta_le_k hβ hC]
  exact ⟨fun h => le_antisymm h hkle, fun h => h.le⟩

/-- **Quantitative Gap Lower Bound (`IndexCoding → NetworkCoding`)**:
If `C_net = min 1 (k / β)` with `0 < k`, `0 ≤ δ`, and `k + δ ≤ β`, then
`1 - C_net ≥ δ / (k + δ)`. -/
theorem one_sub_netCap_ge_of_gap {C_net k β δ : ℝ} (hk : 0 < k) (hδ : 0 ≤ δ)
    (hgap : k + δ ≤ β) (hC : C_net = min 1 (k / β)) :
    δ / (k + δ) ≤ 1 - C_net := by
  have hkδ : 0 < k + δ := by linarith
  have hβ : 0 < β := lt_of_lt_of_le hkδ hgap
  have hle1 : k / β ≤ 1 := (div_le_one hβ).mpr (by linarith)
  have hCeq : C_net = k / β := by rw [hC, min_eq_right hle1]
  rw [one_sub_netCap_eq hβ hCeq, div_le_div_iff₀ hkδ hβ]
  nlinarith

/-- Equivalent upper bound on `C_net`: `k + δ ≤ β` implies `C_net ≤ k / (k + δ)`. -/
theorem netCap_le_of_gap {C_net k β δ : ℝ} (hk : 0 < k) (hδ : 0 ≤ δ)
    (hgap : k + δ ≤ β) (hC : C_net = min 1 (k / β)) :
    C_net ≤ k / (k + δ) := by
  have hkδ : 0 < k + δ := by linarith
  have h := one_sub_netCap_ge_of_gap hk hδ hgap hC
  have heq : 1 - δ / (k + δ) = k / (k + δ) := by field_simp [hkδ.ne']; ring
  linarith

/-- **Quantitative Gap Upper Bound (`IndexCoding → NetworkCoding`)**:
If `C_net = min 1 (k / β)` with `0 < k ≤ β` and `β - k ≤ Δ` (with `0 ≤ Δ`), then
`1 - C_net ≤ Δ / (k + Δ)` and hence `1 - C_net ≤ Δ / k`. -/
theorem one_sub_netCap_le_of_gap {C_net k β Δ : ℝ} (hk : 0 < k) (hkle : k ≤ β)
    (hΔ : 0 ≤ Δ) (hupper : β - k ≤ Δ) (hC : C_net = min 1 (k / β)) :
    1 - C_net ≤ Δ / (k + Δ) ∧ 1 - C_net ≤ Δ / k := by
  have hβ : 0 < β := lt_of_lt_of_le hk hkle
  have hkΔ : 0 < k + Δ := by linarith
  have hle1 : k / β ≤ 1 := (div_le_one hβ).mpr hkle
  have hCeq : C_net = k / β := by rw [hC, min_eq_right hle1]
  rw [one_sub_netCap_eq hβ hCeq]
  have h1 : (β - k) / β ≤ Δ / (k + Δ) := by
    rw [div_le_div_iff₀ hβ hkΔ]
    nlinarith
  have h2 : Δ / (k + Δ) ≤ Δ / k :=
    div_le_div_of_nonneg_left hΔ hk (by linarith)
  exact ⟨h1, h1.trans h2⟩

/-- **Quantitative Matroid-Sandwich Transfer (`index-network-thresholds.md` §3–§4)**:
Given the matroid index-coding sandwich
`d / m ≤ β - k ≤ (r + 1 + 2 * a) * d / (1 + d)` and `C_net = min 1 (k / β)`,
transfers both sides explicitly into the network-coding capacity deficit `1 - C_net`:
- Lower bound: `d / (m * k + d) ≤ 1 - C_net`
- Sharp upper bound: `1 - C_net ≤ ((r + 1 + 2 * a) * d) / (k * (1 + d) + (r + 1 + 2 * a) * d)`
- Simplified upper bound: `1 - C_net ≤ ((r + 1 + 2 * a) * d) / (k * (1 + d))`. -/
theorem matroid_sandwich_to_netCap_gap {C_net k β d m r a : ℝ}
    (hk : 0 < k) (hm : 0 < m) (hd : 0 ≤ d) (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hlo : d / m ≤ β - k)
    (hhi : β - k ≤ (r + 1 + 2 * a) * d / (1 + d))
    (hC : C_net = min 1 (k / β)) :
    d / (m * k + d) ≤ 1 - C_net ∧
    1 - C_net ≤ ((r + 1 + 2 * a) * d) / (k * (1 + d) + (r + 1 + 2 * a) * d) ∧
    1 - C_net ≤ ((r + 1 + 2 * a) * d) / (k * (1 + d)) := by
  have hlo' : k + d / m ≤ β := by linarith
  have hdm_nn : 0 ≤ d / m := div_nonneg hd hm.le
  have hge := one_sub_netCap_ge_of_gap hk hdm_nn hlo' hC
  have hmkd : 0 < m * k + d := by nlinarith
  have hrew_lo : (d / m) / (k + d / m) = d / (m * k + d) := by
    field_simp [hm.ne', hmkd.ne']
  have hkle : k ≤ β := by linarith
  set Δ : ℝ := (r + 1 + 2 * a) * d / (1 + d)
  have h1d : 0 < 1 + d := by linarith
  have hΔ_nn : 0 ≤ Δ := div_nonneg (mul_nonneg (by linarith) hd) h1d.le
  obtain ⟨hub1, hub2⟩ := one_sub_netCap_le_of_gap hk hkle hΔ_nn hhi hC
  have hden1 : 0 < k * (1 + d) + (r + 1 + 2 * a) * d := by
    have : 0 ≤ (r + 1 + 2 * a) * d := mul_nonneg (by linarith) hd
    nlinarith
  have hrew_hi1 : Δ / (k + Δ) = ((r + 1 + 2 * a) * d) / (k * (1 + d) + (r + 1 + 2 * a) * d) := by
    dsimp only [Δ]
    field_simp [h1d.ne', hden1.ne']
  have hrew_hi2 : Δ / k = ((r + 1 + 2 * a) * d) / (k * (1 + d)) := by
    dsimp only [Δ]
    field_simp [h1d.ne', hk.ne']
  exact ⟨hrew_lo ▸ hge, hrew_hi1 ▸ hub1, hrew_hi2 ▸ hub2⟩

/-- **Finite-Block Error Transfer (`IndexCoding → NetworkCoding`)**:
Whenever a network code `CN` on a DAG `G` induces an index code `CI` with the same
or lower average error (e.g., via `IndexToDAG`'s `toIndex` simulation) and the index
code satisfies an exponential success-probability upper bound `1 - CI.avgError ≤ 2^(-δ*t)`,
the network code inherits `1 - 2^(-δ*t) ≤ CN.avgError`. -/
theorem dag_avgError_ge_of_index_success_bound
    {v t n b : ℕ} {I : IndexCoding.IndexInstance v} {G : DAGNetwork v}
    (CN : MultiUnicastCode G t n) (CI : IndexCoding.IndexCode I t b)
    (hsim : CI.avgError ≤ CN.avgError)
    {δ : ℝ} (hsucc : 1 - CI.avgError ≤ (2 : ℝ) ^ (-δ * (t : ℝ))) :
    1 - (2 : ℝ) ^ (-δ * (t : ℝ)) ≤ CN.avgError := by
  linarith

/-- **§6 Semidecision Bridge (`index-network-thresholds.md` §6)**:
Given any computable matroid-to-DAG reduction sending reduced matroids `M` to DAGs `G`
with `cap G ≤ 1` and `cap G = 1 ↔ AlmostEntropic M`, any computable dyadic numerical
oracle for `cap` yields an r.e. semidecision procedure for `¬ AlmostEntropic M`
(without any real-equality test, using only the integer test `f raw p + 1 < 2^p`). -/
theorem rePred_not_almostEntropic_of_dagOracle
    {cap : ∀ {v : ℕ}, DAGNetwork v → ℝ}
    (rawDagOfMatroid : IndexCoding.RawMatroid → RawDAG)
    (hraw_c : Computable rawDagOfMatroid)
    (hred : ∀ {m : ℕ} (M : IndexCoding.FiniteMatroid m), M.Reduced →
      ∃ (v nv : ℕ) (G : DAGNetwork v) (e : G.V ≃ Fin nv),
        0 < v ∧ rawDagOfMatroid M.toRaw = G.toRaw e ∧
        cap G ≤ 1 ∧ (cap G = 1 ↔ IndexCoding.AlmostEntropic M))
    (f : RawDAG → ℕ → ℕ) (hf_c : Computable₂ f)
    (hf_spec : ∀ {v nv : ℕ} (G : DAGNetwork v) (e : G.V ≃ Fin nv), 0 < v → ∀ p : ℕ,
      |(f (G.toRaw e) p : ℝ) / (2 : ℝ) ^ p - cap G| ≤ (1 : ℝ) / (2 : ℝ) ^ p) :
    ∃ semidec : IndexCoding.RawMatroid →. Unit, Partrec semidec ∧
      ∀ {m : ℕ} (M : IndexCoding.FiniteMatroid m), M.Reduced →
        ((semidec M.toRaw).Dom ↔ ¬ IndexCoding.AlmostEntropic M) := by
  let test : IndexCoding.RawMatroid → ℕ →. Bool := fun rawM p =>
    Part.some (decide (f (rawDagOfMatroid rawM) p + 1 < 2 ^ p))
  have htest : Partrec₂ test := by
    have pfst : Computable (fun t : IndexCoding.RawMatroid × ℕ => t.1) := Computable.fst
    have psnd : Computable (fun t : IndexCoding.RawMatroid × ℕ => t.2) := Computable.snd
    have hfval := hf_c.comp (hraw_c.comp pfst) psnd
    have hlhs := Primrec.succ.to_comp.comp hfval
    have hrhs := primrec_nat_pow.to_comp.comp (Computable.const 2) psnd
    exact (Primrec.nat_lt.decide.to_comp.comp hlhs hrhs).partrec.to₂
  let search : IndexCoding.RawMatroid →. ℕ := fun rawM => Nat.rfind (test rawM)
  have hsearch : Partrec search := Partrec.rfind htest
  let semidec : IndexCoding.RawMatroid →. Unit := fun rawM => (search rawM).map (fun _ => ())
  have hsemidec : Partrec semidec :=
    hsearch.map (Computable.const ()).to₂
  refine ⟨semidec, hsemidec, fun {m} M hM => ?_⟩
  obtain ⟨v, nv, G, e, hv, hraw, hle1, hiff⟩ := hred M hM
  have hdom_map : (semidec M.toRaw).Dom ↔ (search M.toRaw).Dom := by
    simp [semidec]
  rw [hdom_map, Nat.rfind_dom]
  have hex_iff : (∃ p : ℕ, true ∈ test M.toRaw p ∧ ∀ {q}, q < p → (test M.toRaw q).Dom) ↔
      ∃ p : ℕ, f (rawDagOfMatroid M.toRaw) p + 1 < 2 ^ p := by
    constructor
    · rintro ⟨p, hp, _⟩
      exact ⟨p, by simpa [test] using hp⟩
    · rintro ⟨p, hp⟩
      exact ⟨p, by simpa [test] using hp, fun _ => trivial⟩
  rw [hex_iff]
  constructor
  · rintro ⟨p, hlt⟩ hae
    have hcap1 : cap G = 1 := hiff.mpr hae
    have happrox := hf_spec G e hv p
    rw [← hraw, hcap1] at happrox
    have hlo : 1 - 1 / (2 : ℝ) ^ p ≤ (f (rawDagOfMatroid M.toRaw) p : ℝ) / (2 : ℝ) ^ p := by
      linarith [(abs_le.mp happrox).1]
    have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
    have hge : (2 : ℝ) ^ p - 1 ≤ (f (rawDagOfMatroid M.toRaw) p : ℝ) := by
      have h := mul_le_mul_of_nonneg_right hlo h2p.le
      field_simp [h2p.ne'] at h
      linarith
    have hlt_r : (f (rawDagOfMatroid M.toRaw) p : ℝ) + 1 < (2 : ℝ) ^ p := by
      exact_mod_cast hlt
    linarith
  · intro hnot
    have hne1 : cap G ≠ 1 := fun h => hnot (hiff.mp h)
    have hlt1 : cap G < 1 := lt_of_le_of_ne hle1 hne1
    set δ : ℝ := 1 - cap G
    have hδ : 0 < δ := sub_pos.mpr hlt1
    set p : ℕ := Nat.ceil (2 / δ) + 1
    have h2p_gt : 2 / δ < (2 : ℝ) ^ p := by
      have h1 : 2 / δ < (p : ℝ) := by
        have := Nat.le_ceil (2 / δ)
        push_cast [p]; linarith
      have h2 : (p : ℝ) < (2 : ℝ) ^ p := by exact_mod_cast Nat.lt_two_pow_self (n := p)
      linarith
    have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
    have hinv : 2 / (2 : ℝ) ^ p < δ := by
      rw [div_lt_iff₀ h2p]
      have h := mul_lt_mul_of_pos_right h2p_gt hδ
      rw [div_mul_cancel₀ 2 hδ.ne'] at h
      linarith
    have happrox := hf_spec G e hv p
    rw [← hraw] at happrox
    have hhi : (f (rawDagOfMatroid M.toRaw) p : ℝ) / (2 : ℝ) ^ p ≤ cap G + 1 / (2 : ℝ) ^ p := by
      linarith [(abs_le.mp happrox).2]
    have hlt_r : (f (rawDagOfMatroid M.toRaw) p : ℝ) + 1 < (2 : ℝ) ^ p := by
      have h1 : (f (rawDagOfMatroid M.toRaw) p : ℝ) / (2 : ℝ) ^ p + 1 / (2 : ℝ) ^ p < 1 := by
        have : 1 / (2 : ℝ) ^ p + 1 / (2 : ℝ) ^ p = 2 / (2 : ℝ) ^ p := by ring
        linarith
      have h2 := mul_lt_mul_of_pos_right h1 h2p
      field_simp [h2p.ne'] at h2
      linarith
    exact ⟨p, by exact_mod_cast hlt_r⟩

/-- **Concrete Two-Sided Quantitative Equivalence on `dagOfIndex` (Incidence-Free)**:
For every reduced matroid `M` on `m` elements and both error conventions
(`z = false` vanishing error, `z = true` zero error), the network capacity deficit
`1 - C_net(G_M)` on `G_M = dagOfIndex (circuitGraph M) (circuitK M)` satisfies
incidence-free two-sided bounds in terms of `d = M.entropyDistance`, with ground-size
loss `1 / m` in the lower direction and universal constant `2` in the upper direction:
`(1 - C) / 2 ≤ (k / (k + 1)) * (1 - C) ≤ d ≤ m * (1 - C)` and
`d / m ≤ 1 - C ≤ (1 + 1 / k) * d ≤ 2 * d`. -/
theorem dagOfIndex_circuit_entropyDistance_equiv {m : ℕ}
    (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced) (z : Bool) :
    let G := dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)
    let C := sSup {r | NetAchievableWithError G z r}
    let k : ℝ := IndexCoding.circuitK M
    let d : ℝ := M.entropyDistance
    (1 - C) / 2 ≤ d ∧
    (k / (k + 1)) * (1 - C) ≤ d ∧
    d ≤ (m : ℝ) * (1 - C) ∧
    d / (m : ℝ) ≤ 1 - C ∧
    1 - C ≤ (1 + 1 / k) * d ∧
    1 - C ≤ 2 * d := by
  intro G C k d
  let β := IndexCoding.BroadcastRate (IndexCoding.circuitGraph M)
  have hk_nat : 0 < IndexCoding.circuitK M := IndexCoding.circuitK_pos M hM
  have hk1 : (1 : ℝ) ≤ k := by
    change (1 : ℝ) ≤ (IndexCoding.circuitK M : ℝ)
    exact_mod_cast (show 1 ≤ IndexCoding.circuitK M from hk_nat)
  have hk : 0 < k := by linarith
  have hk1_pos : 0 < k + 1 := by linarith
  have hkle : k ≤ β := IndexCoding.circuitK_le_broadcastRate M hM
  have hβ : 0 < β := hk.trans_le hkle
  have hβ1 : 0 < β + 1 := by linarith
  have hβ_le : β ≤ 2 * (m : ℝ) := IndexCoding.broadcastRate_le_two_mul_groundSize M hM
  have hm : (0 : ℝ) < (m : ℝ) := by linarith
  have hC : C = k / β := by
    cases z
    · exact (dagOfIndex_circuit_capacities M hM).1
    · exact (dagOfIndex_circuit_capacities M hM).2
  have hdef : 1 - C = (β - k) / β := one_sub_netCap_eq hβ hC
  have hdef_nn : 0 ≤ 1 - C := by rw [hdef]; exact div_nonneg (by linarith) hβ.le
  have hlo : 2 * d ≤ β - k := IndexCoding.broadcastRate_two_mul_distance_lower_bound M hM
  have hhi : (β - k) / (β + 1) ≤ d := IndexCoding.deficit_div_le_entropyDistance M hM
  have h2 : (k / (k + 1)) * (1 - C) ≤ d := by
    have hstep : (k / (k + 1)) * ((β - k) / β) ≤ (β - k) / (β + 1) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hk1_pos hβ) hβ1]
      nlinarith
    rw [hdef]
    exact hstep.trans hhi
  have h1 : (1 - C) / 2 ≤ d := by
    have hhalf : (1 : ℝ) / 2 ≤ k / (k + 1) := by
      rw [div_le_div_iff₀ (by norm_num) hk1_pos]
      linarith
    have hmul := mul_le_mul_of_nonneg_right hhalf hdef_nn
    linarith
  have h3 : d ≤ (m : ℝ) * (1 - C) := by
    have hβdef : β * (1 - C) = β - k := by
      rw [hdef]
      field_simp [hβ.ne']
    have hmul : β * (1 - C) ≤ 2 * (m : ℝ) * (1 - C) :=
      mul_le_mul_of_nonneg_right hβ_le hdef_nn
    linarith
  have h4 : d / (m : ℝ) ≤ 1 - C := by
    rw [div_le_iff₀ hm]
    linarith
  have h5 : 1 - C ≤ (1 + 1 / k) * d := by
    have hmul := mul_le_mul_of_nonneg_left h2 (div_nonneg hk1_pos.le hk.le)
    have hlhs : ((k + 1) / k) * ((k / (k + 1)) * (1 - C)) = 1 - C := by
      field_simp [hk.ne', hk1_pos.ne']
    have hrhs : (k + 1) / k = 1 + 1 / k := by
      field_simp [hk.ne']
    rw [hlhs, hrhs] at hmul
    exact hmul
  exact ⟨h1, h2, h3, h4, h5, by linarith⟩

/-- Exact capacity scaling of the `t`-copy amplified matroid DAG
`dagPow (dagOfIndex (circuitGraph M) (circuitK M)) t` under both error conventions. -/
theorem dagPow_dagOfIndex_circuit_capacities {m : ℕ}
    (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced) (t : ℕ) (ht : 0 < t) :
    let G := dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)
    let R := (t : ℝ) * ((IndexCoding.circuitK M : ℝ) /
      IndexCoding.BroadcastRate (IndexCoding.circuitGraph M))
    SymmetricNetCapacity (dagPow G t) = R ∧
    ZeroErrorSymmetricNetCapacity (dagPow G t) = R := by
  intro G R
  obtain ⟨h1, h2⟩ := dagOfIndex_circuit_capacities M hM
  rw [symmetricNetCapacity_dagPow G t ht, zeroErrorSymmetricNetCapacity_dagPow G t ht, h1, h2]
  exact ⟨rfl, rfl⟩

/-- Exact threshold characterization for the `t`-copy amplified matroid DAG:
`C_net(G_M^{\otimes t}) = t ↔ AlmostEntropic M` (both vanishing and zero error). -/
theorem dagPow_dagOfIndex_circuit_unit_iff {m : ℕ}
    (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced) (t : ℕ) (ht : 0 < t) :
    let G := dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)
    (SymmetricNetCapacity (dagPow G t) = (t : ℝ) ↔ IndexCoding.AlmostEntropic M) ∧
    (ZeroErrorSymmetricNetCapacity (dagPow G t) = (t : ℝ) ↔ IndexCoding.AlmostEntropic M) := by
  intro G
  have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  have hunit := dagOfIndex_unit_iff (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)
    (IndexCoding.circuitK_pos M hM) (IndexCoding.circuitK_le_broadcastRate M hM)
  have hae := IndexCoding.beta_eq_circuitK_iff_almostEntropic M hM
  rw [symmetricNetCapacity_dagPow G t ht, zeroErrorSymmetricNetCapacity_dagPow G t ht]
  constructor
  · calc (t : ℝ) * SymmetricNetCapacity G = (t : ℝ)
        ↔ SymmetricNetCapacity G = 1 := by
          constructor
          · intro h; exact mul_left_cancel₀ ht_ne (by simpa using h)
          · intro h; simp [h]
      _ ↔ IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) = IndexCoding.circuitK M := hunit.1
      _ ↔ IndexCoding.AlmostEntropic M := hae
  · calc (t : ℝ) * ZeroErrorSymmetricNetCapacity G = (t : ℝ)
        ↔ ZeroErrorSymmetricNetCapacity G = 1 := by
          constructor
          · intro h; exact mul_left_cancel₀ ht_ne (by simpa using h)
          · intro h; simp [h]
      _ ↔ IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) = IndexCoding.circuitK M := hunit.2
      _ ↔ IndexCoding.AlmostEntropic M := hae

/-- **Amplified Quantitative Gap Bridge (`dagPow (dagOfIndex ...) t`)**:
Multiplying the matroid DAG by `t > 0` parallel copies scales the capacity deficit
`t - C_net(G_M^{\otimes t})` linearly in `t` with explicit two-sided bounds in terms of
`d = M.entropyDistance`, `k = circuitK M`, and `m`:
`t * (d / m) ≤ t * (2d / (k + 2d)) ≤ t - C_net(G_M^{\otimes t}) ≤ t * ((k+1)d / (k+d)) ≤ 2 t d`. -/
theorem dagPow_dagOfIndex_circuit_gap {m : ℕ}
    (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced) (t : ℕ) (ht : 0 < t) (z : Bool) :
    let G := dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)
    let C := sSup {r | NetAchievableWithError (dagPow G t) z r}
    let k : ℝ := IndexCoding.circuitK M
    let d : ℝ := M.entropyDistance
    (t : ℝ) * (d / (m : ℝ)) ≤ (t : ℝ) - C ∧
    (t : ℝ) * (2 * d / (k + 2 * d)) ≤ (t : ℝ) - C ∧
    (t : ℝ) - C ≤ (t : ℝ) * ((k + 1) * d / (k + d)) ∧
    (t : ℝ) - C ≤ 2 * (t : ℝ) * d := by
  intro G C k d
  have ht_nn : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
  have hscale : C = (t : ℝ) * sSup {r | NetAchievableWithError G z r} :=
    sSup_netAchievable_dagPow G z t ht
  have hsub : (t : ℝ) - C = (t : ℝ) * (1 - sSup {r | NetAchievableWithError G z r}) := by
    rw [hscale]; ring
  obtain ⟨hgap_lo, hgap_hi⟩ := dagOfIndex_circuit_gap M hM z
  obtain ⟨_, _, _, hdm, _, h2d⟩ := dagOfIndex_circuit_entropyDistance_equiv M hM z
  rw [hsub]
  refine ⟨mul_le_mul_of_nonneg_left hdm ht_nn,
    mul_le_mul_of_nonneg_left hgap_lo ht_nn,
    mul_le_mul_of_nonneg_left hgap_hi ht_nn, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left h2d ht_nn
  linarith

/-- **Existential Fixed-Additive-Gap Amplification for Non-Almost-Entropic Matroids**:
For any reduced non-almost-entropic matroid `M` (`d = M.entropyDistance > 0`) and any
target additive gap `Δ > 0`, taking `t = ⌈m * Δ / d⌉ + 1` parallel copies forces
`C_net(G_M^{\otimes t}) ≤ t - Δ` under both vanishing and zero error (whereas every
almost-entropic reduced matroid satisfies `C_net(G_M^{\otimes t}) = t`).
Note that the multiplier `t` depends on the unknown entropic distance `d`; this is an
existential per-instance amplification statement, not a computable promise gap. -/
theorem dagPow_dagOfIndex_circuit_fixed_gap {m : ℕ}
    (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced) (hnot : ¬ IndexCoding.AlmostEntropic M)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    let G := dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)
    ∃ t : ℕ, 0 < t ∧
      SymmetricNetCapacity (dagPow G t) ≤ (t : ℝ) - Δ ∧
      ZeroErrorSymmetricNetCapacity (dagPow G t) ≤ (t : ℝ) - Δ := by
  intro G
  have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hM.pos
  have hd : 0 < M.entropyDistance :=
    lt_of_le_of_ne M.entropyDistance_nonneg (Ne.symm (show M.entropyDistance ≠ 0 from hnot))
  set t : ℕ := Nat.ceil ((m : ℝ) * Δ / M.entropyDistance) + 1
  have ht : 0 < t := Nat.succ_pos _
  have ht_ge : (m : ℝ) * Δ / M.entropyDistance ≤ (t : ℝ) := by
    have := Nat.le_ceil ((m : ℝ) * Δ / M.entropyDistance)
    push_cast [t]; linarith
  have htdm : Δ ≤ (t : ℝ) * (M.entropyDistance / (m : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_right ht_ge (div_nonneg hd.le hm.le)
    have heq : ((m : ℝ) * Δ / M.entropyDistance) * (M.entropyDistance / (m : ℝ)) = Δ := by
      field_simp [hd.ne', hm.ne']
    linarith
  have hgf : (t : ℝ) * (M.entropyDistance / (m : ℝ)) ≤
      (t : ℝ) - SymmetricNetCapacity (dagPow G t) :=
    (dagPow_dagOfIndex_circuit_gap M hM t ht false).1
  have hgt : (t : ℝ) * (M.entropyDistance / (m : ℝ)) ≤
      (t : ℝ) - ZeroErrorSymmetricNetCapacity (dagPow G t) :=
    (dagPow_dagOfIndex_circuit_gap M hM t ht true).1
  exact ⟨t, ht, by linarith, by linarith⟩

/-- **Finite-Block Exponential Error Lower Bound on Amplified Matroid DAGs (`dagPow G_M b`)**:
Any multi-unicast code on `dagPow (dagOfIndex (circuitGraph M) (circuitK M)) b` attempting
symmetric rate `≥ b` (`b * n ≤ t`, `0 < t`) has success probability at most
`2 ^ (-(2 * M.entropyDistance) * t)` and average error at least `1 - 2 ^ (-(2 * d) * t)`. -/
theorem dagPow_dagOfIndex_circuit_avgError_ge {m b t n : ℕ}
    (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced)
    (C : MultiUnicastCode
      (dagPow (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) b) t n)
    (ht : 0 < t) (hbn : b * n ≤ t) :
    1 - C.avgError ≤ (2 : ℝ) ^ (-(2 * M.entropyDistance) * (t : ℝ)) ∧
    1 - (2 : ℝ) ^ (-(2 * M.entropyDistance) * (t : ℝ)) ≤ C.avgError := by
  have h := dagOfIndex_circuit_success_le M hM (flattenDagPowCode _ b t n C) ht hbn
  rw [flattenDagPowCode_avgError] at h
  exact ⟨h, by linarith⟩

/-- Cover-number variant of the amplified finite-block exponential error lower bound
for any `(q + 1)`-independent-set cover of `M`. -/
theorem dagPow_dagOfIndex_circuit_avgError_ge_of_cover {m q b t n : ℕ}
    (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced)
    (F : Fin (q + 1) → Finset (Fin m)) (hF : ∀ i, M.Indep (F i))
    (hcover : ∀ e, ∃ i, e ∈ F i)
    (C : MultiUnicastCode
      (dagPow (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) b) t n)
    (ht : 0 < t) (hbn : b * n ≤ t) :
    1 - C.avgError ≤ (2 : ℝ) ^ (-(M.entropyDistance / (q : ℝ)) * (t : ℝ)) ∧
    1 - (2 : ℝ) ^ (-(M.entropyDistance / (q : ℝ)) * (t : ℝ)) ≤ C.avgError := by
  have h := dagOfIndex_circuit_success_le_of_cover M hM F hF hcover
    (flattenDagPowCode _ b t n C) ht hbn
  rw [flattenDagPowCode_avgError] at h
  exact ⟨h, by linarith⟩

/-- **Exact Optimal Finite-Block Joint Success on `dagPow (dagOfIndex I k) b`**:
the maximum achievable joint success probability on `dagPow (dagOfIndex I k) b` at
blocklength `(t, n)` is attained and equals `IndexDAG.optimalNetSuccess I k t (b * n)`. -/
theorem dagPow_dagOfIndex_optimalSuccess_spec {v : ℕ} (I : IndexCoding.IndexInstance v)
    (k b t n : ℕ) :
    IsGreatest
      (Set.range fun C : MultiUnicastCode (dagPow (dagOfIndex I k) b) t n => 1 - C.avgError)
      (IndexDAG.optimalNetSuccess I k t (b * n)) := by
  rw [dagPow_range_success_eq, IndexDAG.optimalNetSuccess_eq]
  exact IndexDAG.optimalNetSuccess_spec I k t (b * n)

theorem dagPow_dagOfIndex_optimalSuccess_eq {v : ℕ} (I : IndexCoding.IndexInstance v)
    (k b t n : ℕ) :
    (⨆ C : MultiUnicastCode (dagPow (dagOfIndex I k) b) t n, 1 - C.avgError) =
      IndexDAG.optimalNetSuccess I k t (b * n) :=
  dagPow_optimalSuccess_eq (dagOfIndex I k) b t n

/-- **Exact Matched-Width Storage-Density Identity on Amplified Matroid DAGs**:
at matched amplified blocklength `(b * t, t)` on `dagPow G_M b`, the attained optimal
joint success probability is exactly `storageMax (circuitGraph M) (b * t) / 2 ^ ((b * t) * D)`. -/
theorem dagPow_dagOfIndex_circuit_optimalSuccess_matched {m : ℕ}
    (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced) (b t : ℕ) :
    let G := dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)
    (⨆ C : MultiUnicastCode (dagPow G b) (b * t) t, 1 - C.avgError) =
      (IndexCoding.storageMax (IndexCoding.circuitGraph M) (b * t) : ℝ) /
        (2 : ℝ) ^ ((b * t) * IndexCoding.circuitD M) := by
  intro G
  rw [dagPow_dagOfIndex_optimalSuccess_eq, dagOfIndex_circuit_optimalSuccess M hM (b * t)]

/-- **Exact Matched-Width Finite-Block Zero-Error Criterion on Amplified Matroid DAGs**:
a zero-error `(b * t, t)`-code on `dagPow G_M b` exists if and only if
`storageMax (circuitGraph M) (b * t) = 2 ^ ((b * t) * circuitD M)`.
(Asymptotic zero exponent does not imply finite attainment at fixed `t`.) -/
theorem dagPow_dagOfIndex_circuit_zeroError_matched_iff {m : ℕ}
    (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced) (b t : ℕ) :
    let G := dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)
    (∃ C : MultiUnicastCode (dagPow G b) (b * t) t, C.ZeroError) ↔
      IndexCoding.storageMax (IndexCoding.circuitGraph M) (b * t) =
        2 ^ ((b * t) * IndexCoding.circuitD M) := by
  intro G
  rw [dagPow_block_zeroError_iff, dagOfIndex_circuit_zeroError_iff M hM (b * t)]

/-- **Amplified Strong-Converse Success Exponent on `dagPow (dagOfIndex I k) b`**:
for `b > 0`, as `t → ∞`, the matched-width `(b * t, t)` optimal joint-success exponent
`-log₂(P*_{b}(t)) / t` converges to `b * max 0 (BroadcastRate I - k)`. -/
theorem dagPow_dagOfIndex_tendsto_successExponent {v : ℕ} (I : IndexCoding.IndexInstance v)
    (k b : ℕ) (hb : 0 < b) :
    Filter.Tendsto
      (fun t : ℕ =>
        -Real.logb 2 (⨆ C : MultiUnicastCode (dagPow (dagOfIndex I k) b) (b * t) t,
          1 - C.avgError) / (t : ℝ))
      Filter.atTop (nhds ((b : ℝ) * max 0 (IndexCoding.BroadcastRate I - (k : ℝ)))) := by
  have hsub : Filter.Tendsto (fun t : ℕ => b * t) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.mpr fun N =>
      Filter.eventually_atTop.mpr ⟨N, fun t ht => le_trans ht (Nat.le_mul_of_pos_left t hb)⟩
  have hbase := ((IndexDAG.tendsto_successExponent I k).comp hsub).const_mul (b : ℝ)
  refine hbase.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with t ht
  dsimp only [Function.comp_apply]
  rw [dagPow_dagOfIndex_optimalSuccess_eq I k b (b * t) t]
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  push_cast
  field_simp [hb_ne, ht_ne]

/-- **Amplified Matroid Strong-Converse Success Exponent on `dagPow G_M b`**:
for every reduced finite matroid `M` and `b > 0`, the matched-width `(b * t, t)` optimal
joint-success exponent on `dagPow G_M b` converges to `b * (β(I_M) - k)`, which is
`≥ 2 * b * M.entropyDistance` and vanishes if and only if `AlmostEntropic M`.
(Does not assert finite-block attainment or a computable positive separation.) -/
theorem dagPow_dagOfIndex_circuit_tendsto_successExponent {m : ℕ}
    (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced) (b : ℕ) (hb : 0 < b) :
    let G := dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)
    let E : ℝ := (b : ℝ) *
      (IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) - (IndexCoding.circuitK M : ℝ))
    Filter.Tendsto
      (fun t : ℕ =>
        -Real.logb 2 (⨆ C : MultiUnicastCode (dagPow G b) (b * t) t, 1 - C.avgError) / (t : ℝ))
      Filter.atTop (nhds E) ∧
    2 * (b : ℝ) * M.entropyDistance ≤ E ∧
    (E = 0 ↔ IndexCoding.AlmostEntropic M) := by
  intro G E
  have hkle := IndexCoding.circuitK_le_broadcastRate M hM
  have hmax : max (0 : ℝ)
      (IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) - (IndexCoding.circuitK M : ℝ)) =
      IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) - (IndexCoding.circuitK M : ℝ) :=
    max_eq_right (sub_nonneg.mpr hkle)
  have htend := dagPow_dagOfIndex_tendsto_successExponent
    (IndexCoding.circuitGraph M) (IndexCoding.circuitK M) b hb
  rw [hmax] at htend
  have hb_nn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hlo : 2 * (b : ℝ) * M.entropyDistance ≤ E := by
    have h := mul_le_mul_of_nonneg_left
      (IndexCoding.broadcastRate_two_mul_distance_lower_bound M hM) hb_nn
    dsimp only [E]
    linarith
  have hzero : E = 0 ↔ IndexCoding.AlmostEntropic M := by
    dsimp only [E]
    rw [mul_eq_zero, or_iff_right hb_ne, sub_eq_zero]
    exact IndexCoding.beta_eq_circuitK_iff_almostEntropic M hM
  exact ⟨htend, hlo, hzero⟩

/-- **Fixed-Error §6 Semidecision Bridge (`FixedErrorDAGOracle → r.e. Non-Almost-Entropic`)**:
combining `dagPow` fixed-error amplification (`dagNumericalOracle_of_fixedError_amp`) with
`rePred_not_almostEntropic_of_dagOracle`, any computable fixed-additive-error (`ε > 0`)
DAG oracle yields a partial-recursive semidecision procedure recognizing
`¬ IndexCoding.AlmostEntropic M` on reduced finite matroids. -/
theorem rePred_not_almostEntropic_of_fixedError_dagOracle
    {cap : ∀ {v : ℕ}, DAGNetwork v → ℝ}
    (hnn : ∀ {v : ℕ} (G : DAGNetwork v), 0 ≤ cap G)
    (hpow : ∀ {v : ℕ} (G : DAGNetwork v) (k : ℕ), 0 < k → cap (dagPow G k) = (k : ℝ) * cap G)
    (rawDagOfMatroid : IndexCoding.RawMatroid → RawDAG)
    (hraw_c : Computable rawDagOfMatroid)
    (hred : ∀ {m : ℕ} (M : IndexCoding.FiniteMatroid m), M.Reduced →
      ∃ (v nv : ℕ) (G : DAGNetwork v) (e : G.V ≃ Fin nv),
        0 < v ∧ rawDagOfMatroid M.toRaw = G.toRaw e ∧
        cap G ≤ 1 ∧ (cap G = 1 ↔ IndexCoding.AlmostEntropic M))
    {ε : ℝ} (hε : 0 < ε)
    (f : RawDAG → RawEstimate) (hf_c : Computable f)
    (hf_spec : ∀ {v nv : ℕ} (G : DAGNetwork v) (e : G.V ≃ Fin nv), 0 < v →
      |estimateValue (f (G.toRaw e)) - cap G| ≤ ε) :
    ∃ semidec : IndexCoding.RawMatroid →. Unit, Partrec semidec ∧
      ∀ {m : ℕ} (M : IndexCoding.FiniteMatroid m), M.Reduced →
        ((semidec M.toRaw).Dom ↔ ¬ IndexCoding.AlmostEntropic M) := by
  obtain ⟨g, hg_c, hg_spec⟩ :=
    dagNumericalOracle_of_fixedError_amp hnn hpow hε f hf_c hf_spec
  exact rePred_not_almostEntropic_of_dagOracle rawDagOfMatroid hraw_c hred g hg_c hg_spec

section AmplifiedIndexBridges

open scoped NNReal

/-- **Exact Finite-Block Error Characterization on Amplified Index-to-DAG Networks**
(bridging `IndexDAG.avgError_block_iff` through `dagPow`):
below half joint error (`p < 1 / 2`), a `(t, n)` code with `avgError ≤ p` exists on
`dagPow (dagOfIndex I k) b` if and only if
`max t (minBroadcastBits I t p ⌈/⌉ k) ≤ b * n`. -/
theorem dagPow_dagOfIndex_avgError_block_iff {v : ℕ} (I : IndexCoding.IndexInstance v)
    (k b t n : ℕ) (hv : 0 < v) (hk : 0 < k) {p : ℝ≥0} (hp : (p : ℝ) < 1 / 2) :
    (∃ C : MultiUnicastCode (dagPow (dagOfIndex I k) b) t n, C.avgError ≤ p) ↔
      max t (IndexCoding.minBroadcastBits I t p ⌈/⌉ k) ≤ b * n := by
  rw [dagPow_block_avgError_iff, IndexDAG.avgError_block_iff I k t (b * n) hv hk hp]

/-- **Exact Finite-Block Zero-Error Characterization on Amplified Index-to-DAG Networks**:
a zero-error `(t, n)` code exists on `dagPow (dagOfIndex I k) b` iff `t ≤ b * n` and
there is a zero-error `IndexCode I t (k * (b * n))`. -/
theorem dagPow_dagOfIndex_zeroError_block_iff {v : ℕ} (I : IndexCoding.IndexInstance v)
    (k b t n : ℕ) (hv : 0 < v) :
    (∃ C : MultiUnicastCode (dagPow (dagOfIndex I k) b) t n, C.ZeroError) ↔
      t ≤ b * n ∧ ∃ D : IndexCoding.IndexCode I t (k * (b * n)), ∀ x, D.Success x := by
  rw [dagPow_block_zeroError_iff, IndexDAG.zeroError_block_iff I k t (b * n) hv]

/-- **Eventual Exact Zero-Error Achievability on `dagPow (dagOfIndex I k) b`**
(bridging `IndexDAG.eventually_zeroError` through `dagPow`):
for every `0 < b`, `0 < r ≤ b` with `r * BroadcastRate I < b * k`, every sufficiently
large edge blocklength `n` admits a zero-error `(⌈r * n⌉₊, n)` code on
`dagPow (dagOfIndex I k) b`. -/
theorem dagPow_dagOfIndex_eventually_zeroError {v : ℕ} (I : IndexCoding.IndexInstance v)
    (k b : ℕ) (hb : 0 < b) {r : ℝ} (hr : 0 < r) (hrb : r ≤ (b : ℝ))
    (hcut : r * IndexCoding.BroadcastRate I < (b : ℝ) * (k : ℝ)) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ C : MultiUnicastCode (dagPow (dagOfIndex I k) b) ⌈r * (n : ℝ)⌉₊ n, C.ZeroError := by
  have hb_r : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hr' : 0 < r / (b : ℝ) := div_pos hr hb_r
  have hr'1 : r / (b : ℝ) ≤ 1 := (div_le_one hb_r).mpr hrb
  have hcut' : (r / (b : ℝ)) * IndexCoding.BroadcastRate I < (k : ℝ) := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hb_r]
    linarith
  have hsub : Filter.Tendsto (fun n : ℕ => b * n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.mpr fun N =>
      Filter.eventually_atTop.mpr ⟨N, fun n hn => le_trans hn (Nat.le_mul_of_pos_left n hb)⟩
  have hev := hsub.eventually (IndexDAG.eventually_zeroError I k hr' hr'1 hcut')
  filter_upwards [hev] with n h
  have hmul : r / (b : ℝ) * ((b * n : ℕ) : ℝ) = r * (n : ℝ) := by
    push_cast; field_simp [hb_r.ne']
  rw [hmul] at h
  rcases h with ⟨C, hC⟩
  exact ⟨groupDagPowCode (dagOfIndex I k) b ⌈r * (n : ℝ)⌉₊ n C,
    (groupDagPowCode_zeroError _ _ _ _ C).mpr hC⟩

/-- **Exact Asymptotic Scaling of Minimum Edge Blocklength on `dagPow (dagOfIndex I k) b`**:
for `0 < v`, `0 < k`, `0 < b` and any error-tolerance schedule `p t → δ < 1 / 2`, for all
sufficiently large `t` (and pointwise whenever `p t < 1 / 2`), the exact minimum edge
blocklength `n_min(t) = max t (minBroadcastBits I t (p t) ⌈/⌉ k) ⌈/⌉ b` achieving error
`≤ p t` at message length `t` characterizes code existence and satisfies
`n_min(t) / t → 1 / SymmetricNetCapacity (dagPow (dagOfIndex I k) b)`. -/
theorem dagPow_dagOfIndex_tendsto_minEdgeWidth {v : ℕ} (I : IndexCoding.IndexInstance v)
    (k b : ℕ) (hv : 0 < v) (hk : 0 < k) (hb : 0 < b)
    {p : ℕ → ℝ≥0} {δ : ℝ≥0} (hp : Filter.Tendsto p Filter.atTop (nhds δ))
    (hδ : (δ : ℝ) < 1 / 2) :
    let nMin (t : ℕ) : ℕ := max t (IndexCoding.minBroadcastBits I t (p t) ⌈/⌉ k) ⌈/⌉ b
    (∀ᶠ t : ℕ in Filter.atTop, ∀ n : ℕ,
      (∃ C : MultiUnicastCode (dagPow (dagOfIndex I k) b) t n, C.avgError ≤ p t) ↔
        nMin t ≤ n) ∧
    Filter.Tendsto (fun t : ℕ => (nMin t : ℝ) / (t : ℝ)) Filter.atTop
      (nhds (1 / SymmetricNetCapacity (dagPow (dagOfIndex I k) b))) := by
  intro nMin
  have hp_lt : ∀ᶠ t : ℕ in Filter.atTop, ((p t : ℝ≥0) : ℝ) < 1 / 2 :=
    (NNReal.tendsto_coe.mpr hp).eventually (gt_mem_nhds hδ)
  constructor
  · filter_upwards [hp_lt] with t hpt n
    rw [dagPow_dagOfIndex_avgError_block_iff I k b t n hv hk hpt,
      ← ceilDiv_le_iff_le_mul hb]
  · have hδ1 : δ < 1 := by
      have : (δ : ℝ) < (1 : ℝ) := hδ.trans (by norm_num)
      exact_mod_cast this
    have hmin_lim : Filter.Tendsto
        (fun t : ℕ => (IndexCoding.minBroadcastBits I t (p t) : ℝ) / (t : ℝ))
        Filter.atTop (nhds (IndexCoding.BroadcastRate I)) := by
      rw [IndexCoding.broadcastRate_eq_sub_storageRate]
      exact IndexCoding.tendsto_minBroadcastBits I hp hδ1
    have hk_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hb_r : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
    have hβ_pos : 0 < IndexCoding.BroadcastRate I :=
      lt_of_lt_of_le zero_lt_one (IndexCoding.broadcastRate_ge_one I hv)
    have htarget : 1 / SymmetricNetCapacity (dagPow (dagOfIndex I k) b) =
        max (1 : ℝ) (IndexCoding.BroadcastRate I / (k : ℝ)) / (b : ℝ) := by
      rw [symmetricNetCapacity_dagPow _ b hb, symmetricNetCapacity_dagOfIndex I k hv hk]
      rcases le_or_gt (IndexCoding.BroadcastRate I) (k : ℝ) with hle | hgt
      · have h1 : (1 : ℝ) ≤ (k : ℝ) / IndexCoding.BroadcastRate I := (one_le_div hβ_pos).mpr hle
        have h2 : IndexCoding.BroadcastRate I / (k : ℝ) ≤ 1 := (div_le_one hk_r).mpr hle
        rw [min_eq_left h1, max_eq_left h2, mul_one]
      · have h1 : (k : ℝ) / IndexCoding.BroadcastRate I ≤ 1 := (div_le_one hβ_pos).mpr hgt.le
        have h2 : (1 : ℝ) ≤ IndexCoding.BroadcastRate I / (k : ℝ) := (one_le_div hk_r).mpr hgt.le
        rw [min_eq_right h1, max_eq_right h2]
        field_simp [hb_r.ne', hk_r.ne', hβ_pos.ne']
    rw [htarget]
    have hmid_lim : Filter.Tendsto
        (fun t : ℕ => max (1 : ℝ)
          (((IndexCoding.minBroadcastBits I t (p t) : ℝ) / (t : ℝ)) / (k : ℝ)) / (b : ℝ))
        Filter.atTop
        (nhds (max (1 : ℝ) (IndexCoding.BroadcastRate I / (k : ℝ)) / (b : ℝ))) :=
      (tendsto_const_nhds.max (hmin_lim.div_const (k : ℝ))).div_const (b : ℝ)
    have herr_lim : Filter.Tendsto (fun t : ℕ => (2 : ℝ) / (t : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hhi_lim := hmid_lim.add herr_lim
    rw [add_zero] at hhi_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmid_lim hhi_lim ?_ ?_
    · filter_upwards [Filter.eventually_gt_atTop 0] with t ht
      have ht_r : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
      have hceil_k : (IndexCoding.minBroadcastBits I t (p t) : ℝ) / (k : ℝ) ≤
          ((IndexCoding.minBroadcastBits I t (p t) ⌈/⌉ k : ℕ) : ℝ) := by
        rw [div_le_iff₀ hk_r]
        have hnat : IndexCoding.minBroadcastBits I t (p t) ≤
            (IndexCoding.minBroadcastBits I t (p t) ⌈/⌉ k) * k := by
          rw [mul_comm]; exact (ceilDiv_le_iff_le_mul hk).mp le_rfl
        exact_mod_cast hnat
      have hceil_b : ((max t (IndexCoding.minBroadcastBits I t (p t) ⌈/⌉ k) : ℕ) : ℝ) / (b : ℝ) ≤
          (nMin t : ℝ) := by
        rw [div_le_iff₀ hb_r]
        have hnat : max t (IndexCoding.minBroadcastBits I t (p t) ⌈/⌉ k) ≤ nMin t * b := by
          rw [mul_comm]; exact (ceilDiv_le_iff_le_mul hb).mp le_rfl
        exact_mod_cast hnat
      have hmax_le : max (1 : ℝ)
          (((IndexCoding.minBroadcastBits I t (p t) : ℝ) / (t : ℝ)) / (k : ℝ)) ≤
          ((max t (IndexCoding.minBroadcastBits I t (p t) ⌈/⌉ k) : ℕ) : ℝ) / (t : ℝ) := by
        rw [Nat.cast_max, ← max_div_div_right ht_r.le, div_self ht_r.ne']
        refine max_le_max_left 1 ?_
        rw [div_right_comm]
        exact div_le_div_of_nonneg_right hceil_k ht_r.le
      calc max (1 : ℝ) (((IndexCoding.minBroadcastBits I t (p t) : ℝ) / (t : ℝ)) / (k : ℝ)) /
              (b : ℝ)
          ≤ (((max t (IndexCoding.minBroadcastBits I t (p t) ⌈/⌉ k) : ℕ) : ℝ) / (t : ℝ)) /
              (b : ℝ) := div_le_div_of_nonneg_right hmax_le hb_r.le
        _ = (((max t (IndexCoding.minBroadcastBits I t (p t) ⌈/⌉ k) : ℕ) : ℝ) / (b : ℝ)) /
              (t : ℝ) := div_right_comm _ _ _
        _ ≤ (nMin t : ℝ) / (t : ℝ) := div_le_div_of_nonneg_right hceil_b ht_r.le
    · have hceil_ub : ∀ (a d : ℕ), 0 < d → ((a ⌈/⌉ d : ℕ) : ℝ) ≤ (a : ℝ) / (d : ℝ) + 1 := by
        intro a d hd
        have hd_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
        have hnat : (a ⌈/⌉ d) * d ≤ a + d := by
          rcases eq_or_ne (a ⌈/⌉ d) 0 with h0 | hne
          · simp [h0]
          · have hlt : ¬ (a ⌈/⌉ d ≤ a ⌈/⌉ d - 1) := by omega
            have hgt : d * (a ⌈/⌉ d - 1) < a := by
              by_contra hle; push Not at hle
              exact hlt ((ceilDiv_le_iff_le_mul hd).mpr hle)
            have hsub : (a ⌈/⌉ d - 1) * d + d = (a ⌈/⌉ d) * d := by
              rw [← Nat.add_one_mul, Nat.sub_add_cancel (Nat.pos_of_ne_zero hne)]
            rw [Nat.mul_comm] at hgt
            omega
        have hr : ((a ⌈/⌉ d : ℕ) : ℝ) * (d : ℝ) ≤ (a : ℝ) + (d : ℝ) := by exact_mod_cast hnat
        have hdiv := div_le_div_of_nonneg_right hr hd_r.le
        rw [mul_div_cancel_right₀ _ hd_r.ne', add_div, div_self hd_r.ne'] at hdiv
        exact hdiv
      filter_upwards [Filter.eventually_gt_atTop 0] with t ht
      have ht_r : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
      have hceil_k_ub := hceil_ub (IndexCoding.minBroadcastBits I t (p t)) k hk
      have hceil_b_ub := hceil_ub (max t (IndexCoding.minBroadcastBits I t (p t) ⌈/⌉ k)) b hb
      have hmax_ub : ((max t (IndexCoding.minBroadcastBits I t (p t) ⌈/⌉ k) : ℕ) : ℝ) / (t : ℝ) ≤
          max (1 : ℝ) (((IndexCoding.minBroadcastBits I t (p t) : ℝ) / (t : ℝ)) / (k : ℝ)) +
            1 / (t : ℝ) := by
        rw [Nat.cast_max, ← max_div_div_right ht_r.le, div_self ht_r.ne']
        refine max_le (le_add_of_le_of_nonneg (le_max_left _ _) (by positivity)) ?_
        have h1 := div_le_div_of_nonneg_right hceil_k_ub ht_r.le
        rw [add_div, div_right_comm] at h1
        exact h1.trans (add_le_add (le_max_right _ _) le_rfl)
      have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      have h1bt : (1 / (t : ℝ)) / (b : ℝ) ≤ 1 / (t : ℝ) := by
        rw [div_le_iff₀ hb_r]
        exact le_mul_of_one_le_right (by positivity) hb_ge1
      calc (nMin t : ℝ) / (t : ℝ)
          ≤ (((max t (IndexCoding.minBroadcastBits I t (p t) ⌈/⌉ k) : ℕ) : ℝ) / (b : ℝ) + 1) /
              (t : ℝ) := div_le_div_of_nonneg_right hceil_b_ub ht_r.le
        _ = (((max t (IndexCoding.minBroadcastBits I t (p t) ⌈/⌉ k) : ℕ) : ℝ) / (t : ℝ)) /
              (b : ℝ) + 1 / (t : ℝ) := by rw [add_div, div_right_comm]
        _ ≤ (max (1 : ℝ) (((IndexCoding.minBroadcastBits I t (p t) : ℝ) / (t : ℝ)) / (k : ℝ)) +
              1 / (t : ℝ)) / (b : ℝ) + 1 / (t : ℝ) :=
            add_le_add (div_le_div_of_nonneg_right hmax_ub hb_r.le) le_rfl
        _ = max (1 : ℝ) (((IndexCoding.minBroadcastBits I t (p t) : ℝ) / (t : ℝ)) / (k : ℝ)) /
              (b : ℝ) + (1 / (t : ℝ)) / (b : ℝ) + 1 / (t : ℝ) := by rw [add_div, add_assoc]
        _ ≤ max (1 : ℝ) (((IndexCoding.minBroadcastBits I t (p t) : ℝ) / (t : ℝ)) / (k : ℝ)) /
              (b : ℝ) + 1 / (t : ℝ) + 1 / (t : ℝ) := by linarith
        _ = max (1 : ℝ) (((IndexCoding.minBroadcastBits I t (p t) : ℝ) / (t : ℝ)) / (k : ℝ)) /
              (b : ℝ) + 2 / (t : ℝ) := by ring

/-- **Strict Finite-Block Storage Certificate → Exact Matched-Width Zero-Error Codes on
`dagPow (dagOfIndex I k) b`** (bridging `StorageSet.xor_cover_amplification`):
if `I` admits a single nonempty `StorageSet I S` at blocklength `t > 0` with strict rate
slack `v - log₂ |S| / t < k`, then for every `b > 0` and all sufficiently large `m`,
`dagPow (dagOfIndex I k) b` admits an **exact zero-error** matched-width `(b * (m * t), m * t)`
code achieving symmetric rate `b`. -/
theorem dagPow_dagOfIndex_eventually_zeroError_matched_of_storageSet
    {v t : ℕ} {I : IndexCoding.IndexInstance v} {S : Finset (IndexCoding.Tuples v t)}
    (hS : IndexCoding.StorageSet I S) (hne : S.Nonempty) (ht : 0 < t)
    (k b : ℕ) (hb : 0 < b) (hslack : (v : ℝ) - Real.logb 2 S.card / (t : ℝ) < (k : ℝ)) :
    ∀ᶠ m : ℕ in Filter.atTop,
      ∃ C : MultiUnicastCode (dagPow (dagOfIndex I k) b) (b * (m * t)) (m * t), C.ZeroError := by
  obtain ⟨hcodes, hlim⟩ := hS.xor_cover_amplification hne ht
  have hsub : Filter.Tendsto (fun m : ℕ => b * m) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.mpr fun N =>
      Filter.eventually_atTop.mpr ⟨N, fun m hm => le_trans hm (Nat.le_mul_of_pos_left m hb)⟩
  have hlt : ∀ᶠ m : ℕ in Filter.atTop,
      ((⌈Real.logb 2 (IndexCoding.xorCoverBound v ((b * m) * t) (S.card ^ (b * m)))⌉₊ : ℝ) /
        (((b * m) * t : ℕ) : ℝ)) < (k : ℝ) :=
    (hlim.comp hsub).eventually (gt_mem_nhds hslack)
  filter_upwards [Filter.eventually_gt_atTop 0, hlt] with m hm hrate
  obtain ⟨_, D, hD⟩ := hcodes (b * m)
  have hbm_t_pos : (0 : ℝ) < (((b * m) * t : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.mul_pos hb hm) ht)
  have hbits_r : (⌈Real.logb 2
      (IndexCoding.xorCoverBound v ((b * m) * t) (S.card ^ (b * m)))⌉₊ : ℝ) ≤
      (k : ℝ) * (((b * m) * t : ℕ) : ℝ) :=
    ((div_lt_iff₀ hbm_t_pos).mp hrate).le
  have hbits : ⌈Real.logb 2
      (IndexCoding.xorCoverBound v ((b * m) * t) (S.card ^ (b * m)))⌉₊ ≤
      k * (b * (m * t)) := by
    have hnat : ⌈Real.logb 2
        (IndexCoding.xorCoverBound v ((b * m) * t) (S.card ^ (b * m)))⌉₊ ≤ k * ((b * m) * t) := by
      exact_mod_cast hbits_r
    simpa [Nat.mul_assoc] using hnat
  have hbm : ∀ (l : ℕ), (b * m) * t = l →
      ∃ D' : IndexCoding.IndexCode I l
          ⌈Real.logb 2 (IndexCoding.xorCoverBound v ((b * m) * t) (S.card ^ (b * m)))⌉₊,
        ∀ x, D'.Success x := by
    rintro _ rfl
    exact ⟨D, hD⟩
  obtain ⟨D', hD'⟩ := hbm (b * (m * t)) (Nat.mul_assoc b m t)
  let C0 : MultiUnicastCode (dagOfIndex I k) (b * (m * t)) (b * (m * t)) :=
    IndexDAG.route D' le_rfl hbits
  have hC0 : C0.ZeroError := fun x => (IndexDAG.route_success D' le_rfl hbits x).mpr (hD' x)
  exact ⟨groupDagPowCode (dagOfIndex I k) b (b * (m * t)) (m * t) C0,
    (groupDagPowCode_zeroError _ _ _ _ C0).mpr hC0⟩

/-- **Exact Groupcast Matroid Storage Identity for `G_M`** (eliminating both `β(I_M)` and
the auxiliary share incidence count `a`, bridging `CircuitAsymptoticStorageRate`):
for every reduced finite matroid `M` and both error conventions `z : Bool`,
- `C_net(G_M) = k / (k + (r(M) - γ_G(M)))`,
- `1 - C_net(G_M) = (r(M) - γ_G(M)) / (k + (r(M) - γ_G(M)))`,
- `C_net(G_M) = 1 ↔ γ_G(M) = r(M)`. -/
theorem dagOfIndex_circuit_groupcast_identity {m : ℕ} (M : IndexCoding.FiniteMatroid m)
    (hM : M.Reduced) (z : Bool) :
    let G := dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)
    let C := sSup {r | NetAchievableWithError G z r}
    let k : ℝ := IndexCoding.circuitK M
    let gGap : ℝ := (M.rank Finset.univ : ℝ) - IndexCoding.CircuitAsymptoticStorageRate M
    C = k / (k + gGap) ∧
      1 - C = gGap / (k + gGap) ∧
      (C = 1 ↔ IndexCoding.CircuitAsymptoticStorageRate M = (M.rank Finset.univ : ℝ)) := by
  intro G C k gGap
  have hC : C = k / IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) := by
    cases z
    · exact (dagOfIndex_circuit_capacities M hM).1
    · exact (dagOfIndex_circuit_capacities M hM).2
  have hdef := IndexCoding.deficit_eq_rank_sub_circuitAsymptoticStorageRate M hM
  have hβ_eq : IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) = k + gGap := by
    dsimp only [k, gGap]; linarith
  have hk_pos : 0 < k := Nat.cast_pos.mpr (IndexCoding.circuitK_pos M hM)
  have hβ_pos : 0 < k + gGap := by
    rw [← hβ_eq]
    exact lt_of_lt_of_le hk_pos (IndexCoding.circuitK_le_broadcastRate M hM)
  have hC_eq : C = k / (k + gGap) := by rwa [hβ_eq] at hC
  have h1_sub : 1 - C = gGap / (k + gGap) := by
    rw [hC_eq]; field_simp [hβ_pos.ne']; ring
  have hiff : C = 1 ↔ IndexCoding.CircuitAsymptoticStorageRate M = (M.rank Finset.univ : ℝ) := by
    rw [hC_eq, div_eq_one_iff_eq hβ_pos.ne']
    dsimp only [gGap]
    constructor <;> intro h <;> linarith
  exact ⟨hC_eq, h1_sub, hiff⟩

/-- **Amplified Groupcast Capacity Deficit on `dagPow G_M b`**:
`b - C_net(dagPow G_M b) = b * (r(M) - γ_G(M)) / (k + (r(M) - γ_G(M)))`, with
`C_net(dagPow G_M b) = b ↔ γ_G(M) = r(M)` (no `β(I_M)` or share count `a`). -/
theorem dagPow_dagOfIndex_circuit_groupcast_gap {m : ℕ} (M : IndexCoding.FiniteMatroid m)
    (hM : M.Reduced) (z : Bool) (b : ℕ) (hb : 0 < b) :
    let G := dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)
    let C := sSup {r | NetAchievableWithError (dagPow G b) z r}
    let k : ℝ := IndexCoding.circuitK M
    let gGap : ℝ := (M.rank Finset.univ : ℝ) - IndexCoding.CircuitAsymptoticStorageRate M
    (b : ℝ) - C = (b : ℝ) * gGap / (k + gGap) ∧
      (C = (b : ℝ) ↔ IndexCoding.CircuitAsymptoticStorageRate M = (M.rank Finset.univ : ℝ)) := by
  intro G C k gGap
  obtain ⟨_, h1, hiff⟩ := dagOfIndex_circuit_groupcast_identity M hM z
  have hpow : C = (b : ℝ) * sSup {r | NetAchievableWithError G z r} := by
    cases z
    · exact symmetricNetCapacity_dagPow G b hb
    · exact zeroErrorSymmetricNetCapacity_dagPow G b hb
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  constructor
  · rw [hpow, show (b : ℝ) - (b : ℝ) * sSup {r | NetAchievableWithError G z r} =
      (b : ℝ) * (1 - sSup {r | NetAchievableWithError G z r}) by ring, h1, mul_div_assoc]
  · rw [hpow, show (b : ℝ) * sSup {r | NetAchievableWithError G z r} = (b : ℝ) ↔
        sSup {r | NetAchievableWithError G z r} = 1 by
      constructor
      · intro h
        have h' : (b : ℝ) * sSup {r | NetAchievableWithError G z r} = (b : ℝ) * 1 := by
          simpa using h
        exact mul_left_cancel₀ hb_ne h'
      · intro h; simp [h], hiff]

/-- **Amplified Zero-Error Achievability on `dagPow G_M b` for Almost-Entropic Matroids**:
if `M` is reduced and almost entropic, then for every `b > 0` and every `0 < r < b`, all
sufficiently large `n` admit a zero-error `(⌈r * n⌉₊, n)` code on `dagPow G_M b`. -/
theorem dagPow_dagOfIndex_circuit_eventually_zeroError_of_almostEntropic
    {m : ℕ} (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced)
    (hAE : IndexCoding.AlmostEntropic M) (b : ℕ) (hb : 0 < b)
    {r : ℝ} (hr : 0 < r) (hrb : r < (b : ℝ)) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ C : MultiUnicastCode
          (dagPow (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) b)
          ⌈r * (n : ℝ)⌉₊ n, C.ZeroError := by
  have hβ := (IndexCoding.beta_eq_circuitK_iff_almostEntropic M hM).mpr hAE
  have hk_pos : (0 : ℝ) < (IndexCoding.circuitK M : ℝ) :=
    Nat.cast_pos.mpr (IndexCoding.circuitK_pos M hM)
  refine dagPow_dagOfIndex_eventually_zeroError (IndexCoding.circuitGraph M)
    (IndexCoding.circuitK M) b hb hr hrb.le ?_
  rw [hβ]
  exact mul_lt_mul_of_pos_right hrb hk_pos

/-- **Quantitative Amplified Zero-Error Achievability on `dagPow G_M b` from Matroid
Entropy Distance**: for any reduced finite matroid `M` with entropy distance `d`, any
`b > 0`, and any `0 < r` below the linear-sandwich threshold
`r * (k + (r(M) + 1 + 2 m) d / (1 + d)) < b * k`, all sufficiently large `n` admit a
zero-error `(⌈r * n⌉₊, n)` code on `dagPow G_M b`. -/
theorem dagPow_dagOfIndex_circuit_eventually_zeroError_of_entropyDistance
    {m : ℕ} (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced) (b : ℕ) (hb : 0 < b)
    {r : ℝ} (hr : 0 < r)
    (hcut : r * ((IndexCoding.circuitK M : ℝ) +
        ((M.rank Finset.univ : ℝ) + 1 + 2 * (m : ℝ)) * M.entropyDistance /
          (1 + M.entropyDistance)) < (b : ℝ) * (IndexCoding.circuitK M : ℝ)) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ C : MultiUnicastCode
          (dagPow (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) b)
          ⌈r * (n : ℝ)⌉₊ n, C.ZeroError := by
  have hk_pos : (0 : ℝ) < (IndexCoding.circuitK M : ℝ) :=
    Nat.cast_pos.mpr (IndexCoding.circuitK_pos M hM)
  obtain ⟨_, hdef, hhi⟩ := IndexCoding.quantitative_sandwich_linear M hM
  have hβ_le : IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) ≤
      (IndexCoding.circuitK M : ℝ) +
        ((M.rank Finset.univ : ℝ) + 1 + 2 * (m : ℝ)) * M.entropyDistance /
          (1 + M.entropyDistance) := by
    linarith
  have hcut' : r * IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) <
      (b : ℝ) * (IndexCoding.circuitK M : ℝ) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hβ_le hr.le) hcut
  have hrb : r ≤ (b : ℝ) := by
    have hkle := IndexCoding.circuitK_le_broadcastRate M hM
    have h1 : r * (IndexCoding.circuitK M : ℝ) < (b : ℝ) * (IndexCoding.circuitK M : ℝ) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hkle hr.le) hcut'
    exact (lt_of_mul_lt_mul_right h1 hk_pos.le).le
  exact dagPow_dagOfIndex_eventually_zeroError (IndexCoding.circuitGraph M)
    (IndexCoding.circuitK M) b hb hr hrb hcut'

/-- **Finite-Block Matroid Rank-Profile Extraction from an Amplified DAG Code**
(bridging `IndexCode.exists_fiber_deficit_bounds` + `storage_rank_dist_le` +
`storageEntropy_mains_mem` through `flattenDagPowCode` and `IndexDAG.toIndex`):
any finite-block `(t, n)` code `C` on `dagPow G_M b` (`0 < t`) achieving joint success
probability `≥ q > 0` yields a normalized finite-block entropy profile
`h ∈ entropyCone m` (almost entropic, obtained as the uniform successful-fiber main
entropy divided by `t`) approximating `M.rankProfile` in `ℓ_∞` to within
`(m - r(M)) * (((k * (b * n) : ℝ) - log₂ q) / t - k)`. -/
theorem dagPow_dagOfIndex_circuit_exists_entropyProfile_of_code
    {m b t n : ℕ} (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced)
    (C : MultiUnicastCode
      (dagPow (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) b) t n)
    (ht : 0 < t) {q : ℝ} (hq : 0 < q) (hs : q ≤ 1 - C.avgError) :
    ∃ h ∈ IndexCoding.entropyCone m,
      dist M.rankProfile h ≤
        ((m : ℝ) - (M.rank Finset.univ : ℝ)) *
          ((((IndexCoding.circuitK M * (b * n) : ℕ) : ℝ) - Real.logb 2 q) / (t : ℝ) -
            (IndexCoding.circuitK M : ℝ)) := by
  let C0 := flattenDagPowCode (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M))
    b t n C
  let D : IndexCoding.IndexCode (IndexCoding.circuitGraph M) t
      (IndexCoding.circuitK M * (b * n)) := IndexDAG.toIndex C0
  have hsD : q ≤ 1 - D.avgError := by
    rwa [IndexDAG.toIndex_avgError, flattenDagPowCode_avgError]
  obtain ⟨u, hne, _, hdef_ub⟩ := D.exists_fiber_deficit_bounds hM ht hq hsD
  let S := D.successSet.filter fun x => D.enc x = u
  have hS : IndexCoding.StorageSet (IndexCoding.circuitGraph M) S := D.storage_fiber u
  have hmem := IndexCoding.storageEntropy_mains_mem M hne ht
  have hdist := IndexCoding.storage_rank_dist_le hM hS hne ht
  have hmr_nn : (0 : ℝ) ≤ (m : ℝ) - (M.rank Finset.univ : ℝ) :=
    sub_nonneg.mpr (Nat.cast_le.mpr (IndexCoding.rank_lt_groundSize M hM).le)
  exact ⟨fun W => IndexCoding.storageEntropy S (IndexCoding.mains M W), hmem,
    hdist.trans (mul_le_mul_of_nonneg_left hdef_ub hmr_nn)⟩

/-- **Matched-Width Finite-Block Matroid Entropy-Distance Bound on `dagPow G_M b`**:
any matched-width `(b * n, n)` code `C` on `dagPow G_M b` (`0 < b`, `0 < n`) with joint
success probability `≥ q > 0` yields a normalized finite-block entropy profile
`h ∈ entropyCone m` with `dist M.rankProfile h ≤ (m - r(M)) * (-log₂ q / (b * n))`,
and in particular `M.entropyDistance ≤ (m - r(M)) * (-log₂ q / (b * n))`. -/
theorem dagPow_dagOfIndex_circuit_entropyDistance_le_of_matched_code
    {m b n : ℕ} (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced)
    (C : MultiUnicastCode
      (dagPow (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) b) (b * n) n)
    (hb : 0 < b) (hn : 0 < n) {q : ℝ} (hq : 0 < q) (hs : q ≤ 1 - C.avgError) :
    M.entropyDistance ≤
      ((m : ℝ) - (M.rank Finset.univ : ℝ)) * (-Real.logb 2 q / ((b * n : ℕ) : ℝ)) := by
  have hbn : 0 < b * n := Nat.mul_pos hb hn
  obtain ⟨h, hmem, hdist⟩ :=
    dagPow_dagOfIndex_circuit_exists_entropyProfile_of_code M hM C hbn hq hs
  have hsimp : (((IndexCoding.circuitK M * (b * n) : ℕ) : ℝ) - Real.logb 2 q) / ((b * n : ℕ) : ℝ) -
      (IndexCoding.circuitK M : ℝ) = -Real.logb 2 q / ((b * n : ℕ) : ℝ) := by
    have hbn_ne : ((b * n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hbn.ne'
    push_cast
    field_simp [hbn_ne]
    ring
  rw [hsimp] at hdist
  exact (Metric.infDist_le_dist_of_mem hmem).trans hdist

/-! ### Round 5 Quantitative Bridges: `flatWidthBound`, Strict `2d < β - k`, Fiber CMI Stability,
Matched Zero-Error / Flat-Lattice Equivalences, Entropic Variational & Min-Rank Formulas,
Groupcast-to-DAG Zero-Error Amplification, and Computable-Gap Conditional Uncomputability -/

section Round5QuantitativeBridges

/-- Every non-almost-entropic reduced finite matroid has `2 ≤ M.flatWidthBound`. -/
theorem flatWidthBound_ge_two_of_not_almostEntropic {m : ℕ} (M : IndexCoding.FiniteMatroid m)
    (hM : M.Reduced) (hnotAE : ¬ IndexCoding.AlmostEntropic M) :
    2 ≤ M.flatWidthBound := by
  have hpos := M.flatWidthBound_pos
  by_contra hlt
  have hw1 : M.flatWidthBound = 1 := by omega
  have hbd := IndexCoding.broadcastRate_flatWidth_lower_bound M hM
  rw [hw1] at hbd
  norm_num at hbd
  have hd0 : M.entropyDistance = 0 := le_antisymm hbd M.entropyDistance_nonneg
  exact hnotAE hd0

/-- **Sharpened `flatWidthBound` and Strict `2d` Deficit Transfer on `G_M`**
(bridging `broadcastRate_flatWidth_lower_bound` and `two_mul_entropyDistance_lt_deficit`
into `1 - C_net(G_M)` for both vanishing and zero error):
1. Unconditional multiplicative form (valid even when `w = 1`):
   `(2 * w - 1) * d ≤ ((w - 1) * k + (2 * w - 1) * d) * (1 - C_net(G_M))`.
2. Fractional form whenever `2 ≤ M.flatWidthBound`:
   `((2 * w - 1) * d) / ((w - 1) * k + (2 * w - 1) * d) ≤ 1 - C_net(G_M)`.
3. Strict dimension-free lower bound whenever `¬ AlmostEntropic M`:
   `2 * d / (k + 2 * d) < 1 - C_net(G_M)`. -/
theorem dagOfIndex_circuit_flatWidth_gap {m : ℕ} (M : IndexCoding.FiniteMatroid m)
    (hM : M.Reduced) (z : Bool) :
    let G := dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)
    let C := sSup {r | NetAchievableWithError G z r}
    let k : ℝ := (IndexCoding.circuitK M : ℝ)
    let d : ℝ := M.entropyDistance
    let w : ℝ := (M.flatWidthBound : ℝ)
    (2 * w - 1) * d ≤ ((w - 1) * k + (2 * w - 1) * d) * (1 - C) ∧
      (2 ≤ M.flatWidthBound →
        ((2 * w - 1) * d) / ((w - 1) * k + (2 * w - 1) * d) ≤ 1 - C) ∧
      (¬ IndexCoding.AlmostEntropic M → 2 * d / (k + 2 * d) < 1 - C) := by
  intro G C k d w
  have hk_pos_nat : 0 < IndexCoding.circuitK M := IndexCoding.circuitK_pos M hM
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos_nat
  have hβ_ge : k ≤ IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) :=
    IndexCoding.circuitK_le_broadcastRate M hM
  have hβ_pos : 0 < IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) :=
    lt_of_lt_of_le hk_pos hβ_ge
  have hcap : C = k / IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) := by
    have hc := dagOfIndex_circuit_capacities M hM
    cases z
    · exact hc.1
    · exact hc.2
  have hgap_eq : 1 - C = (IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) - k) /
      IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) := by
    rw [hcap]
    field_simp [hβ_pos.ne']
  have hfw : (2 * w - 1) * d ≤
      (w - 1) * (IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) - k) :=
    IndexCoding.broadcastRate_flatWidth_lower_bound M hM
  have hw_ge1 : (1 : ℝ) ≤ w := by
    change (1 : ℝ) ≤ (M.flatWidthBound : ℝ)
    exact_mod_cast M.flatWidthBound_pos
  have hd_nn : 0 ≤ d := M.entropyDistance_nonneg
  have hmult : (2 * w - 1) * d ≤ ((w - 1) * k + (2 * w - 1) * d) * (1 - C) := by
    rw [hgap_eq, mul_div_assoc', le_div_iff₀ hβ_pos]
    have hkey : (2 * w - 1) * d * k ≤
        (w - 1) * k * (IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) - k) := by
      have := mul_le_mul_of_nonneg_right hfw hk_pos.le
      linarith
    have hmul_sub : (2 * w - 1) * d * IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) =
        (2 * w - 1) * d * k +
          (2 * w - 1) * d * (IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) - k) := by
      ring
    linarith
  refine ⟨hmult, fun hw2 => ?_, fun hnotAE => ?_⟩
  · have hw2_r : (2 : ℝ) ≤ w := by
      change (2 : ℝ) ≤ (M.flatWidthBound : ℝ)
      exact_mod_cast hw2
    have hden_pos : 0 < (w - 1) * k + (2 * w - 1) * d := by nlinarith
    exact (div_le_iff₀ hden_pos).mpr (by linarith)
  · have hγ_ne : IndexCoding.AsymptoticStorageRate (IndexCoding.circuitGraph M) ≠
        (IndexCoding.circuitD M : ℝ) := fun h =>
      hnotAE ((IndexCoding.gamma_eq_circuitD_iff_almostEntropic M hM).mp h)
    have hγ_le : IndexCoding.AsymptoticStorageRate (IndexCoding.circuitGraph M) ≤
        (IndexCoding.circuitD M : ℝ) := by
      have h1 := (IndexCoding.broadcastRate_lower_sandwich M hM).2
      linarith
    have hγ_lt : IndexCoding.AsymptoticStorageRate (IndexCoding.circuitGraph M) <
        (IndexCoding.circuitD M : ℝ) := lt_of_le_of_ne hγ_le hγ_ne
    have hstrict : 2 * d <
        IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) - k := by
      have h1 := IndexCoding.two_mul_entropyDistance_lt_deficit M hM hγ_lt
      have h2 := (IndexCoding.broadcastRate_lower_sandwich M hM).2
      linarith
    have hden_pos : 0 < k + 2 * d := by linarith
    rw [hgap_eq, div_lt_div_iff₀ hden_pos hβ_pos]
    nlinarith

/-- **Amplified `flatWidthBound` and Strict `2d` Deficit Transfer on `dagPow G_M b`**:
scales `dagOfIndex_circuit_flatWidth_gap` by `b > 0` to `b - C_net(dagPow G_M b)`. -/
theorem dagPow_dagOfIndex_circuit_flatWidth_gap {m : ℕ} (M : IndexCoding.FiniteMatroid m)
    (hM : M.Reduced) (b : ℕ) (hb : 0 < b) (z : Bool) :
    let G := dagPow (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) b
    let C := sSup {r | NetAchievableWithError G z r}
    let k : ℝ := (IndexCoding.circuitK M : ℝ)
    let d : ℝ := M.entropyDistance
    let w : ℝ := (M.flatWidthBound : ℝ)
    (b : ℝ) * ((2 * w - 1) * d) ≤ ((w - 1) * k + (2 * w - 1) * d) * ((b : ℝ) - C) ∧
      (2 ≤ M.flatWidthBound →
        (b : ℝ) * (((2 * w - 1) * d) / ((w - 1) * k + (2 * w - 1) * d)) ≤ (b : ℝ) - C) ∧
      (¬ IndexCoding.AlmostEntropic M →
        (b : ℝ) * (2 * d / (k + 2 * d)) < (b : ℝ) - C) := by
  intro G C k d w
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hcap : C = (b : ℝ) * sSup {r | NetAchievableWithError
      (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) z r} := by
    cases z
    · exact symmetricNetCapacity_dagPow _ b hb
    · exact zeroErrorSymmetricNetCapacity_dagPow _ b hb
  have hsub : (b : ℝ) - C = (b : ℝ) * (1 - sSup {r | NetAchievableWithError
      (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) z r}) := by
    rw [hcap]; ring
  obtain ⟨h1, h2, h3⟩ := dagOfIndex_circuit_flatWidth_gap M hM z
  rw [hsub]
  refine ⟨?_, fun hw2 => ?_, fun hnotAE => ?_⟩
  · have hm := mul_le_mul_of_nonneg_left h1 hb_pos.le
    linarith
  · exact mul_le_mul_of_nonneg_left (h2 hw2) hb_pos.le
  · exact mul_lt_mul_of_pos_left (h3 hnotAE) hb_pos

/-- **Sharpened `flatWidthBound` & Strict `2d` Bound on the Matched-Width Strong-Converse
Success Exponent of `dagPow G_M b`**. -/
theorem dagPow_dagOfIndex_circuit_flatWidth_successExponent {m : ℕ}
    (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced) (b : ℕ) (hb : 0 < b) :
    let E : ℝ := (b : ℝ) *
      (IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) - (IndexCoding.circuitK M : ℝ))
    (2 * (M.flatWidthBound : ℝ) - 1) * ((b : ℝ) * M.entropyDistance) ≤
      ((M.flatWidthBound : ℝ) - 1) * E ∧
      (¬ IndexCoding.AlmostEntropic M → 2 * (b : ℝ) * M.entropyDistance < E) := by
  intro E
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  refine ⟨?_, fun hnotAE => ?_⟩
  · have hfw := IndexCoding.broadcastRate_flatWidth_lower_bound M hM
    have hm := mul_le_mul_of_nonneg_left hfw hb_pos.le
    dsimp only [E]
    linarith
  · have hγ_ne : IndexCoding.AsymptoticStorageRate (IndexCoding.circuitGraph M) ≠
        (IndexCoding.circuitD M : ℝ) := fun h =>
      hnotAE ((IndexCoding.gamma_eq_circuitD_iff_almostEntropic M hM).mp h)
    have hγ_le : IndexCoding.AsymptoticStorageRate (IndexCoding.circuitGraph M) ≤
        (IndexCoding.circuitD M : ℝ) := by
      have h1 := (IndexCoding.broadcastRate_lower_sandwich M hM).2
      have h2 := IndexCoding.circuitK_le_broadcastRate M hM
      linarith
    have hstrict := IndexCoding.two_mul_entropyDistance_lt_deficit M hM
      (lt_of_le_of_ne hγ_le hγ_ne)
    have h2 := (IndexCoding.broadcastRate_lower_sandwich M hM).2
    have hm : (b : ℝ) * (2 * M.entropyDistance) <
        (b : ℝ) * (IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) -
          (IndexCoding.circuitK M : ℝ)) :=
      mul_lt_mul_of_pos_left (by linarith) hb_pos
    dsimp only [E]
    linarith

/-- **Sharpened Finite-Block Exponential Strong Converse on `dagPow G_M b` via
`flatWidthBound`** (bridging `flatWidth_mul_entropyDistance_le_storageDeficit`):
whenever `2 ≤ M.flatWidthBound` (which holds automatically for every non-almost-entropic
reduced matroid), every rate-`≥ b` (`b * n ≤ t`, `0 < t`) code `C` on `dagPow G_M b`
satisfies `1 - C.avgError ≤ 2 ^ (-(((2 * w - 1) / (w - 1)) * d) * t)`, strictly beating
the `2 * d` exponent whenever `M.entropyDistance > 0`. -/
theorem dagPow_dagOfIndex_circuit_avgError_ge_flatWidth {m b t n : ℕ}
    (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced) (hw : 2 ≤ M.flatWidthBound)
    (C : MultiUnicastCode
      (dagPow (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) b) t n)
    (ht : 0 < t) (hbn : b * n ≤ t) :
    let α : ℝ := ((2 * (M.flatWidthBound : ℝ) - 1) / ((M.flatWidthBound : ℝ) - 1)) *
      M.entropyDistance
    1 - (C.avgError : ℝ) ≤ (2 : ℝ) ^ (-α * (t : ℝ)) ∧
      1 - (2 : ℝ) ^ (-α * (t : ℝ)) ≤ (C.avgError : ℝ) := by
  intro α
  suffices h : 1 - (C.avgError : ℝ) ≤ (2 : ℝ) ^ (-α * (t : ℝ)) by
    exact ⟨h, by linarith⟩
  by_cases hq0 : 1 - (C.avgError : ℝ) ≤ 0
  · exact hq0.trans (by positivity)
  · push Not at hq0
    set q : ℝ := 1 - (C.avgError : ℝ)
    let C0 := flattenDagPowCode
      (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) b t n C
    let D : IndexCoding.IndexCode (IndexCoding.circuitGraph M) t
        (IndexCoding.circuitK M * (b * n)) := IndexDAG.toIndex C0
    have hsD : q ≤ 1 - D.avgError := by
      rw [IndexDAG.toIndex_avgError, flattenDagPowCode_avgError]
    obtain ⟨u, hne, _, hdef_ub⟩ := D.exists_fiber_deficit_bounds hM ht hq0 hsD
    let S := D.successSet.filter fun x => D.enc x = u
    have hS : IndexCoding.StorageSet (IndexCoding.circuitGraph M) S := D.storage_fiber u
    have hfw := IndexCoding.flatWidth_mul_entropyDistance_le_storageDeficit hM hS hne ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    have hw1_pos : (0 : ℝ) < (M.flatWidthBound : ℝ) - 1 := by
      have hw2_r : (2 : ℝ) ≤ (M.flatWidthBound : ℝ) := by exact_mod_cast hw
      linarith
    have hdef_le_log : IndexCoding.storageDeficit M S ≤ -Real.logb 2 q / (t : ℝ) := by
      have hk_nn : (0 : ℝ) ≤ (IndexCoding.circuitK M : ℝ) := Nat.cast_nonneg _
      have hbn_r : ((b * n : ℕ) : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hbn
      have hratio : ((IndexCoding.circuitK M * (b * n) : ℕ) : ℝ) / (t : ℝ) ≤
          (IndexCoding.circuitK M : ℝ) := by
        rw [div_le_iff₀ ht_pos, Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left hbn_r hk_nn
      have hsplit : (((IndexCoding.circuitK M * (b * n) : ℕ) : ℝ) - Real.logb 2 q) / (t : ℝ) -
          (IndexCoding.circuitK M : ℝ) =
          (((IndexCoding.circuitK M * (b * n) : ℕ) : ℝ) / (t : ℝ) -
            (IndexCoding.circuitK M : ℝ)) + (-Real.logb 2 q / (t : ℝ)) := by
        ring
      linarith
    have hα_le : α ≤ -Real.logb 2 q / (t : ℝ) := by
      dsimp only [α]
      rw [div_mul_eq_mul_div, div_le_iff₀ hw1_pos]
      have hmul := mul_le_mul_of_nonneg_left hdef_le_log hw1_pos.le
      linarith
    have hlog_le : Real.logb 2 q ≤ -α * (t : ℝ) := by
      have hmul := (le_div_iff₀ ht_pos).mp hα_le
      linarith
    calc q = (2 : ℝ) ^ Real.logb 2 q := (Real.rpow_logb (by norm_num) (by norm_num) hq0).symm
      _ ≤ (2 : ℝ) ^ (-α * (t : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog_le

/-- **Finite-Block Bottleneck-Cut Fiber Submodularity & Conditional Mutual Information
Stability on `dagPow G_M b`** (bridging `storage_rank_submod_dist_le`,
`storage_rank_mutualInfo_lower`, `storage_rank_dist_le`, and
`flatWidth_mul_entropyDistance_le_storageDeficit` through `flattenDagPowCode` and
`IndexDAG.toIndex`):
any `(t, n)` code `C` on `dagPow G_M b` (`0 < t`) achieving joint success probability
`≥ q > 0` admits a bottleneck-cut transcript `u` whose explicit cut fiber
`S = C.successSet.filter (fun x => IndexDAG.cut (flattenDagPowCode _ b t n C) x = u)` is a
nonempty storage set with deficit at most `δ_ub = ((k * (b * n) : ℝ) - log₂ q) / t - k`,
and whose main entropy profile simultaneously satisfies the `flatWidthBound` inequality,
conditional mutual information stability
`|I_S(A; B | A ∩ B) - (r(A) + r(B) - r(A ∪ B) - r(A ∩ B))| ≤ δ_ub`, mutual information lower
bound `r(A) + r(B) - r(A ∪ B) - δ_ub ≤ I_S(A; B)`, and rank-profile `ℓ_∞` proximity
`(m - r(M)) * δ_ub`. -/
theorem dagPow_dagOfIndex_circuit_exists_fiber_submod_stability
    {m b t n : ℕ} (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced)
    (C : MultiUnicastCode
      (dagPow (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) b) t n)
    (ht : 0 < t) {q : ℝ} (hq : 0 < q) (hs : q ≤ 1 - C.avgError) :
    let δ_ub : ℝ := (((IndexCoding.circuitK M * (b * n) : ℕ) : ℝ) - Real.logb 2 q) / (t : ℝ) -
      (IndexCoding.circuitK M : ℝ)
    let C0 := flattenDagPowCode
      (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) b t n C
    ∃ u : IndexCoding.Bits (IndexCoding.circuitK M * (b * n)),
      let S := C.successSet.filter fun x => IndexDAG.cut C0 x = u
      S.Nonempty ∧
      IndexCoding.StorageSet (IndexCoding.circuitGraph M) S ∧
      IndexCoding.storageDeficit M S ≤ δ_ub ∧
      (2 * (M.flatWidthBound : ℝ) - 1) * M.entropyDistance ≤
        ((M.flatWidthBound : ℝ) - 1) * IndexCoding.storageDeficit M S ∧
      (∀ A B : Finset (Fin m),
        |IndexCoding.storageMutualInfo S (IndexCoding.mains M A) (IndexCoding.mains M B) -
          IndexCoding.storageEntropy S (IndexCoding.mains M (A ∩ B)) -
          ((M.rank A : ℝ) + (M.rank B : ℝ) - (M.rank (A ∪ B) : ℝ) -
            (M.rank (A ∩ B) : ℝ))| ≤ δ_ub) ∧
      (∀ A B : Finset (Fin m),
        (M.rank A : ℝ) + (M.rank B : ℝ) - (M.rank (A ∪ B) : ℝ) - δ_ub ≤
          IndexCoding.storageMutualInfo S (IndexCoding.mains M A) (IndexCoding.mains M B)) ∧
      dist M.rankProfile (fun W => IndexCoding.storageEntropy S (IndexCoding.mains M W)) ≤
        ((m : ℝ) - (M.rank Finset.univ : ℝ)) * δ_ub := by
  intro δ_ub C0
  let D : IndexCoding.IndexCode (IndexCoding.circuitGraph M) t
      (IndexCoding.circuitK M * (b * n)) := IndexDAG.toIndex C0
  have hsD : q ≤ 1 - D.avgError := by
    rwa [IndexDAG.toIndex_avgError, flattenDagPowCode_avgError]
  obtain ⟨u, hne, _, hdef_ub⟩ := D.exists_fiber_deficit_bounds hM ht hq hsD
  have hSeq : (C.successSet.filter fun x => IndexDAG.cut C0 x = u) =
      D.successSet.filter fun x => D.enc x = u := by
    rw [IndexDAG.toIndex_successSet, flattenDagPowCode_successSet]
    rfl
  let S := D.successSet.filter fun x => D.enc x = u
  have hS : IndexCoding.StorageSet (IndexCoding.circuitGraph M) S := D.storage_fiber u
  have hmr_nn : (0 : ℝ) ≤ (m : ℝ) - (M.rank Finset.univ : ℝ) :=
    sub_nonneg.mpr (Nat.cast_le.mpr (IndexCoding.rank_lt_groundSize M hM).le)
  refine ⟨u, ?_⟩
  dsimp only
  rw [hSeq]
  refine ⟨hne, hS, hdef_ub,
    IndexCoding.flatWidth_mul_entropyDistance_le_storageDeficit hM hS hne ht,
    fun A B => (IndexCoding.storage_rank_submod_dist_le hM hS hne ht A B).trans hdef_ub,
    fun A B => ?_,
    (IndexCoding.storage_rank_dist_le hM hS hne ht).trans
      (mul_le_mul_of_nonneg_left hdef_ub hmr_nn)⟩
  have hmi := IndexCoding.storage_rank_mutualInfo_lower hM hS hne ht A B
  linarith

/-- **Matched-Width Fiber Submodularity & CMI Stability on `dagPow G_M b`**:
specializes `dagPow_dagOfIndex_circuit_exists_fiber_submod_stability` to `(b * n, n)`,
surfacing the explicit bottleneck-cut fiber `u` and simplifying the deficit bound to
`-log₂ q / (b * n)`. -/
theorem dagPow_dagOfIndex_circuit_exists_fiber_submod_stability_matched
    {m b n : ℕ} (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced)
    (C : MultiUnicastCode
      (dagPow (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) b) (b * n) n)
    (hb : 0 < b) (hn : 0 < n) {q : ℝ} (hq : 0 < q) (hs : q ≤ 1 - C.avgError) :
    let δ_ub : ℝ := -Real.logb 2 q / ((b * n : ℕ) : ℝ)
    let C0 := flattenDagPowCode
      (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) b (b * n) n C
    ∃ u : IndexCoding.Bits (IndexCoding.circuitK M * (b * n)),
      let S := C.successSet.filter fun x => IndexDAG.cut C0 x = u
      S.Nonempty ∧
      IndexCoding.StorageSet (IndexCoding.circuitGraph M) S ∧
      IndexCoding.storageDeficit M S ≤ δ_ub ∧
      (∀ A B : Finset (Fin m),
        |IndexCoding.storageMutualInfo S (IndexCoding.mains M A) (IndexCoding.mains M B) -
          IndexCoding.storageEntropy S (IndexCoding.mains M (A ∩ B)) -
          ((M.rank A : ℝ) + (M.rank B : ℝ) - (M.rank (A ∪ B) : ℝ) -
            (M.rank (A ∩ B) : ℝ))| ≤ δ_ub) ∧
      (∀ A B : Finset (Fin m),
        (M.rank A : ℝ) + (M.rank B : ℝ) - (M.rank (A ∪ B) : ℝ) - δ_ub ≤
          IndexCoding.storageMutualInfo S (IndexCoding.mains M A) (IndexCoding.mains M B)) := by
  intro δ_ub C0
  have hbn : 0 < b * n := Nat.mul_pos hb hn
  obtain ⟨u, hne, hS, hdef, _, hsub, hmi, _⟩ :=
    dagPow_dagOfIndex_circuit_exists_fiber_submod_stability M hM C hbn hq hs
  have hsimp : (((IndexCoding.circuitK M * (b * n) : ℕ) : ℝ) - Real.logb 2 q) / ((b * n : ℕ) : ℝ) -
      (IndexCoding.circuitK M : ℝ) = δ_ub := by
    have hbn_ne : ((b * n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hbn.ne'
    dsimp only [δ_ub]
    push_cast
    field_simp [hbn_ne]
    ring
  rw [hsimp] at hdef hsub hmi
  exact ⟨u, hne, hS, hdef, hsub, hmi⟩

/-- **Exact Matched-Width Finite-Block Zero-Error ↔ Groupcast ↔ Flat-Lattice Equivalence on
`dagPow G_M b`**:
for every reduced matroid `M` and `b, t : ℕ`, a zero-error `(b * t, t)` multi-unicast code
on `dagPow G_M b` exists iff `circuitStorageMax M (b * t) = 2 ^ ((b * t) * r(M))` iff
there is a full-rank `CircuitStorageSet M Z` at blocklength `b * t` iff the `2^(b * t)`-ary
flat-lattice agreement maximum `agreementMax M.flats (2 ^ (b * t))` attains `2 ^ ((b * t) * r(M))`. -/
theorem dagPow_dagOfIndex_circuit_zeroError_matched_iff_flat_agreementMax {m : ℕ}
    (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced) (b t : ℕ) :
    (∃ C : MultiUnicastCode
      (dagPow (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) b) (b * t) t,
        C.ZeroError) ↔
      IndexCoding.circuitStorageMax M (b * t) = 2 ^ ((b * t) * M.rank Finset.univ) ∧
      (∃ Z : Finset (IndexCoding.Tuples m (b * t)),
        IndexCoding.CircuitStorageSet M Z ∧ Z.card = 2 ^ ((b * t) * M.rank Finset.univ)) ∧
      IndexCoding.agreementMax M.flats (2 ^ (b * t)) = 2 ^ ((b * t) * M.rank Finset.univ) := by
  have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) (IndexCoding.rank_lt_groundSize M hM)
  have hv : 0 < m + IndexCoding.incidenceCount M := lt_of_lt_of_le hm_pos (Nat.le_add_right _ _)
  rw [dagPow_dagOfIndex_zeroError_block_iff _ _ b (b * t) t hv]
  have h1 : (b * t ≤ b * t ∧
      ∃ D : IndexCoding.IndexCode (IndexCoding.circuitGraph M) (b * t)
        (IndexCoding.circuitK M * (b * t)), ∀ x, D.Success x) ↔
      IndexCoding.circuitStorageMax M (b * t) = 2 ^ ((b * t) * M.rank Finset.univ) := by
    rw [and_iff_right le_rfl, IndexCoding.zeroError_circuitK_iff_circuitStorageMax M hM (b * t)]
  have h2 : (∃ D : IndexCoding.IndexCode (IndexCoding.circuitGraph M) (b * t)
        (IndexCoding.circuitK M * (b * t)), ∀ x, D.Success x) ↔
      ∃ Z : Finset (IndexCoding.Tuples m (b * t)),
        IndexCoding.CircuitStorageSet M Z ∧ Z.card = 2 ^ ((b * t) * M.rank Finset.univ) :=
    IndexCoding.zeroError_circuitK_iff_exists_circuit_mains M hM (b * t)
  have h3 := IndexCoding.circuitStorageMax_eq_agreementMax M (b * t)
  constructor
  · intro h
    have hmax := h1.mp h
    exact ⟨hmax, h2.mp h.2, h3.symm.trans hmax⟩
  · rintro ⟨hmax, _, _⟩
    exact h1.mpr hmax

/-- **Groupcast-to-DAG Zero-Error Code Amplification on `dagPow G_M b`**
(bridging `CircuitStorageSet.xor_cover_amplification` through `IndexDAG.route` and
`groupDagPowCode`):
given any nonempty main-only `CircuitStorageSet M Z` at blocklength `t > 0` for a reduced
matroid `M` and `b > 0`, for every edge-per-message ratio `s > (2m - log₂ |Z| / t) / (b * k)`,
every sufficiently large `n` admits a zero-error `(n * t, ⌈s * (n * t)⌉₊)` multi-unicast
code on `dagPow G_M b` built explicitly from XOR share splitting and cover amplification. -/
theorem dagPow_dagOfIndex_circuit_eventually_zeroError_of_circuitStorageSet {m t : ℕ}
    (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced)
    {Z : Finset (IndexCoding.Tuples m t)} (hZ : IndexCoding.CircuitStorageSet M Z)
    (hne : Z.Nonempty) (ht : 0 < t) (b : ℕ) (hb : 0 < b) {s : ℝ}
    (hs : (2 * (m : ℝ) - Real.logb 2 (Z.card : ℝ) / (t : ℝ)) /
      ((b : ℝ) * (IndexCoding.circuitK M : ℝ)) < s) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ C : MultiUnicastCode
        (dagPow (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) b)
        (n * t) ⌈s * ((n * t : ℕ) : ℝ)⌉₊, C.ZeroError := by
  obtain ⟨hcodes, hlim⟩ := hZ.xor_cover_amplification hM hne ht
  have hk_pos : (0 : ℝ) < (IndexCoding.circuitK M : ℝ) :=
    Nat.cast_pos.mpr (IndexCoding.circuitK_pos M hM)
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hbk_pos : (0 : ℝ) < (b : ℝ) * (IndexCoding.circuitK M : ℝ) := mul_pos hb_pos hk_pos
  have hs_mul : 2 * (m : ℝ) - Real.logb 2 (Z.card : ℝ) / (t : ℝ) <
      s * ((b : ℝ) * (IndexCoding.circuitK M : ℝ)) := by
    rwa [div_lt_iff₀ hbk_pos] at hs
  have hZ_le_rank : Real.logb 2 (Z.card : ℝ) / (t : ℝ) ≤ (M.rank Finset.univ : ℝ) := by
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    have hZ_pos : (0 : ℝ) < (Z.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    have hcard : (Z.card : ℝ) ≤ (2 : ℝ) ^ (t * M.rank Finset.univ) := by
      have h1 := hZ.card_le.trans (IndexCoding.circuitStorageMax_le_pow_rank M t)
      exact_mod_cast h1
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hZ_pos hcard
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_mul] at hlog
    exact (div_le_iff₀ ht_pos).mpr (by linarith)
  have hkr : (IndexCoding.circuitK M : ℝ) + (M.rank Finset.univ : ℝ) = 2 * (m : ℝ) := by
    have hle : M.rank Finset.univ ≤ 2 * m :=
      (M.rank_le_card Finset.univ).trans (by rw [Finset.card_fin]; omega)
    have hnat : IndexCoding.circuitK M + M.rank Finset.univ = 2 * m := by
      unfold IndexCoding.circuitK
      omega
    exact_mod_cast hnat
  have hge_k : (IndexCoding.circuitK M : ℝ) ≤
      2 * (m : ℝ) - Real.logb 2 (Z.card : ℝ) / (t : ℝ) := by linarith
  have hs_ge : (1 : ℝ) / (b : ℝ) < s := by
    have h1 : (IndexCoding.circuitK M : ℝ) < s * ((b : ℝ) * (IndexCoding.circuitK M : ℝ)) :=
      lt_of_le_of_lt hge_k hs_mul
    have h2 : (1 : ℝ) < s * (b : ℝ) := by nlinarith
    exact (div_lt_iff₀ hb_pos).mpr (by linarith)
  have hev_rate := hlim.eventually (gt_mem_nhds hs_mul)
  filter_upwards [hev_rate, Filter.eventually_gt_atTop 0] with n hrate hn
  have hnt_pos : 0 < n * t := Nat.mul_pos hn ht
  have hnt_r : (0 : ℝ) < ((n * t : ℕ) : ℝ) := Nat.cast_pos.mpr hnt_pos
  set N : ℕ := ⌈s * ((n * t : ℕ) : ℝ)⌉₊
  have hN_ge : s * ((n * t : ℕ) : ℝ) ≤ (N : ℝ) := Nat.le_ceil _
  have hnt_le_bN : n * t ≤ b * N := by
    have h1 : ((n * t : ℕ) : ℝ) ≤ ((b * N : ℕ) : ℝ) := by
      have h2 : (1 : ℝ) / (b : ℝ) * ((n * t : ℕ) : ℝ) ≤ s * ((n * t : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hs_ge.le hnt_r.le
      have h3 : (1 : ℝ) / (b : ℝ) * ((n * t : ℕ) : ℝ) ≤ (N : ℝ) := h2.trans hN_ge
      have h4 := mul_le_mul_of_nonneg_left h3 hb_pos.le
      have h5 : (b : ℝ) * ((1 : ℝ) / (b : ℝ) * ((n * t : ℕ) : ℝ)) = ((n * t : ℕ) : ℝ) := by
        field_simp [hb_pos.ne']
      have hcast : ((b * N : ℕ) : ℝ) = (b : ℝ) * (N : ℝ) := Nat.cast_mul b N
      linarith
    exact_mod_cast h1
  set bits : ℕ :=
    ⌈Real.logb 2 (IndexCoding.xorCoverBound (m + IndexCoding.incidenceCount M) (n * t)
      ((Z.card * 2 ^ (t * (IndexCoding.incidenceCount M - m))) ^ n))⌉₊
  have hbits_le : bits ≤ IndexCoding.circuitK M * (b * N) := by
    have h1 : (bits : ℝ) < s * ((b : ℝ) * (IndexCoding.circuitK M : ℝ)) * ((n * t : ℕ) : ℝ) :=
      (div_lt_iff₀ hnt_r).mp hrate
    have h2 : s * ((b : ℝ) * (IndexCoding.circuitK M : ℝ)) * ((n * t : ℕ) : ℝ) ≤
        ((IndexCoding.circuitK M * (b * N) : ℕ) : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hN_ge hbk_pos.le
      have hcast : ((IndexCoding.circuitK M * (b * N) : ℕ) : ℝ) =
          (IndexCoding.circuitK M : ℝ) * ((b : ℝ) * (N : ℝ)) := by
        rw [Nat.cast_mul, Nat.cast_mul]
      linarith
    have hlt_r : (bits : ℝ) < ((IndexCoding.circuitK M * (b * N) : ℕ) : ℝ) := lt_of_lt_of_le h1 h2
    exact_mod_cast hlt_r.le
  obtain ⟨D, hD⟩ := hcodes n
  let D' : IndexCoding.IndexCode (IndexCoding.circuitGraph M) (n * t)
      (IndexCoding.circuitK M * (b * N)) :=
    { enc := fun x j => if hj : j.1 < bits then D.enc x ⟨j.1, hj⟩ else 0
      dec := fun i u y => D.dec i (fun j => u ⟨j.1, lt_of_lt_of_le j.2 hbits_le⟩) y }
  have hD' : ∀ x, D'.Success x := fun x i => by
    simp only [D']
    have hproj : (fun j : Fin bits =>
        if hj : (j : ℕ) < bits then D.enc x ⟨(j : ℕ), hj⟩ else 0) = D.enc x := by
      funext j
      simp [j.2]
    rw [hproj]
    exact hD x i
  have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) (IndexCoding.rank_lt_groundSize M hM)
  have hv : 0 < m + IndexCoding.incidenceCount M := lt_of_lt_of_le hm_pos (Nat.le_add_right _ _)
  exact (dagPow_dagOfIndex_zeroError_block_iff
    (IndexCoding.circuitGraph M) (IndexCoding.circuitK M) b (n * t) N hv).mpr
    ⟨hnt_le_bN, D', hD'⟩

/-- **Piecewise Min-Rank Capacity-Gap Sandwich on `dagPow G_M b`**
(bridging `circuitD_sub_gamma_le_min_rank_linear` and
`circuitD_sub_gamma_le_min_rank_balanced`):
for every reduced matroid `M`, `b > 0`, and both error conventions `z`:
1. Unconditional floor & piecewise linear upper gap bound:
   `b - C_net(dagPow G_M b) ≤ b * min (r(M) / (2m)) (((r(M) + 1 + 2m) * d) / (k * (1 + d) + (r(M) + 1 + 2m) * d))`,
   in particular `(b : ℝ) * (k / (2 * m)) ≤ C_net(dagPow G_M b)`.
2. Unconditional piecewise balanced upper gap bound:
   `b - C_net(dagPow G_M b) ≤ b * min (r(M) / (2m)) (((k + 1) * d) / (k + d))`. -/
theorem dagPow_dagOfIndex_circuit_min_rank_gap {m : ℕ} (M : IndexCoding.FiniteMatroid m)
    (hM : M.Reduced) (b : ℕ) (hb : 0 < b) (z : Bool) :
    let G := dagPow (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) b
    let C := sSup {r | NetAchievableWithError G z r}
    let k : ℝ := (IndexCoding.circuitK M : ℝ)
    let rM : ℝ := (M.rank Finset.univ : ℝ)
    let d : ℝ := M.entropyDistance
    (b : ℝ) - C ≤ (b : ℝ) * min (rM / (2 * (m : ℝ)))
      (((rM + 1 + 2 * (m : ℝ)) * d) / (k * (1 + d) + (rM + 1 + 2 * (m : ℝ)) * d)) ∧
      (b : ℝ) * (k / (2 * (m : ℝ))) ≤ C ∧
      (b : ℝ) - C ≤ (b : ℝ) * min (rM / (2 * (m : ℝ))) (((k + 1) * d) / (k + d)) := by
  intro G C k rM d
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (IndexCoding.circuitK_pos M hM)
  have hm_pos : (0 : ℝ) < (m : ℝ) :=
    Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le _) (IndexCoding.rank_lt_groundSize M hM))
  have hβ_ge : k ≤ IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) :=
    IndexCoding.circuitK_le_broadcastRate M hM
  have hβ_pos : 0 < IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) :=
    lt_of_lt_of_le hk_pos hβ_ge
  have hcap1 : sSup {r | NetAchievableWithError
      (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) z r} =
      k / IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) := by
    have hc := dagOfIndex_circuit_capacities M hM
    cases z
    · exact hc.1
    · exact hc.2
  have hcap : C = (b : ℝ) * (k / IndexCoding.BroadcastRate (IndexCoding.circuitGraph M)) := by
    rw [← hcap1]
    exact sSup_netAchievable_dagPow _ z b hb
  have hkr : k + rM = 2 * (m : ℝ) := by
    have hle : M.rank Finset.univ ≤ 2 * m :=
      (M.rank_le_card Finset.univ).trans (by rw [Finset.card_fin]; omega)
    have hnat : IndexCoding.circuitK M + M.rank Finset.univ = 2 * m := by
      unfold IndexCoding.circuitK
      omega
    change (IndexCoding.circuitK M : ℝ) + (M.rank Finset.univ : ℝ) = 2 * (m : ℝ)
    exact_mod_cast hnat
  have hdef_le_rM : IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) - k ≤ rM := by
    have h1 := (IndexCoding.broadcastRate_lower_sandwich M hM).2
    have h2 := (IndexCoding.circuitD_sub_gamma_le_min_rank_linear M hM).trans (min_le_left _ _)
    linarith
  have hβ_le_2m : IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) ≤ 2 * (m : ℝ) := by
    linarith
  have h1C_le_rank : 1 - k / IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) ≤
      rM / (2 * (m : ℝ)) := by
    have hsub : 1 - k / IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) =
        (IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) - k) /
          IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) := by
      field_simp [hβ_pos.ne']
    rw [hsub, div_le_div_iff₀ hβ_pos (by linarith)]
    nlinarith
  have h1C_le_lin : 1 - k / IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) ≤
      ((rM + 1 + 2 * (m : ℝ)) * d) / (k * (1 + d) + (rM + 1 + 2 * (m : ℝ)) * d) := by
    have h1 := (IndexCoding.broadcastRate_lower_sandwich M hM).2
    have h2 := (IndexCoding.circuitD_sub_gamma_le_min_rank_linear M hM).trans (min_le_right _ _)
    have hd_nn : 0 ≤ d := M.entropyDistance_nonneg
    have h1d_pos : 0 < 1 + d := by linarith
    have hdef_le : (IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) - k) * (1 + d) ≤
        (rM + 1 + 2 * (m : ℝ)) * d := by
      have h3 : IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) - k ≤
          (rM + 1 + 2 * (m : ℝ)) * d / (1 + d) := by linarith
      exact (le_div_iff₀ h1d_pos).mp h3
    have hden_pos : 0 < k * (1 + d) + (rM + 1 + 2 * (m : ℝ)) * d := by positivity
    have hsub : 1 - k / IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) =
        (IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) - k) /
          IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) := by
      field_simp [hβ_pos.ne']
    rw [hsub, div_le_div_iff₀ hβ_pos hden_pos]
    nlinarith
  have hC_ge_floor : (b : ℝ) * (k / (2 * (m : ℝ))) ≤ C := by
    rw [hcap]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hk_pos.le hβ_pos hβ_le_2m) hb_pos.le
  have hsub_b : (b : ℝ) - C = (b : ℝ) *
      (1 - k / IndexCoding.BroadcastRate (IndexCoding.circuitGraph M)) := by
    rw [hcap]; ring
  refine ⟨?_, hC_ge_floor, ?_⟩
  · rw [mul_min_of_nonneg _ _ hb_pos.le, hsub_b]
    exact le_min (mul_le_mul_of_nonneg_left h1C_le_rank hb_pos.le)
      (mul_le_mul_of_nonneg_left h1C_le_lin hb_pos.le)
  · rw [mul_min_of_nonneg _ _ hb_pos.le]
    refine le_min ?_ (dagPow_dagOfIndex_circuit_gap M hM b hb z).2.2.1
    rw [hsub_b]
    exact mul_le_mul_of_nonneg_left h1C_le_rank hb_pos.le

/-- **Exact Variational Entropic Formula for Amplified Index-to-DAG Capacity**:
for every nonempty `I : IndexInstance v`, `k : ℕ`, `0 < b`, and error convention `z`,
`C_net(dagPow (dagOfIndex I k) b) = b * min 1 (k / inf_{h ∈ IndexEntropicFeasible I} (v - h univ))`. -/
theorem dagPow_dagOfIndex_capacity_eq_entropicFeasible {v : ℕ}
    (I : IndexCoding.IndexInstance v) (k b : ℕ) (hv : 0 < v) (hb : 0 < b)
    (z : Bool) :
    sSup {r | NetAchievableWithError (dagPow (dagOfIndex I k) b) z r} =
      (b : ℝ) * min 1 ((k : ℝ) /
        sInf ((fun h : IndexCoding.Profile v => (v : ℝ) - h Finset.univ) ''
          IndexCoding.IndexEntropicFeasible I)) := by
  rw [sSup_netAchievable_dagPow _ z b hb, ← IndexCoding.broadcastRate_eq_sInf_entropicFeasible I]
  have h1 := dagOfIndex_capacities I k hv
  cases z
  · exact congrArg ((b : ℝ) * ·) h1.1
  · exact congrArg ((b : ℝ) * ·) h1.2

/-- **Exact Main-Only Variational Entropic Formula for Amplified Matroid-Circuit DAG Capacity**:
for every reduced matroid `M`, `0 < b`, and error convention `z`,
`C_net(dagPow G_M b) = b * (k / (2m - sup_{h ∈ CircuitEntropicFeasible M} h univ))`. -/
theorem dagPow_dagOfIndex_circuit_capacity_eq_circuitEntropicFeasible {m : ℕ}
    (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced) (b : ℕ) (hb : 0 < b) (z : Bool) :
    sSup {r | NetAchievableWithError
      (dagPow (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) b) z r} =
      (b : ℝ) * ((IndexCoding.circuitK M : ℝ) /
        (2 * (m : ℝ) -
          sSup ((fun h : IndexCoding.Profile m => h Finset.univ) ''
            IndexCoding.CircuitEntropicFeasible M))) := by
  rw [← IndexCoding.circuitAsymptoticStorageRate_eq_sSup_entropicFeasible M]
  have hkr : (IndexCoding.circuitK M : ℝ) + (M.rank Finset.univ : ℝ) = 2 * (m : ℝ) := by
    have hle : M.rank Finset.univ ≤ 2 * m :=
      (M.rank_le_card Finset.univ).trans (by rw [Finset.card_fin]; omega)
    have hnat : IndexCoding.circuitK M + M.rank Finset.univ = 2 * m := by
      unfold IndexCoding.circuitK
      omega
    exact_mod_cast hnat
  have hβ_eq : IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) =
      2 * (m : ℝ) - IndexCoding.CircuitAsymptoticStorageRate M := by
    have hdef := IndexCoding.deficit_eq_rank_sub_circuitAsymptoticStorageRate M hM
    linarith
  rw [← hβ_eq, sSup_netAchievable_dagPow _ z b hb]
  have hc := dagOfIndex_circuit_capacities M hM
  cases z
  · exact congrArg ((b : ℝ) * ·) hc.1
  · exact congrArg ((b : ℝ) * ·) hc.2

/-- **Closure-System Growth-Limit Formula on `dagPow (dagOfIndex I k) b`**
(bridging `broadcastRate_eq_sub_of_agreementMax`):
if `log₂(agreementMax I.closedSets q) / log₂ q → L`, then
`C_net(dagPow (dagOfIndex I k) b) = b * min 1 (k / (v - L))`. -/
theorem dagPow_dagOfIndex_capacity_of_agreementMax {v : ℕ}
    (I : IndexCoding.IndexInstance v) (k b : ℕ) (hv : 0 < v) (hb : 0 < b)
    (z : Bool) {L : ℝ}
    (hL : Filter.Tendsto
      (fun q : ℕ => Real.logb 2 (IndexCoding.agreementMax I.closedSets q) / Real.logb 2 q)
      Filter.atTop (nhds L)) :
    sSup {r | NetAchievableWithError (dagPow (dagOfIndex I k) b) z r} =
      (b : ℝ) * min 1 ((k : ℝ) / ((v : ℝ) - L)) := by
  have hβ := IndexCoding.broadcastRate_eq_sub_of_agreementMax I hL
  rw [← hβ, sSup_netAchievable_dagPow _ z b hb]
  have hcap := dagOfIndex_capacities I k hv
  cases z
  · exact congrArg ((b : ℝ) * ·) hcap.1
  · exact congrArg ((b : ℝ) * ·) hcap.2

/-- **Matroid Flat-Lattice Growth-Limit Formula on `dagPow G_M b`**
(bridging `circuitAsymptoticStorageRate_eq_of_agreementMax`):
if `log₂(agreementMax M.flats q) / log₂ q → L`, then
`C_net(dagPow G_M b) = b * (k / (2m - L))`. -/
theorem dagPow_dagOfIndex_circuit_capacity_of_flat_agreementMax {m : ℕ}
    (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced) (b : ℕ) (hb : 0 < b) (z : Bool) {L : ℝ}
    (hL : Filter.Tendsto
      (fun q : ℕ => Real.logb 2 (IndexCoding.agreementMax M.flats q) / Real.logb 2 q)
      Filter.atTop (nhds L)) :
    sSup {r | NetAchievableWithError
      (dagPow (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) b) z r} =
      (b : ℝ) * ((IndexCoding.circuitK M : ℝ) / (2 * (m : ℝ) - L)) := by
  rw [dagPow_dagOfIndex_circuit_capacity_eq_circuitEntropicFeasible M hM b hb z,
    ← IndexCoding.circuitAsymptoticStorageRate_eq_sSup_entropicFeasible M,
    IndexCoding.circuitAsymptoticStorageRate_eq_of_agreementMax M hM hL]

/-- **Main-Only Finite-Block Integer Witness Characterization of `C_net(dagPow G_M b) = b`**
(bridging `almostEntropic_iff_forall_circuitStorage_witness`):
eliminates all share vertices and incidence counts from the `Π⁰₂` finite-block witness for
`C_net(dagPow G_M b) = b`. -/
theorem dagPow_dagOfIndex_circuit_unit_iff_forall_circuitStorage_witness {m : ℕ}
    (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced) (b : ℕ) (hb : 0 < b) (z : Bool) :
    sSup {r | NetAchievableWithError
      (dagPow (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) b) z r} =
        (b : ℝ) ↔
      ∀ n : ℕ, ∃ t : ℕ, 0 < t ∧
        2 ^ (t * M.rank Finset.univ * 2 ^ n) <
          IndexCoding.circuitStorageMax M t ^ (2 ^ n) * 2 ^ t := by
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  rw [sSup_netAchievable_dagPow _ z b hb]
  have hmul_iff : (b : ℝ) * sSup {r | NetAchievableWithError
      (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) z r} = (b : ℝ) ↔
      sSup {r | NetAchievableWithError
        (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) z r} = 1 := by
    constructor
    · intro h
      exact mul_left_cancel₀ hb_ne (h.trans (mul_one (b : ℝ)).symm)
    · intro h
      rw [h, mul_one]
  rw [hmul_iff]
  have h1 : sSup {r | NetAchievableWithError
      (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) z r} = 1 ↔
      IndexCoding.AlmostEntropic M := by
    have hk_pos : (0 : ℝ) < (IndexCoding.circuitK M : ℝ) :=
      Nat.cast_pos.mpr (IndexCoding.circuitK_pos M hM)
    have hβ_pos : 0 < IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) :=
      lt_of_lt_of_le hk_pos (IndexCoding.circuitK_le_broadcastRate M hM)
    have hc := dagOfIndex_circuit_capacities M hM
    have hcap : sSup {r | NetAchievableWithError
        (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) z r} =
        (IndexCoding.circuitK M : ℝ) / IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) := by
      cases z
      · exact hc.1
      · exact hc.2
    rw [hcap, div_eq_one_iff_eq hβ_pos.ne', eq_comm]
    exact IndexCoding.beta_eq_circuitK_iff_almostEntropic M hM
  exact h1.trans (IndexCoding.almostEntropic_iff_forall_circuitStorage_witness M)

/-! #### Computable-Gap Collapse & Conditional DAG Numerical / Fixed-Error Uncomputability -/

/-- Computable raw-table compiler sending a raw matroid through `IndexCoding.rawMatroidToRawIndex`
and `rawDagOfIndex` to its unit-edge DAG encoding. -/
def rawDagOfReducedMatroid (r : IndexCoding.RawMatroid) : RawDAG :=
  let p := IndexCoding.rawMatroidToRawIndex r
  rawDagOfIndex p.1 p.2

theorem computable_rawDagOfReducedMatroid : Computable rawDagOfReducedMatroid := by
  have h1 : Computable (fun r : IndexCoding.RawMatroid => (IndexCoding.rawMatroidToRawIndex r).1) :=
    Computable.fst.comp IndexCoding.computable_rawMatroidToRawIndex
  have h2 : Computable (fun r : IndexCoding.RawMatroid => (IndexCoding.rawMatroidToRawIndex r).2) :=
    Computable.snd.comp IndexCoding.computable_rawMatroidToRawIndex
  exact computable_rawDagOfIndex.comp h1 h2

/-- Correctness contract of `rawDagOfReducedMatroid` on reduced finite matroids for both
vanishing (`z = false`) and zero-error (`z = true`) symmetric DAG capacities. -/
theorem rawDagOfReducedMatroid_spec {m : ℕ} (M : IndexCoding.FiniteMatroid m)
    (hM : M.Reduced) (z : Bool) :
    ∃ (v nv : ℕ) (G : DAGNetwork v) (e : G.V ≃ Fin nv),
      0 < v ∧ rawDagOfReducedMatroid M.toRaw = G.toRaw e ∧
      sSup {r | NetAchievableWithError G z r} ≤ 1 ∧
      (sSup {r | NetAchievableWithError G z r} = 1 ↔ IndexCoding.AlmostEntropic M) := by
  obtain ⟨hraw, hβ_eq, _⟩ := IndexCoding.rawMatroidToRawIndex_spec_reduced M hM
  let I := IndexCoding.explicitCircuitGraph M
  let k := IndexCoding.circuitK M
  have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) (IndexCoding.rank_lt_groundSize M hM)
  have hv : 0 < m + (IndexCoding.rawIncList m M.toRaw.2).length :=
    lt_of_lt_of_le hm_pos (Nat.le_add_right _ _)
  have hk : 0 < k := IndexCoding.circuitK_pos M hM
  obtain ⟨nv, e, he⟩ := rawDagOfIndex_spec I k
  refine ⟨m + (IndexCoding.rawIncList m M.toRaw.2).length, nv, dagOfIndex I k, e, hv, ?_, ?_, ?_⟩
  · dsimp only [rawDagOfReducedMatroid]
    rw [hraw]
    exact he
  · have hcap := dagOfIndex_capacities I k hv
    have hce : sSup {r | NetAchievableWithError (dagOfIndex I k) z r} =
        min 1 ((k : ℝ) / IndexCoding.BroadcastRate I) := by
      cases z
      · exact hcap.1
      · exact hcap.2
    rw [hce]
    exact min_le_left _ _
  · have hcap := dagOfIndex_capacities I k hv
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hkle : (k : ℝ) ≤ IndexCoding.BroadcastRate I := by
      rw [hβ_eq]; exact IndexCoding.circuitK_le_broadcastRate M hM
    have hβ_pos : 0 < IndexCoding.BroadcastRate I := lt_of_lt_of_le hk_pos hkle
    have hce : sSup {r | NetAchievableWithError (dagOfIndex I k) z r} =
        (k : ℝ) / IndexCoding.BroadcastRate I := by
      have hmin : min (1 : ℝ) ((k : ℝ) / IndexCoding.BroadcastRate I) =
          (k : ℝ) / IndexCoding.BroadcastRate I :=
        min_eq_right ((div_le_one hβ_pos).mpr hkle)
      cases z
      · exact hcap.1.trans hmin
      · exact hcap.2.trans hmin
    rw [hce, div_eq_one_iff_eq hβ_pos.ne', eq_comm, hβ_eq]
    exact IndexCoding.beta_eq_circuitK_iff_almostEntropic M hM

/-- **Threshold Undecidability + Computable DAG Gap → Both Dyadic & Fixed-Error DAG
Uncomputability** (bridging `DAGThresholdUndecidableFor.numerical_of_gap` with `dagPow`
fixed-error amplification): for both vanishing (`z = false`) and zero-error (`z = true`)
DAG capacities, a computable gap exponent `g : RawDAG → ℕ` separating `cap G < 1` from `1`
together with `DAGThresholdUndecidableFor` implies both `DAGNumericalUncomputableFor` and
`DAGCapacityUncomputableFor`. -/
theorem dagCapacityUncomputable_of_threshold_of_computable_gap (z : Bool)
    (ht : DAGThresholdUndecidableFor (fun {_} G => sSup {r | NetAchievableWithError G z r}))
    {g : RawDAG → ℕ} (hg : Computable g)
    (hgap : ∀ {v m : ℕ} (G : DAGNetwork v) (e : G.V ≃ Fin m), 0 < v →
      sSup {r | NetAchievableWithError G z r} < 1 →
      sSup {r | NetAchievableWithError G z r} + 1 / (2 : ℝ) ^ g (G.toRaw e) ≤ 1) :
    DAGNumericalUncomputableFor (fun {_} G => sSup {r | NetAchievableWithError G z r}) ∧
      DAGCapacityUncomputableFor (fun {_} G => sSup {r | NetAchievableWithError G z r}) := by
  have hnum := ht.numerical_of_gap hg hgap
  have hnn : ∀ {v : ℕ} (G : DAGNetwork v), 0 ≤ sSup {r | NetAchievableWithError G z r} := by
    intro v G
    cases z
    · exact symmetricNetCapacity_nonneg G
    · exact zeroErrorSymmetricNetCapacity_nonneg G
  have hpow : ∀ {v : ℕ} (G : DAGNetwork v) (k : ℕ), 0 < k →
      sSup {r | NetAchievableWithError (dagPow G k) z r} =
        (k : ℝ) * sSup {r | NetAchievableWithError G z r} :=
    fun G k hk => sSup_netAchievable_dagPow G z k hk
  exact ⟨hnum, dagCapacityUncomputable_of_numerical_amp hnn hpow hnum⟩

/-- Promise-threshold version of `dagCapacityUncomputable_of_threshold_of_computable_gap`
via `dagPromiseThresholdUndecidable_iff` and `zeroErrorDAGPromiseThresholdUndecidable_iff`. -/
theorem dagCapacityUncomputable_of_promiseThreshold_of_computable_gap (z : Bool)
    (ht : DAGPromiseThresholdUndecidableFor (fun {_} G => sSup {r | NetAchievableWithError G z r}))
    {g : RawDAG → ℕ} (hg : Computable g)
    (hgap : ∀ {v m : ℕ} (G : DAGNetwork v) (e : G.V ≃ Fin m), 0 < v →
      sSup {r | NetAchievableWithError G z r} < 1 →
      sSup {r | NetAchievableWithError G z r} + 1 / (2 : ℝ) ^ g (G.toRaw e) ≤ 1) :
    DAGNumericalUncomputableFor (fun {_} G => sSup {r | NetAchievableWithError G z r}) ∧
      DAGCapacityUncomputableFor (fun {_} G => sSup {r | NetAchievableWithError G z r}) :=
  dagCapacityUncomputable_of_threshold_of_computable_gap z ht.total hg hgap

/-- **Computable Amplified-DAG Gap Collapses `AlmostEntropic` to `Σ⁰₁`**
(bridging `almostEntropicSemidecidable_of_computable_circuitGraph_gap`):
any computable copy count `b : RawMatroid → ℕ` (positive on reduced matroids) and computable
gap exponent `g : RawMatroid → ℕ` with `1 / 2 ^ g M.toRaw ≤ b M.toRaw - C_net(dagPow G_M (b M.toRaw))`
on non-almost-entropic reduced matroids implies `IndexCoding.AlmostEntropicSemidecidable`. -/
theorem almostEntropicSemidecidable_of_computable_dagPow_circuit_gap (z : Bool)
    {b g : IndexCoding.RawMatroid → ℕ} (hb_c : Computable b) (hg_c : Computable g)
    (hb_pos : ∀ {m : ℕ} (M : IndexCoding.FiniteMatroid m), M.Reduced → 0 < b M.toRaw)
    (hgap : ∀ {m : ℕ} (M : IndexCoding.FiniteMatroid m), M.Reduced →
      ¬ IndexCoding.AlmostEntropic M →
      1 / (2 : ℝ) ^ g M.toRaw ≤ (b M.toRaw : ℝ) -
        sSup {r | NetAchievableWithError
          (dagPow (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M))
            (b M.toRaw)) z r}) :
    IndexCoding.AlmostEntropicSemidecidable := by
  let g' : IndexCoding.RawMatroid → ℕ := fun r => g r + b r
  have hg'_c : Computable g' := Primrec.nat_add.to_comp.comp hg_c hb_c
  refine IndexCoding.almostEntropicSemidecidable_of_computable_circuitGraph_gap hg'_c
    fun M hM hnotAE => ?_
  have hbM : 0 < b M.toRaw := hb_pos M hM
  have h1 := hgap M hM hnotAE
  have hpow : sSup {r | NetAchievableWithError
      (dagPow (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M))
        (b M.toRaw)) z r} =
      (b M.toRaw : ℝ) * sSup {r | NetAchievableWithError
        (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) z r} :=
    sSup_netAchievable_dagPow _ z _ hbM
  have hc := dagOfIndex_circuit_capacities M hM
  have hcap : sSup {r | NetAchievableWithError
      (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) z r} =
      (IndexCoding.circuitK M : ℝ) / IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) := by
    cases z
    · exact hc.1
    · exact hc.2
  have hk_ge1 : (1 : ℝ) ≤ (IndexCoding.circuitK M : ℝ) := by
    exact_mod_cast IndexCoding.circuitK_pos M hM
  have hβ_ge_k : (IndexCoding.circuitK M : ℝ) ≤
      IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) :=
    IndexCoding.circuitK_le_broadcastRate M hM
  have hβ_ge1 : (1 : ℝ) ≤ IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) :=
    hk_ge1.trans hβ_ge_k
  have hβ_pos : 0 < IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) := by linarith
  have hsub : (b M.toRaw : ℝ) -
      sSup {r | NetAchievableWithError
        (dagPow (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M))
          (b M.toRaw)) z r} =
      (b M.toRaw : ℝ) *
        ((IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) -
          (IndexCoding.circuitK M : ℝ)) /
          IndexCoding.BroadcastRate (IndexCoding.circuitGraph M)) := by
    rw [hpow, hcap]
    field_simp [hβ_pos.ne']
  rw [hsub] at h1
  have hdef_nn : 0 ≤ IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) -
      (IndexCoding.circuitK M : ℝ) := sub_nonneg.mpr hβ_ge_k
  have hdiv_le : (IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) -
      (IndexCoding.circuitK M : ℝ)) /
      IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) ≤
      IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) -
        (IndexCoding.circuitK M : ℝ) :=
    div_le_self hdef_nn hβ_ge1
  have hb_le_pow : (b M.toRaw : ℝ) ≤ (2 : ℝ) ^ (b M.toRaw) := by
    have hnat : b M.toRaw ≤ 2 ^ b M.toRaw := (Nat.lt_two_pow_self (n := b M.toRaw)).le
    exact_mod_cast hnat
  have h2g_pos : (0 : ℝ) < (2 : ℝ) ^ g M.toRaw := by positivity
  have h2b_pos : (0 : ℝ) < (2 : ℝ) ^ b M.toRaw := by positivity
  have hb_pos_r : (0 : ℝ) < (b M.toRaw : ℝ) := Nat.cast_pos.mpr hbM
  have hbound : 1 / (2 : ℝ) ^ g M.toRaw ≤
      (b M.toRaw : ℝ) * (IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) -
        (IndexCoding.circuitK M : ℝ)) :=
    h1.trans (mul_le_mul_of_nonneg_left hdiv_le hb_pos_r.le)
  have hbound2 : 1 / (2 : ℝ) ^ g' M.toRaw ≤
      IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) -
        (IndexCoding.circuitK M : ℝ) := by
    dsimp only [g']
    rw [pow_add]
    have hstep1 : 1 / ((2 : ℝ) ^ g M.toRaw * (2 : ℝ) ^ b M.toRaw) ≤
        1 / ((2 : ℝ) ^ g M.toRaw * (b M.toRaw : ℝ)) := by
      refine one_div_le_one_div_of_le (mul_pos h2g_pos hb_pos_r) ?_
      exact mul_le_mul_of_nonneg_left hb_le_pow h2g_pos.le
    have hstep2 : 1 / ((2 : ℝ) ^ g M.toRaw * (b M.toRaw : ℝ)) ≤
        IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) -
          (IndexCoding.circuitK M : ℝ) := by
      rw [div_le_iff₀ (mul_pos h2g_pos hb_pos_r)]
      have hmul := (div_le_iff₀ h2g_pos).mp hbound
      linarith
    exact hstep1.trans hstep2
  linarith

/-- Unamplified (`b = 1`) specialization of
`almostEntropicSemidecidable_of_computable_dagPow_circuit_gap`. -/
theorem almostEntropicSemidecidable_of_computable_dag_circuit_gap (z : Bool)
    {g : IndexCoding.RawMatroid → ℕ} (hg_c : Computable g)
    (hgap : ∀ {m : ℕ} (M : IndexCoding.FiniteMatroid m), M.Reduced →
      ¬ IndexCoding.AlmostEntropic M →
      1 / (2 : ℝ) ^ g M.toRaw ≤ 1 -
        sSup {r | NetAchievableWithError
          (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) z r}) :
    IndexCoding.AlmostEntropicSemidecidable :=
  almostEntropicSemidecidable_of_computable_dagPow_circuit_gap z (Computable.const 1) hg_c
    (fun _ _ => Nat.one_pos) fun M hM hnotAE => by
      have hpow : sSup {r | NetAchievableWithError
          (dagPow (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) 1) z r} =
          sSup {r | NetAchievableWithError
            (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) z r} := by
        simpa using sSup_netAchievable_dagPow
          (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) z 1 Nat.one_pos
      simpa [hpow] using hgap M hM hnotAE

/-- **Refuting `NonAlmostEntropicSemidecidable` yields BOTH Dyadic and Fixed-Error DAG
Uncomputability** (for both vanishing `z = false` and zero-error `z = true` capacities). -/
theorem dagCapacityUncomputable_of_not_nonAlmostEntropicSemidecidable (z : Bool)
    (hnot : ¬ IndexCoding.NonAlmostEntropicSemidecidable) :
    DAGNumericalUncomputableFor (fun {_} G => sSup {r | NetAchievableWithError G z r}) ∧
      DAGCapacityUncomputableFor (fun {_} G => sSup {r | NetAchievableWithError G z r}) := by
  have hnum : DAGNumericalUncomputableFor (fun {_} G => sSup {r | NetAchievableWithError G z r}) := by
    rintro ⟨f, hf_c, hf_spec⟩
    obtain ⟨semidec, hsem_pr, hsem_spec⟩ :=
      rePred_not_almostEntropic_of_dagOracle rawDagOfReducedMatroid
        computable_rawDagOfReducedMatroid
        (fun M hM => rawDagOfReducedMatroid_spec M hM z) f hf_c hf_spec
    exact hnot (IndexCoding.nonAlmostEntropicSemidecidable_iff_reduced.mpr
      ⟨semidec, hsem_pr, hsem_spec⟩)
  have hnn : ∀ {v : ℕ} (G : DAGNetwork v), 0 ≤ sSup {r | NetAchievableWithError G z r} := by
    intro v G
    cases z
    · exact symmetricNetCapacity_nonneg G
    · exact zeroErrorSymmetricNetCapacity_nonneg G
  have hpow : ∀ {v : ℕ} (G : DAGNetwork v) (k : ℕ), 0 < k →
      sSup {r | NetAchievableWithError (dagPow G k) z r} =
        (k : ℝ) * sSup {r | NetAchievableWithError G z r} :=
    fun G k hk => sSup_netAchievable_dagPow G z k hk
  exact ⟨hnum, dagCapacityUncomputable_of_numerical_amp hnn hpow hnum⟩

/-- **Conditional Dyadic & Fixed-Error DAG Uncomputability from `AlmostEntropicUndecidable`
+ Computable Amplified-DAG Gap** (explicitly requiring a computable gap exponent
`g : RawMatroid → ℕ` and positive computable copy count `b : RawMatroid → ℕ`). -/
theorem dagCapacityUncomputable_of_almostEntropicUndecidable_of_computable_dagPow_gap (z : Bool)
    (hAE : IndexCoding.AlmostEntropicUndecidable)
    {b g : IndexCoding.RawMatroid → ℕ} (hb_c : Computable b) (hg_c : Computable g)
    (hb_pos : ∀ {m : ℕ} (M : IndexCoding.FiniteMatroid m), M.Reduced → 0 < b M.toRaw)
    (hgap : ∀ {m : ℕ} (M : IndexCoding.FiniteMatroid m), M.Reduced →
      ¬ IndexCoding.AlmostEntropic M →
      1 / (2 : ℝ) ^ g M.toRaw ≤ (b M.toRaw : ℝ) -
        sSup {r | NetAchievableWithError
          (dagPow (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M))
            (b M.toRaw)) z r}) :
    DAGNumericalUncomputableFor (fun {_} G => sSup {r | NetAchievableWithError G z r}) ∧
      DAGCapacityUncomputableFor (fun {_} G => sSup {r | NetAchievableWithError G z r}) :=
  dagCapacityUncomputable_of_not_nonAlmostEntropicSemidecidable z
    (IndexCoding.not_nonAlmostEntropicSemidecidable_of_almostEntropicSemidecidable hAE
      (almostEntropicSemidecidable_of_computable_dagPow_circuit_gap z hb_c hg_c hb_pos hgap))

/-- **Conditional Dyadic & Fixed-Error DAG Uncomputability from `AlmostEntropicUndecidable`
+ Computable Matroid Entropy-Distance Gap** (explicitly requiring a computable gap
exponent `g : RawMatroid → ℕ` separating `M.entropyDistance` from `0` on non-almost-entropic
reduced matroids). -/
theorem dagCapacityUncomputable_of_almostEntropicUndecidable_of_computable_entropyDistance_gap
    (z : Bool) (hAE : IndexCoding.AlmostEntropicUndecidable)
    {g : IndexCoding.RawMatroid → ℕ} (hg_c : Computable g)
    (hgap : ∀ {m : ℕ} (M : IndexCoding.FiniteMatroid m), M.Reduced →
      ¬ IndexCoding.AlmostEntropic M →
      1 / (2 : ℝ) ^ g M.toRaw ≤ M.entropyDistance) :
    DAGNumericalUncomputableFor (fun {_} G => sSup {r | NetAchievableWithError G z r}) ∧
      DAGCapacityUncomputableFor (fun {_} G => sSup {r | NetAchievableWithError G z r}) :=
  dagCapacityUncomputable_of_not_nonAlmostEntropicSemidecidable z
    (IndexCoding.not_nonAlmostEntropicSemidecidable_of_computable_entropyDistance_gap hAE
      hg_c hgap)

end Round5QuantitativeBridges

section Round6QuantitativeBridges

/-! ### 6.1 Simultaneous Sibling Removal & Finite-Block Small-Error-to-Zero-Error Collapse
(bridging `exists_circuit_mains_of_optimalSuccess` &
`IndexCode.exists_circuit_mains_of_small_error` into `G_M` and `dagPow G_M b`) -/

/-- **Matched-Width Density-Weighted Circuit-Storage Proximity on `G_M`**:
composing `exists_circuit_mains_of_optimalSuccess` with
`IndexDAG.optimalNetSuccess_matched`, if `M` has matroid density at most `ρ ≥ 1`, then the
missing main-basis fraction of an exact `CircuitStorageSet M Z` at blocklength `t` is at
most `(1 + ρ)` times the optimal matched-width `(t, t)` joint error on `G_M`. -/
theorem dagOfIndex_circuit_exists_circuit_mains_of_optimalSuccess {m : ℕ}
    (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced) (t : ℕ)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (hd : ∀ A : Finset (Fin m), (A.card : ℝ) ≤ ρ * M.rank A) :
    ∃ Z : Finset (IndexCoding.Tuples m t),
      IndexCoding.CircuitStorageSet M Z ∧
      1 - (Z.card : ℝ) / (2 : ℝ) ^ (t * M.rank Finset.univ) ≤
        (1 + ρ) *
          (1 - IndexDAG.optimalNetSuccess (IndexCoding.circuitGraph M)
            (IndexCoding.circuitK M) t t) := by
  rw [IndexDAG.optimalNetSuccess_matched]
  exact IndexCoding.exists_circuit_mains_of_optimalSuccess M hM t hρ hd

/-- **Amplified Matched-Width Density-Weighted Circuit-Storage Proximity on `dagPow G_M b`**:
for any `b, t : ℕ` and matroid density bound `ρ ≥ 1`, there exists a main-only
`CircuitStorageSet M Z` at blocklength `b * t` whose missing main-basis fraction is at most
`(1 + ρ)` times the optimal `(b * t, t)` joint error on `dagPow G_M b`. -/
theorem dagPow_dagOfIndex_circuit_exists_circuit_mains_of_optimalSuccess {m : ℕ}
    (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced) (b t : ℕ)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (hd : ∀ A : Finset (Fin m), (A.card : ℝ) ≤ ρ * M.rank A) :
    let G := dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)
    ∃ Z : Finset (IndexCoding.Tuples m (b * t)),
      IndexCoding.CircuitStorageSet M Z ∧
      1 - (Z.card : ℝ) / (2 : ℝ) ^ ((b * t) * M.rank Finset.univ) ≤
        (1 + ρ) *
          (1 - ⨆ C : MultiUnicastCode (dagPow G b) (b * t) t, 1 - C.avgError) := by
  intro G
  rw [dagPow_dagOfIndex_optimalSuccess_eq]
  exact dagOfIndex_circuit_exists_circuit_mains_of_optimalSuccess M hM (b * t) hρ hd

/-- **Code-Level Density-Weighted Circuit-Storage Extraction on `dagPow G_M b`**:
any matched-width `(b * t, t)` code `C` on `dagPow G_M b` yields a main-only
`CircuitStorageSet M Z` at blocklength `b * t` with missing main-basis fraction at most
`(1 + ρ) * C.avgError`. -/
theorem dagPow_dagOfIndex_circuit_exists_circuit_mains_of_code {m b t : ℕ}
    (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced)
    (C : MultiUnicastCode
      (dagPow (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) b) (b * t) t)
    {ρ : ℝ} (hρ : 1 ≤ ρ) (hd : ∀ A : Finset (Fin m), (A.card : ℝ) ≤ ρ * M.rank A) :
    ∃ Z : Finset (IndexCoding.Tuples m (b * t)),
      IndexCoding.CircuitStorageSet M Z ∧
      1 - (Z.card : ℝ) / (2 : ℝ) ^ ((b * t) * M.rank Finset.univ) ≤
        (1 + ρ) * C.avgError := by
  obtain ⟨Z, hZ, hle⟩ :=
    dagPow_dagOfIndex_circuit_exists_circuit_mains_of_optimalSuccess M hM b t hρ hd
  have hopt := (dagPow_dagOfIndex_optimalSuccess_spec
    (IndexCoding.circuitGraph M) (IndexCoding.circuitK M) b (b * t) t).2
    (Set.mem_range_self C)
  rw [← dagPow_dagOfIndex_optimalSuccess_eq] at hopt
  refine ⟨Z, hZ, hle.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))⟩

/-- **Finite-Block Small-Error-to-Zero-Error Collapse on `dagPow G_M b`**:
if a matched-width `(b * t, t)` multi-unicast code `C` on `dagPow G_M b` satisfies
`((m - r(M) + 2) * C.avgError < 1 / 2 ^ ((b * t) * r(M)))`, then there exists an **exact
zero-error** `(b * t, t)` multi-unicast code `C₀` on `dagPow G_M b` (at the same
blocklength!), together with a full-rank `CircuitStorageSet M Z` and exact attainment of
`circuitStorageMax M (b * t)` and `agreementMax M.flats (2 ^ (b * t))`. -/
theorem dagPow_dagOfIndex_circuit_zeroError_of_small_error {m b t : ℕ}
    (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced)
    (C : MultiUnicastCode
      (dagPow (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) b) (b * t) t)
    (he : ((m : ℝ) - (M.rank Finset.univ : ℝ) + 2) * C.avgError <
      1 / (2 : ℝ) ^ ((b * t) * M.rank Finset.univ)) :
    (∃ C₀ : MultiUnicastCode
      (dagPow (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) b) (b * t) t,
        C₀.ZeroError) ∧
      IndexCoding.circuitStorageMax M (b * t) = 2 ^ ((b * t) * M.rank Finset.univ) ∧
      (∃ Z : Finset (IndexCoding.Tuples m (b * t)),
        IndexCoding.CircuitStorageSet M Z ∧ Z.card = 2 ^ ((b * t) * M.rank Finset.univ)) ∧
      IndexCoding.agreementMax M.flats (2 ^ (b * t)) = 2 ^ ((b * t) * M.rank Finset.univ) := by
  let C0 := flattenDagPowCode
    (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) b (b * t) t C
  let D : IndexCoding.IndexCode (IndexCoding.circuitGraph M) (b * t)
      (IndexCoding.circuitK M * (b * t)) := IndexDAG.toIndex C0
  have heD : ((m : ℝ) - (M.rank Finset.univ : ℝ) + 2) * D.avgError <
      1 / (2 : ℝ) ^ ((b * t) * M.rank Finset.univ) := by
    rwa [IndexDAG.toIndex_avgError, flattenDagPowCode_avgError]
  obtain ⟨Z, hZ, hZcard⟩ := D.exists_circuit_mains_of_small_error hM heD
  have hmax : IndexCoding.circuitStorageMax M (b * t) = 2 ^ ((b * t) * M.rank Finset.univ) :=
    le_antisymm (IndexCoding.circuitStorageMax_le_pow_rank M (b * t))
      (hZcard ▸ hZ.card_le)
  have hagree : IndexCoding.agreementMax M.flats (2 ^ (b * t)) =
      2 ^ ((b * t) * M.rank Finset.univ) :=
    (IndexCoding.circuitStorageMax_eq_agreementMax M (b * t)).symm.trans hmax
  have hze := (dagPow_dagOfIndex_circuit_zeroError_matched_iff_flat_agreementMax M hM b t).mpr
    ⟨hmax, ⟨Z, hZ, hZcard⟩, hagree⟩
  exact ⟨hze, hmax, ⟨Z, hZ, hZcard⟩, hagree⟩

/-- **Unamplified Finite-Block Small-Error-to-Zero-Error Collapse on `G_M`**:
for any matched-width `(t, t)` code `C` on `G_M` with
`((m - r(M) + 2) * C.avgError < 1 / 2 ^ (t * r(M)))`, there exists an exact zero-error
`(t, t)` code on `G_M`, a full-rank `CircuitStorageSet M Z`, and exact attainment of
`agreementMax M.flats (2 ^ t) = 2 ^ (t * r(M))`. -/
theorem dagOfIndex_circuit_zeroError_of_small_error {m t : ℕ}
    (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced)
    (C : MultiUnicastCode
      (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) t t)
    (he : ((m : ℝ) - (M.rank Finset.univ : ℝ) + 2) * C.avgError <
      1 / (2 : ℝ) ^ (t * M.rank Finset.univ)) :
    (∃ C₀ : MultiUnicastCode
      (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) t t, C₀.ZeroError) ∧
      IndexCoding.circuitStorageMax M t = 2 ^ (t * M.rank Finset.univ) ∧
      (∃ Z : Finset (IndexCoding.Tuples m t),
        IndexCoding.CircuitStorageSet M Z ∧ Z.card = 2 ^ (t * M.rank Finset.univ)) ∧
      IndexCoding.agreementMax M.flats (2 ^ t) = 2 ^ (t * M.rank Finset.univ) := by
  let D : IndexCoding.IndexCode (IndexCoding.circuitGraph M) t
      (IndexCoding.circuitK M * t) := IndexDAG.toIndex C
  have heD : ((m : ℝ) - (M.rank Finset.univ : ℝ) + 2) * D.avgError <
      1 / (2 : ℝ) ^ (t * M.rank Finset.univ) := by
    rwa [IndexDAG.toIndex_avgError]
  obtain ⟨Z, hZ, hZcard⟩ := D.exists_circuit_mains_of_small_error hM heD
  have hmax : IndexCoding.circuitStorageMax M t = 2 ^ (t * M.rank Finset.univ) :=
    le_antisymm (IndexCoding.circuitStorageMax_le_pow_rank M t) (hZcard ▸ hZ.card_le)
  have hagree : IndexCoding.agreementMax M.flats (2 ^ t) = 2 ^ (t * M.rank Finset.univ) :=
    (IndexCoding.circuitStorageMax_eq_agreementMax M t).symm.trans hmax
  have hD0 : ∃ D₀ : IndexCoding.IndexCode (IndexCoding.circuitGraph M) t
      (IndexCoding.circuitK M * t), ∀ x, D₀.Success x :=
    (IndexCoding.zeroError_circuitK_iff_exists_circuit_mains M hM t).mpr ⟨Z, hZ, hZcard⟩
  have hze : ∃ C₀ : MultiUnicastCode
      (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) t t, C₀.ZeroError := by
    have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) (IndexCoding.rank_lt_groundSize M hM)
    have hv : 0 < m + IndexCoding.incidenceCount M := lt_of_lt_of_le hm_pos (Nat.le_add_right _ _)
    exact (IndexDAG.zeroError_block_iff _ _ t t hv).mpr ⟨le_rfl, hD0⟩
  exact ⟨hze, hmax, ⟨Z, hZ, hZcard⟩, hagree⟩

/-- **Finite-Block Error Floor from Non-Attainment of Zero-Error Codes on `dagPow G_M b`**:
whenever no zero-error `(b * t, t)` code exists on `dagPow G_M b` (equivalently
`agreementMax M.flats (2 ^ (b * t)) < 2 ^ ((b * t) * r(M))`), every `(b * t, t)` code `C`
satisfies `1 / ((m - r(M) + 2) * 2 ^ ((b * t) * r(M))) ≤ C.avgError`. -/
theorem dagPow_dagOfIndex_circuit_avgError_ge_of_not_zeroError {m b t : ℕ}
    (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced)
    (hno : ¬ ∃ C₀ : MultiUnicastCode
      (dagPow (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) b) (b * t) t,
        C₀.ZeroError)
    (C : MultiUnicastCode
      (dagPow (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) b) (b * t) t) :
    1 / (((m : ℝ) - (M.rank Finset.univ : ℝ) + 2) *
        (2 : ℝ) ^ ((b * t) * M.rank Finset.univ)) ≤ C.avgError := by
  have hm_ge : (0 : ℝ) ≤ (m : ℝ) - (M.rank Finset.univ : ℝ) :=
    sub_nonneg.mpr (Nat.cast_le.mpr (IndexCoding.rank_lt_groundSize M hM).le)
  have hfac_pos : (0 : ℝ) < (m : ℝ) - (M.rank Finset.univ : ℝ) + 2 := by linarith
  have hge : 1 / (2 : ℝ) ^ ((b * t) * M.rank Finset.univ) ≤
      ((m : ℝ) - (M.rank Finset.univ : ℝ) + 2) * C.avgError := by
    by_contra hlt
    push Not at hlt
    exact hno (dagPow_dagOfIndex_circuit_zeroError_of_small_error M hM C hlt).1
  rw [div_le_iff₀ (mul_pos hfac_pos (by positivity))]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((b * t) * M.rank Finset.univ) := by positivity
  have hmul := (div_le_iff₀ h2pos).mp hge
  linarith

/-! ### 6.2 Flat-Width Two-Sided Sandwiches on `dagPow G_M b` and `G_M`
(bridging `flatWidth_two_sided_sandwich` and `zeroError_flatWidth_two_sided_sandwich`) -/

/-- **Two-Sided Flat-Width Sandwich on `dagPow G_M b`** (for both vanishing and zero error):
for every reduced finite matroid `M`, `0 < b`, and `z : Bool`, let `C = C_net(dagPow G_M b)`,
`k = circuitK M`, and `w = M.flatWidthBound`. Then `0 < C` and
`(k * (b - C)) / (b * k + C) ≤ M.entropyDistance ≤ ((w - 1) / (2 * w - 1)) * (k * (b - C) / C)`. -/
theorem dagPow_dagOfIndex_circuit_flatWidth_two_sided_sandwich {m : ℕ}
    (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced) (b : ℕ) (hb : 0 < b) (z : Bool) :
    let G := dagPow (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) b
    let C := sSup {r | NetAchievableWithError G z r}
    let k : ℝ := (IndexCoding.circuitK M : ℝ)
    let w : ℝ := (M.flatWidthBound : ℝ)
    0 < C ∧
      (k * ((b : ℝ) - C)) / ((b : ℝ) * k + C) ≤ M.entropyDistance ∧
      M.entropyDistance ≤ ((w - 1) / (2 * w - 1)) * (k * ((b : ℝ) - C) / C) := by
  intro G C k w
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (IndexCoding.circuitK_pos M hM)
  set β : ℝ := IndexCoding.BroadcastRate (IndexCoding.circuitGraph M)
  have hβ_ge : k ≤ β := IndexCoding.circuitK_le_broadcastRate M hM
  have hβ_pos : 0 < β := lt_of_lt_of_le hk_pos hβ_ge
  have hC_eq : C = (b : ℝ) * (k / β) := by
    have h1 : sSup {r | NetAchievableWithError
        (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) z r} = k / β := by
      have hc := dagOfIndex_circuit_capacities M hM
      cases z
      · exact hc.1
      · exact hc.2
    rw [← h1]
    exact sSup_netAchievable_dagPow _ z b hb
  have hC_pos : 0 < C := by rw [hC_eq]; positivity
  have hβ_sub : β - k = k * ((b : ℝ) - C) / C := by
    rw [hC_eq]
    field_simp [hb_pos.ne', hk_pos.ne', hβ_pos.ne']
  have hfrac_eq : (β - k) / (β + 1) = (k * ((b : ℝ) - C)) / ((b : ℝ) * k + C) := by
    rw [hC_eq]
    have hden1 : β + 1 ≠ 0 := by linarith
    have hden2 : (b : ℝ) * k + (b : ℝ) * (k / β) ≠ 0 := by positivity
    field_simp [hb_pos.ne', hk_pos.ne', hβ_pos.ne', hden1, hden2]
  obtain ⟨hlo, hhi⟩ := IndexCoding.flatWidth_two_sided_sandwich M hM
  change (β - k) / (β + 1) ≤ M.entropyDistance at hlo
  change M.entropyDistance ≤ ((w - 1) / (2 * w - 1)) * (β - k) at hhi
  rw [hfrac_eq] at hlo
  rw [hβ_sub] at hhi
  exact ⟨hC_pos, hlo, hhi⟩

/-- **Unamplified Two-Sided Flat-Width Sandwich on `G_M`** (`b = 1` specialization). -/
theorem dagOfIndex_circuit_flatWidth_two_sided_sandwich {m : ℕ}
    (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced) (z : Bool) :
    let G := dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)
    let C := sSup {r | NetAchievableWithError G z r}
    let k : ℝ := (IndexCoding.circuitK M : ℝ)
    let w : ℝ := (M.flatWidthBound : ℝ)
    0 < C ∧
      (k * (1 - C)) / (k + C) ≤ M.entropyDistance ∧
      M.entropyDistance ≤ ((w - 1) / (2 * w - 1)) * (k * (1 - C) / C) := by
  intro G C k w
  have h := dagPow_dagOfIndex_circuit_flatWidth_two_sided_sandwich M hM 1 Nat.one_pos z
  have hC1 : sSup {r | NetAchievableWithError (dagPow G 1) z r} = C := by
    rw [sSup_netAchievable_dagPow G z 1 Nat.one_pos]
    simp [C]
  dsimp only at h
  rw [hC1, Nat.cast_one, one_mul] at h
  exact h

/-! ### 6.3 Matroid-Minor Superadditive Deficit Law & Exact Low-Rank/Small Attainment
(bridging `deficit_superadditive`, `almostEntropic_of_rank_le_two`,
`almostEntropic_of_corank_le_one`, and `almostEntropic_of_card_le_four`) -/

/-- **Matroid-Minor Superadditive Deficit Law on `dagPow G_M b`**:
for every reduced finite matroid `M`, subset `A ⊆ Fin m`, `0 < b`, and `z : Bool`, let
`Δ_res = r(M | A) - γ_G(M | A)` and `Δ_con = r(M / A) - γ_G(M / A)` be the restriction and
contraction groupcast deficits. Then:
1. `Δ_res + Δ_con ≤ k * (b - C) / C`,
2. `C ≤ b * k / (k + Δ_res + Δ_con)`, and
3. `b * (Δ_res + Δ_con) / (k + Δ_res + Δ_con) ≤ b - C`. -/
theorem dagPow_dagOfIndex_circuit_minor_deficit_superadditive {m : ℕ}
    (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced) (A : Finset (Fin m))
    (b : ℕ) (hb : 0 < b) (z : Bool) :
    let G := dagPow (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) b
    let C := sSup {r | NetAchievableWithError G z r}
    let k : ℝ := (IndexCoding.circuitK M : ℝ)
    let Δ_res : ℝ := ((M.restrictSub A).rank Finset.univ : ℝ) -
      IndexCoding.CircuitAsymptoticStorageRate (M.restrictSub A)
    let Δ_con : ℝ := ((M.contractSub A).rank Finset.univ : ℝ) -
      IndexCoding.CircuitAsymptoticStorageRate (M.contractSub A)
    Δ_res + Δ_con ≤ k * ((b : ℝ) - C) / C ∧
      C ≤ (b : ℝ) * k / (k + Δ_res + Δ_con) ∧
      (b : ℝ) * (Δ_res + Δ_con) / (k + Δ_res + Δ_con) ≤ (b : ℝ) - C := by
  intro G C k Δ_res Δ_con
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (IndexCoding.circuitK_pos M hM)
  set β : ℝ := IndexCoding.BroadcastRate (IndexCoding.circuitGraph M)
  have hβ_ge : k ≤ β := IndexCoding.circuitK_le_broadcastRate M hM
  have hβ_pos : 0 < β := lt_of_lt_of_le hk_pos hβ_ge
  have hC_eq : C = (b : ℝ) * (k / β) := by
    have h1 : sSup {r | NetAchievableWithError
        (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) z r} = k / β := by
      have hc := dagOfIndex_circuit_capacities M hM
      cases z
      · exact hc.1
      · exact hc.2
    rw [← h1]
    exact sSup_netAchievable_dagPow _ z b hb
  have hC_pos : 0 < C := by rw [hC_eq]; positivity
  have hΔ_res_nn : 0 ≤ Δ_res :=
    sub_nonneg.mpr (IndexCoding.circuitAsymptoticStorageRate_le_rank (M.restrictSub A))
  have hΔ_con_nn : 0 ≤ Δ_con :=
    sub_nonneg.mpr (IndexCoding.circuitAsymptoticStorageRate_le_rank (M.contractSub A))
  have hden_pos : 0 < k + Δ_res + Δ_con := by linarith
  have hsup : Δ_res + Δ_con ≤ β - k := IndexCoding.deficit_superadditive M hM A
  have hβ_sub : β - k = k * ((b : ℝ) - C) / C := by
    rw [hC_eq]
    field_simp [hb_pos.ne', hk_pos.ne', hβ_pos.ne']
  have h1 : Δ_res + Δ_con ≤ k * ((b : ℝ) - C) / C := hβ_sub ▸ hsup
  have h2 : C ≤ (b : ℝ) * k / (k + Δ_res + Δ_con) := by
    rw [hC_eq, ← mul_div_assoc]
    exact div_le_div_of_nonneg_left (by positivity) hden_pos (by linarith)
  have h3 : (b : ℝ) * (Δ_res + Δ_con) / (k + Δ_res + Δ_con) ≤ (b : ℝ) - C := by
    have hrew : (b : ℝ) * (Δ_res + Δ_con) / (k + Δ_res + Δ_con) =
        (b : ℝ) - (b : ℝ) * k / (k + Δ_res + Δ_con) := by
      field_simp [hden_pos.ne']
      ring
    linarith
  exact ⟨h1, h2, h3⟩

private lemma dagPow_dagOfIndex_circuit_cap_eq_of_almostEntropic {m : ℕ}
    (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced) (hAE : IndexCoding.AlmostEntropic M)
    (b : ℕ) (hb : 0 < b) (z : Bool) :
    sSup {r | NetAchievableWithError
      (dagPow (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) b) z r} =
      (b : ℝ) := by
  have hβ : IndexCoding.BroadcastRate (IndexCoding.circuitGraph M) =
      (IndexCoding.circuitK M : ℝ) :=
    (IndexCoding.beta_eq_circuitK_iff_almostEntropic M hM).mpr hAE
  have hk_pos : (0 : ℝ) < (IndexCoding.circuitK M : ℝ) :=
    Nat.cast_pos.mpr (IndexCoding.circuitK_pos M hM)
  have h1 : sSup {r | NetAchievableWithError
      (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) z r} = 1 := by
    have hc := dagOfIndex_circuit_capacities M hM
    cases z
    · rw [show sSup _ = _ from hc.1, hβ, div_self hk_pos.ne']
    · rw [show sSup _ = _ from hc.2, hβ, div_self hk_pos.ne']
  rw [sSup_netAchievable_dagPow _ z b hb, h1, mul_one]

/-- **Exact Full-Capacity Attainment on `dagPow G_M b` for Rank `≤ 2` Matroids**:
every reduced finite matroid `M` of rank at most `2` attains `C_net(dagPow G_M b) = b`
under both vanishing and zero error. -/
theorem dagPow_dagOfIndex_circuit_cap_eq_of_rank_le_two {m : ℕ}
    (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced) (hr : M.rank Finset.univ ≤ 2)
    (b : ℕ) (hb : 0 < b) (z : Bool) :
    sSup {r | NetAchievableWithError
      (dagPow (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) b) z r} =
      (b : ℝ) :=
  dagPow_dagOfIndex_circuit_cap_eq_of_almostEntropic M hM
    (IndexCoding.almostEntropic_of_rank_le_two M hr) b hb z

/-- **Exact Full-Capacity Attainment on `dagPow G_M b` for Corank `≤ 1` Matroids**:
every reduced finite matroid `M` with `m - r(M) ≤ 1` attains `C_net(dagPow G_M b) = b`
under both vanishing and zero error. -/
theorem dagPow_dagOfIndex_circuit_cap_eq_of_corank_le_one {m : ℕ}
    (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced) (hc : m - M.rank Finset.univ ≤ 1)
    (b : ℕ) (hb : 0 < b) (z : Bool) :
    sSup {r | NetAchievableWithError
      (dagPow (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) b) z r} =
      (b : ℝ) :=
  dagPow_dagOfIndex_circuit_cap_eq_of_almostEntropic M hM
    (IndexCoding.almostEntropic_of_corank_le_one M (by omega)) b hb z

/-- **Exact Full-Capacity Attainment on `dagPow G_M b` for All Small Matroids (`m ≤ 4`)**:
every reduced finite matroid `M` on at most `4` elements attains `C_net(dagPow G_M b) = b`
under both vanishing and zero error. -/
theorem dagPow_dagOfIndex_circuit_cap_eq_of_card_le_four {m : ℕ}
    (M : IndexCoding.FiniteMatroid m) (hM : M.Reduced) (hm : m ≤ 4)
    (b : ℕ) (hb : 0 < b) (z : Bool) :
    sSup {r | NetAchievableWithError
      (dagPow (dagOfIndex (IndexCoding.circuitGraph M) (IndexCoding.circuitK M)) b) z r} =
      (b : ℝ) :=
  dagPow_dagOfIndex_circuit_cap_eq_of_almostEntropic M hM
    (IndexCoding.almostEntropic_of_card_le_four M hm) b hb z

/-! ### 6.4 General Single-Unicast Index-Coding Bounds on `dagPow (dagOfIndex I k) b`:
MAIS Finite-Block/Asymptotic Bounds, Polymatroidal LP Bound, and Closure-System Invariance
(bridging `StorageSet.card_le_of_isAcyclic`, `polymatroidBroadcastBound`, and
`indexEntropicFeasible_eq_of_closedSets_eq`) -/

/-- **Finite-Blocklength MAIS Upper Bound on `dagPow (dagOfIndex I k) b`**:
for any acyclic subset `A` of `I` and any `(t, n)` code `C` on `dagPow (dagOfIndex I k) b`:
1. `C.successSet.card ≤ 2 ^ (k * (b * n)) * 2 ^ (t * (v - A.card))`, and
2. `1 - C.avgError ≤ 2 ^ (k * (b * n)) / 2 ^ (t * A.card)`. -/
theorem dagPow_dagOfIndex_success_le_of_isAcyclic {v : ℕ} (I : IndexCoding.IndexInstance v)
    (k b t n : ℕ) {A : Finset (Fin v)} (hA : I.IsAcyclic A)
    (C : MultiUnicastCode (dagPow (dagOfIndex I k) b) t n) :
    C.successSet.card ≤ 2 ^ (k * (b * n)) * 2 ^ (t * (v - A.card)) ∧
      1 - (C.avgError : ℝ) ≤ (2 : ℝ) ^ (k * (b * n)) / (2 : ℝ) ^ (t * A.card) := by
  let C0 := flattenDagPowCode (dagOfIndex I k) b t n C
  let D : IndexCoding.IndexCode I t (k * (b * n)) := IndexDAG.toIndex C0
  have hsucc : D.successSet = C.successSet := by
    rw [IndexDAG.toIndex_successSet, flattenDagPowCode_successSet]
  have hmax : IndexCoding.storageMax I t ≤ 2 ^ (t * (v - A.card)) := by
    obtain ⟨S, hS, hcard⟩ := IndexCoding.exists_storageMax I t
    rw [← hcard]
    exact hS.card_le_of_isAcyclic hA
  have hcard : C.successSet.card ≤ 2 ^ (k * (b * n)) * 2 ^ (t * (v - A.card)) := by
    rw [← hsucc]
    exact D.successSet_card_le.trans (Nat.mul_le_mul_left _ hmax)
  refine ⟨hcard, ?_⟩
  have herr : 1 - (C.avgError : ℝ) = (C.successSet.card : ℝ) / (2 : ℝ) ^ (t * v) := by
    have heq : (C.avgError : ℝ) = D.avgError := by
      rw [IndexDAG.toIndex_avgError, flattenDagPowCode_avgError]
    rw [heq, IndexCoding.IndexCode.avgError, hsucc]
    ring
  rw [herr]
  have hAv : A.card ≤ v := (Finset.card_le_univ A).trans_eq (by simp)
  have hsplit : t * v = t * (v - A.card) + t * A.card := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hAv]
  have hcard_r : (C.successSet.card : ℝ) ≤
      (2 : ℝ) ^ (k * (b * n)) * (2 : ℝ) ^ (t * (v - A.card)) := by
    exact_mod_cast hcard
  have h2pos1 : (0 : ℝ) < (2 : ℝ) ^ (t * (v - A.card)) := by positivity
  have h2pos2 : (0 : ℝ) < (2 : ℝ) ^ (t * A.card) := by positivity
  calc (C.successSet.card : ℝ) / (2 : ℝ) ^ (t * v)
      ≤ ((2 : ℝ) ^ (k * (b * n)) * (2 : ℝ) ^ (t * (v - A.card))) /
          ((2 : ℝ) ^ (t * (v - A.card)) * (2 : ℝ) ^ (t * A.card)) := by
        rw [hsplit, pow_add]
        exact div_le_div_of_nonneg_right hcard_r (by positivity)
    _ = (2 : ℝ) ^ (k * (b * n)) / (2 : ℝ) ^ (t * A.card) := by
        field_simp [h2pos1.ne', h2pos2.ne']

/-- **Polymatroidal (LP) Outer Bound on `dagPow (dagOfIndex I k) b`**:
for `0 < v`, `0 < k`, `0 < b`, and both `z : Bool`:
1. Unconditional multiplicative form:
   `polymatroidBroadcastBound I * C_net(dagPow (dagOfIndex I k) b) ≤ b * k`.
2. Fractional form whenever `0 < polymatroidBroadcastBound I`:
   `C_net(dagPow (dagOfIndex I k) b) ≤ min b (b * k / polymatroidBroadcastBound I)`. -/
theorem dagPow_dagOfIndex_cap_le_polymatroid {v : ℕ} (I : IndexCoding.IndexInstance v)
    (k b : ℕ) (hv : 0 < v) (hk : 0 < k) (hb : 0 < b) (z : Bool) :
    let G := dagPow (dagOfIndex I k) b
    let C := sSup {r | NetAchievableWithError G z r}
    IndexCoding.polymatroidBroadcastBound I * C ≤ (b : ℝ) * (k : ℝ) ∧
      (0 < IndexCoding.polymatroidBroadcastBound I →
        C ≤ min (b : ℝ) ((b : ℝ) * (k : ℝ) / IndexCoding.polymatroidBroadcastBound I)) := by
  intro G C
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hβ_pos : 0 < IndexCoding.BroadcastRate I := by
    have h1 : (1 : ℝ) ≤ IndexCoding.BroadcastRate I := by
      rw [IndexCoding.broadcastRate_eq_sub_storageRate]
      have hA : I.IsAcyclic {⟨0, hv⟩} := by
        intro W hW hne
        have hWeq : W = {⟨0, hv⟩} := by
          obtain ⟨x, hx⟩ := hne
          have hx0 : x = ⟨0, hv⟩ := Finset.mem_singleton.mp (hW hx)
          subst hx0
          exact Finset.Subset.antisymm hW (Finset.singleton_subset_iff.mpr hx)
        subst hWeq
        refine ⟨⟨0, hv⟩, Finset.mem_singleton_self _, ?_⟩
        rw [Finset.disjoint_singleton_right]
        exact I.no_self ⟨0, hv⟩
      have := IndexCoding.asymptoticStorageRate_le_of_isAcyclic I hA
      simp only [Finset.card_singleton, Nat.cast_one] at this
      linarith
    linarith
  have hC_eq : C = (b : ℝ) * min 1 ((k : ℝ) / IndexCoding.BroadcastRate I) := by
    have h1 : sSup {r | NetAchievableWithError (dagOfIndex I k) z r} =
        min 1 ((k : ℝ) / IndexCoding.BroadcastRate I) := by
      cases z
      · exact symmetricNetCapacity_dagOfIndex I k hv hk
      · rw [show sSup _ = _ from zeroErrorSymmetricNetCapacity_dagOfIndex I k hv hk,
          IndexCoding.zeroErrorBroadcastRate_eq_broadcastRate]
    rw [← h1]
    exact sSup_netAchievable_dagPow _ z b hb
  have hC_nn : 0 ≤ C := by
    cases z
    · exact symmetricNetCapacity_nonneg G
    · exact zeroErrorSymmetricNetCapacity_nonneg G
  have hC_le_b : C ≤ (b : ℝ) := by
    rw [hC_eq]
    calc (b : ℝ) * min 1 ((k : ℝ) / IndexCoding.BroadcastRate I)
        ≤ (b : ℝ) * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) hb_pos.le
      _ = (b : ℝ) := mul_one _
  have hC_le_bk : C ≤ (b : ℝ) * ((k : ℝ) / IndexCoding.BroadcastRate I) := by
    rw [hC_eq]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) hb_pos.le
  have hpm_le : IndexCoding.polymatroidBroadcastBound I ≤ IndexCoding.BroadcastRate I :=
    IndexCoding.polymatroidBroadcastBound_le_broadcastRate I
  have hmult : IndexCoding.polymatroidBroadcastBound I * C ≤ (b : ℝ) * (k : ℝ) := by
    calc IndexCoding.polymatroidBroadcastBound I * C
        ≤ IndexCoding.BroadcastRate I * C := mul_le_mul_of_nonneg_right hpm_le hC_nn
      _ ≤ IndexCoding.BroadcastRate I *
            ((b : ℝ) * ((k : ℝ) / IndexCoding.BroadcastRate I)) :=
          mul_le_mul_of_nonneg_left hC_le_bk hβ_pos.le
      _ = (b : ℝ) * (k : ℝ) := by field_simp [hβ_pos.ne']
  refine ⟨hmult, fun hpm_pos => ?_⟩
  exact le_min hC_le_b ((le_div_iff₀ hpm_pos).mpr (by linarith))

/-- **Asymptotic MAIS & Polymatroidal Outer-Bound Chain on `dagPow (dagOfIndex I k) b`**:
for any nonempty acyclic subset `A` of `I` (`0 < v`, `0 < k`, `0 < b`, `z : Bool`):
`C_net(dagPow (dagOfIndex I k) b) ≤ min b (b * k / β_PM(I)) ≤ min b (b * k / |A|)`. -/
theorem dagPow_dagOfIndex_cap_le_of_isAcyclic {v : ℕ} (I : IndexCoding.IndexInstance v)
    (k b : ℕ) (hv : 0 < v) (hk : 0 < k) (hb : 0 < b)
    {A : Finset (Fin v)} (hAne : A.Nonempty) (hA : I.IsAcyclic A) (z : Bool) :
    let G := dagPow (dagOfIndex I k) b
    let C := sSup {r | NetAchievableWithError G z r}
    C ≤ min (b : ℝ) ((b : ℝ) * (k : ℝ) / IndexCoding.polymatroidBroadcastBound I) ∧
      min (b : ℝ) ((b : ℝ) * (k : ℝ) / IndexCoding.polymatroidBroadcastBound I) ≤
        min (b : ℝ) ((b : ℝ) * (k : ℝ) / (A.card : ℝ)) := by
  intro G C
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hAne.card_pos
  have hA_le_pm : (A.card : ℝ) ≤ IndexCoding.polymatroidBroadcastBound I :=
    IndexCoding.card_le_polymatroidBroadcastBound_of_isAcyclic I hA
  have hpm_pos : 0 < IndexCoding.polymatroidBroadcastBound I := lt_of_lt_of_le hA_pos hA_le_pm
  refine ⟨(dagPow_dagOfIndex_cap_le_polymatroid I k b hv hk hb z).2 hpm_pos, ?_⟩
  refine min_le_min le_rfl ?_
  exact div_le_div_of_nonneg_left (by positivity) hA_pos hA_le_pm

/-- **Closure-System Invariance of DAG Network Capacity**:
if two single-unicast index-coding instances `I₁, I₂ : IndexInstance v` generate the same
closed-set family (`I₁.closedSets = I₂.closedSets`), then `dagPow (dagOfIndex I₁ k) b` and
`dagPow (dagOfIndex I₂ k) b` have identical symmetric network capacities (under both
vanishing and zero error) for all `0 < v`, `0 < k`, `0 < b`. -/
theorem dagPow_dagOfIndex_cap_eq_of_closedSets_eq {v : ℕ} {I₁ I₂ : IndexCoding.IndexInstance v}
    (hcl : I₁.closedSets = I₂.closedSets) (k b : ℕ) (hv : 0 < v) (hk : 0 < k) (hb : 0 < b)
    (z : Bool) :
    sSup {r | NetAchievableWithError (dagPow (dagOfIndex I₁ k) b) z r} =
      sSup {r | NetAchievableWithError (dagPow (dagOfIndex I₂ k) b) z r} := by
  have hβ : IndexCoding.BroadcastRate I₁ = IndexCoding.BroadcastRate I₂ := by
    rw [IndexCoding.broadcastRate_eq_sInf_entropicFeasible I₁,
      IndexCoding.broadcastRate_eq_sInf_entropicFeasible I₂,
      IndexCoding.indexEntropicFeasible_eq_of_closedSets_eq hcl]
  rw [sSup_netAchievable_dagPow _ z b hb, sSup_netAchievable_dagPow _ z b hb]
  cases z
  · rw [show sSup _ = _ from symmetricNetCapacity_dagOfIndex I₁ k hv hk,
      show sSup _ = _ from symmetricNetCapacity_dagOfIndex I₂ k hv hk, hβ]
  · rw [show sSup _ = _ from zeroErrorSymmetricNetCapacity_dagOfIndex I₁ k hv hk,
      show sSup _ = _ from zeroErrorSymmetricNetCapacity_dagOfIndex I₂ k hv hk,
      IndexCoding.zeroErrorBroadcastRate_eq_broadcastRate,
      IndexCoding.zeroErrorBroadcastRate_eq_broadcastRate, hβ]

end Round6QuantitativeBridges

end AmplifiedIndexBridges

end QuantitativeGapBridge

end NetworkCoding
