module

public import K2.Defs
public import K2.ZPCtoFA
public import K2.BlockPencils1
public import K2.BlockPencils2
public import K2.Catalogue
public import K2.Catalogue.Certificate
public import K2.Catalogue.Enumeration
public import K2.Catalogue.Hardness
public import K2.FourierPFR
public import K2.FourierField
public import K2.PartitionSum
public import K2.TransferBridge
import K2.BinaryPFR

@[expose] public section

/-!
# K = 2 Broadcast Capacity Uncomputability: Main Theorem Assembly & Axiom Gate

This module is the top-level integration gate0`) for the zero-axiom, gap-free
formalization of broadcast core (uncomputability of the capacity region of finite rational
two-receiver discrete memoryless broadcast channels).

Using Lean 4's `module` system with private `import K2.BinaryPFR`, this file jointly
imports `MIPRE.TailoredMIP` (via `K2.ZPCtoFA`), `Mathlib` (via `K2.Defs` and downstream
modules), and `PFR.Main` (privately via `K2.BinaryPFR` and `K2.FourierPFR`) without
declaration collisions.

## Proved End-to-End Unconditional Main Theorems
1. `K2_sum_capacity_uncomputable : K2.SumCapacityUncomputable`
2. `K2_capacity_region_uncomputable : K2.CapacityRegionUncomputable`
3. `K2_capacity_region_uncomputable_L2 : K2.CapacityRegionUncomputableL2`
4. `no_computable_alphabet_family_algorithm : K2.NoComputableAlphabetAlgorithmFamily`
5. `no_computable_max_alphabet_algorithm_family : K2.NoComputableMaxAlphabetAlgorithmFamily`
6. `no_computable_sum_capacity_alphabet_algorithm : K2.NoComputableSumCapacityAlgorithmFamily`
7. `no_sum_capacity_approximation_scheme : K2.NoSumCapacityApproximationScheme`
8. `no_capacity_region_approximation_scheme : K2.NoCapacityRegionApproximationScheme`

All eight theorems are proved unconditionally from `K2.Defs` alone by composing
Seam A (`enumeratedCatalogue : EnumeratedCatalogue`, via `K2.Catalogue.enumeration` +
`K2.PartitionSum.source_no_val` + `K2.FA.halting_reduction`) with
Seam B (`pointwiseChannelTransfer : PointwiseChannelTransfer`, via `K2.TransferBridge` +
`K2.TransferBridgeRaw` + `K2.BoolAndTransfer`), depending ONLY on the three standard Lean
axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace K2

open scoped Classical K2.Catalogue
open SubgroupTestValue (SubgroupTestData FiniteAction)

set_option synthInstance.maxSize 1536

/-- Exact rational-free-game halting-gap promise between the structural soundess pipeline
(`K2.ZPCtoFA` + `K2.Catalogue` + `K2.BlockPencils1/2` + `K2.FourierPFR` + `K2.PartitionSum`)
and the Booleanization + hash-mask channel transfer (`K2.BoolAndTransfer`). -/
def RatFreeGameHaltingGap : Prop :=
  ∃ (G : Nat.Partrec.Code → RatFreeGame) (uNum uDen : Nat.Partrec.Code → ℕ),
    Computable G ∧ Computable uNum ∧ Computable uDen ∧
    ∀ c : Nat.Partrec.Code,
      0 < uNum c ∧ 0 < uDen c ∧
      (HaltsOnEmptyInput c →
        ∃ n₀ : ℕ, 0 < n₀ ∧ ((uNum c : ℝ) / (uDen c : ℝ)) ^ n₀ ≤ (G c).val n₀) ∧
      (¬ HaltsOnEmptyInput c →
        ∀ n : ℕ, 0 < n → (G c).val n ≤ (((uNum c : ℝ) / (uDen c : ℝ)) / 4) ^ n)

/-- Channel-transfer contract turning any computable rational-free-game halting gap
into a computable two-receiver DMBC sum-capacity halting gap (`K2.HaltingGapReduction`). -/
def ChannelTransfer : Prop :=
  RatFreeGameHaltingGap → HaltingGapReduction

/-- **Pointwise Computable Channel Transfer (`K2.BoolAndTransfer` → `K2.Defs`)**:
given any finite rational free game `G`, positive rational benchmark `u = uNum / uDen`,
and integer gap `gap ≥ 4`, computably outputs a finite rational two-receiver DMBC
`chan G uNum uDen gap` and natural threshold `bench G uNum uDen gap` preserving the
YES/NO gap. Strictly stronger than `ChannelTransfer`, and directly composes with the module
`EnumeratedCatalogue` (`K2.Catalogue.enumeration`) without needing single-game certificate
search. -/
def PointwiseChannelTransfer : Prop :=
  ∃ (chan : RatFreeGame → ℕ → ℕ → ℕ → RationalDMBC)
    (bench : RatFreeGame → ℕ → ℕ → ℕ → ℕ),
    Computable (fun t : RatFreeGame × ℕ × ℕ × ℕ => chan t.1 t.2.1 t.2.2.1 t.2.2.2) ∧
    Computable (fun t : RatFreeGame × ℕ × ℕ × ℕ => bench t.1 t.2.1 t.2.2.1 t.2.2.2) ∧
    ∀ (G : RatFreeGame) (uNum uDen gap : ℕ),
      0 < uNum → 0 < uDen → 4 ≤ gap →
      ((∃ n₀ : ℕ, 0 < n₀ ∧ ((uNum : ℝ) / (uDen : ℝ)) ^ n₀ ≤ G.val n₀) →
        (bench G uNum uDen gap : ℝ) ≤ SumCapacity (chan G uNum uDen gap)) ∧
      ((∀ n : ℕ, 0 < n → G.val n ≤ (((uNum : ℝ) / (uDen : ℝ)) / 4) ^ n) →
        SumCapacity (chan G uNum uDen gap) ≤ (bench G uNum uDen gap : ℝ) - (gap : ℝ))

/-- **Enumerated Catalogue Contract (`K2.Catalogue.enumeration`)**:
a computable enumeration `G : SubgroupTestData → ℕ → RatFreeGame` such that:
- Every perfect finite action `σ` passes EVERY enumerated game `G T k` at threshold `u^σ.N`;
- Every certified `SourceBook T 2` has its parallel-repetition values attained by SOME
  enumerated game `G T k`.
Composed with `PointwiseChannelTransfer` and `K2.PartitionSum.source_no_val`, any
computable `SumCapacity` approximator would make non-halting r.e., contradicting
`ComputablePred.halting_problem_not_re 0`. -/
def EnumeratedCatalogue : Prop :=
  ∃ G : SubgroupTestData → ℕ → RatFreeGame,
    Computable₂ G ∧
    ∀ T : SubgroupTestData,
      (∀ σ : FiniteAction T.nGen,
        (∀ c ∈ T.challenges, 0 < c.1 → ∀ i, σ.Passes c.2.1 c.2.2 i) →
        ∀ k : ℕ, (K2.Catalogue.u T.nGen (K2.Catalogue.width T 2) : ℝ) ^ σ.N ≤ (G T k).val σ.N) ∧
      (∀ C : K2.Catalogue.SourceBook T 2,
        ∃ k : ℕ, ∀ n : ℕ, (G T k).val n = (C.table.ratGame (K2.Catalogue.accepts T)).val n)

/-- `PointwiseChannelTransfer` implies `ChannelTransfer`. -/
theorem channelTransfer_of_pointwise (hpt : PointwiseChannelTransfer) : ChannelTransfer := by
  intro hgame
  obtain ⟨chan, bench, hchan, hbench, hspec⟩ := hpt
  obtain ⟨G, uNum, uDen, hG, huNum, huDen, hGspec⟩ := hgame
  refine ⟨fun c k => chan (G c) (uNum c) (uDen c) k,
    fun c k => bench (G c) (uNum c) (uDen c) k, ?_, ?_, ?_⟩
  · have harg : Computable (fun p : Nat.Partrec.Code × ℕ =>
        (G p.1, uNum p.1, uDen p.1, p.2)) :=
      (hG.comp Computable.fst).pair
        ((huNum.comp Computable.fst).pair ((huDen.comp Computable.fst).pair Computable.snd))
    exact (hchan.comp harg).to₂
  · have harg : Computable (fun p : Nat.Partrec.Code × ℕ =>
        (G p.1, uNum p.1, uDen p.1, p.2)) :=
      (hG.comp Computable.fst).pair
        ((huNum.comp Computable.fst).pair ((huDen.comp Computable.fst).pair Computable.snd))
    exact (hbench.comp harg).to₂
  · intro c k hk
    obtain ⟨huN, huD, hyes, hno⟩ := hGspec c
    obtain ⟨hCyes, hCno⟩ := hspec (G c) (uNum c) (uDen c) k huN huD hk
    exact ⟨fun hh => hCyes (hyes hh), fun hnh => hCno (hno hnh)⟩

/-- Effective computable selection contract for the module (`K2.Catalogue`): a computable map
`(T, η) ↦ G : RatFreeGame` such that for every valid `(T, η)` there exists a certified
`SourceBook T η` whose `ratGame` has identical parallel-repetition values `val n`
(for example via `RatFreeGame.val_eq_of_equiv`, without needing to match `Fintype.equivFin`). -/
def EffectiveCatalogueSelection : Prop :=
  ∃ G : SubgroupTestData → ℕ → RatFreeGame,
    Computable₂ G ∧
    ∀ (T : SubgroupTestData) (η : ℕ),
      0 < T.nGen → 0 < T.totalWeight → 0 < η →
      ∃ C : K2.Catalogue.SourceBook T η,
        ∀ n : ℕ, 0 < n →
          (G T η).val n = (C.table.ratGame (K2.Catalogue.accepts T)).val n

/-- Relabelling question and answer alphabets preserves `RatFreeGame.val n`. -/
theorem RatFreeGame.val_eq_of_equiv {G₁ G₂ : RatFreeGame}
    (eQA : Fin G₁.qA ≃ Fin G₂.qA) (eQB : Fin G₁.qB ≃ Fin G₂.qB)
    (eAA : Fin G₁.aA ≃ Fin G₂.aA) (eAB : Fin G₁.aB ≃ Fin G₂.aB)
    (hpay : ∀ x y a b, G₂.payoff (eQA x) (eQB y) (eAA a) (eAB b) = G₁.payoff x y a b)
    (n : ℕ) : G₁.val n = G₂.val n := by
  have hqA : G₁.qA = G₂.qA := by simpa using Fintype.card_congr eQA
  have hqB : G₁.qB = G₂.qB := by simpa using Fintype.card_congr eQB
  let ex : (Fin n → Fin G₁.qA) ≃ (Fin n → Fin G₂.qA) :=
    (Equiv.refl (Fin n)).arrowCongr eQA
  let ey : (Fin n → Fin G₁.qB) ≃ (Fin n → Fin G₂.qB) :=
    (Equiv.refl (Fin n)).arrowCongr eQB
  let ea : (Fin n → Fin G₁.aA) ≃ (Fin n → Fin G₂.aA) :=
    (Equiv.refl (Fin n)).arrowCongr eAA
  let eb : (Fin n → Fin G₁.aB) ≃ (Fin n → Fin G₂.aB) :=
    (Equiv.refl (Fin n)).arrowCongr eAB
  let mapA : ((Fin n → Fin G₁.qA) → (Fin n → Fin G₁.aA)) ≃
      ((Fin n → Fin G₂.qA) → (Fin n → Fin G₂.aA)) := ex.arrowCongr ea
  let mapB : ((Fin n → Fin G₁.qB) → (Fin n → Fin G₁.aB)) ≃
      ((Fin n → Fin G₂.qB) → (Fin n → Fin G₂.aB)) := ey.arrowCongr eb
  have hstrat : ∀ fA fB, G₂.stratVal n (mapA fA) (mapB fB) = G₁.stratVal n fA fB := by
    intro fA fB
    unfold RatFreeGame.stratVal
    congr 1
    · rw [hqA, hqB]
    · rw [← Equiv.sum_comp ex]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Equiv.sum_comp ey]
      refine Finset.sum_congr rfl fun y _ => ?_
      refine Finset.prod_congr rfl fun i _ => ?_
      have hA : mapA fA (ex x) i = eAA (fA x i) := by
        simp [mapA, ea, Equiv.arrowCongr]
      have hB : mapB fB (ey y) i = eAB (fB y i) := by
        simp [mapB, eb, Equiv.arrowCongr]
      rw [hA, hB]
      exact congrArg (fun q : ℚ => (q : ℝ)) (hpay (x i) (y i) (fA x i) (fB y i))
  unfold RatFreeGame.val
  congr 1
  ext r
  constructor
  · rintro ⟨fA, fB, rfl⟩
    exact ⟨mapA fA, mapB fB, hstrat fA fB⟩
  · rintro ⟨fA, fB, rfl⟩
    exact ⟨mapA.symm fA, mapB.symm fB, by simpa using (hstrat (mapA.symm fA) (mapB.symm fB)).symm⟩

/-- **Complete End-to-End Structural Dichotomy (`MIPRE` → `ZPCtoFA` → `Catalogue` →
`BlockPencils1/2` → `FourierPFR` [`BinaryPFR`] → `PartitionSum.source_no_val` → `K2.RatFreeGame`)**:
There is a computable compiler `compile : Nat.Partrec.Code → SubgroupTestData` with computable
rational benchmark `thresh c = 1 / denom c` and computable game dimensions `dims c` such that:
- Every program `c` admits a valid `K2.Catalogue.SourceBook (compile c) 2` defining a
  `K2.RatFreeGame` of dimensions `dims c`;
- **YES (`HaltsOnEmptyInput c`)**: every source book achieves repeated game value
  `≥ (thresh c).toReal ^ n₀` at some `n₀ > 0` (hence `root ≥ (thresh c).toReal`);
- **NO (`¬ HaltsOnEmptyInput c`)**: every source book has repeated game value
  `G.val n ≤ ((thresh c).toReal / 4) ^ n` for ALL `n > 0` (hence `G.root ≤ (thresh c).toReal / 4`). -/
theorem halting_to_catalogue_game :
    ∃ (compile : Nat.Partrec.Code → SubgroupTestData)
      (denom : Nat.Partrec.Code → ℕ)
      (thresh : Nat.Partrec.Code → RatRep)
      (dims : Nat.Partrec.Code → ℕ × ℕ × ℕ × ℕ),
      Computable compile ∧ Computable denom ∧ Computable thresh ∧ Computable dims ∧
      ∀ c : Nat.Partrec.Code,
        0 < (compile c).nGen ∧
        0 < (compile c).totalWeight ∧
        0 < denom c ∧
        (thresh c).toRat = K2.Catalogue.u (compile c).nGen (K2.Catalogue.width (compile c) 2) ∧
        (thresh c).toReal = 1 / (denom c : ℝ) ∧
        Nonempty (K2.Catalogue.SourceBook (compile c) 2) ∧
        (∀ C : K2.Catalogue.SourceBook (compile c) 2,
          let G := C.table.ratGame (K2.Catalogue.accepts (compile c))
          (G.qA, G.qB, G.aA, G.aB) = dims c) ∧
        (HaltsOnEmptyInput c →
          ∀ C : K2.Catalogue.SourceBook (compile c) 2,
            let G := C.table.ratGame (K2.Catalogue.accepts (compile c))
            (∃ n₀ : ℕ, 0 < n₀ ∧ ((thresh c).toReal) ^ n₀ ≤ G.val n₀) ∧
            (thresh c).toReal ≤ G.root) ∧
        (¬ HaltsOnEmptyInput c →
          ∀ C : K2.Catalogue.SourceBook (compile c) 2,
            let G := C.table.ratGame (K2.Catalogue.accepts (compile c))
            (∀ n : ℕ, 0 < n → G.val n ≤ (((thresh c).toReal) / 4) ^ n) ∧
            G.root ≤ (thresh c).toReal / 4) := by
  obtain ⟨compile, hcomp, hred⟩ := K2.FA.halting_reduction
  refine ⟨compile,
    fun c => K2.Catalogue.denominator (compile c) 2,
    fun c => K2.Catalogue.threshold (compile c) 2,
    fun c => K2.Catalogue.alphabets (compile c) 2,
    hcomp,
    K2.Catalogue.primrec_denominator.to_comp.comp hcomp (Computable.const 2),
    K2.Catalogue.primrec_threshold.to_comp.comp hcomp (Computable.const 2),
    K2.Catalogue.primrec_alphabets.to_comp.comp hcomp (Computable.const 2),
    fun c => ?_⟩
  obtain ⟨hnGen, hwt, hyes, hno⟩ := hred c
  have hden_pos : 0 < K2.Catalogue.denominator (compile c) 2 := by
    unfold K2.Catalogue.denominator
    positivity
  have hthresh_eq : (K2.Catalogue.threshold (compile c) 2).toRat =
      K2.Catalogue.u (compile c).nGen (K2.Catalogue.width (compile c) 2) :=
    K2.Catalogue.threshold_eq (compile c) 2
  have hthresh_real : (K2.Catalogue.threshold (compile c) 2).toReal =
      (K2.Catalogue.u (compile c).nGen (K2.Catalogue.width (compile c) 2) : ℝ) := by
    rw [RatRep.toReal, hthresh_eq]
  have hthresh_div : (K2.Catalogue.threshold (compile c) 2).toReal =
      1 / (K2.Catalogue.denominator (compile c) 2 : ℝ) := by
    rw [hthresh_real, K2.Catalogue.u_fraction]
    push_cast
    rfl
  refine ⟨hnGen, hwt, hden_pos, hthresh_eq, hthresh_div,
    K2.Catalogue.source_exists (compile c) 2,
    fun C => K2.Catalogue.source_dimensions C, ?_, ?_⟩
  · intro hhalt C
    obtain ⟨σ, hσ⟩ := hyes hhalt
    refine ⟨⟨σ.N, σ.N_pos, ?_⟩, ?_⟩
    · rw [hthresh_real]
      exact K2.Catalogue.source_yes C σ hσ
    · rw [hthresh_real]
      exact K2.Catalogue.source_root C σ hσ
  · intro hnhalt C
    have hgap : ∀ σ : FiniteAction (compile c).nGen,
        (1 : ℝ) / ((2 : ℕ) : ℝ) ≤ 1 - (compile c).value σ := by
      intro σ
      simpa using hno hnhalt σ
    have hval : ∀ n : ℕ, 0 < n →
        (C.table.ratGame (K2.Catalogue.accepts (compile c))).val n ≤
          (((K2.Catalogue.threshold (compile c) 2).toReal) / 4) ^ n := by
      intro n hn
      rw [hthresh_real]
      exact K2.PartitionSum.source_no_val C hnGen hwt (by decide : 0 < 2) hgap hn
    refine ⟨hval, ?_⟩
    apply RatFreeGame.root_le_of_val_le_pow
    · rw [hthresh_div]
      positivity
    · exact hval

/-- Any effective computable catalogue selection`) immediately closes
`RatFreeGameHaltingGap` by composing with `halting_to_catalogue_game`. -/
theorem ratFreeGameHaltingGap_of_effectiveCatalogue (heff : EffectiveCatalogueSelection) :
    RatFreeGameHaltingGap := by
  obtain ⟨Gsel, hGsel, hmatch⟩ := heff
  obtain ⟨compile, denom, thresh, _, hcomp, hdenom, _, _, hspec⟩ := halting_to_catalogue_game
  refine ⟨fun c => Gsel (compile c) 2, fun _ => 1, denom,
    hGsel.comp hcomp (Computable.const 2), Computable.const 1, hdenom, fun c => ?_⟩
  obtain ⟨hnGen, hwt, hden_pos, _, hthresh_div, _, _, hyes, hno⟩ := hspec c
  obtain ⟨C, hC⟩ := hmatch (compile c) 2 hnGen hwt (by decide : 0 < 2)
  have hrat : ((1 : ℕ) : ℝ) / (denom c : ℝ) = (thresh c).toReal := by
    simpa using hthresh_div.symm
  refine ⟨Nat.one_pos, hden_pos, ?_, ?_⟩
  · intro hhalt
    obtain ⟨⟨n₀, hn₀, hle⟩, _⟩ := hyes hhalt C
    refine ⟨n₀, hn₀, ?_⟩
    rw [hrat, hC n₀ hn₀]
    exact hle
  · intro hnhalt n hn
    obtain ⟨hval, _⟩ := hno hnhalt C
    rw [hrat, hC n hn]
    exact hval n hn

/-- Master reduction: any `HaltingGapReduction` implies `SumCapacityUncomputable`. -/
theorem K2_sum_capacity_uncomputable_of_haltingGap (hgap : HaltingGapReduction) :
    SumCapacityUncomputable :=
  sumCapacityUncomputable_of_haltingGap hgap

/-- Master reduction: any `HaltingGapReduction` implies `CapacityRegionUncomputable`. -/
theorem K2_capacity_region_uncomputable_of_haltingGap (hgap : HaltingGapReduction) :
    CapacityRegionUncomputable :=
  capacityRegionUncomputable_of_haltingGap hgap

/-- Master reduction: any `HaltingGapReduction` implies
`NoComputableAlphabetAlgorithmFamily`. -/
theorem no_computable_alphabet_family_algorithm_of_haltingGap (hgap : HaltingGapReduction) :
    NoComputableAlphabetAlgorithmFamily :=
  noComputableAlphabetAlgorithmFamily_of_haltingGap hgap

/-- Master reduction: any `HaltingGapReduction` implies
`NoComputableSumCapacityAlgorithmFamily`. -/
theorem no_computable_sum_capacity_alphabet_algorithm_of_haltingGap
    (hgap : HaltingGapReduction) :
    NoComputableSumCapacityAlgorithmFamily :=
  noComputableSumCapacityAlgorithmFamily_of_haltingGap hgap

/-- Compositional master theorem: rational-free-game halting gap + channel transfer
imply `CapacityRegionUncomputable`. -/
theorem K2_capacity_region_uncomputable_of_ratFreeGameGap
    (hgame : RatFreeGameHaltingGap) (htransfer : ChannelTransfer) :
    CapacityRegionUncomputable :=
  capacityRegionUncomputable_of_haltingGap (htransfer hgame)

/-- Compositional master theorem: rational-free-game halting gap + channel transfer
imply `NoComputableAlphabetAlgorithmFamily`. -/
theorem no_computable_alphabet_family_algorithm_of_ratFreeGameGap
    (hgame : RatFreeGameHaltingGap) (htransfer : ChannelTransfer) :
    NoComputableAlphabetAlgorithmFamily :=
  noComputableAlphabetAlgorithmFamily_of_haltingGap (htransfer hgame)

/-- **Master Uncomputability Theorem via Enumerated Catalogue (`K2.Catalogue.enumeration` +
`K2.PartitionSum.source_no_val` + `PointwiseChannelTransfer`)**:
any computable `SumCapacity` approximator would make `{c | ¬ HaltsOnEmptyInput c}`
recursively enumerable via `Partrec.rfind`, contradicting
`ComputablePred.halting_problem_not_re 0`. -/
theorem sumCapacityUncomputable_of_enumerated
    (henum : EnumeratedCatalogue) (hpt : PointwiseChannelTransfer) :
    SumCapacityUncomputable := by
  obtain ⟨G, hG, hGspec⟩ := henum
  obtain ⟨chan, bench, hchan, hbench, hptSpec⟩ := hpt
  obtain ⟨compile, hcomp, hred⟩ := K2.FA.halting_reduction
  let denom : Nat.Partrec.Code → ℕ := fun c => K2.Catalogue.denominator (compile c) 2
  have hdenom : Computable denom :=
    K2.Catalogue.primrec_denominator.to_comp.comp hcomp (Computable.const 2)
  intro ε hε ⟨f, hf, happrox⟩
  set m : ℕ := Nat.ceil ε
  have hm : ε ≤ (m : ℝ) := Nat.le_ceil ε
  set gap : ℕ := max 4 (2 * m + 2)
  have hgap4 : 4 ≤ gap := le_max_left _ _
  have hgap2 : 2 * m + 2 ≤ gap := le_max_right _ _
  let W : Nat.Partrec.Code → ℕ → RationalDMBC :=
    fun c k => chan (G (compile c) k) 1 (denom c) gap
  let R : Nat.Partrec.Code → ℕ → ℕ :=
    fun c k => bench (G (compile c) k) 1 (denom c) gap
  have harg : Computable (fun p : Nat.Partrec.Code × ℕ =>
      (G (compile p.1) p.2, (1 : ℕ), denom p.1, gap)) :=
    (hG.comp (hcomp.comp Computable.fst) Computable.snd).pair
      ((Computable.const 1).pair ((hdenom.comp Computable.fst).pair (Computable.const gap)))
  have hW : Computable (fun p : Nat.Partrec.Code × ℕ => W p.1 p.2) := hchan.comp harg
  have hR : Computable (fun p : Nat.Partrec.Code × ℕ => R p.1 p.2) := hbench.comp harg
  let fails : Nat.Partrec.Code → ℕ → Bool := fun c k =>
    !((f (W c k)).add (RatRep.ofNat m)).geNatSubHalf (R c k)
  have hfails : Computable (fun p : Nat.Partrec.Code × ℕ => fails p.1 p.2) := by
    have hfW : Computable (fun p : Nat.Partrec.Code × ℕ => f (W p.1 p.2)) := hf.comp hW
    have hadd : Computable (fun p : Nat.Partrec.Code × ℕ =>
        (f (W p.1 p.2)).add (RatRep.ofNat m)) :=
      RatRep.primrec₂_add.to_comp.comp hfW (Computable.const (RatRep.ofNat m))
    have hge : Computable (fun p : Nat.Partrec.Code × ℕ =>
        ((f (W p.1 p.2)).add (RatRep.ofNat m)).geNatSubHalf (R p.1 p.2)) :=
      RatRep.primrec₂_geNatSubHalf.to_comp.comp hadd hR
    exact Primrec.not.to_comp.comp hge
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
      · rintro ⟨k, hk, _⟩
        exact ⟨k, by simpa [searchP] using hk⟩
      · rintro ⟨k, hk⟩
        exact ⟨k, by simpa [searchP] using hk, fun _ => trivial⟩
    rw [hiff_ex]
    obtain ⟨hnGen, hwt, hyes, hno⟩ := hred c
    have hden_pos : 0 < denom c := by
      dsimp only [denom]
      unfold K2.Catalogue.denominator
      positivity
    have hu_eq : ((1 : ℕ) : ℝ) / (denom c : ℝ) =
        (K2.Catalogue.u (compile c).nGen (K2.Catalogue.width (compile c) 2) : ℝ) := by
      dsimp only [denom]
      rw [K2.Catalogue.u_fraction]
      push_cast
      rfl
    obtain ⟨hGyes, hGno⟩ := hGspec (compile c)
    constructor
    · rintro ⟨k, hfk⟩ hhalt
      obtain ⟨σ, hσ⟩ := hyes hhalt
      have hval_yes : (((1 : ℕ) : ℝ) / (denom c : ℝ)) ^ σ.N ≤ (G (compile c) k).val σ.N := by
        rw [hu_eq]
        exact hGyes σ hσ k
      have hcap : (R c k : ℝ) ≤ SumCapacity (W c k) :=
        (hptSpec (G (compile c) k) 1 (denom c) gap Nat.one_pos hden_pos hgap4).1
          ⟨σ.N, σ.N_pos, hval_yes⟩
      have ha := happrox (W c k)
      have hlo : SumCapacity (W c k) - ε ≤ (f (W c k)).toReal := by
        linarith [(abs_le.mp ha).1]
      have hge_true : ((f (W c k)).add (RatRep.ofNat m)).geNatSubHalf (R c k) = true := by
        rw [RatRep.geNatSubHalf_eq_true_iff, RatRep.toReal_add, RatRep.toReal_ofNat]
        linarith
      simp [fails, hge_true] at hfk
    · intro hnhalt
      obtain ⟨C⟩ := K2.Catalogue.source_exists (compile c) 2
      obtain ⟨k, hk⟩ := hGno C
      refine ⟨k, ?_⟩
      have hgap_fa : ∀ σ : FiniteAction (compile c).nGen,
          (1 : ℝ) / ((2 : ℕ) : ℝ) ≤ 1 - (compile c).value σ := by
        intro σ
        simpa using hno hnhalt σ
      have hval_no : ∀ n : ℕ, 0 < n →
          (G (compile c) k).val n ≤ ((((1 : ℕ) : ℝ) / (denom c : ℝ)) / 4) ^ n := by
        intro n hn
        rw [hk n, hu_eq]
        exact K2.PartitionSum.source_no_val C hnGen hwt (by decide : 0 < 2) hgap_fa hn
      have hcap : SumCapacity (W c k) ≤ (R c k : ℝ) - (gap : ℝ) :=
        (hptSpec (G (compile c) k) 1 (denom c) gap Nat.one_pos hden_pos hgap4).2 hval_no
      have ha := happrox (W c k)
      have hhi : (f (W c k)).toReal ≤ SumCapacity (W c k) + ε := by
        linarith [(abs_le.mp ha).2]
      have hgap_r : (2 * (m : ℝ) + 2 : ℝ) ≤ (gap : ℝ) := by exact_mod_cast hgap2
      have hge_false : ((f (W c k)).add (RatRep.ofNat m)).geNatSubHalf (R c k) = false := by
        cases h : ((f (W c k)).add (RatRep.ofNat m)).geNatSubHalf (R c k)
        · rfl
        · rw [RatRep.geNatSubHalf_eq_true_iff, RatRep.toReal_add, RatRep.toReal_ofNat] at h
          linarith
      simp [fails, hge_false]
  have hre_dom : REPred (fun c : Nat.Partrec.Code =>
      (Nat.rfind (searchP c)).Dom) := hsearch.dom_re
  have hre_not_halt : REPred (fun c : Nat.Partrec.Code => ¬ (c.eval 0).Dom) := by
    have hfun : (fun c : Nat.Partrec.Code =>
        (Nat.rfind (searchP c)).Dom) =
        (fun c : Nat.Partrec.Code => ¬ (c.eval 0).Dom) :=
      funext fun c => propext (hdom_iff c)
    rwa [← hfun]
  exact ComputablePred.halting_problem_not_re 0 hre_not_halt

/-- Compositional master theorem via `EnumeratedCatalogue` + `PointwiseChannelTransfer`:
uncomputability of the two-receiver DMBC capacity region. -/
theorem K2_capacity_region_uncomputable_of_enumerated
    (henum : EnumeratedCatalogue) (hpt : PointwiseChannelTransfer) :
    CapacityRegionUncomputable :=
  capacityRegionUncomputable_of_sumCapacityUncomputable
    (sumCapacityUncomputable_of_enumerated henum hpt)

/-- Compositional master theorem via `EnumeratedCatalogue` + `PointwiseChannelTransfer`:
no computable way to generate capacity-region algorithms as alphabet sizes grow. -/
theorem no_computable_alphabet_family_algorithm_of_enumerated
    (henum : EnumeratedCatalogue) (hpt : PointwiseChannelTransfer) :
    NoComputableAlphabetAlgorithmFamily :=
  noComputableAlphabetAlgorithmFamily_of_capacityRegionUncomputable
    (K2_capacity_region_uncomputable_of_enumerated henum hpt)

/-- Compositional master theorem via `EnumeratedCatalogue` + `PointwiseChannelTransfer`:
no computable way to generate sum-capacity algorithms as alphabet sizes grow. -/
theorem no_computable_sum_capacity_alphabet_algorithm_of_enumerated
    (henum : EnumeratedCatalogue) (hpt : PointwiseChannelTransfer) :
    NoComputableSumCapacityAlgorithmFamily :=
  noComputableSumCapacityAlgorithmFamily_of_sumCapacityUncomputable
    (sumCapacityUncomputable_of_enumerated henum hpt)

/-- Unconditional Seam A discharge via `K2.Catalogue.enumeration`. -/
theorem enumeratedCatalogue : EnumeratedCatalogue :=
  K2.Catalogue.enumeration

/-- Seam-A-discharged sum-capacity uncomputability (needs only `PointwiseChannelTransfer`). -/
theorem sumCapacityUncomputable_of_pointwise (hpt : PointwiseChannelTransfer) :
    SumCapacityUncomputable :=
  sumCapacityUncomputable_of_enumerated enumeratedCatalogue hpt

/-- Seam-A-discharged capacity-region uncomputability (`ℓ∞` Hausdorff). -/
theorem K2_capacity_region_uncomputable_of_pointwise (hpt : PointwiseChannelTransfer) :
    CapacityRegionUncomputable :=
  capacityRegionUncomputable_of_sumCapacityUncomputable
    (sumCapacityUncomputable_of_pointwise hpt)

/-- Seam-A-discharged capacity-region uncomputability (Euclidean `ℓ₂` Hausdorff). -/
theorem K2_capacity_region_uncomputable_L2_of_pointwise (hpt : PointwiseChannelTransfer) :
    CapacityRegionUncomputableL2 :=
  capacityRegionUncomputableL2_of_capacityRegionUncomputable
    (K2_capacity_region_uncomputable_of_pointwise hpt)

/-- Seam-A-discharged nonexistence of a computable alphabet-indexed capacity-region family. -/
theorem no_computable_alphabet_family_algorithm_of_pointwise (hpt : PointwiseChannelTransfer) :
    NoComputableAlphabetAlgorithmFamily :=
  noComputableAlphabetAlgorithmFamily_of_capacityRegionUncomputable
    (K2_capacity_region_uncomputable_of_pointwise hpt)

/-- Seam-A-discharged nonexistence of a computable max-alphabet-indexed capacity-region family. -/
theorem no_computable_max_alphabet_algorithm_family_of_pointwise (hpt : PointwiseChannelTransfer) :
    NoComputableMaxAlphabetAlgorithmFamily :=
  noComputableMaxAlphabetAlgorithmFamily_of_noComputableAlphabetAlgorithmFamily
    (no_computable_alphabet_family_algorithm_of_pointwise hpt)

/-- Seam-A-discharged nonexistence of a computable alphabet-indexed sum-capacity family. -/
theorem no_computable_sum_capacity_alphabet_algorithm_of_pointwise (hpt : PointwiseChannelTransfer) :
    NoComputableSumCapacityAlgorithmFamily :=
  noComputableSumCapacityAlgorithmFamily_of_sumCapacityUncomputable
    (sumCapacityUncomputable_of_pointwise hpt)

/-- Seam-A-discharged nonexistence of a uniform sum-capacity approximation scheme. -/
theorem no_sum_capacity_approximation_scheme_of_pointwise (hpt : PointwiseChannelTransfer) :
    NoSumCapacityApproximationScheme :=
  noSumCapacityApproximationScheme_of_sumCapacityUncomputable
    (sumCapacityUncomputable_of_pointwise hpt)

/-- Seam-A-discharged nonexistence of a uniform capacity-region approximation scheme. -/
theorem no_capacity_region_approximation_scheme_of_pointwise (hpt : PointwiseChannelTransfer) :
    NoCapacityRegionApproximationScheme :=
  noCapacityRegionApproximationScheme_of_capacityRegionUncomputable
    (K2_capacity_region_uncomputable_of_pointwise hpt)

/-! ## Unconditional Seam B Discharge & Unconditional Main Theorems -/

/-- Unconditional Seam B discharge via `K2.TransferBridge` (`K2.TransferBridgeRaw` +
`K2.BoolAndTransfer`). -/
theorem pointwiseChannelTransfer : PointwiseChannelTransfer :=
  ⟨fun G uNum uDen gap => K2.TransferBridge.chanDefs (G, uNum, uDen, gap),
   fun G uNum uDen gap => K2.TransferBridge.benchDefs (G, uNum, uDen, gap),
   K2.TransferBridge.computable_chanDefs,
   K2.TransferBridge.computable_benchDefs,
   K2.TransferBridge.chanDefs_benchDefs_gap⟩

/-- Unconditional `ChannelTransfer` discharge (`RatFreeGameHaltingGap → HaltingGapReduction`). -/
theorem channelTransfer : ChannelTransfer :=
  channelTransfer_of_pointwise pointwiseChannelTransfer

/-- **Main Theorem 1 (Unconditional)**: No computable algorithm approximates the sum capacity
of finite rational two-receiver discrete memoryless broadcast channels to within any fixed
additive error `ε > 0`. -/
theorem K2_sum_capacity_uncomputable : SumCapacityUncomputable :=
  sumCapacityUncomputable_of_pointwise pointwiseChannelTransfer

/-- **Main Theorem 2 (Unconditional)**: The capacity region of a finite rational two-receiver
discrete memoryless broadcast channel is uncomputable (`ℓ∞` Hausdorff approximation). -/
theorem K2_capacity_region_uncomputable : CapacityRegionUncomputable :=
  K2_capacity_region_uncomputable_of_pointwise pointwiseChannelTransfer

/-- **Main Theorem 3 (Unconditional)**: The capacity region of a finite rational two-receiver
discrete memoryless broadcast channel is uncomputable (Euclidean `ℓ₂` Hausdorff approximation). -/
theorem K2_capacity_region_uncomputable_L2 : CapacityRegionUncomputableL2 :=
  K2_capacity_region_uncomputable_L2_of_pointwise pointwiseChannelTransfer

/-- **Main Theorem 4 (Unconditional)**: There is no computable way to generate capacity-region
approximation algorithms indexed by channel alphabet sizes `(a, b, c)` as the alphabet sizes
grow. -/
theorem no_computable_alphabet_family_algorithm : NoComputableAlphabetAlgorithmFamily :=
  no_computable_alphabet_family_algorithm_of_pointwise pointwiseChannelTransfer

/-- **Main Theorem 5 (Unconditional)**: There is no computable way to generate capacity-region
approximation algorithms indexed by the maximum alphabet size `M = max(a, b, c)`. -/
theorem no_computable_max_alphabet_algorithm_family :
    NoComputableMaxAlphabetAlgorithmFamily :=
  no_computable_max_alphabet_algorithm_family_of_pointwise pointwiseChannelTransfer

/-- **Main Theorem 6 (Unconditional)**: There is no computable way to generate sum-capacity
approximation algorithms indexed by channel alphabet sizes `(a, b, c)`. -/
theorem no_computable_sum_capacity_alphabet_algorithm :
    NoComputableSumCapacityAlgorithmFamily :=
  no_computable_sum_capacity_alphabet_algorithm_of_pointwise pointwiseChannelTransfer

/-- **Main Theorem 7 (Unconditional)**: There is no uniform computable sum-capacity
approximation scheme taking `(W, k)` and outputting a `(1/(k+1))`-accurate rational
approximation. -/
theorem no_sum_capacity_approximation_scheme : NoSumCapacityApproximationScheme :=
  no_sum_capacity_approximation_scheme_of_pointwise pointwiseChannelTransfer

/-- **Main Theorem 8 (Unconditional)**: There is no uniform computable capacity-region
approximation scheme taking `(W, k)` and outputting a `(1/(k+1))`-accurate finite rational
approximation set. -/
theorem no_capacity_region_approximation_scheme : NoCapacityRegionApproximationScheme :=
  no_capacity_region_approximation_scheme_of_pointwise pointwiseChannelTransfer

end K2

/-! ## Consolidated Cross-Module Axiom Audit -/
#print axioms K2.K2_sum_capacity_uncomputable
#print axioms K2.K2_capacity_region_uncomputable
#print axioms K2.K2_capacity_region_uncomputable_L2
#print axioms K2.no_computable_alphabet_family_algorithm
#print axioms K2.no_computable_max_alphabet_algorithm_family
#print axioms K2.no_computable_sum_capacity_alphabet_algorithm
#print axioms K2.no_sum_capacity_approximation_scheme
#print axioms K2.no_capacity_region_approximation_scheme
#print axioms K2.pointwiseChannelTransfer
#print axioms K2.channelTransfer
#print axioms K2.TransferBridge.chanDefs_benchDefs_gap
#print axioms K2.TransferBridge.computable_chanDefs
#print axioms K2.TransferBridge.computable_benchDefs
#print axioms K2.enumeratedCatalogue
#print axioms K2.Catalogue.no_game_separator
#print axioms K2.Catalogue.root_uncomputable
#print axioms K2.sumCapacityUncomputable_of_pointwise
#print axioms K2.K2_capacity_region_uncomputable_of_pointwise
#print axioms K2.K2_capacity_region_uncomputable_L2_of_pointwise
#print axioms K2.no_computable_alphabet_family_algorithm_of_pointwise
#print axioms K2.no_computable_max_alphabet_algorithm_family_of_pointwise
#print axioms K2.no_computable_sum_capacity_alphabet_algorithm_of_pointwise
#print axioms K2.no_sum_capacity_approximation_scheme_of_pointwise
#print axioms K2.no_capacity_region_approximation_scheme_of_pointwise
#print axioms K2.RatFreeGame.val_eq_of_equiv
#print axioms K2.halting_to_catalogue_game
#print axioms K2.ratFreeGameHaltingGap_of_effectiveCatalogue
#print axioms K2.K2_sum_capacity_uncomputable_of_haltingGap
#print axioms K2.K2_capacity_region_uncomputable_of_haltingGap
#print axioms K2.no_computable_alphabet_family_algorithm_of_haltingGap
#print axioms K2.no_computable_sum_capacity_alphabet_algorithm_of_haltingGap
#print axioms K2.K2_capacity_region_uncomputable_of_ratFreeGameGap
#print axioms K2.no_computable_alphabet_family_algorithm_of_ratFreeGameGap
#print axioms K2.channelTransfer_of_pointwise
#print axioms K2.sumCapacityUncomputable_of_enumerated
#print axioms K2.K2_capacity_region_uncomputable_of_enumerated
#print axioms K2.no_computable_alphabet_family_algorithm_of_enumerated
#print axioms K2.no_computable_sum_capacity_alphabet_algorithm_of_enumerated
#print axioms K2.FA.halting_reduction
#print axioms K2.Block.round_cuts
#print axioms K2.Block.diagonal_approx
#print axioms K2.Pencil.diagonal_pencils
#print axioms K2.Catalogue.source_yes
#print axioms K2.Catalogue.source_no
#print axioms K2.Catalogue.source_root
#print axioms K2.Catalogue.Certificate.good
#print axioms K2.Catalogue.source_certified
#print axioms K2.FourierPFR.Catalogue.rigid
#print axioms K2.FourierPFR.gate_loud
#print axioms K2.PartitionSum.Geometry.bound
#print axioms K2.PartitionSum.Gates.estimate
#print axioms K2.PartitionSum.no_of_ledger
#print axioms K2.PartitionSum.source_no_val
#print axioms K2.binaryPFR
