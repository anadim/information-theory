module

public import K2.MainTheorem
public import K2.BinaryPFR
public import K2.DefsAudit
public import IC.MainTheorem
public import IC.Channel
public import IC.FourColor
public import Relay.Defs
public import Relay.MainTheorem
public import Relay.ClockAndReplication
public import Relay.BudgetAndCoupling
public import Relay.ChannelAndConverse
public import IndexCoding.MainTheorem
public import NetworkCoding.MainTheorem
public import NetworkCoding.DiamondRounding
public import ExtraChannels.BroadcastKReceivers
public import ExtraChannels.CognitiveAndX
public import ExtraChannels.FeedbackBCDefs
public import ExtraChannels.FeedbackBC
public import ExtraChannels.FeedbackBCConverse
public import ExtraChannels.GFMAC
public import ExtraChannels.MultipleDescriptions
public import ExtraChannels.SourceCoding3
public import ExtraChannels.TwoUnicastDAG
public import ExtraChannels.TwoUnicastRegion
public import ExtraChannels.ZInterference
public import ExtraChannels.ZInterferencePositive
public import ExtraChannels.NoisyIndexCoding
public import ExtraChannels.NoisyNetworks
public import ExtraChannels.GFMACSum
public import PositiveMultiUser.UpSetCutTest
meta import Lean.Elab.Print

/-! Axiom checks concern proof dependencies, not the premises of an implication.
In particular, an implication from a finite-action gap or matroid undecidability
is not itself an unconditional capacity hardness result. -/

@[expose] public section

namespace ExtraChannels.MasterAudit

open K2 in
/-- Discharge the representation-change lemmas with the actual broadcast theorems. -/
theorem joint_broadcast_uncomputable :
    JointSumCapacityUncomputable ∧ JointCapacityRegionUncomputable ∧
    JointNoComputableAlphabetAlgorithmFamily ∧ NoComputableTableOnlyAlphabetAlgorithmFamily :=
  ⟨jointSumCapacityUncomputable_of_sumCapacityUncomputable K2_sum_capacity_uncomputable,
   jointCapacityRegionUncomputable_of_capacityRegionUncomputable K2_capacity_region_uncomputable,
   jointNoComputableAlphabetAlgorithmFamily_of_capacityRegionUncomputable
     K2_capacity_region_uncomputable,
   noComputableTableOnlyAlphabetAlgorithmFamily_of_capacityRegionUncomputable
     K2_capacity_region_uncomputable⟩

open IC

/-- Postcompose a partial program with the rational-output conversion. This
does not require a decision procedure for the promise on its inputs. -/
theorem rational_output_compiler :
    ∃ F : Nat.Partrec.Code → Nat.Partrec.Code, Primrec F ∧
      ∀ (c : Nat.Partrec.Code) (n : ℕ) (q : ℚ), Encodable.encode q ∈ c.eval n →
        Encodable.encode (ICRat.ofRat q) ∈ (F c).eval n := by
  have unpack : Primrec fun p : ℕ × ℕ => (p.1.bodd, (p.1 + 1).div2, p.2 - 1) :=
    (Primrec.nat_bodd.comp .fst).pair
      ((Primrec.nat_div2.comp (Primrec.succ.comp .fst)).pair (Primrec.nat_sub.comp .snd (.const 1)))
  obtain ⟨post, hpost⟩ := Nat.Partrec.Code.exists_code.mp unpack.to_comp
  refine ⟨post.comp, Nat.Partrec.Code.primrec₂_comp.comp (.const post) .id, fun c n q hq => ?_⟩
  rw [Nat.Partrec.Code.eval]
  refine Part.mem_bind (g := post.eval) hq ?_
  change _ ∈ post.eval (Encodable.encode (Encodable.encode q.num, q.den))
  rw [hpost]
  simp only [Encodable.encodek, Part.coe_some, Part.bind_some, PFun.coe_val, Part.map_some,
    Part.mem_some_iff, Encodable.encode_inj, ICRat.ofRat]
  cases q.num with
  | ofNat n =>
    change _ = ((2 * n).bodd, (2 * n + 1).div2, _)
    simp
  | negSucc n =>
    change _ = ((2 * n + 1).bodd, (2 * n + 2).div2, _)
    rw [← Nat.mul_succ]
    simp

open K2 in
theorem joint_broadcast_no_sum_rat_program (ε : ℝ) (hε : 0 < ε) (p : Nat.Partrec.Code) :
    ¬ ∀ W : JointRationalDMBC, ∃ q : ℚ,
      Encodable.encode q ∈ p.eval (Encodable.encode W.toRaw) ∧
      |(q : ℝ) - JointSumCapacity W| ≤ ε := by
  intro hp
  choose f hf herr using hp
  obtain ⟨F, _, hF⟩ := rational_output_compiler
  have hr := Nat.Partrec.Code.eval_part.comp (Computable.const (F p))
    (Computable.encode.comp JointRationalDMBC.primrec_toRaw.to_comp)
  have hg : Computable fun W => RatRep.equivTriple.symm (ICRat.ofRat (f W)) :=
    Computable.encode_iff.mp (hr.of_eq_tot fun W => hF p _ (f W) (hf W))
  refine joint_broadcast_uncomputable.1 ε hε ⟨_, hg, fun W => ?_⟩
  change |(ICRat.ofRat (f W)).toReal - JointSumCapacity W| ≤ ε
  simpa only [ICRat.toReal_ofRat] using herr W

/-- Two noiseless binary links, with independent encoders and separate decoders. -/
def binaryPair : DetIC2 where
  a1 := 2
  a2 := 2
  b1 := 2
  b2 := 2
  a1_pos := by decide
  a2_pos := by decide
  b1_pos := by decide
  b2_pos := by decide
  f1 x _ := x
  f2 _ y := y

theorem binaryPair_capacities :
    ICZeroErrorSumCapacity binaryPair = 2 ∧ ICSumCapacity binaryPair = 2 := by
  let C : ICCode binaryPair 1 2 2 :=
    ⟨fun x _ => x, fun y _ => y, fun u => u 0, fun v => v 0⟩
  have hz : C.ZeroError := fun _ _ => ⟨rfl, rfl⟩
  have hlo : 2 ≤ ICZeroErrorSumCapacity binaryPair := by
    simpa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), one_add_one_eq_two]
      using le_icZeroErrorSumCapacity Nat.one_pos hz
  have hhi : ICSumCapacity binaryPair ≤ 2 := by
    apply csSup_le (icSumCapacity_nonempty binaryPair)
    rintro _ ⟨R, hR, rfl⟩
    refine hR.sum_le.trans ?_
    change Real.logb 2 ((↑(2 : ℕ) : ℝ) * ↑(2 : ℕ)) ≤ 2
    rw [← sq, Real.logb_pow]
    norm_num [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  have h := icZeroErrorSumCapacity_le_icSumCapacity binaryPair
  exact ⟨le_antisymm (h.trans hhi) hlo, le_antisymm hhi (hlo.trans h)⟩

/-- The one-sided construction supplies the stronger finite-pair contract:
the two integer rates are printed separately, and a single code attains both. -/
theorem interference_pair_reduction : ICPairFAReduction := by
  refine ⟨ZIC.channel, fun T => ZIC.ports T * ZIC.tableLen T,
    fun T => bParam T + ZIC.ports T * (2 + ZIC.readLen T), epsNum, epsDen,
    ZIC.computable_channel, (Primrec.nat_mul.comp ZIC.pr_ports ZIC.pr_tableLen).to_comp,
    (Primrec.nat_add.comp primrec_bParam (Primrec.nat_mul.comp ZIC.pr_ports
      (Primrec.nat_add.comp (Primrec.const 2) ZIC.pr_readLen))).to_comp,
    computable_epsNum, computable_epsDen, fun T hw =>
      ⟨epsNum_pos T, epsDen_pos T, ?_, ZIC.no_capacity hw⟩⟩
  rintro ⟨σ, hσ⟩
  exact ZIC.yes_code σ hσ

theorem interference_uncomputable :
    ICSumCapacityUncomputable ∧ ICZeroErrorUncomputable ∧
    ICCapacityRegionUncomputable ∧ NoComputableICAlphabetFamily ∧
    DMICSumCapacityUncomputable ∧ DMICZeroErrorUncomputable ∧
    DMICCapacityRegionUncomputable ∧ NoComputableDMICAlphabetFamily := by
  have h := icFAReduction_of_pairFAReduction interference_pair_reduction
  have hs := icSumCapacityUncomputable_of_faReduction h
  have hz := icZeroErrorUncomputable_of_faReduction h
  have hr := icCapacityRegionUncomputable_of_sumCapacityUncomputable hs
  exact ⟨hs, hz, hr, hr.noComputableICAlphabetFamily, dmicSumCapacityUncomputable_of_det hs,
    dmicZeroErrorUncomputable_of_det hz, dmicCapacityRegionUncomputable_of_det hr,
    noComputableDMICAlphabetFamily_of_det hr⟩

theorem interference_no_uniform_algorithms :
    ICCapacityRegionUncomputableL2 ∧ NoComputableICMaxAlphabetFamily ∧
    NoComputableICSumCapacityAlphabetFamily ∧ NoComputableICZeroErrorAlphabetFamily ∧
    NoICSumCapacityApproximationScheme ∧ NoICZeroErrorApproximationScheme ∧
    NoICCapacityRegionApproximationScheme := by
  obtain ⟨hs, hz, hr, ha, _⟩ := interference_uncomputable
  exact ⟨icCapacityRegionUncomputableL2_of_capacityRegionUncomputable hr,
    noComputableICMaxAlphabetFamily_of_noComputableICAlphabetFamily ha,
    noComputableICSumCapacityAlphabetFamily_of_sumCapacityUncomputable hs,
    noComputableICZeroErrorAlphabetFamily_of_zeroErrorUncomputable hz,
    noICSumCapacityApproximationScheme_of_sumCapacityUncomputable hs,
    noICZeroErrorApproximationScheme_of_zeroErrorUncomputable hz,
    noICCapacityRegionApproximationScheme_of_capacityRegionUncomputable hr⟩

/-- Decoding is required only on valid rational channel tables. -/
theorem interference_no_sum_program (zeroError : Bool) (ε : ℝ) (hε : 0 < ε)
    (p : Nat.Partrec.Code) :
    ¬ ∀ W : RatDMIC2, ∃ q : ICRat,
      Encodable.encode q ∈ p.eval (Encodable.encode W.toRaw) ∧
      |q.toReal - (if zeroError then DMICZeroErrorSumCapacity W else DMICSumCapacity W)| ≤ ε := by
  intro hp
  choose f hf herr using hp
  have hrun : Partrec (fun W : RatDMIC2 => p.eval (Encodable.encode W.toRaw)) :=
    Nat.Partrec.Code.eval_part.comp (Computable.const p)
      (Computable.encode.comp RatDMIC2.primrec_toRaw.to_comp)
  have hcomp : Computable f := Computable.encode_iff.mp (hrun.of_eq_tot hf)
  cases zeroError
  · exact DMIC_sum_capacity_uncomputable ε hε ⟨f, hcomp, herr⟩
  · exact DMIC_zero_error_uncomputable ε hε ⟨f, hcomp, herr⟩

/-- The same impossibility for Mathlib's canonical rational encoding, not
just the signed triples used in the interference-channel API. -/
theorem interference_no_sum_rat_program (zeroError : Bool) (ε : ℝ) (hε : 0 < ε)
    (p : Nat.Partrec.Code) :
    ¬ ∀ W : RatDMIC2, ∃ q : ℚ,
      Encodable.encode q ∈ p.eval (Encodable.encode W.toRaw) ∧
      |(q : ℝ) - (if zeroError then DMICZeroErrorSumCapacity W else DMICSumCapacity W)| ≤ ε := by
  intro hp
  obtain ⟨F, _, hF⟩ := rational_output_compiler
  refine interference_no_sum_program zeroError ε hε (F p) fun W => ?_
  obtain ⟨q, hq, he⟩ := hp W
  exact ⟨ICRat.ofRat q, hF p _ q hq, by simpa only [ICRat.toReal_ofRat] using he⟩

/-- A purported program on valid tables alone already gives a constant family. -/
theorem interference_no_region_program (ε : ℝ) (hε : 0 < ε) :
    ¬ ∃ p : Nat.Partrec.Code, ∀ W : RatDMIC2, ∃ L : List (ICRat × ICRat),
      Encodable.encode L ∈ p.eval (Encodable.encode W.toRaw) ∧
      ApproximatesDMICCapacityRegion W L ε := by
  rintro ⟨p, hp⟩
  obtain ⟨_, _, _, _, _, _, _, h⟩ := interference_uncomputable
  exact h ε hε ⟨fun _ => p, Computable.const p, hp⟩

theorem interference_pair_undecidable :
    (¬ ComputablePred (fun p : DetIC2 × ICRat × ICRat =>
      InICCapacityRegion p.1 (p.2.1.toReal, p.2.2.toReal))) ∧
    (¬ ComputablePred (fun p : DetIC2 × ICRat × ICRat =>
      HasFiniteZeroErrorCode p.1 p.2.1.toReal p.2.2.toReal)) := by
  have h := icPairHaltingGap_of_pairFAReduction interference_pair_reduction
  exact ⟨no_decidable_inICCapacityRegion_rat_of_pairHaltingGap h,
    no_decidable_hasFiniteZeroErrorCode_rat_of_pairHaltingGap h⟩

open Relay in
/-- An independent route via the strictly causal relay underlying the feedback MAC. -/
theorem relay_uncomputable :
    RelayCapacityUncomputable ∧ RelayZeroErrorUncomputable ∧
    NoComputableRelayAlphabetFamily ∧ NoComputableRelayZeroErrorAlphabetFamily ∧
    NoRelayCapacityApproximationScheme ∧ NoRelayZeroErrorApproximationScheme ∧
    NoComputableRelayZeroErrorBlockHorizon := by
  have h := GFMAC2.Clocked.reduction.gap
  exact ⟨relay_capacity_uncomputable_of_pointwiseFAGap h,
    relay_zero_error_uncomputable_of_pointwiseFAGap h,
    no_computable_relay_alphabet_family_of_pointwiseFAGap h,
    no_computable_relay_zero_error_alphabet_family_of_pointwiseFAGap h,
    no_relay_capacity_approx_scheme_of_pointwiseFAGap h,
    no_relay_zero_error_approx_scheme_of_pointwiseFAGap h,
    no_computable_relay_zero_error_blockHorizon_of_pointwiseFAGap h⟩

open Relay in
theorem relay_no_program (zeroError : Bool) (ε : ℝ) (hε : 0 < ε) (p : Nat.Partrec.Code) :
    ¬ ∀ W : RationalRelayChannel, ∃ q : RatRep,
      Encodable.encode q ∈ p.eval (Encodable.encode W.toRaw) ∧
      |q.toReal - (if zeroError then RelayZeroErrorCapacity W else RelayCapacity W)| ≤ ε := by
  intro hp
  obtain ⟨_, _, ha, hz, _⟩ := relay_uncomputable
  cases zeroError
  · exact ha ε hε ⟨fun _ => p, Computable.const p, hp⟩
  · exact hz ε hε ⟨fun _ => p, Computable.const p, hp⟩

open Relay in
theorem relay_upper_thresholds_not_re :
    (¬ REPred (fun p : RationalRelayChannel × RatRep => RelayCapacity p.1 ≤ p.2.toReal)) ∧
    (¬ REPred (fun p : RationalRelayChannel × RatRep => RelayCapacity p.1 < p.2.toReal)) ∧
    (¬ REPred (fun p : RationalRelayChannel × RatRep => RelayZeroErrorCapacity p.1 ≤ p.2.toReal)) ∧
    (¬ REPred (fun p : RationalRelayChannel × RatRep => RelayZeroErrorCapacity p.1 < p.2.toReal)) :=
  ⟨relayCapacity_le_not_re, relayCapacity_lt_not_re,
    relayZeroErrorCapacity_le_not_re, relayZeroErrorCapacity_lt_not_re⟩

open IndexCoding (trivialIndex broadcastRate_trivialIndex)
open NetworkCoding

/-- A one-request instance and one unit of broadcast give unit symmetric capacity. -/
theorem singleRequest_capacities :
    SymmetricNetCapacity (dagOfIndex trivialIndex 1) = 1 ∧
      ZeroErrorSymmetricNetCapacity (dagOfIndex trivialIndex 1) = 1 := by
  simpa [broadcastRate_trivialIndex] using
    dagOfIndex_capacities_of_le trivialIndex 1 Nat.one_pos (by simp [broadcastRate_trivialIndex])

open IndexCoding in
/-- A single program produces all four queries from the same rank table, even
for empty cores. It compiles the thresholds; it does not decide the equalities. -/
theorem common_threshold_program :
    ∃ c : Nat.Partrec.Code, ∀ {m : ℕ} (M : FiniteMatroid m),
      ∃ (v k n : ℕ) (I : IndexInstance v) (e : (dagOfIndex I k).V ≃ Fin n),
        0 < v ∧ 0 < k ∧
        Encodable.encode ((I.toRaw, k), (dagOfIndex I k).toRaw e,
          (mdTable I.toRaw, k + mdArcCount I), TwoUnicast.matroidQuery M.toRaw) ∈
          c.eval (Encodable.encode M.toRaw) ∧
        (k : ℝ) ≤ BroadcastRate I ∧
        (BroadcastRate I = k ↔ AlmostEntropic M) ∧
        (ZeroErrorBroadcastRate I = k ↔ AlmostEntropic M) ∧
        (SymmetricNetCapacity (dagOfIndex I k) = 1 ↔ AlmostEntropic M) ∧
        (ZeroErrorSymmetricNetCapacity (dagOfIndex I k) = 1 ↔ AlmostEntropic M) ∧
        (∀ z, TwoUnicast.Feasible z (TwoUnicast.matroidQuery M.toRaw) ↔ AlmostEntropic M) ∧
        ∀ z, mdSumRate I z = ((k + mdArcCount I : ℕ) : ℝ) ↔ AlmostEntropic M := by
  have h := computable_rawMatroidToRawIndex.pair
    (computable_rawMatroidToRawDAG.pair
      (computable_rawMatroidToMD.pair TwoUnicast.computable_matroidQuery))
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp h
  refine ⟨c, fun {m} M => ?_⟩
  obtain ⟨v, I, hv, hk, hi, hlo, _, hβ, hβ₀⟩ := rawMatroidToRawIndex_spec M
  let k := (rawMatroidToRawIndex M.toRaw).2
  have hp : rawMatroidToRawIndex M.toRaw = (I.toRaw, k) := Prod.ext hi rfl
  obtain ⟨n, e, he⟩ := rawDagOfIndex_spec I k
  have hn := dagOfIndex_unit_iff I k hk hlo
  refine ⟨v, k, n, I, e, hv, hk, ?_, hlo, hβ, hβ₀, hn.1.trans hβ, hn.2.trans hβ,
    TwoUnicast.matroidQuery_feasible_iff M, fun z => ?_⟩
  · simp only [hc, Encodable.encodek, Part.coe_some, Part.bind_some, PFun.coe_val, Part.map_some,
      Part.mem_some_iff, rawMatroidToRawDAG, rawMatroidToMD, hp, he, mdRawArcCount_toRaw]
  · rw [md_sumRate_eq, Nat.cast_add, add_left_inj]
    exact hβ

open IndexCoding Primrec in
/-- One total Boolean test of a proposed finite witness works for all four
models. A witness is needed at *each* precision; this is not a decider. -/
theorem common_threshold_verifier :
    ∃ c : Nat.Partrec.Code, ∀ {v : ℕ} (I : IndexInstance v) (k : ℕ),
      let run := fun n t : ℕ => c.eval (Encodable.encode ((I.toRaw, k, n), t))
      (∀ n t, (run n t).Dom) ∧
      (0 < k → (k : ℝ) ≤ BroadcastRate I →
        let passes := ∀ n : ℕ, ∃ t : ℕ, Encodable.encode true ∈ run n t
        (BroadcastRate I = k ↔ passes) ∧ (ZeroErrorBroadcastRate I = k ↔ passes) ∧
        (SymmetricNetCapacity (dagOfIndex I k) = 1 ↔ passes) ∧
        (ZeroErrorSymmetricNetCapacity (dagOfIndex I k) = 1 ↔ passes) ∧
        (∀ z, TwoUnicast.C₂ z (twoUnicastOfIndex I k) = v ↔ passes) ∧
        (∀ z, mdSumRate I z = (k : ℝ) + mdArcCount I ↔ passes) ∧
        (mdZeroDistortionSumRate I = (k : ℝ) + mdArcCount I ↔ passes)) := by
  let valid (p : (AnyIndexInstance × ℕ × ℕ) × ℕ) :=
    0 < p.2 ∧ 2 ^ (p.2 * p.1.1.1 * 2 ^ p.1.2.2) <
      storageMax p.1.1.2 p.2 ^ (2 ^ p.1.2.2) * 2 ^ (p.2 * (p.1.2.1 * 2 ^ p.1.2.2 + 1))
  have hv : PrimrecPred valid := by
    have pow : Primrec₂ (fun x y : ℕ => x ^ y) := Primrec₂.unpaired'.mp Nat.Primrec.pow
    have size : Primrec fun p : (AnyIndexInstance × ℕ × ℕ) × ℕ => p.1.1.1 :=
      fst.comp (AnyIndexInstance.primrec_toRaw.comp (fst.comp fst))
    have d : Primrec fun p : (AnyIndexInstance × ℕ × ℕ) × ℕ => 2 ^ p.1.2.2 :=
      pow.comp (const 2) (snd.comp (snd.comp fst))
    have bound := succ.comp (nat_mul.comp (fst.comp (snd.comp fst)) d)
    exact (nat_lt.comp (const 0) snd).and <| nat_lt.comp
      (pow.comp (const 2) (nat_mul.comp (nat_mul.comp snd size) d))
      (nat_mul.comp (pow.comp (primrec_storageMax.comp (fst.comp fst) snd) d)
        (pow.comp (const 2) (nat_mul.comp snd bound)))
  obtain ⟨test, ht, hs⟩ := ComputablePred.computable_iff.mp hv.computablePred
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp ht
  refine ⟨c, fun {v} I k => ?_⟩
  intro run
  let input (n t : ℕ) := (((⟨v, I⟩ : AnyIndexInstance), k, n), t)
  have he (n t : ℕ) : run n t = Part.some (Encodable.encode (test (input n t))) := by
    change c.eval (Encodable.encode (input n t)) = _
    rw [hc]
    simp
  refine ⟨fun n t => by rw [he]; trivial, fun hk hlo => ?_⟩
  intro passes
  have h : BroadcastRate I = k ↔ passes := by
    rw [beta_eq_k_iff_forall_storage_witness I k hlo]
    refine forall_congr' fun n => exists_congr fun t => ?_
    change valid (input n t) ↔ Encodable.encode true ∈ run n t
    simp only [hs, he, Part.mem_some_iff, Encodable.encode_inj, eq_comm]
  obtain ⟨h₁, h₂⟩ := dagOfIndex_unit_iff I k hk hlo
  refine ⟨h, by rwa [zeroErrorBroadcastRate_eq_broadcastRate], h₁.trans h, h₂.trans h,
    fun z => ?_, fun z => ?_, ?_⟩
  · exact (TwoUnicast.capacity_spec I k z).2.trans
      (Iff.trans ⟨fun hle => le_antisymm hle hlo, Eq.le⟩ h)
  · rwa [md_sumRate_eq, add_left_inj]
  · rwa [md_zeroDistortion_sumRate_eq, add_left_inj]

open IndexCoding in
/-- The same machine can start with a rank table, including one with empty core.
The paired codes preserve the whole success set. Their edge width is rounded
up, not presumed to equal the message width at the limiting rate. -/
theorem paired_threshold_program :
    ∃ c : Nat.Partrec.Code, ∀ {m : ℕ} (M : FiniteMatroid m),
      let run := fun p t : ℕ => c.eval (Encodable.encode ((M.toRaw, p), t))
      (∀ p t, (run p t).Dom) ∧
      let passes := ∀ p : ℕ, ∃ t : ℕ, Encodable.encode true ∈ run p t
      (AlmostEntropic M ↔ passes) ∧
      ∃ (v k : ℕ) (I : IndexInstance v), rawMatroidToRawIndex M.toRaw = (I.toRaw, k) ∧
        0 < v ∧ 0 < k ∧
        (∀ z, (∀ p : ℕ, ∃ (t b : ℕ) (C : IndexCode I t b)
            (D : MultiUnicastCode (dagOfIndex I k) t (max t (b ⌈/⌉ k))),
          p ≤ t ∧ C.ThresholdWitness z k p ∧ D.UnitWitness z p ∧ D.successSet = C.successSet)
          ↔ passes) ∧
        (∀ z, TwoUnicast.C₂ z (twoUnicastOfIndex I k) = v ↔ passes) ∧
        ∀ z, mdSumRate I z = (k : ℝ) + mdArcCount I ↔ passes := by
  obtain ⟨test, htest⟩ := common_threshold_verifier
  let input (x : (RawMatroid × ℕ) × ℕ) :=
    let q := rawMatroidToRawIndex x.1.1
    ((q.1, q.2, x.1.2), x.2)
  have hi : Computable input := by
    have hq : Computable fun x : (RawMatroid × ℕ) × ℕ => rawMatroidToRawIndex x.1.1 :=
      computable_rawMatroidToRawIndex.comp (Computable.fst.comp Computable.fst)
    exact ((Computable.fst.comp hq).pair
      ((Computable.snd.comp hq).pair (Computable.snd.comp Computable.fst))).pair Computable.snd
  obtain ⟨pre, hpre⟩ := Nat.Partrec.Code.exists_code.mp hi
  refine ⟨test.comp pre, fun {m} M => ?_⟩
  intro run
  obtain ⟨v, I, hv, hk, hI, hlo, _, hAE, _⟩ := rawMatroidToRawIndex_spec M
  let k := (rawMatroidToRawIndex M.toRaw).2
  have hq : rawMatroidToRawIndex M.toRaw = (I.toRaw, k) := Prod.ext hI rfl
  have he (p t : ℕ) : run p t = test.eval (Encodable.encode ((I.toRaw, k, p), t)) := by
    unfold run
    rw [Nat.Partrec.Code.eval]
    refine Part.bind_of_mem ?_ test.eval
    simp only [hpre, Encodable.encodek, Part.coe_some, Part.bind_some, PFun.coe_val,
      Part.map_some, Part.mem_some_iff, input, hq]
  obtain ⟨ht, hs⟩ := htest I k
  obtain ⟨hβ, _, _, _, hu, hm, _⟩ := hs hk hlo
  refine ⟨fun p t => by rw [he]; exact ht p t, ?_⟩
  intro passes
  have hp : BroadcastRate I = k ↔ passes := by
    unfold passes
    simp_rw [he]
    exact hβ
  refine ⟨hAE.symm.trans hp, v, k, I, hq, hv, hk, fun z => ?_,
    fun z => (hu z).trans (hβ.symm.trans hp), fun z => (hm z).trans (hβ.symm.trans hp)⟩
  have hrate : (if z then ZeroErrorBroadcastRate I else BroadcastRate I) = BroadcastRate I := by
    simp [zeroErrorBroadcastRate_eq_broadcastRate]
  rw [← hp, ← hrate, eq_threshold_iff_forall_code_witness I k z (by rwa [hrate])]
  constructor
  · rintro h p
    obtain ⟨t, b, C, _, ht, hC, _⟩ := h p
    exact ⟨t, b, C, ht, hC⟩
  · intro h p
    obtain ⟨t, b, C, ht, hC⟩ := h p
    obtain ⟨D, hd, hw⟩ := IndexDAG.route_unitWitness C hk hC
    exact ⟨t, b, C, D, ht, hC, hw, hd⟩

noncomputable def positiveToy : K2.RationalDMBC :=
  Diamond.rounded (Diamond.privateWires K2.parallelBitChannel 1 1) 40

open Diamond in
/-- Both sides of the equal-link saturation test occur on the same strictly
positive dyadic table. Rounding loses less than one bit per receiver. -/
theorem positiveToy_saturation :
    PositiveDyadic positiveToy ∧ DiamondCapacity (natDiamond positiveToy (1, 1)) = 2 ∧
      DiamondCapacity (natDiamond positiveToy (3, 3)) < 6 := by
  let W := privateWires K2.parallelBitChannel 1 1
  have hbc : K2.InCapacityRegion W (2, 2) := by
    apply (privateWires_region _ _ _ _).mpr
    norm_num
    exact K2.parallelBitChannel_one_one
  have hc := (diamond_saturation W 2 2 (by norm_num) (by norm_num)).mpr (by simpa using hbc)
  have hα : (0 : ℝ) < 1 / 32 := by norm_num
  have hk : 2 ≤ (2 : ℝ)^40 * slack W (1 / 32) := by
    norm_num [slack, gap, show width W = 9 from rfl, min_def]
  have hr := (rounded_near_broadcast W hα (by norm_num) hk (c₁ := 2) (c₂ := 2)
    (by norm_num) (by norm_num)).1 (hc.symm.le.trans (le_add_of_nonneg_right (slack_pos W hα).le))
  have hle : (1 : ℝ) ≤ max 0 ((↑(2 : ℚ) : ℝ) - 12 * (1 / 32) / Real.log 2) := by
    refine le_trans ?_ (le_max_right _ _)
    rw [le_sub_comm, div_le_iff₀ (Real.log_pos (by norm_num))]
    push_cast
    linarith only [Real.log_two_gt_d9]
  refine ⟨rounded_positiveDyadic W 40, ?_, ?_⟩
  · have h : K2.InCapacityRegion positiveToy (1, 1) :=
      K2.inCapacityRegion_downward hr zero_le_one zero_le_one hle hle
    have hs := (nat_saturation positiveToy (1, 1)).mpr (by simpa using h)
    norm_num at hs
    exact hs
  · apply lt_of_le_of_ne
    · have h := diamond_capacity_le_sum (natDiamond positiveToy (3, 3))
      norm_num [natDiamond, diamondOfDMBC] at h ⊢
      exact h
    intro he
    have h := K2.inCapacityRegion_le_logb_left
      ((nat_saturation positiveToy (3, 3)).mp (by norm_num; exact he))
    change ((3 : ℕ) : ℝ) ≤ Real.logb 2 ((4 : ℕ) : ℝ) at h
    rw [show ((4 : ℕ) : ℝ) = (2 : ℝ)^2 by norm_num, Real.logb_pow] at h
    norm_num [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h

/-- The machine need only halt for strictly positive dyadic product first
hops and equal positive integer link budgets. -/
theorem no_positiveDyadicDiamond_program (ε : ℝ) :
    ¬ ∃ c : Nat.Partrec.Code, ∀ W : K2.RationalDMBC, Diamond.PositiveDyadic W →
      ∀ b : ℕ, 0 < b →
      ∃ q : RawEstimate,
        Encodable.encode q ∈ c.eval (Encodable.encode (Diamond.natDiamond W (b, b)).toRaw) ∧
        |estimateValue q - DiamondCapacity (Diamond.natDiamond W (b, b))| ≤ ε := by
  rintro ⟨c, hc⟩
  have hrun : Partrec (fun t : RawDiamond => c.eval (Encodable.encode t)) :=
    Nat.Partrec.Code.eval_part.comp (Computable.const c) Computable.encode
  have hdec : Partrec₂ (fun (_ : RawDiamond) (n : ℕ) =>
      (Encodable.decode (α := RawEstimate) n : Part RawEstimate)) :=
    (Computable.decode.comp Computable.snd).ofOption.to₂
  refine diamond_fixed_error_uncomputable_on_positive_dyadic ε
    ⟨_, hrun.bind hdec, fun W hW b hb => ?_⟩
  obtain ⟨q, hq, he⟩ := hc W hW b hb
  exact ⟨q, Part.mem_bind_iff.mpr ⟨_, hq, by simp⟩, he⟩

theorem no_positiveDyadicDiamond_rat_program (ε : ℝ) :
    ¬ ∃ c : Nat.Partrec.Code, ∀ W : K2.RationalDMBC, Diamond.PositiveDyadic W →
      ∀ b : ℕ, 0 < b → ∃ q : ℚ,
        Encodable.encode q ∈ c.eval (Encodable.encode (Diamond.natDiamond W (b, b)).toRaw) ∧
        |(q : ℝ) - DiamondCapacity (Diamond.natDiamond W (b, b))| ≤ ε := by
  rintro ⟨c, hc⟩
  obtain ⟨F, _, hF⟩ := rational_output_compiler
  refine no_positiveDyadicDiamond_program ε ⟨F c, fun W hW b hb => ?_⟩
  obtain ⟨q, hq, he⟩ := hc W hW b hb
  have hval (r : ICRat) : estimateValue r = r.toReal := by
    rcases r with ⟨s, n, d⟩
    cases s <;> simp [estimateValue, ICRat.toReal, ICRat.toRat]
  exact ⟨ICRat.ofRat q, hF c _ q hq, by simpa only [hval, ICRat.toReal_ofRat] using he⟩

theorem no_equalLinkDiamond_program (ε : ℝ) :
    ¬ ∃ c : Nat.Partrec.Code, ∀ (W : K2.RationalDMBC) (b : ℕ), 0 < b →
      ∃ q : RawEstimate,
        Encodable.encode q ∈ c.eval (Encodable.encode (Diamond.natDiamond W (b, b)).toRaw) ∧
        |estimateValue q - DiamondCapacity (Diamond.natDiamond W (b, b))| ≤ ε :=
  fun ⟨c, hc⟩ => no_positiveDyadicDiamond_program ε ⟨c, fun W _ => hc W⟩

theorem no_productDiamond_program (ε : ℝ) :
    ¬ ∃ c : Nat.Partrec.Code, ∀ (W : K2.RationalDMBC) (p : ℕ × ℕ),
      ∃ q : RawEstimate,
        Encodable.encode q ∈ c.eval (Encodable.encode (Diamond.natDiamond W p).toRaw) ∧
        |estimateValue q - DiamondCapacity (Diamond.natDiamond W p)| ≤ ε :=
  fun ⟨c, hc⟩ => no_equalLinkDiamond_program ε ⟨c, fun W b _ => hc W (b, b)⟩

end ExtraChannels.MasterAudit

#print axioms ExtraChannels.MasterAudit.joint_broadcast_uncomputable
#print axioms ExtraChannels.MasterAudit.rational_output_compiler
#print axioms ExtraChannels.MasterAudit.joint_broadcast_no_sum_rat_program
#print axioms ExtraChannels.MasterAudit.binaryPair_capacities
#print axioms ExtraChannels.MasterAudit.interference_pair_reduction
#print axioms ExtraChannels.MasterAudit.interference_uncomputable
#print axioms ExtraChannels.MasterAudit.interference_no_uniform_algorithms
#print axioms ExtraChannels.MasterAudit.interference_no_sum_program
#print axioms ExtraChannels.MasterAudit.interference_no_sum_rat_program
#print axioms ExtraChannels.MasterAudit.interference_no_region_program
#print axioms ExtraChannels.MasterAudit.interference_pair_undecidable
#print axioms ExtraChannels.MasterAudit.relay_uncomputable
#print axioms ExtraChannels.MasterAudit.relay_no_program
#print axioms ExtraChannels.MasterAudit.relay_upper_thresholds_not_re
#print axioms ExtraChannels.MasterAudit.singleRequest_capacities
#print axioms ExtraChannels.MasterAudit.common_threshold_program
#print axioms ExtraChannels.MasterAudit.common_threshold_verifier
#print axioms ExtraChannels.MasterAudit.paired_threshold_program
#print axioms ExtraChannels.MasterAudit.positiveToy_saturation
#print axioms ExtraChannels.MasterAudit.no_positiveDyadicDiamond_program
#print axioms ExtraChannels.MasterAudit.no_positiveDyadicDiamond_rat_program
#print axioms ExtraChannels.MasterAudit.no_equalLinkDiamond_program
#print axioms ExtraChannels.MasterAudit.no_productDiamond_program
#print axioms K2.K2_sum_capacity_uncomputable
#print axioms K2.K2_capacity_region_uncomputable
#print axioms K2.K2_capacity_region_uncomputable_L2
#print axioms K2.no_computable_alphabet_family_algorithm
#print axioms K2.no_computable_max_alphabet_algorithm_family
#print axioms K2.no_computable_sum_capacity_alphabet_algorithm
#print axioms K2.no_sum_capacity_approximation_scheme
#print axioms K2.no_capacity_region_approximation_scheme
#print axioms IC.inICCapacityRegion_group
#print axioms IC.icSumCapacity_group
#print axioms IC.icZeroErrorSumCapacity_group
#print axioms IC.sum_capacity_le_benchB
#print axioms IC.yes_zero_error_sum_capacity
#print axioms IC.yes_sum_capacity
#print axioms IC.vanishing_failingRoots_in_capacity_region
#print axioms IC.vanishing_failingRoots_zero_error_sum_capacity
#print axioms IC.vanishing_failingRoots_sum_capacity
#print axioms IC.DetIC2.exists_computable_iff_raw_program
#print axioms IC.icZeroErrorSumCapacity_gt_re
#print axioms IC.pairFAReduction
#print axioms IC.IC_sum_capacity_uncomputable
#print axioms IC.IC_zero_error_uncomputable
#print axioms IC.IC_capacity_region_uncomputable
#print axioms IC.no_computable_IC_alphabet_family
#print axioms IC.DMIC_sum_capacity_uncomputable
#print axioms IC.DMIC_zero_error_uncomputable
#print axioms IC.DMIC_capacity_region_uncomputable
#print axioms IC.no_computable_DMIC_alphabet_family
#print axioms IC.IC_zeroError_gt_sigma1_complete
#print axioms IC.no_re_IC_sumCapacity_le
#print axioms IC.no_re_DMIC_sumCapacity_le
#print axioms IC.no_re_DMIC_zeroError_le
#print axioms IC.icZeroError_bounded_blocklength_decidable
#print axioms IC.no_computable_IC_zero_error_blockHorizon
#print axioms IC.no_computable_IC_zero_error_pow2_blockHorizon
#print axioms Relay.RationalRelayChannel.computable_iff_table
#print axioms Relay.relayCapacity_parallel
#print axioms Relay.relayZeroErrorCapacity_parallel
#print axioms Relay.primrecPred_hasZeroErrorCodeWithin
#print axioms Relay.relayZeroError_bounded_blocklength_decidable
#print axioms Relay.toyRelayChannel_two_capacities
#print axioms Relay.Clock.halting_port_reduction
#print axioms Relay.Clock.replicated_agreement_iff
#print axioms Relay.Budget.relay_near_capacity
#print axioms Relay.Channel.computable_relayChannelOfFA
#print axioms Relay.Channel.yes_zero_error_capacity
#print axioms Relay.Channel.no_capacity_le
#print axioms Relay.relayPointwiseFAGap
#print axioms Relay.relay_capacity_uncomputable
#print axioms Relay.relay_zero_error_uncomputable
#print axioms Relay.relay_capacity_uncomputable_rat_program
#print axioms Relay.relay_zero_error_uncomputable_rat_program
#print axioms Relay.no_computable_relay_max_alphabet_family
#print axioms Relay.no_computable_relay_zero_error_max_alphabet_family
#print axioms IndexCoding.beta_eq_k_iff_almostEntropic
#print axioms IndexCoding.zeroErrorBeta_eq_k_iff_almostEntropic
#print axioms IndexCoding.beta_eq_k_iff_forall_storage_witness
#print axioms IndexCoding.zeroErrorBeta_eq_k_iff_forall_storage_witness
#print axioms IndexCoding.beta_eq_k_iff_forall_code_witness
#print axioms IndexCoding.zeroErrorBeta_eq_k_iff_forall_code_witness
#print axioms IndexCoding.almostEntropic_iff_forall_code_witness
#print axioms IndexCoding.groupcast_deficit_superadditive
#print axioms IndexCoding.beta_eq_k_of_rank_le_two
#print axioms IndexCoding.beta_eq_k_of_corank_le_one
#print axioms IndexCoding.beta_eq_k_of_card_le_four
#print axioms IndexCoding.rawMatroidToRawIndex_spec
#print axioms IndexCoding.dimension_free_quantitative_sandwich
#print axioms IndexCoding.flatWidth_two_sided_sandwich
#print axioms IndexCoding.indexThresholdUndecidable_iff_promise
#print axioms IndexCoding.indexNumericalUncomputable_iff_fixedErrorUncomputable
#print axioms IndexCoding.indexNumericalUncomputable_iff_not_re_dyadic_lt
#print axioms IndexCoding.computable_matroidToAnyIndex
#print axioms IndexCoding.nonAlmostEntropicSemidecidable_iff_re
#print axioms IndexCoding.almostEntropicSemidecidable_iff_re
#print axioms NetworkCoding.dagOfIndex_capacities_of_le
#print axioms NetworkCoding.IndexDAG.route_unitWitness
#print axioms NetworkCoding.IndexDAG.toIndex_thresholdWitness
#print axioms NetworkCoding.IndexDAG.unit_iff_broadcast
#print axioms NetworkCoding.IndexDAG.success_le_capacity
#print axioms NetworkCoding.dagOfIndex_unit_iff_forall_storage_witness
#print axioms NetworkCoding.dag_unit_witness_iff
#print axioms NetworkCoding.dag_unit_capacity_iff_forall_storage_witness
#print axioms NetworkCoding.dag_unit_capacity_iff_almostEntropic
#print axioms NetworkCoding.zeroError_dag_unit_capacity_iff_almostEntropic
#print axioms NetworkCoding.rawMatroidToRawDAG_spec
#print axioms NetworkCoding.dag_almostEntropic_iff_successExponent
#print axioms NetworkCoding.dag_quantitative_sandwich_dimension_free
#print axioms NetworkCoding.dag_flatWidth_gap_lower_bound
#print axioms NetworkCoding.diamond_cut_witness_iff
#print axioms NetworkCoding.diamond_saturation
#print axioms NetworkCoding.Diamond.rounded_positiveDyadic
#print axioms NetworkCoding.Diamond.computable_rounded
#print axioms NetworkCoding.Diamond.rounded_near_broadcast
#print axioms NetworkCoding.Diamond.PositiveDyadic.joint
#print axioms NetworkCoding.Diamond.gridQuery_positiveDyadic
#print axioms NetworkCoding.diamond_fixed_error_uncomputable_on_positive_dyadic
#print axioms NetworkCoding.diamond_numerical_uncomputable_on_positive_dyadic
#print axioms NetworkCoding.diamond_no_cut_search_on_products
#print axioms NetworkCoding.diamond_strict_cut_not_re
#print axioms NetworkCoding.diamond_not_cutFeasible_not_re
#print axioms NetworkCoding.diamond_numerical_uncomputable_by_cut_search
#print axioms NetworkCoding.diamond_saturation_undecidable_by_grid
#print axioms NetworkCoding.diamond_numerical_uncomputable_by_grid
#print axioms NetworkCoding.no_diamond_approximation_scheme_by_grid
#print axioms NetworkCoding.diamond_fixed_error_uncomputable_on_products
#print axioms NetworkCoding.diamond_saturation_undecidable_on_equal_links
#print axioms NetworkCoding.diamond_fixed_error_uncomputable_on_equal_links
#print axioms NetworkCoding.diamond_numerical_uncomputable_on_equal_links
#print axioms NetworkCoding.diamond_fixed_error_uncomputable
#print axioms NetworkCoding.diamond_saturation_undecidable
#print axioms NetworkCoding.diamond_numerical_uncomputable
#print axioms NetworkCoding.diamond_numerical_uncomputable_on_intBudgets
#print axioms NetworkCoding.diamond_capacity_uncomputable_on_intBudgets
#print axioms NetworkCoding.diamond_capacity_uncomputable
#print axioms NetworkCoding.diamond_capacity_uncomputable_via_pow
#print axioms NetworkCoding.diamond_capacity_uncomputable_via_gridRefine
#print axioms NetworkCoding.diamond_saturation_undecidable_not_partrec
#print axioms NetworkCoding.diamond_numerical_uncomputable_not_partrec
#print axioms NetworkCoding.diamond_capacity_uncomputable_not_partrec
#print axioms NetworkCoding.no_diamond_rational_approximation_scheme
#print axioms NetworkCoding.no_computable_diamond_alphabet_algorithm_family
#print axioms ExtraChannels.broadcastK_sum_capacity_uncomputable
#print axioms ExtraChannels.broadcastK_capacity_region_uncomputable
#print axioms ExtraChannels.broadcastK_no_computable_alphabet_family
#print axioms ExtraChannels.broadcastK_no_joint_alphabet_family
#print axioms ExtraChannels.broadcastK_rational_programs
#print axioms ExtraChannels.RationalDMBC_K.binaryToy_sumCapacity
#print axioms ExtraChannels.cognitiveIC_sum_capacity_uncomputable
#print axioms ExtraChannels.cognitiveIC_capacity_region_uncomputable
#print axioms ExtraChannels.xChannel_sum_capacity_uncomputable
#print axioms ExtraChannels.xChannel_capacity_region_uncomputable
#print axioms ExtraChannels.cognitiveIC_no_program
#print axioms ExtraChannels.cognitiveIC_no_joint_program
#print axioms ExtraChannels.xChannel_no_program
#print axioms ExtraChannels.xChannel_no_joint_program
#print axioms ExtraChannels.cognitiveXToy_sum
#print axioms ExtraChannels.pureZIC_sum_capacity_uncomputable
#print axioms ExtraChannels.pureZIC_zero_error_uncomputable
#print axioms ExtraChannels.pureZIC_rational_programs
#print axioms ExtraChannels.pureZIC_projected_rational_no_program
#print axioms ExtraChannels.pureZIC_positive_sum_capacity_uncomputable
#print axioms ExtraChannels.pureZIC_positive_no_program
#print axioms ExtraChannels.ZIC.Smoothing.toy_sanity
#print axioms ExtraChannels.FeedbackBC.toy_capacities
#print axioms ExtraChannels.FeedbackBCCode.error_program
#print axioms ExtraChannels.FeedbackBC.noProgram_iff_rat
#print axioms ExtraChannels.FeedbackBC.MatrixLock.channel_lock
#print axioms ExtraChannels.FeedbackBC.computable_channelOfFA
#print axioms ExtraChannels.FeedbackBC.yes_zero_error_capacity
#print axioms ExtraChannels.FeedbackBC.registry_lower
#print axioms ExtraChannels.FeedbackBC.noProgram_iff
#print axioms ExtraChannels.FeedbackBC.yes_capacities
#print axioms ExtraChannels.FeedbackBC.no_capacity
#print axioms ExtraChannels.feedbackBC_sum_capacity_uncomputable
#print axioms ExtraChannels.feedbackBC_max_error_sum_capacity_uncomputable
#print axioms ExtraChannels.feedbackBC_max_error_no_program
#print axioms ExtraChannels.feedbackBC_zero_error_sum_capacity_uncomputable
#print axioms ExtraChannels.feedbackBC_flat_dyadic_programs
#print axioms ExtraChannels.feedbackBC_rational_programs
#print axioms ExtraChannels.GFMAC2.toy
#print axioms ExtraChannels.GFMAC2.Code.error_program
#print axioms ExtraChannels.GFMAC3.Code.error_program
#print axioms ExtraChannels.GFMAC2.Clocked.reduction
#print axioms ExtraChannels.GFMAC2.first_capacity_uncomputable
#print axioms ExtraChannels.GFMAC2.tilted_capacity_uncomputable
#print axioms ExtraChannels.GFMAC2.capacity_region_uncomputable
#print axioms ExtraChannels.GFMAC2.hausdorff_uncomputable
#print axioms ExtraChannels.GFMAC2.first_capacity_no_program
#print axioms ExtraChannels.GFMAC2.tilted_capacity_no_program
#print axioms ExtraChannels.GFMAC2.hausdorff_no_program
#print axioms ExtraChannels.GFMAC3.sum_capacity_uncomputable
#print axioms ExtraChannels.GFMAC3.sum_capacity_no_program
#print axioms ExtraChannels.md_sumRate_eq
#print axioms ExtraChannels.md_zeroDistortion_sumRate_eq_iff_almostEntropic
#print axioms ExtraChannels.md_threshold_reduction
#print axioms ExtraChannels.md_program_reduction
#print axioms ExtraChannels.md_no_threshold_program_iff_index
#print axioms ExtraChannels.md_raw_threshold_compiler
#print axioms ExtraChannels.md_exchange
#print axioms ExtraChannels.DistSource3.sharedBit_achievable
#print axioms ExtraChannels.DistSource3.sharedBit_table
#print axioms ExtraChannels.DistSource3.sharedBit_rates
#print axioms ExtraChannels.SC3.halting_gap
#print axioms ExtraChannels.sourceCoding3_min_sum_rate_no_program
#print axioms ExtraChannels.sourceCoding3_min_sum_rate_uncomputable
#print axioms ExtraChannels.sourceCoding3_zero_sum_rate_no_program
#print axioms ExtraChannels.sourceCoding3_zero_sum_rate_uncomputable
#print axioms ExtraChannels.sourceCoding3_rational_partrec
#print axioms ExtraChannels.sourceCoding3_positive_distortion_partrec
#print axioms NetworkCoding.TwoUnicast.threshold
#print axioms NetworkCoding.TwoUnicast.capacity_spec
#print axioms NetworkCoding.TwoUnicast.Padded.five_capacity
#print axioms NetworkCoding.TwoUnicast.Padded.ordered_capacity
#print axioms NetworkCoding.TwoUnicast.Padded.five_depthFive_capacity
#print axioms NetworkCoding.TwoUnicast.Padded.ordered_depthFive_capacity
#print axioms NetworkCoding.TwoUnicast.Padded.five_sum_capacity
#print axioms NetworkCoding.TwoUnicast.Padded.ordered_sum_capacity
#print axioms NetworkCoding.TwoUnicast.Padded.ordered_region
#print axioms NetworkCoding.TwoUnicast.circuit_iff_almostEntropic
#print axioms NetworkCoding.TwoUnicast.toy
#print axioms NetworkCoding.TwoUnicast.matroid_reduction
#print axioms NetworkCoding.TwoUnicast.matroidQuery_feasible_iff
#print axioms NetworkCoding.TwoUnicast.program_reduction
#print axioms NetworkCoding.TwoUnicast.threshold_compiler
#print axioms Row11.nic_sum_capacity_uncomputable
#print axioms Row11.capacity_embed
#print axioms Row11.noisy_network_capacity_uncomputable
#print axioms ExtraChannels.GFMAC2.sum_capacity_uncomputable
#print axioms PositiveMultiUser.UpSetCutTest.sharp_loss
#print axioms PositiveMultiUser.UpSetCutTest.cut_criterion
#print axioms PositiveMultiUser.UpSetCutTest.single_letter
#print axioms PositiveMultiUser.UpSetCutTest.Picard.maxLoss_eq
#print axioms PositiveMultiUser.UpSetCutTest.Closure.minimumSide_spec
#print axioms PositiveMultiUser.UpSetCutTest.Closure.polynomial_bounds
#print axioms PositiveMultiUser.UpSetCutTest.algorithm_criterion
#print axioms PositiveMultiUser.UpSetCutTest.rejection_certificate

-- Select by defining module, not namespace: some ExtraChannels results extend other APIs.
open Lean Elab Command in
set_option maxHeartbeats 8000000 in
run_cmd do
  let env ← getEnv
  let roots := #[`K2, `IC, `Relay, `IndexCoding, `NetworkCoding, `ExtraChannels, `PositiveMultiUser]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut localProofs : Nat := 0
  for (n, c) in env.constants.map₂ do
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "{n} uses unapproved axioms: {axs}"
    unless c.isTheorem || c.isAxiom do continue
    if n.isInternal || isPrivateName n then continue
    unless axs.qsort Name.lt == allowed do throwError "{n}: expected {allowed}, found {axs}"
    localProofs := localProofs + 1
  logInfo m!"MasterAudit local: {localProofs} public proofs checked"
  let mut checked : Nat := 0
  let mut printed : Nat := 0
  for m in env.header.modules, data in env.header.moduleData do
    unless roots.contains m.module.getRoot do continue
    let mut count : Nat := 0
    for c in data.constants do
      let axs ← collectAxioms c.name
      unless axs.all allowed.contains do
        throwError "{c.name} uses unapproved axioms: {axs}"
      checked := checked + 1
      -- Module exports normally hide proof bodies behind `axiomInfo`.
      unless c.isTheorem || c.isAxiom do continue
      unless c.name.isInternal || isPrivateName c.name do
        elabCommand (← `(#print axioms $(mkIdent c.name)))
        count := count + 1
    printed := printed + count
    logInfo m!"MasterAudit {m.module}: {count} public proofs"
  logInfo m!"MasterAudit imports: {checked} constants checked, {printed} public proofs printed"
