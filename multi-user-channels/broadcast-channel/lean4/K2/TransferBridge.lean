module

public import K2.Defs
public import K2.TransferBridgeRaw
public import K2.BoolAndTransfer

@[expose] public section

/-!
# Channel Capacity Bridge (`K2.BoolAndTransfer` → `K2.Defs`)

Connects the primitive-recursive channel and benchmark printers in `K2.TransferBridgeRaw`
(`chanDefs`, `benchDefs`) to the module zero-axiom Booleanization + hash-mask converse +
zero-error type-binning achievability pipeline (`K2.BoolAndTransfer`), establishing the
complete `PointwiseChannelTransfer` specification over `K2.Defs.RationalDMBC` and
`K2.Defs.SumCapacity`.
-/

open scoped BigOperators
open K2.BoolAndTransfer

noncomputable section

namespace K2.TransferBridge

/-- View a `K2.RationalDMBC` as a `K2.BoolAndTransfer.DMBC (Fin W.a) (Fin W.b) (Fin W.c)`. -/
def toBATDMBC (W : K2.RationalDMBC) :
    K2.BoolAndTransfer.DMBC (Fin W.a) (Fin W.b) (Fin W.c) where
  W_Y := W.W_Y
  W_Z := W.W_Z
  W_Y_nonneg := W.W_Y_nonneg
  W_Z_nonneg := W.W_Z_nonneg
  W_Y_sum_one := W.W_Y_sum_one
  W_Z_sum_one := W.W_Z_sum_one

lemma code_avgJointError_eq (W : K2.RationalDMBC) {n A B : ℕ} (C : K2.Code W n A B) :
    C.avgJointError =
      ({ enc := C.enc, decY := C.decY, decZ := C.decZ } :
        K2.BoolAndTransfer.Code (toBATDMBC W) n A B).avgJointError := by
  simp only [K2.Code.avgJointError, K2.Code.avgJointSuccess, K2.Code.jointSuccessProb,
    K2.RationalDMBC.blockProbJoint_eq_mul,
    K2.BoolAndTransfer.Code.avgJointError, K2.BoolAndTransfer.Code.avgJointSuccess,
    Fintype.sum_prod_type, Nat.cast_mul, one_div]
  rfl

theorem inCapacityRegion_iff_toBATDMBC (W : K2.RationalDMBC) (R : ℝ × ℝ) :
    K2.InCapacityRegion W R ↔ K2.BoolAndTransfer.InCapacityRegion (toBATDMBC W) R := by
  unfold K2.InCapacityRegion K2.BoolAndTransfer.InCapacityRegion
  constructor
  · rintro ⟨h1, h2, hall⟩
    refine ⟨h1, h2, fun ε hε => ?_⟩
    obtain ⟨N₀, hN₀⟩ := hall ε hε
    refine ⟨N₀, fun n hn hn0 => ?_⟩
    obtain ⟨A, B, C, hA, hB, hR1, hR2, herr⟩ := hN₀ n hn hn0
    let C' : K2.BoolAndTransfer.Code (toBATDMBC W) n A B := ⟨C.enc, C.decY, C.decZ⟩
    exact ⟨A, B, C', hA, hB, hR1, hR2, by rwa [← code_avgJointError_eq W C]⟩
  · rintro ⟨h1, h2, hall⟩
    refine ⟨h1, h2, fun ε hε => ?_⟩
    obtain ⟨N₀, hN₀⟩ := hall ε hε
    refine ⟨N₀, fun n hn hn0 => ?_⟩
    obtain ⟨A, B, C', hA, hB, hR1, hR2, herr⟩ := hN₀ n hn hn0
    let C : K2.Code W n A B := ⟨C'.enc, C'.decY, C'.decZ⟩
    exact ⟨A, B, C, hA, hB, hR1, hR2, by rwa [code_avgJointError_eq W C]⟩

theorem sumCapacity_eq_toBATDMBC (W : K2.RationalDMBC) :
    K2.SumCapacity W = K2.BoolAndTransfer.SumCapacity (toBATDMBC W) := by
  unfold K2.SumCapacity K2.BoolAndTransfer.SumCapacity
  congr 1
  ext s
  simp only [Set.mem_ofPred_eq, inCapacityRegion_iff_toBATDMBC]

theorem sumCapacity_constDefsDMBC : K2.SumCapacity constDefsDMBC = 0 := by
  rw [sumCapacity_eq_toBATDMBC]
  exact K2.BoolAndTransfer.sumCapacity_constDMBC

/-- Bijection between `Fin (winsList G k).length` and `WinQuad (boolBlockGame (toBATRatGame G) k)`. -/
def winEquiv (G : K2.RatFreeGame) (k : ℕ) :
    Fin (winsList G k).length ≃
      K2.BoolAndTransfer.WinQuad (K2.BoolAndTransfer.boolBlockGame (toBATRatGame G) k) := by
  let H := K2.BoolAndTransfer.boolBlockGame (toBATRatGame G) k
  let toF : Fin (winsList G k).length → K2.BoolAndTransfer.WinQuad H := fun i =>
    let w := (winsList G k)[i.val]'i.2
    have hw : w ∈ winsList G k := List.getElem_mem i.2
    have hex := (winsList_mem_iff G k w).mp hw
    have hx : w.1 < H.qA := hex.choose
    have hy : w.2.1 < H.qB := hex.choose_spec.choose
    have ha : w.2.2.1 < H.aA := hex.choose_spec.choose_spec.choose
    have hb : w.2.2.2 < H.aB := hex.choose_spec.choose_spec.choose_spec.choose
    have hpred : H.pred ⟨w.1, hx⟩ ⟨w.2.1, hy⟩ ⟨w.2.2.1, ha⟩ ⟨w.2.2.2, hb⟩ = true :=
      hex.choose_spec.choose_spec.choose_spec.choose_spec
    ⟨((⟨w.1, hx⟩, ⟨w.2.1, hy⟩), (⟨w.2.2.1, ha⟩, ⟨w.2.2.2, hb⟩)), hpred⟩
  refine Equiv.ofBijective toF ⟨?_, ?_⟩
  · intro i j hij
    have h1 := congrArg (fun q : K2.BoolAndTransfer.WinQuad H => q.1.1.1.val) hij
    have h2 := congrArg (fun q : K2.BoolAndTransfer.WinQuad H => q.1.1.2.val) hij
    have h3 := congrArg (fun q : K2.BoolAndTransfer.WinQuad H => q.1.2.1.val) hij
    have h4 := congrArg (fun q : K2.BoolAndTransfer.WinQuad H => q.1.2.2.val) hij
    have hget : (winsList G k)[i.val]'i.2 = (winsList G k)[j.val]'j.2 :=
      Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
    exact Fin.ext (((List.Nodup.getElem_inj_iff (winsList_nodup G k)).mp hget))
  · intro q
    let w : ℕ × ℕ × ℕ × ℕ := (q.1.1.1.val, q.1.1.2.val, q.1.2.1.val, q.1.2.2.val)
    have hw : w ∈ winsList G k :=
      (winsList_mem_iff G k w).mpr ⟨q.1.1.1.2, q.1.1.2.2, q.1.2.1.2, q.1.2.2.2, q.2⟩
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hw
    refine ⟨⟨i, hi⟩, ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · apply Prod.ext <;> apply Fin.ext
      · exact congrArg Prod.fst hget
      · exact congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.1) hget
    · apply Prod.ext <;> apply Fin.ext
      · exact congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.1) hget
      · exact congrArg (fun t : ℕ × ℕ × ℕ × ℕ => t.2.2.2) hget

lemma winEquiv_qA_val (G : K2.RatFreeGame) (k : ℕ) (i : Fin (winsList G k).length) :
    (winEquiv G k i).qA.val = ((winsList G k).getD i.val (0, 0, 0, 0)).1 := by
  change ((winsList G k)[i.val]'i.2).1 = _
  rw [List.getD_eq_getElem (winsList G k) (0, 0, 0, 0) i.2]

lemma winEquiv_qB_val (G : K2.RatFreeGame) (k : ℕ) (i : Fin (winsList G k).length) :
    (winEquiv G k i).qB.val = ((winsList G k).getD i.val (0, 0, 0, 0)).2.1 := by
  change ((winsList G k)[i.val]'i.2).2.1 = _
  rw [List.getD_eq_getElem (winsList G k) (0, 0, 0, 0) i.2]

lemma winEquiv_aA_val (G : K2.RatFreeGame) (k : ℕ) (i : Fin (winsList G k).length) :
    (winEquiv G k i).aA.val = ((winsList G k).getD i.val (0, 0, 0, 0)).2.2.1 := by
  change ((winsList G k)[i.val]'i.2).2.2.1 = _
  rw [List.getD_eq_getElem (winsList G k) (0, 0, 0, 0) i.2]

lemma winEquiv_aB_val (G : K2.RatFreeGame) (k : ℕ) (i : Fin (winsList G k).length) :
    (winEquiv G k i).aB.val = ((winsList G k).getD i.val (0, 0, 0, 0)).2.2.2 := by
  change ((winsList G k)[i.val]'i.2).2.2.2 = _
  rw [List.getD_eq_getElem (winsList G k) (0, 0, 0, 0) i.2]

/-- Exact sum-capacity equality between `hashMaskDefsDMBC` on `winsList G k` and
`K2.BoolAndTransfer.hashMaskDMBC H b₁ b₂`. -/
theorem sumCapacity_hashMaskDefsDMBC (G : K2.RatFreeGame) (k b₁ b₂ : ℕ)
    (hne : 0 < (winsList G k).length)
    (hwins_lt : ∀ w ∈ winsList G k,
      let H := K2.BoolAndTransfer.boolBlockGame (toBATRatGame G) k
      w.1 < H.qA ∧ w.2.1 < H.qB ∧ w.2.2.1 < H.aA ∧ w.2.2.2 < H.aB) :
    let H := K2.BoolAndTransfer.boolBlockGame (toBATRatGame G) k
    K2.SumCapacity
      (hashMaskDefsDMBC H.qA H.qB H.aA H.aB H.hqA H.hqB H.haA H.haB
        (winsList G k) hne b₁ b₂ hwins_lt) =
    K2.BoolAndTransfer.SumCapacity (K2.BoolAndTransfer.hashMaskDMBC H b₁ b₂) := by
  intro H
  let W := hashMaskDefsDMBC H.qA H.qB H.aA H.aB H.hqA H.hqB H.haA H.haB
    (winsList G k) hne b₁ b₂ hwins_lt
  rw [sumCapacity_eq_toBATDMBC W]
  let eX : Fin W.a ≃ HMInput H b₁ b₂ :=
    finProdFinEquiv.symm.trans
      (Equiv.prodCongr (winEquiv G k)
        (finProdFinEquiv.symm.trans (Equiv.prodCongr (padEquiv b₁) (padEquiv b₂))))
  let eY : Fin W.b ≃ HMOutY H b₁ :=
    finProdFinEquiv.symm.trans
      (Equiv.prodCongr (Equiv.refl (Fin H.qA))
        (finProdFinEquiv.symm.trans (Equiv.prodCongr (hashEquiv H.aA b₁) (padEquiv b₁))))
  let eZ : Fin W.c ≃ HMOutZ H b₂ :=
    finProdFinEquiv.symm.trans
      (Equiv.prodCongr (Equiv.refl (Fin H.qB))
        (finProdFinEquiv.symm.trans (Equiv.prodCongr (hashEquiv H.aB b₂) (padEquiv b₂))))
  refine K2.BoolAndTransfer.sumCapacity_eq_of_equiv (toBATDMBC W) (hashMaskDMBC H b₁ b₂)
    eX eY eZ ?_ ?_
  · intro x y
    let px := finProdFinEquiv.symm x
    let z12 := finProdFinEquiv.symm px.2
    let py := finProdFinEquiv.symm y
    let fp := finProdFinEquiv.symm py.2
    let w := (winsList G k).getD px.1.val (0, 0, 0, 0)
    have hcard : Fintype.card (Hash (Fin H.aA) b₁) = (2 ^ b₁) ^ H.aA := by
      rw [card_hash, Fintype.card_fin]
    have hq_iff : py.1 = (winEquiv G k px.1).qA ↔ py.1.val = w.1 := by
      rw [Fin.ext_iff, winEquiv_qA_val]
    have hfa_eq : hashEquiv H.aA b₁ fp.1 (winEquiv G k px.1).aA =
        padEquiv b₁ ⟨fp.1.val / (2 ^ b₁) ^ w.2.2.1 % (2 ^ b₁),
          Nat.mod_lt _ (pow_pos (by norm_num) b₁)⟩ := by
      rw [hashEquiv_apply_eq, winEquiv_aA_val]
    have hp_iff :
        padEquiv b₁ fp.2 = padEquiv b₁ z12.1 + hashEquiv H.aA b₁ fp.1 (winEquiv G k px.1).aA ↔
        padEqXor b₁ fp.2.val z12.1.val (fp.1.val / (2 ^ b₁) ^ w.2.2.1 % (2 ^ b₁)) = true := by
      rw [hfa_eq]
      exact (padEqXor_iff b₁ fp.2 z12.1 ⟨fp.1.val / (2 ^ b₁) ^ w.2.2.1 % (2 ^ b₁),
        Nat.mod_lt _ (pow_pos (by norm_num) b₁)⟩).symm
    change (if py.1 = (winEquiv G k px.1).qA ∧
        padEquiv b₁ fp.2 = padEquiv b₁ z12.1 + hashEquiv H.aA b₁ fp.1 (winEquiv G k px.1).aA
      then ((Fintype.card (Hash (Fin H.aA) b₁) : ℚ)⁻¹) else 0) =
      (if py.1.val = w.1 ∧
        padEqXor b₁ fp.2.val z12.1.val (fp.1.val / (2 ^ b₁) ^ w.2.2.1 % (2 ^ b₁)) = true
      then (((2 ^ b₁) ^ H.aA : ℕ) : ℚ)⁻¹ else 0)
    rw [hcard]
    exact if_congr (and_congr hq_iff hp_iff) rfl rfl
  · intro x z
    let px := finProdFinEquiv.symm x
    let z12 := finProdFinEquiv.symm px.2
    let pz := finProdFinEquiv.symm z
    let fp := finProdFinEquiv.symm pz.2
    let w := (winsList G k).getD px.1.val (0, 0, 0, 0)
    have hcard : Fintype.card (Hash (Fin H.aB) b₂) = (2 ^ b₂) ^ H.aB := by
      rw [card_hash, Fintype.card_fin]
    have hq_iff : pz.1 = (winEquiv G k px.1).qB ↔ pz.1.val = w.2.1 := by
      rw [Fin.ext_iff, winEquiv_qB_val]
    have hfb_eq : hashEquiv H.aB b₂ fp.1 (winEquiv G k px.1).aB =
        padEquiv b₂ ⟨fp.1.val / (2 ^ b₂) ^ w.2.2.2 % (2 ^ b₂),
          Nat.mod_lt _ (pow_pos (by norm_num) b₂)⟩ := by
      rw [hashEquiv_apply_eq, winEquiv_aB_val]
    have hp_iff :
        padEquiv b₂ fp.2 = padEquiv b₂ z12.2 + hashEquiv H.aB b₂ fp.1 (winEquiv G k px.1).aB ↔
        padEqXor b₂ fp.2.val z12.2.val (fp.1.val / (2 ^ b₂) ^ w.2.2.2 % (2 ^ b₂)) = true := by
      rw [hfb_eq]
      exact (padEqXor_iff b₂ fp.2 z12.2 ⟨fp.1.val / (2 ^ b₂) ^ w.2.2.2 % (2 ^ b₂),
        Nat.mod_lt _ (pow_pos (by norm_num) b₂)⟩).symm
    change (if pz.1 = (winEquiv G k px.1).qB ∧
        padEquiv b₂ fp.2 = padEquiv b₂ z12.2 + hashEquiv H.aB b₂ fp.1 (winEquiv G k px.1).aB
      then ((Fintype.card (Hash (Fin H.aB) b₂) : ℚ)⁻¹) else 0) =
      (if pz.1.val = w.2.1 ∧
        padEqXor b₂ fp.2.val z12.2.val (fp.1.val / (2 ^ b₂) ^ w.2.2.2 % (2 ^ b₂)) = true
      then (((2 ^ b₂) ^ H.aB : ℕ) : ℚ)⁻¹ else 0)
    rw [hcard]
    exact if_congr (and_congr hq_iff hp_iff) rfl rfl

/-- `hashSlack Tsize b` is antitone in the payload width `b`. -/
lemma hashSlack_antitone {Tsize b b' : ℕ} (hT : 1 ≤ Tsize) (hbb' : b ≤ b') :
    hashSlack Tsize b' ≤ hashSlack Tsize b := by
  unfold hashSlack
  have hT1 : (0 : ℝ) ≤ (Tsize : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (Tsize : ℝ) := by exact_mod_cast hT
    linarith
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(b' : ℤ)) := by positivity
  have hpow_le : (2 : ℝ) ^ (-(b' : ℤ)) ≤ (2 : ℝ) ^ (-(b : ℤ)) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hbb')
  refine Real.logb_le_logb_of_le (by norm_num) (by nlinarith) ?_
  nlinarith

/-- Full pointwise channel gap transfer for `chanDefs` and `benchDefs`. -/
theorem chanDefs_benchDefs_gap (G : K2.RatFreeGame) (uNum uDen gap : ℕ)
    (huNum : 0 < uNum) (huDen : 0 < uDen) (_hgap : 4 ≤ gap) :
    ((∃ n₀ : ℕ, 0 < n₀ ∧ ((uNum : ℝ) / (uDen : ℝ)) ^ n₀ ≤ G.val n₀) →
      (benchDefs (G, uNum, uDen, gap) : ℝ) ≤ K2.SumCapacity (chanDefs (G, uNum, uDen, gap))) ∧
    ((∀ n : ℕ, 0 < n → G.val n ≤ (((uNum : ℝ) / (uDen : ℝ)) / 4) ^ n) →
      K2.SumCapacity (chanDefs (G, uNum, uDen, gap)) ≤
        (benchDefs (G, uNum, uDen, gap) : ℝ) - (gap : ℝ)) := by
  let G' := toBATRatGame G
  let k := chooseBlockSize (distinctNumCount G') gap
  let H := boolBlockGame G' k
  let u : ℝ := (uNum : ℝ) / (uDen : ℝ)
  have hu : 0 < u := div_pos (Nat.cast_pos.2 huNum) (Nat.cast_pos.2 huDen)
  have hk4 : 4 ≤ k := chooseBlockSize_ge_four _ _
  have hkgap : gap ≤ k := chooseBlockSize_ge_gap _ _
  have hval_eq : ∀ n, G.val n = ratVal G' n := fun n => (ratVal_toBATRatGame_eq G n).symm
  by_cases hne : 0 < (winsList G k).length
  · have : Nonempty (WinQuad H) := ⟨winEquiv G k ⟨0, hne⟩⟩
    let b₁₀ := payloadWidth H.aA
    let b₂ := payloadWidth H.aB
    let N := H.qA * H.qB * uNum ^ k
    let D := uDen ^ k
    let b₁ := padWidth b₁₀ b₂ k N D
    have hchan_cap :
        K2.SumCapacity (chanDefs (G, uNum, uDen, gap)) =
          K2.BoolAndTransfer.SumCapacity (hashMaskDMBC H b₁ b₂) := by
      unfold chanDefs
      dsimp only
      rw [dite_eq_left hne]
      exact sumCapacity_hashMaskDefsDMBC G k b₁ b₂ hne _
    have hbench_eq :
        benchDefs (G, uNum, uDen, gap) = benchNat b₁₀ b₂ k N D := by
      unfold benchDefs
      dsimp only
      rw [ite_eq_left hne]
      rfl
    have hNpos : 0 < N := Nat.mul_pos (Nat.mul_pos H.hqA H.hqB) (pow_pos huNum k)
    have hDpos : 0 < D := pow_pos huDen k
    have hlog_ident :
        Real.logb 2 ((H.qA * H.qB : ℕ) : ℝ) + (k : ℝ) * Real.logb 2 u =
          Real.logb 2 ((N : ℝ) / (D : ℝ)) := by
      have hQpos : (0 : ℝ) < ((H.qA * H.qB : ℕ) : ℝ) :=
        Nat.cast_pos.2 (Nat.mul_pos H.hqA H.hqB)
      rw [← Real.logb_pow, ← Real.logb_mul hQpos.ne' (pow_pos hu k).ne']
      congr 1
      dsimp only [u, N, D]
      rw [div_pow]
      push_cast
      ring
    let R : ℝ :=
      ((b₁ + b₂ : ℕ) : ℝ) + Real.logb 2 ((H.qA * H.qB : ℕ) : ℝ) + (k : ℝ) * Real.logb 2 u
    have hbench_cast :
        (benchDefs (G, uNum, uDen, gap) : ℝ) =
          ((b₁ + b₂ : ℕ) : ℝ) + (logFloorRat N D : ℝ) := by
      rw [hbench_eq, benchNat_cast_eq]
      dsimp only [b₁, logFloorRat]
      split_ifs <;> push_cast <;> rfl
    have hB_le_R : (benchDefs (G, uNum, uDen, gap) : ℝ) ≤ R := by
      rw [hbench_cast]
      have h1 := logFloorRat_le_logb hNpos hDpos
      dsimp only [R]
      linarith [hlog_ident]
    have hR_lt_B1 : R < (benchDefs (G, uNum, uDen, gap) : ℝ) + 1 := by
      rw [hbench_cast]
      have h1 := logb_lt_logFloorRat_add_one hNpos hDpos
      dsimp only [R]
      linarith [hlog_ident]
    constructor
    · rintro ⟨n₀, hn₀, hyes⟩
      rw [hchan_cap]
      have hyes' : ∃ n₀ : ℕ, 0 < n₀ ∧ u ^ n₀ ≤ ratVal G' n₀ :=
        ⟨n₀, hn₀, by rwa [← hval_eq n₀]⟩
      have hroot : u ^ k ≤ boolRoot H := boolBlock_root_yes G' k (by omega) hu hyes'
      have hach := hashMaskDMBC_sumCapacity_ge H b₁ b₂
      have hlog : (k : ℝ) * Real.logb 2 u ≤ Real.logb 2 (boolRoot H) := by
        rw [← Real.logb_pow]
        exact Real.logb_le_logb_of_le (by norm_num) (pow_pos hu k) hroot
      dsimp only [R] at hB_le_R
      linarith
    · intro hno
      rw [hchan_cap]
      have hno' : ∀ n : ℕ, 0 < n → ratVal G' n ≤ (u / 4) ^ n := fun n hn => by
        rw [← hval_eq n]; exact hno n hn
      have hBsq : (1 + (k + 1) ^ distinctNumCount G') ^ 2 ≤ 2 ^ k :=
        chooseBlockSize_bin_sq_le _ _
      have hroot : boolRoot H ≤ (2 : ℝ) ^ (-((3 : ℝ) * (k : ℝ) / 2)) * u ^ k :=
        boolBlock_root_no G' k (by omega) hBsq hu hno'
      have hconv := hashMaskDMBC_sumCapacity_le H b₁ b₂
      have hroot_pos : 0 < boolRoot H := by
        have hv1 : 0 < boolVal H 1 := by
          have hmpos : (0 : ℝ) < (maxGoodCard H 1 : ℝ) :=
            Nat.cast_pos.2 (maxGoodCard_pos_of_nonempty H 1)
          rw [maxGoodCard_eq_mul_boolVal] at hmpos
          have hQpos : (0 : ℝ) < ((H.qA * H.qB : ℕ) : ℝ) :=
            Nat.cast_pos.2 (Nat.mul_pos H.hqA H.hqB)
          exact (mul_pos_iff_of_pos_left (pow_pos hQpos 1)).1 hmpos
        have hle1 := boolVal_le_pow_boolRoot H (by omega : 0 < 1)
        rw [pow_one] at hle1
        exact lt_of_lt_of_le hv1 hle1
      have hlog : Real.logb 2 (boolRoot H) ≤ -((3 : ℝ) * (k : ℝ) / 2) + (k : ℝ) * Real.logb 2 u := by
        have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hroot_pos hroot
        rw [Real.logb_mul (Real.rpow_pos_of_pos (by norm_num) _).ne' (pow_pos hu k).ne',
          Real.logb_rpow (by norm_num) (by norm_num), Real.logb_pow] at h1
        exact h1
      have hslack : hashSlack H.aA b₁ + hashSlack H.aB b₂ < 1 := by
        have hanti : hashSlack H.aA b₁ ≤ hashSlack H.aA b₁₀ :=
          hashSlack_antitone H.haA (le_padWidth b₁₀ b₂ k N D)
        have hsum := sum_hashSlack_payloadWidth_lt_one H.aA H.aB H.haA H.haB
        linarith
      have hk4_r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
      have hkgap_r : (gap : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkgap
      dsimp only [R] at hR_lt_B1
      linarith
  · have hemp : IsEmpty (WinQuad H) :=
      ⟨fun q => by
        have hlt := ((winEquiv G k).symm q).2
        omega⟩
    have hchan_cap : K2.SumCapacity (chanDefs (G, uNum, uDen, gap)) = 0 := by
      unfold chanDefs
      dsimp only
      rw [dite_eq_right hne]
      exact sumCapacity_constDefsDMBC
    have hbench_eq : benchDefs (G, uNum, uDen, gap) = gap := by
      unfold benchDefs
      dsimp only
      rw [ite_eq_right hne]
    have hgap_empty := d007_channel_gap_empty G' hu gap hemp
    constructor
    · rintro ⟨n₀, hn₀, hyes⟩
      exfalso
      exact hgap_empty.1 ⟨n₀, hn₀, by rwa [← hval_eq n₀]⟩
    · intro _
      rw [hchan_cap, hbench_eq]
      linarith

#print axioms chanDefs_benchDefs_gap

end K2.TransferBridge

end
