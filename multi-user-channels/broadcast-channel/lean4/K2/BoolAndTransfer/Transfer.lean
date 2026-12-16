module

public import K2.BoolAndTransfer.Achievability

@[expose] public section

open scoped BigOperators
open Finset

set_option linter.unusedSectionVars false

noncomputable section

namespace K2.BoolAndTransfer

/-!
## Section 6: broadcast core §6 Complete Channel Gap Transfer (`C_Σ ≥ R` vs `C_Σ ≤ R - k`)

Combining threshold Booleanization (Section 1), the whole-word hash-mask converse (Section 4),
and zero-error type-binning achievability (Section 5), we prove:
1. Choosing payload widths `b₁ = Nat.clog 2 H.aA + 3`, `b₂ = Nat.clog 2 H.aB + 3` guarantees
   `hashSlack H.aA b₁ + hashSlack H.aB b₂ < 1`.
2. For any rational free game `G`, positive benchmark `u`, and gap `gap ≥ 4`, with block size
   `k = chooseBlockSize (distinctNumCount G) gap` (`k ≥ max 4 gap`), the hash-mask channel
   `W` (or `constDMBC` if `H = boolBlockGame G k` has no winning quadruple) satisfies:
   - YES (`∃ n₀ ≥ 1, ratVal G n₀ ≥ u ^ n₀`): `SumCapacity W ≥ R`
   - NO (`∀ n ≥ 1, ratVal G n ≤ (u / 4) ^ n`): `SumCapacity W ≤ R - k ≤ R - gap`
3. Furthermore, for any positive rational `u = p / q` (`p, q ≥ 1`), the purely `ℕ`-computable
   integer benchmark `R_int = logFloorRat ...` satisfies BOTH `SumCapacity W ≥ R_int` (YES)
   and `SumCapacity W ≤ R_int - k ≤ R_int - gap` (NO) — and equals `R` identically whenever
   `G.qA, G.qB, G.den, u` are powers of 2!
-/

section FullChannelTransfer

/-- Standard broadcast core §6 payload width `b'(T) = ⌈log₂ T⌉ + 3`. -/
def payloadWidth (Tsize : ℕ) : ℕ := Nat.clog 2 Tsize + 3

theorem hashSlack_payloadWidth_le (Tsize : ℕ) (hT : 1 ≤ Tsize) :
    hashSlack Tsize (payloadWidth Tsize) ≤ Real.logb 2 ((9 : ℝ) / 8) := by
  unfold hashSlack payloadWidth
  apply Real.logb_le_logb_of_le (by norm_num)
  · have h1 : (0 : ℝ) ≤ (Tsize : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (Tsize : ℝ) := by exact_mod_cast hT
      linarith
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-((Nat.clog 2 Tsize + 3 : ℕ) : ℤ)) := by positivity
    nlinarith
  · have hclog : Tsize ≤ 2 ^ (Nat.clog 2 Tsize) := Nat.le_pow_clog (by norm_num) Tsize
    have hclog_r : (Tsize : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 Tsize) := by exact_mod_cast hclog
    rw [zpow_neg, zpow_natCast, pow_add]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (Nat.clog 2 Tsize) := by positivity
    have hstep : ((Tsize : ℝ) - 1) * ((2 : ℝ) ^ (Nat.clog 2 Tsize) * (2 : ℝ) ^ 3)⁻¹ ≤ 1 / 8 := by
      have hsub : (Tsize : ℝ) - 1 ≤ (2 : ℝ) ^ (Nat.clog 2 Tsize) := by linarith
      calc ((Tsize : ℝ) - 1) * ((2 : ℝ) ^ (Nat.clog 2 Tsize) * (2 : ℝ) ^ 3)⁻¹
          ≤ (2 : ℝ) ^ (Nat.clog 2 Tsize) * ((2 : ℝ) ^ (Nat.clog 2 Tsize) * (2 : ℝ) ^ 3)⁻¹ :=
            mul_le_mul_of_nonneg_right hsub (by positivity)
        _ = 1 / 8 := by field_simp [hpow_pos.ne']; norm_num
    linarith

theorem sum_hashSlack_payloadWidth_lt_one (T1 T2 : ℕ) (h1 : 1 ≤ T1) (h2 : 1 ≤ T2) :
    hashSlack T1 (payloadWidth T1) + hashSlack T2 (payloadWidth T2) < 1 := by
  have ha := hashSlack_payloadWidth_le T1 h1
  have hb := hashSlack_payloadWidth_le T2 h2
  have hlt : Real.logb 2 ((9 : ℝ) / 8) + Real.logb 2 ((9 : ℝ) / 8) < 1 := by
    rw [← Real.logb_mul (by norm_num) (by norm_num), ← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- Exact computable integer floor `⌊log₂ (N / D)⌋` for any positive naturals `N, D`. -/
def logFloorRat (N D : ℕ) : ℤ :=
  if D ≤ N then (Nat.log 2 (N / D) : ℤ)
  else -((Nat.clog 2 ((D + N - 1) / N) : ℤ))

theorem logFloorRat_le_logb {N D : ℕ} (hN : 0 < N) (hD : 0 < D) :
    (logFloorRat N D : ℝ) ≤ Real.logb 2 ((N : ℝ) / (D : ℝ)) := by
  unfold logFloorRat
  split_ifs with hDN
  · have hq_pos : 0 < N / D := Nat.div_pos hDN hD
    have h1 : 2 ^ Nat.log 2 (N / D) ≤ N / D := Nat.pow_log_le_self 2 hq_pos.ne'
    have h2 : ((N / D : ℕ) : ℝ) ≤ (N : ℝ) / (D : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.2 hD)]
      exact_mod_cast Nat.div_mul_le_self N D
    have hpow : (2 : ℝ) ^ (Nat.log 2 (N / D) : ℝ) ≤ (N : ℝ) / (D : ℝ) := by
      rw [Real.rpow_natCast]
      exact le_trans (by exact_mod_cast h1) h2
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _) hpow
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    simpa using hlog
  · push Not at hDN
    let s := Nat.clog 2 ((D + N - 1) / N)
    have hs_ge : (D + N - 1) / N ≤ 2 ^ s := Nat.le_pow_clog (by norm_num) _
    have hD_le : D ≤ 2 ^ s * N := by
      have hmul := Nat.mul_le_mul_right N hs_ge
      have hdiv : D ≤ ((D + N - 1) / N) * N := by
        have hmod := Nat.div_add_mod (D + N - 1) N
        have hrem : (D + N - 1) % N ≤ N - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ hN)
        have hmul_comm : N * ((D + N - 1) / N) = ((D + N - 1) / N) * N := mul_comm _ _
        omega
      exact hdiv.trans hmul
    have hpow : (2 : ℝ) ^ (-(s : ℝ)) ≤ (N : ℝ) / (D : ℝ) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_eq_one_div,
        div_le_div_iff₀ (by positivity) (Nat.cast_pos.2 hD), one_mul, mul_comm]
      exact_mod_cast hD_le
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _) hpow
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    simpa [s] using hlog

theorem logb_lt_logFloorRat_add_one {N D : ℕ} (hN : 0 < N) (hD : 0 < D) :
    Real.logb 2 ((N : ℝ) / (D : ℝ)) < (logFloorRat N D : ℝ) + 1 := by
  unfold logFloorRat
  split_ifs with hDN
  · have hlt : N / D < 2 ^ (Nat.log 2 (N / D) + 1) := Nat.lt_pow_succ_log_self (by norm_num) (N / D)
    have hN_lt : N < D * 2 ^ (Nat.log 2 (N / D) + 1) := by
      have hstep : N / D + 1 ≤ 2 ^ (Nat.log 2 (N / D) + 1) := hlt
      have h1 : N < D * (N / D + 1) := by
        have hmod := Nat.div_add_mod N D
        have hrem : N % D < D := Nat.mod_lt N hD
        linarith
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left D hstep)
    have hpow : (N : ℝ) / (D : ℝ) < (2 : ℝ) ^ ((Nat.log 2 (N / D) : ℝ) + 1) := by
      have hexp : ((Nat.log 2 (N / D) : ℝ) + 1) = ((Nat.log 2 (N / D) + 1 : ℕ) : ℝ) := by
        push_cast; rfl
      rw [hexp, Real.rpow_natCast, div_lt_iff₀ (Nat.cast_pos.2 hD), mul_comm]
      exact_mod_cast hN_lt
    have hlog := Real.logb_lt_logb (b := 2) (by norm_num) (div_pos (Nat.cast_pos.2 hN) (Nat.cast_pos.2 hD)) hpow
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    simpa using hlog
  · push Not at hDN
    let q := (D + N - 1) / N
    have hq_ge2 : 2 ≤ q := by
      have h1 : 2 * N ≤ D + N - 1 := by omega
      exact (Nat.le_div_iff_mul_le hN).2 h1
    let s := Nat.clog 2 q
    have hs_pos : 0 < s := by
      have : 1 < q := by omega
      exact Nat.clog_pos (by norm_num) this
    have hlt : 2 ^ (s - 1) < q :=
      Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) (by omega : 1 < q)
    have hmul_lt : 2 ^ (s - 1) * N < D := by
      have hstep : 2 ^ (s - 1) + 1 ≤ (D + N - 1) / N := hlt
      have h1 : (2 ^ (s - 1) + 1) * N ≤ D + N - 1 := (Nat.le_div_iff_mul_le hN).1 hstep
      have h2 : (2 ^ (s - 1) + 1) * N = 2 ^ (s - 1) * N + N := by ring
      omega
    have hpow : (N : ℝ) / (D : ℝ) < (2 : ℝ) ^ (-(s : ℝ) + 1) := by
      have hexp : -(s : ℝ) + 1 = -((s - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hs_pos, Nat.cast_one]; ring
      rw [hexp, Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_eq_one_div,
        div_lt_div_iff₀ (Nat.cast_pos.2 hD) (by positivity), one_mul, mul_comm (N : ℝ)]
      exact_mod_cast hmul_lt
    have hlog := Real.logb_lt_logb (b := 2) (by norm_num) (div_pos (Nat.cast_pos.2 hN) (Nat.cast_pos.2 hD)) hpow
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    simpa [s] using hlog

/-- **broadcast core §6 Channel Gap Transfer (Real Benchmark `R`)**:
given any rational free game `G`, positive benchmark `u > 0`, and requested gap `gap ≥ 4`,
with `k := chooseBlockSize (distinctNumCount G) gap` and `H := boolBlockGame G k`:
- If `Nonempty (WinQuad H)`, let `W := hashMaskDMBC H (payloadWidth H.aA) (payloadWidth H.aB)` and
  `R := (payloadWidth H.aA + payloadWidth H.aB) + log₂ (H.qA * H.qB) + k * log₂ u`.
  Then:
  - YES (`∃ n₀ ≥ 1, ratVal G n₀ ≥ u ^ n₀`) ⇒ `SumCapacity W ≥ R`.
  - NO (`∀ n ≥ 1, ratVal G n ≤ (u / 4) ^ n`) ⇒ `SumCapacity W ≤ R - k ≤ R - gap`.
- If `IsEmpty (WinQuad H)`, then YES is impossible and `SumCapacity constDMBC = 0 ≤ gap - gap`. -/
theorem d007_channel_gap_nonempty (G : RatFreeGame) {u : ℝ} (hu : 0 < u) (gap : ℕ) (hgap : 4 ≤ gap)
    (hwin : Nonempty (WinQuad (boolBlockGame G (chooseBlockSize (distinctNumCount G) gap)))) :
    let k := chooseBlockSize (distinctNumCount G) gap
    let H := boolBlockGame G k
    let b₁ := payloadWidth H.aA
    let b₂ := payloadWidth H.aB
    let W := hashMaskDMBC H b₁ b₂
    let R : ℝ := ((b₁ + b₂ : ℕ) : ℝ) + Real.logb 2 ((H.qA * H.qB : ℕ) : ℝ) + (k : ℝ) * Real.logb 2 u
    ((∃ n₀ : ℕ, 0 < n₀ ∧ u ^ n₀ ≤ ratVal G n₀) → R ≤ SumCapacity W) ∧
    ((∀ n : ℕ, 0 < n → ratVal G n ≤ (u / 4) ^ n) → SumCapacity W ≤ R - (k : ℝ)) := by
  intro k H b₁ b₂ W R
  have _ := hgap
  have hk4 : 4 ≤ k := chooseBlockSize_ge_four _ _
  have hBsq : (1 + (k + 1) ^ distinctNumCount G) ^ 2 ≤ 2 ^ k := chooseBlockSize_bin_sq_le _ _
  have hslack : hashSlack H.aA b₁ + hashSlack H.aB b₂ < 1 :=
    sum_hashSlack_payloadWidth_lt_one H.aA H.aB H.haA H.haB
  constructor
  · rintro ⟨n₀, hn₀, hyes⟩
    have hroot : u ^ k ≤ boolRoot H := boolBlock_root_yes G k (by omega) hu ⟨n₀, hn₀, hyes⟩
    have hach := hashMaskDMBC_sumCapacity_ge H b₁ b₂
    have hlog : (k : ℝ) * Real.logb 2 u ≤ Real.logb 2 (boolRoot H) := by
      rw [← Real.logb_pow]
      exact Real.logb_le_logb_of_le (by norm_num) (pow_pos hu k) hroot
    dsimp only [R, W] at hach ⊢
    linarith
  · intro hno
    have hroot : boolRoot H ≤ (2 : ℝ) ^ (-((3 : ℝ) * (k : ℝ) / 2)) * u ^ k :=
      boolBlock_root_no G k (by omega) hBsq hu hno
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
    have hk_r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
    dsimp only [R, W] at hconv ⊢
    linarith

/-- Empty-win branch: if `WinQuad H` is empty, YES cannot hold and `constDMBC` satisfies NO with
benchmark `k` (or `gap`). -/
theorem d007_channel_gap_empty (G : RatFreeGame) {u : ℝ} (hu : 0 < u) (gap : ℕ)
    (hemp : IsEmpty (WinQuad (boolBlockGame G (chooseBlockSize (distinctNumCount G) gap)))) :
    ¬ (∃ n₀ : ℕ, 0 < n₀ ∧ u ^ n₀ ≤ ratVal G n₀) ∧
    SumCapacity constDMBC ≤ (gap : ℝ) - (gap : ℝ) := by
  let k := chooseBlockSize (distinctNumCount G) gap
  let H := boolBlockGame G k
  have hk4 : 4 ≤ k := chooseBlockSize_ge_four _ _
  refine ⟨?_, by rw [sumCapacity_constDMBC]; norm_num⟩
  rintro ⟨n₀, hn₀, hyes⟩
  have hroot : u ^ k ≤ boolRoot H := boolBlock_root_yes G k (by omega) hu ⟨n₀, hn₀, hyes⟩
  -- Every `boolVal H m = 0` when `WinQuad H` is empty, so `boolRoot H = 0`, contradicting `u^k > 0`.
  have hval0 : ∀ m : ℕ, 0 < m → boolVal H m = 0 := by
    intro m hm
    have hmax0 : maxGoodCard H m = 0 := by
      obtain ⟨fA, fB, hfmax⟩ := exists_table_eq_maxGoodCard H m
      rw [← hfmax]
      unfold tableWinCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro q _ hall
      have h0 := hall ⟨0, hm⟩
      exact hemp.false ⟨((q.1 ⟨0, hm⟩, q.2 ⟨0, hm⟩), (fA q.1 ⟨0, hm⟩, fB q.2 ⟨0, hm⟩)), h0⟩
    have hmul := maxGoodCard_eq_mul_boolVal H m
    rw [hmax0, Nat.cast_zero] at hmul
    have hQne : (((H.qA * H.qB : ℕ) : ℝ) ^ m) ≠ 0 :=
      pow_ne_zero m (Nat.cast_ne_zero.2 (Nat.mul_pos H.hqA H.hqB).ne')
    exact (mul_eq_zero.1 hmul.symm).resolve_left hQne
  have hroot0 : boolRoot H ≤ 0 := by
    unfold boolRoot ratRoot Poly.ratRoot
    refine ciSup_le fun m => ?_
    change (boolVal H (m + 1)) ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤ 0
    rw [hval0 (m + 1) (Nat.succ_pos m), Real.zero_rpow (by positivity)]
  linarith [pow_pos hu k]

/-- **broadcast core §6 Channel Gap Transfer with Computable Integer Benchmark `R_int : ℤ`**:
for ANY rational free game `G`, ANY positive rational benchmark `u = uNum / uDen` (`0 < uNum, 0 < uDen`),
and ANY gap `gap ≥ 4`, the computable integer benchmark
`R_int := (b₁ + b₂ : ℤ) + logFloorRat (H.qA * H.qB * uNum ^ k) (uDen ^ k)` satisfies:
- YES ⇒ `(R_int : ℝ) ≤ SumCapacity W`
- NO  ⇒ `SumCapacity W ≤ (R_int : ℝ) - (k : ℝ) ≤ (R_int : ℝ) - (gap : ℝ)`!
Notice `3k/2 - 2 ≥ k` holds for ALL `k ≥ 4`, absorbing BOTH `< 1` hash slack AND `< 1` floor rounding! -/
theorem d007_channel_gap_int_nonempty (G : RatFreeGame) (uNum uDen : ℕ)
    (huNum : 0 < uNum) (huDen : 0 < uDen) (gap : ℕ) (hgap : 4 ≤ gap)
    (hwin : Nonempty (WinQuad (boolBlockGame G (chooseBlockSize (distinctNumCount G) gap)))) :
    let k := chooseBlockSize (distinctNumCount G) gap
    let H := boolBlockGame G k
    let b₁ := payloadWidth H.aA
    let b₂ := payloadWidth H.aB
    let W := hashMaskDMBC H b₁ b₂
    let u : ℝ := (uNum : ℝ) / (uDen : ℝ)
    let R_int : ℤ := ((b₁ + b₂ : ℕ) : ℤ) + logFloorRat (H.qA * H.qB * uNum ^ k) (uDen ^ k)
    ((∃ n₀ : ℕ, 0 < n₀ ∧ u ^ n₀ ≤ ratVal G n₀) → (R_int : ℝ) ≤ SumCapacity W) ∧
    ((∀ n : ℕ, 0 < n → ratVal G n ≤ (u / 4) ^ n) → SumCapacity W ≤ (R_int : ℝ) - (k : ℝ)) := by
  intro k H b₁ b₂ W u R_int
  have hu : 0 < u := div_pos (Nat.cast_pos.2 huNum) (Nat.cast_pos.2 huDen)
  have hk4 : 4 ≤ k := chooseBlockSize_ge_four _ _
  have hBsq : (1 + (k + 1) ^ distinctNumCount G) ^ 2 ≤ 2 ^ k := chooseBlockSize_bin_sq_le _ _
  have hslack : hashSlack H.aA b₁ + hashSlack H.aB b₂ < 1 :=
    sum_hashSlack_payloadWidth_lt_one H.aA H.aB H.haA H.haB
  have hNpos : 0 < H.qA * H.qB * uNum ^ k :=
    Nat.mul_pos (Nat.mul_pos H.hqA H.hqB) (pow_pos huNum k)
  have hDpos : 0 < uDen ^ k := pow_pos huDen k
  let R : ℝ := ((b₁ + b₂ : ℕ) : ℝ) + Real.logb 2 ((H.qA * H.qB : ℕ) : ℝ) + (k : ℝ) * Real.logb 2 u
  -- Relate `R` and `(R_int : ℝ)`: `(R_int : ℝ) ≤ R < (R_int : ℝ) + 1`.
  have hlog_ident :
      Real.logb 2 ((H.qA * H.qB : ℕ) : ℝ) + (k : ℝ) * Real.logb 2 u =
        Real.logb 2 (((H.qA * H.qB * uNum ^ k : ℕ) : ℝ) / ((uDen ^ k : ℕ) : ℝ)) := by
    have hQpos : (0 : ℝ) < ((H.qA * H.qB : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.mul_pos H.hqA H.hqB)
    rw [← Real.logb_pow, ← Real.logb_mul hQpos.ne' (pow_pos hu k).ne']
    congr 1
    dsimp only [u]
    rw [div_pow]
    push_cast
    ring
  have hRint_le : (R_int : ℝ) ≤ R := by
    dsimp only [R_int, R]
    rw [Int.cast_add, Int.cast_natCast]
    have h1 := logFloorRat_le_logb hNpos hDpos
    linarith [hlog_ident]
  have hR_lt : R < (R_int : ℝ) + 1 := by
    dsimp only [R_int, R]
    rw [Int.cast_add, Int.cast_natCast]
    have h1 := logb_lt_logFloorRat_add_one hNpos hDpos
    linarith [hlog_ident]
  constructor
  · intro hyes
    have hmain := (d007_channel_gap_nonempty G hu gap hgap hwin).1 hyes
    exact hRint_le.trans hmain
  · intro hno
    -- Use the sharper `R - 3k/2 + 1` bound directly so `R < R_int + 1` still yields `≤ R_int - k`!
    have hroot : boolRoot H ≤ (2 : ℝ) ^ (-((3 : ℝ) * (k : ℝ) / 2)) * u ^ k :=
      boolBlock_root_no G k (by omega) hBsq hu hno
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
    have hk_r : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
    dsimp only [R, W] at hconv hR_lt ⊢
    linarith

end FullChannelTransfer

end K2.BoolAndTransfer

end
