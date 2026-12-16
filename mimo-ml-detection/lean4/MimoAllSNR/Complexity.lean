import MimoAllSNR.BitFirst
import MimoAllSNR.GaussianTails
import MimoAllSNR.LinearLift
import MimoAllSNR.ScaledNewton
import MimoAllSNR.ShrinkingRelaxation

/-!
Arithmetic accounting for `paper/paper.tex`, Sections 2, 3, 6 and 7.
The cost model charges exact real operations, not bits. Multiplication is
parameterized by a cost function. The fast multiplication exponent is an
explicit input. The Gaussian frequency bound uses the actual quick tests.
-/

noncomputable section

open Filter Asymptotics Real

namespace MimoAllSNR.Complexity

/-! ### Calls, terminal lists, and the cutoff for invalid trials -/

/-- `TrialRun k b t` allows any prefix of `t` calls with budget `k` and `b`
remaining radii. Accepting keeps the radius; rejecting keeps the budget. -/
inductive TrialRun : ℕ → ℕ → ℕ → Prop
  | stop (k b : ℕ) : TrialRun k b 0
  | reject {k b t : ℕ} : TrialRun k b t → TrialRun k (b + 1) (t + 1)
  | accept {k b t : ℕ} : 1 < k → TrialRun (k / 2) (b + 1) t → TrialRun k (b + 1) (t + 1)

theorem TrialRun.count {k b t : ℕ} (h : TrialRun k b t) : t ≤ b + Nat.clog 2 k := by
  induction h with
  | stop => omega
  | reject _ ih => omega
  | @accept k _ _ hk _ ih =>
    rw [Nat.clog_of_one_lt (by decide : 1 < 2) hk]
    have := Nat.clog_mono_right 2 (show k / 2 ≤ (k + 2 - 1) / 2 by omega)
    omega

def calls (n : ℕ) : ℕ := 9 * Nat.clog 2 n + 1

theorem calls_bound {n k t : ℕ} (hk : k ≤ n)
    (h : TrialRun k (8 * Nat.clog 2 n + 1) t) : t ≤ calls n := by
  unfold calls
  have := h.count
  have := Nat.clog_mono_right 2 hk
  omega

def buckets (n : ℕ) : ℕ := max 4 (1 + Nat.clog 2 (Nat.clog 2 n))

theorem padded_bound {n : ℕ} (hn : 1 < n) : 2 ^ Nat.clog 2 n ≤ 2 * n := by
  have hp := Nat.clog_pos (by decide : 1 < 2) hn
  rw [← Nat.succ_pred_eq_of_pos hp, pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_pred_clog_lt_self (by decide) hn).le

theorem bucket_bound (n : ℕ) : 2 ^ buckets n ≤ 16 + 4 * Nat.clog 2 n := by
  unfold buckets
  rcases le_total (1 + Nat.clog 2 (Nat.clog 2 n)) 4 with h | h
  · rw [max_eq_left h]
    omega
  · have hn : 1 < Nat.clog 2 n := by
      by_contra! he
      rw [Nat.clog_of_right_le_one he] at h
      omega
    rw [max_eq_right h, pow_add]
    have := padded_bound hn
    omega

private theorem clog_tendsto : Tendsto (Nat.clog 2) atTop atTop := by
  refine tendsto_atTop.2 fun m => ?_
  filter_upwards [eventually_gt_atTop (2 ^ m)] with n hn
  exact ((Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr hn).le

theorem buckets_tendsto : Tendsto buckets atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) (clog_tendsto.comp clog_tendsto)
  simp only [Function.comp_apply, buckets]
  omega

def initialShift (n : ℕ) : ℝ := 100 * (7 + 3 * √((n : ℝ) - 2))

def gain (n : ℕ) : ℝ := 1 + 3 / (20 * √(n : ℝ))

/-- Here `ν = d + 2 = n`. -/
def weight (n j : ℕ) : ℝ := (n : ℝ) / initialShift n * gain n ^ j

def steps (n : ℕ) : ℕ := ⌈90 * √(n : ℝ) * log n⌉₊ + 1

private theorem gain_log {n : ℕ} (hn : 1 ≤ (n : ℝ)) :
    1 / (10 * √(n : ℝ)) ≤ log (gain n) := by
  have hs : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr hn
  have hp : 0 < √(n : ℝ) := by linarith
  refine le_trans ?_ (Real.le_log_one_add_of_nonneg
    (show 0 ≤ 3 / (20 * √(n : ℝ)) by positivity))
  field_simp
  linarith

private theorem threshold_bound {n : ℕ} (hn : 3 ≤ (n : ℝ)) :
    2 * ((n : ℝ) - 2) * initialShift n ≤ (n : ℝ) ^ 9 := by
  have hr : √((n : ℝ) - 2) ≤ n :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hz : initialShift n ≤ 1000 * n := by unfold initialShift; linarith
  calc
    _ ≤ 2 * (n : ℝ) * (1000 * n) := by
      have : 0 ≤ initialShift n := by unfold initialShift; positivity
      gcongr
      linarith
    _ = 2000 * (n : ℝ) ^ 2 := by ring
    _ ≤ (n : ℝ) ^ 7 * (n : ℝ) ^ 2 := by
      have hp : (3 : ℝ) ^ 7 ≤ (n : ℝ) ^ 7 := by gcongr
      gcongr
      linarith
    _ = _ := by ring

/-- Even the step crossing the `2dν` threshold is charged. No correctness,
decrement, or distributional hypothesis is needed to cap rejected trials. -/
theorem steps_bound {n j : ℕ} (hn : 3 ≤ n)
    (hw : weight n j ≤ 2 * ((n : ℝ) - 2) * n) : j + 1 ≤ steps n := by
  have h3 : 3 ≤ (n : ℝ) := by exact_mod_cast hn
  have hp : 0 < (n : ℝ) := by linarith
  have hz : 0 < initialShift n := by unfold initialShift; positivity
  have hpow : gain n ^ j ≤ (n : ℝ) ^ 9 := by
    refine le_trans ?_ (threshold_bound h3)
    unfold weight at hw
    rw [div_mul_eq_mul_div, div_le_iff₀ hz] at hw
    apply le_of_mul_le_mul_left _ hp
    linarith
  have hg : 0 < gain n := by unfold gain; positivity
  have hl := Real.log_le_log (pow_pos hg j) hpow
  rw [Real.log_pow, Real.log_pow] at hl
  have hj := (mul_le_mul_of_nonneg_left (gain_log (by linarith : 1 ≤ (n : ℝ)))
    (Nat.cast_nonneg j)).trans hl
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)] at hj
  have hj' : (j : ℝ) ≤ 90 * √(n : ℝ) * log n := by norm_num at hj; linarith
  unfold steps
  exact Nat.add_le_add_right (Nat.cast_le.mp (hj'.trans (Nat.le_ceil _))) _

theorem first_crossing {n : ℕ} (hn : 3 ≤ n) :
    ∃ j ≤ steps n, (∀ i < j, weight n i ≤ 2 * ((n : ℝ) - 2) * n) ∧
      2 * ((n : ℝ) - 2) * n < weight n j := by
  have hl : 2 * ((n : ℝ) - 2) * n < weight n (steps n) := by
    by_contra! h
    have := steps_bound hn h
    omega
  have h : ∃ j, 2 * ((n : ℝ) - 2) * n < weight n j := ⟨_, hl⟩
  exact ⟨Nat.find h, Nat.find_min' h hl, fun _ hi => le_of_not_gt (Nat.find_min h hi),
    Nat.find_spec h⟩

open Matrix ScaledNewton in
/-- A valid trial has a certificate no later than the first threshold
crossing. The guard here is exactly the one used in `PinRun` below. -/
theorem trial_within_cap {n k : ℕ} (hn : 3 ≤ n)
    {B : Matrix (Fin n) (Fin (n - 3)) ℝ} {y : Fin n → ℝ} {x a : Fin (n - 3) → ℝ}
    {r : ℝ} (hx : Signs x) (ha : Signs a) (hr : 0 < r) (hk : 0 < k)
    (hres : normSq (B *ᵥ x - y) ≤ r ^ 2) (hd : hammingDist x a ≤ k)
    {R : Sq (Option (Fin (n - 3)))} (hR : Rᵀ * R = trialGram B y a r k) :
    ∃ j ≤ steps n, (∀ i < j, weight n i ≤ 2 * ((n : ℝ) - 2) * n) ∧
      Certificate (frame R) (path (frame R) j).X (path (frame R) j).z ∧
      (path (frame R) j).z ≤ 1 / ((n : ℝ) - 2) := by
  let I := Option (Fin (n - 3))
  have hd' : (Fintype.card I : ℝ) = (n : ℝ) - 2 := by
    simp only [I, Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_sub hn]
    push_cast
    ring
  have hν : barrier I = n := by rw [barrier, hd']; ring
  obtain ⟨j, hj, hg, hw⟩ := first_crossing hn
  have hw' : 2 * (Fintype.card I : ℝ) * barrier I ≤ pathWeight I j := by
    rw [pathWeight, increment, startShift, hν, hd']
    exact hw.le
  have hc := halving_certificate hR hx ha hr (by exact_mod_cast hk) hres
    (by exact_mod_cast hd) hw'
  exact ⟨j, hj, hg, hc, hc.2.2.1.trans_eq (dimensions hn).1⟩

private theorem log_tendsto : Tendsto (fun n : ℕ => log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private theorem eventually_log : ∀ᶠ n : ℕ in atTop, 1 ≤ log n :=
  log_tendsto.eventually (eventually_ge_atTop 1)

def logFactor (n : ℕ) : ℝ := 1 + Nat.clog 2 n

theorem logFactor_bound : logFactor =O[atTop] (fun n : ℕ => log n) := by
  refine IsBigO.of_bound (2 + (log 2)⁻¹) ?_
  filter_upwards [eventually_log] with n hn
  rw [Real.norm_of_nonneg (by unfold logFactor; positivity), Real.norm_of_nonneg (by linarith)]
  unfold logFactor
  rw [← Real.natCeil_logb_natCast]
  have hb : 0 < log 2 := Real.log_pos (by norm_num)
  norm_num [Real.logb]
  have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ log n / log 2)
  rw [div_eq_mul_inv] at *
  linarith

theorem calls_isBigO : (fun n => (calls n : ℝ)) =O[atTop] (fun n => log n) := by
  refine IsBigO.trans (g := logFactor) (IsBigO.of_bound 9 ?_) logFactor_bound
  filter_upwards with n
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg (calls n)),
    Real.norm_of_nonneg (show 0 ≤ logFactor n by unfold logFactor; positivity)]
  unfold calls logFactor
  push_cast
  linarith

theorem bucket_isBigO : (fun n => (2 : ℝ) ^ buckets n) =O[atTop] (fun n => log n) := by
  refine IsBigO.trans (g := logFactor) (IsBigO.of_bound 16 ?_) logFactor_bound
  filter_upwards with n
  have h : (2 : ℝ) ^ buckets n ≤ 16 + 4 * Nat.clog 2 n := by exact_mod_cast bucket_bound n
  rw [Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (show 0 ≤ logFactor n by unfold logFactor; positivity)]
  unfold logFactor
  linarith

theorem steps_isBigO :
    (fun n => 1 + (steps n : ℝ)) =O[atTop] (fun n => √(n : ℝ) * log n) := by
  refine IsBigO.of_bound 93 ?_
  filter_upwards [eventually_log, eventually_ge_atTop 1] with n hl hn
  have hs := Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hn : 1 ≤ (n : ℝ))
  have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ 90 * √(n : ℝ) * log n)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  unfold steps
  push_cast
  linarith [one_le_mul_of_one_le_of_one_le hs hl]

/-! ### Block elimination and padding -/

/-- A dyadic charge for simultaneous triangular factorization and triangular
inversion. At a split one forms the off-diagonal factor and its Schur product,
then two products for the off-diagonal inverse block. -/
def schurCost (M : ℕ → ℕ) : ℕ → ℕ
  | 0 => 3
  | j + 1 => 2 * schurCost M j + 4 * M (2 ^ j) + 2 * (2 ^ j) ^ 2

section Schur

open Matrix ScaledNewton

/-- A factorization trace on input `A` returning `R,U`. Reindexing is free;
the four rectangular products at a branch are padded to width `b`. -/
inductive SchurRun (M : ℕ → ℕ) :
    {ι : Type} → [Fintype ι] → [DecidableEq ι] → Sq ι → Sq ι → Sq ι → ℕ → Prop
  | leaf {ι : Type} [Fintype ι] [DecidableEq ι] (A : Sq ι) (h : Fintype.card ι ≤ 1) :
      SchurRun M A (diagonal fun i => √(A i i)) (diagonal fun i => (√(A i i))⁻¹) 3
  | split {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      {A R U : Sq ι} {D S T : Sq κ} {b a c : ℕ} (B : Matrix ι κ ℝ)
      (hl : Fintype.card ι ≤ b) (hr : Fintype.card κ ≤ b)
      (left : SchurRun M A R U a)
      (right : SchurRun M (D - (Uᵀ * B)ᵀ * (Uᵀ * B)) S T c) :
      SchurRun M (fromBlocks A B Bᵀ D) (fromBlocks R (Uᵀ * B) 0 S)
        (fromBlocks U (-(U * (Uᵀ * B) * T)) 0 T) (a + c + 4 * M b + 2 * b ^ 2)
  | reindex {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      {P R U : Sq ι} {a : ℕ} (e : κ ≃ ι) (p : SchurRun M P R U a) :
      SchurRun M (P.submatrix e e) (R.submatrix e e) (U.submatrix e e) a

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private def Factors (M : ℕ → ℕ) (j : ℕ) (A : Sq ι) : Prop :=
  ∃ R U, SchurRun M A R U (schurCost M j) ∧ Rᵀ * R = A ∧ R * U = 1

private theorem schur_combine {A R U : Sq ι} {D : Sq κ} {B : Matrix ι κ ℝ}
    (hp : (fromBlocks A B Bᵀ D).PosDef) (ha : Rᵀ * R = A) (hru : R * U = 1) :
    let L := Uᵀ * B
    (D - Lᵀ * L).PosDef ∧ ∀ S T : Sq κ, Sᵀ * S = D - Lᵀ * L → S * T = 1 →
      (fromBlocks R L 0 S)ᵀ * fromBlocks R L 0 S = fromBlocks A B Bᵀ D ∧
      fromBlocks R L 0 S * fromBlocks U (-(U * L * T)) 0 T = 1 := by
  intro L
  have hau : A * U = Rᵀ := by rw [← ha, Matrix.mul_assoc, hru, mul_one]
  have hb : Rᵀ * L = B := by
    rw [show L = Uᵀ * B from rfl, ← Matrix.mul_assoc, ← transpose_mul,
      mul_eq_one_comm.mp hru, transpose_one, Matrix.one_mul]
  have hpos : (D - Lᵀ * L).PosDef := by
    let Q := fromRows (-(U * L)) (1 : Sq κ)
    have hq : Function.Injective Q.mulVec := by
      intro x y he
      rw [show Q = _ from rfl, fromRows_mulVec, fromRows_mulVec, one_mulVec, one_mulVec] at he
      exact funext fun i => congrFun he (Sum.inr i)
    have hs := hp.conjTranspose_mul_mul_same hq
    have htop : A * (-(U * L)) + B * (1 : Sq κ) = 0 := by
      rw [Matrix.mul_neg, ← Matrix.mul_assoc, hau, hb, Matrix.mul_one, neg_add_cancel]
    have hbot : Bᵀ * (-(U * L)) + D * 1 = D - Lᵀ * L := by
      have ht : Lᵀ = Bᵀ * U := by simp [L]
      rw [Matrix.mul_neg, mul_one, ht, Matrix.mul_assoc, sub_eq_add_neg, add_comm]
    unfold Q at hs
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc, fromBlocks_mul_fromRows,
      htop, hbot, transpose_fromRows, fromCols_mul_fromRows, Matrix.mul_zero, zero_add, transpose_one,
      one_mul] at hs
    exact hs
  refine ⟨hpos, fun S T hs hst => ⟨?_, ?_⟩⟩
  · have hbt : Lᵀ * R = Bᵀ := by simpa using congrArg Matrix.transpose hb
    rw [fromBlocks_transpose, fromBlocks_multiply]
    simp [ha, hb, hbt, hs]
  · have h : R * (U * L * T) = L * T := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hru, Matrix.one_mul]
    rw [fromBlocks_multiply]
    simp [hru, hst, h]

private theorem factors_split {M : ℕ → ℕ} {j : ℕ} {A : Sq ι} {D : Sq κ} {B : Matrix ι κ ℝ}
    (hp : (fromBlocks A B Bᵀ D).PosDef) (hl : Fintype.card ι ≤ 2 ^ j)
    (hr : Fintype.card κ ≤ 2 ^ j) (left : Factors M j A)
    (right : ∀ S : Sq κ, S.PosDef → Factors M j S) :
    Factors M (j + 1) (fromBlocks A B Bᵀ D) := by
  obtain ⟨R, U, hu, ha, hru⟩ := left
  obtain ⟨hp', combine⟩ := schur_combine hp ha hru
  obtain ⟨S, T, ht, hs, hst⟩ := right _ hp'
  rw [Factors, schurCost, two_mul]
  exact ⟨_, _, SchurRun.split B hl hr hu ht, combine S T hs hst⟩

omit [DecidableEq ι] in
private theorem split_layout {A : Sq ι} (hs : A.IsHermitian) {j : ℕ}
    (hn : Fintype.card ι ≤ 2 ^ (j + 1)) :
    ∃ m l, ∃ e : Fin m ⊕ Fin l ≃ ι, Fintype.card (Fin m) ≤ 2 ^ j ∧
      Fintype.card (Fin l) ≤ 2 ^ j ∧
      let P := A.submatrix e e
      fromBlocks P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₁₂ᵀ P.toBlocks₂₂ = P := by
  rw [pow_succ] at hn
  let m := Fintype.card ι / 2
  let l := Fintype.card ι - m
  let e : Fin m ⊕ Fin l ≃ ι := Fintype.equivOfCardEq (by simp [m, l]; omega)
  refine ⟨m, l, e, by simp [m]; omega, by simp [l, m]; omega, ?_⟩
  intro P
  have ht : P.toBlocks₁₂ᵀ = P.toBlocks₂₁ := by
    ext i j
    exact Matrix.ext_iff.mpr (isHermitian_iff_isSymm.mp (hs.submatrix e)).eq
      (Sum.inr i) (Sum.inl j)
  rw [ht, fromBlocks_toBlocks]

private theorem factors_dyadic (M : ℕ → ℕ) (j : ℕ) (A : Sq ι) (hp : A.PosDef)
    (hn : Fintype.card ι ≤ 2 ^ j) : Factors M j A := by
  induction j generalizing ι with
  | zero =>
    rw [pow_zero] at hn
    have := Fintype.card_le_one_iff_subsingleton.mp hn
    refine ⟨_, _, SchurRun.leaf A hn, ?_, ?_⟩
    · rw [diagonal_transpose, diagonal_mul_diagonal]
      ext i j
      rw [Subsingleton.elim i j, diagonal_apply_eq, Real.mul_self_sqrt hp.diag_pos.le]
    · rw [diagonal_mul_diagonal]
      ext i j
      rw [Subsingleton.elim i j, diagonal_apply_eq, mul_inv_cancel₀ (Real.sqrt_pos.mpr hp.diag_pos).ne',
        one_apply_eq]
  | succ j ih =>
    obtain ⟨m, l, e, hl, hr, he⟩ := split_layout hp.isHermitian hn
    let P := A.submatrix e e
    have hP : P.PosDef := hp.submatrix e.injective
    change fromBlocks P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₁₂ᵀ P.toBlocks₂₂ = P at he
    have ha : P.toBlocks₁₁.PosDef := hP.submatrix Sum.inl_injective
    have h : Factors M (j + 1) P := by
      rw [← he]
      exact factors_split (by rw [he]; exact hP) hl hr (ih _ ha hl) (fun _ hs => ih _ hs hr)
    obtain ⟨R, U, hrun, hR, hU⟩ := h
    have hback : P.submatrix e.symm e.symm = A := by simp [P]
    have he' := SchurRun.reindex e.symm hrun
    rw [hback] at he'
    refine ⟨_, _, he', ?_, ?_⟩
    · rw [transpose_submatrix, submatrix_mul_equiv, hR, hback]
    · rw [submatrix_mul_equiv, hU, submatrix_one_equiv]

private theorem factor_inverse {A R U : Sq ι} (hR : Rᵀ * R = A) (hU : R * U = 1) :
    U = R⁻¹ ∧ A⁻¹ = U * Uᵀ := by
  refine ⟨(Matrix.inv_eq_right_inv hU).symm, Matrix.inv_eq_right_inv ?_⟩
  rw [← hR, ← Matrix.mul_assoc, Matrix.mul_assoc Rᵀ, hU, mul_one,
    ← transpose_mul, mul_eq_one_comm.mp hU, transpose_one]

/-- Every positive definite input of order at most `n` admits the charged
trace. A single further product gives its inverse. -/
theorem schur_factor (M : ℕ → ℕ) {n : ℕ} {A : Sq ι} (hp : A.PosDef)
    (hn : Fintype.card ι ≤ n) :
    ∃ R U, SchurRun M A R U (schurCost M (Nat.clog 2 n)) ∧
      Rᵀ * R = A ∧ U = R⁻¹ ∧ A⁻¹ = U * Uᵀ := by
  obtain ⟨R, U, h, hR, hU⟩ := factors_dyadic M (Nat.clog 2 n) A hp
    (hn.trans (Nat.le_pow_clog (by decide) _))
  exact ⟨R, U, h, hR, factor_inverse hR hU⟩

/-! A singular pivot cannot simply reject a terminal sweep: `terminalList`
uses the minimum-norm center and projected kernel columns even on that
null event. An inner inverse of the *squared* Gram suffices for both. -/

/-- The zero pivot returns zero. For a split, write `L = Hᵀ B`; form the
Schur complement, `L T`, `T Lᵀ`, and `L T Lᵀ`. Twice the Schur charge
covers these five padded products, two signs and two block additions. -/
inductive InnerRun (M : ℕ → ℕ) :
    {ι : Type} → [Fintype ι] → [DecidableEq ι] → Sq ι → Sq ι → ℕ → Prop
  | leaf {ι : Type} [Fintype ι] [DecidableEq ι] (A : Sq ι) (h : Fintype.card ι ≤ 1) :
      InnerRun M A (diagonal fun i => (A i i)⁻¹) 6
  | split {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      {A H : Sq ι} {D T : Sq κ} {b a c : ℕ} (B : Matrix ι κ ℝ)
      (hl : Fintype.card ι ≤ b) (hr : Fintype.card κ ≤ b)
      (left : InnerRun M A H a) (right : InnerRun M (D - Bᵀ * (Hᵀ * B)) T c) :
      InnerRun M (fromBlocks A B Bᵀ D)
        (fromBlocks (H + Hᵀ * B * T * (Hᵀ * B)ᵀ) (-(Hᵀ * B * T)) (-(T * (Hᵀ * B)ᵀ)) T)
        (a + c + 8 * M b + 4 * b ^ 2)
  | reindex {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
      {P H : Sq ι} {a : ℕ} (e : κ ≃ ι) (p : InnerRun M P H a) :
      InnerRun M (P.submatrix e e) (H.submatrix e e) a

private def InnerSolve (M : ℕ → ℕ) (j : ℕ) (A : Sq ι) : Prop :=
  ∃ H, InnerRun M A H (2 * schurCost M j) ∧ A * H * A = A

omit [DecidableEq ι] [DecidableEq κ] [Fintype κ] in
private theorem psd_annihilate {G : Sq ι} (hg : G.PosSemidef) {Q : Matrix ι κ ℝ}
    (hq : Qᵀ * G * Q = 0) : G * Q = 0 := by
  apply Matrix.ext_col
  intro j
  change G *ᵥ Q.col j = 0
  rw [← hg.dotProduct_mulVec_zero_iff, star_trivial]
  rw [Matrix.mul_assoc] at hq
  exact Matrix.ext_iff.mpr hq j j

omit [DecidableEq κ] in
private theorem psd_offdiag {A H : Sq ι} {B : Matrix ι κ ℝ} {D : Sq κ}
    (hp : (fromBlocks A B Bᵀ D).PosSemidef) (ha : A * H * A = A) :
    A * (Hᵀ * B) = B := by
  let P := 1 - H * A
  have hP : A * P = 0 := by
    rw [show P = _ from rfl, Matrix.mul_sub, mul_one, ← Matrix.mul_assoc, ha, sub_self]
  let Q := fromRows P (0 : Matrix κ ι ℝ)
  have hQ : fromBlocks A B Bᵀ D * Q = fromRows 0 (Bᵀ * P) := by
    simp [Q, fromBlocks_mul_fromRows, hP]
  have h := psd_annihilate hp (Q := Q) (by
    rw [Matrix.mul_assoc, hQ, show Q = _ from rfl, transpose_fromRows, fromCols_mul_fromRows]
    simp)
  rw [hQ] at h
  have hb : Bᵀ * P = 0 := Matrix.ext fun i j => Matrix.ext_iff.mpr h (Sum.inr i) j
  have hs : Aᵀ = A := (isHermitian_iff_isSymm.mp (hp.submatrix Sum.inl).isHermitian).eq
  have ht := congrArg Matrix.transpose hb
  rw [transpose_mul, transpose_transpose, transpose_zero, show P = _ from rfl,
    transpose_sub, transpose_one, transpose_mul, hs, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_assoc, sub_eq_zero] at ht
  exact ht.symm

private theorem inner_combine {A H : Sq ι} {D : Sq κ} {B : Matrix ι κ ℝ}
    (hp : (fromBlocks A B Bᵀ D).PosSemidef) (ha : A * H * A = A) :
    let L := Hᵀ * B
    let S := D - Bᵀ * L
    let G := fromBlocks A B Bᵀ D
    S.PosSemidef ∧ ∀ T, S * T * S = S →
      G * fromBlocks (H + L * T * Lᵀ) (-(L * T)) (-(T * Lᵀ)) T * G = G := by
  intro L S G
  let U := fromBlocks (1 : Sq ι) (-L) 0 (1 : Sq κ)
  have hu : IsUnit U := by
    refine IsUnit.of_mul_eq_one (fromBlocks 1 L 0 1) ?_
    simp [U, fromBlocks_multiply]
  have hL : A * L = B := psd_offdiag hp ha
  have hLt : Lᵀ * A = Bᵀ := by
    have hs : Aᵀ = A := (isHermitian_iff_isSymm.mp (hp.submatrix Sum.inl).isHermitian).eq
    simpa only [transpose_mul, hs] using congrArg Matrix.transpose hL
  have he : Uᵀ * G * U = fromBlocks A 0 0 S := by
    rw [Matrix.mul_assoc]
    simp [U, G, S, fromBlocks_transpose, fromBlocks_multiply, hL, hLt, sub_eq_add_neg, add_comm]
  have hs : S.PosSemidef := by
    have hc := hp.conjTranspose_mul_mul_same U
    rw [conjTranspose_eq_transpose_of_trivial, he] at hc
    exact hc.submatrix Sum.inr
  refine ⟨hs, fun T ht => ?_⟩
  let W := fromBlocks H 0 0 T
  have hw : U * W * Uᵀ = fromBlocks (H + L * T * Lᵀ) (-(L * T)) (-(T * Lᵀ)) T := by
    simp [U, W, fromBlocks_multiply, fromBlocks_transpose]
  have ht' : (Uᵀ * G * U) * W * (Uᵀ * G * U) = Uᵀ * G * U := by
    rw [he]
    simp [W, fromBlocks_multiply, ha, ht]
  rw [← hw]
  apply (show IsUnit Uᵀ by simpa using hu).mul_left_cancel
  apply hu.mul_right_cancel
  simp only [Matrix.mul_assoc] at ht' ⊢
  exact ht'

private theorem inner_split {M : ℕ → ℕ} {j : ℕ} {A : Sq ι} {D : Sq κ} {B : Matrix ι κ ℝ}
    (hp : (fromBlocks A B Bᵀ D).PosSemidef) (hl : Fintype.card ι ≤ 2 ^ j)
    (hr : Fintype.card κ ≤ 2 ^ j) (left : InnerSolve M j A)
    (right : ∀ S : Sq κ, S.PosSemidef → InnerSolve M j S) :
    InnerSolve M (j + 1) (fromBlocks A B Bᵀ D) := by
  obtain ⟨H, hH, ha⟩ := left
  obtain ⟨hs, combine⟩ := inner_combine hp ha
  obtain ⟨T, hT, ht⟩ := right _ hs
  rw [InnerSolve, schurCost, show 2 * (2 * schurCost M j + 4 * M (2 ^ j) + 2 * (2 ^ j) ^ 2) =
    2 * schurCost M j + 2 * schurCost M j + 8 * M (2 ^ j) + 4 * (2 ^ j) ^ 2 by ring]
  exact ⟨_, InnerRun.split B hl hr hH hT, combine _ ht⟩

private theorem inner_dyadic (M : ℕ → ℕ) (j : ℕ) (A : Sq ι) (hp : A.PosSemidef)
    (hn : Fintype.card ι ≤ 2 ^ j) : InnerSolve M j A := by
  induction j generalizing ι with
  | zero =>
    rw [pow_zero] at hn
    have := Fintype.card_le_one_iff_subsingleton.mp hn
    refine ⟨_, InnerRun.leaf A hn, ?_⟩
    ext i l
    rw [Subsingleton.elim i l, mul_apply, Fintype.sum_subsingleton _ l,
      mul_diagonal, mul_inv_mul_cancel]
  | succ j ih =>
    obtain ⟨m, l, e, hl, hr, he⟩ := split_layout hp.isHermitian hn
    let P := A.submatrix e e
    have hP : P.PosSemidef := hp.submatrix e
    change fromBlocks P.toBlocks₁₁ P.toBlocks₁₂ P.toBlocks₁₂ᵀ P.toBlocks₂₂ = P at he
    have h : InnerSolve M (j + 1) P := by
      rw [← he]
      exact inner_split (by rw [he]; exact hP) hl hr
        (ih _ (hP.submatrix Sum.inl) hl) (fun _ hs => ih _ hs hr)
    obtain ⟨H, hH, hh⟩ := h
    have hback : P.submatrix e.symm e.symm = A := by simp [P]
    have ht := InnerRun.reindex e.symm hH
    rw [hback] at ht
    refine ⟨_, ht, ?_⟩
    simpa only [hback] using
      (show P.submatrix e.symm e.symm * H.submatrix e.symm e.symm * P.submatrix e.symm e.symm =
        P.submatrix e.symm e.symm by rw [submatrix_mul_equiv, submatrix_mul_equiv, hh])

end Schur

def kernel (M : ℕ → ℕ) (n : ℕ) : ℝ :=
  (M n : ℝ) + (n : ℝ) ^ 2 + schurCost M (Nat.clog 2 n)

section Trial

open Matrix ScaledNewton

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

/-- Charges apart from Schur recursion, using padded products. Setup uses
`CᵀC,DᵀD` and the seed uses `VᵀV,V diag(q),V diag(q) Vᵀ`. The quadratic
terms cover entries, vectors, dot products, tests and scalar blocks. -/
def gramOps (M : ℕ → ℕ) (n : ℕ) := 2 * M n + 12 * n ^ 2
def seedOps (M : ℕ → ℕ) (n : ℕ) := 3 * M n + 20 * n ^ 2

/-- With `Y = XV`, allow products for `Y, VᵀY, YᵀY, XᵀX, VᵀV`,
`Y diag(q), Y diag(q) Yᵀ, XX`. The solve uses two matrix-vector
products once the inverse factor is available. -/
def stepOps (M : ℕ → ℕ) (n : ℕ) := 8 * M n + 40 * n ^ 2

def factOps (M : ℕ → ℕ) (n : ℕ) := schurCost M (Nat.clog 2 n)

def trialOps (M : ℕ → ℕ) (n j : ℕ) : ℕ :=
  (gramOps M n + factOps M n) + (seedOps M n + factOps M n + j * (stepOps M n + factOps M n))

def updateFrom (V : Sq ι) (Z : Block ι) (μ : ℝ) (q : Option ι → ℝ) : Block ι :=
  let Y := Z.X * V
  ⟨Z.X + (Z.X - (synth Y (q ∘ some) + q none • (Z.X * Z.X))),
   Z.z + (Z.z - Z.z ^ 2 * (μ - q ⬝ᵥ coeff V)), Z.s + (Z.s - Z.s ^ 2 * q none)⟩

theorem updateFrom_eq {V : Sq ι} {Z : Block ι} (μ : ℝ) (hx : Z.X.PosDef) :
    updateFrom V Z μ (multiplier V Z μ) = newtonStep V Z μ := by
  let D := direction V Z μ (multiplier V Z μ)
  change _ = (⟨Z.X + D.X, Z.z + D.z, Z.s + D.s⟩ : Block ι)
  unfold updateFrom D
  rw [direction_eq _ _ _ _ (isHermitian_iff_isSymm.mp hx.isHermitian).eq]

def applyStep (V : Sq ι) (Z : Block ι) (μ : ℝ) (U : Sq (Option ι)) : Block ι :=
  updateFrom V Z μ (U *ᵥ Uᵀ *ᵥ newtonRhs V Z μ)

theorem applyStep_eq {V : Sq ι} {Z : Block ι} (μ : ℝ) {U : Sq (Option ι)}
    (hx : Z.X.PosDef) (hu : (newtonMatrix V Z)⁻¹ = U * Uᵀ) :
    applyStep V Z μ U = newtonStep V Z μ := by
  rw [← updateFrom_eq μ hx, applyStep, multiplier, hu, mulVec_mulVec]

/-- A path trace starts with the unbordered seed solve. Each transition
executes one bordered solve and the rank-one update, without a matrix inverse
oracle. The last index counts the charged real operations. -/
inductive NewtonRun (M : ℕ → ℕ) (n : ℕ) (V : Sq ι) : ℕ → Block ι → ℕ → Prop
  | seed {R U : Sq ι} {a : ℕ} (p : SchurRun M (initialGram V) R U a) :
      NewtonRun M n V 0 (startPoint (synth V (U *ᵥ Uᵀ *ᵥ 1))) (seedOps M n + a)
  | step {j a b : ℕ} {Z : Block ι} {R U : Sq (Option ι)}
      (prev : NewtonRun M n V j Z a) (p : SchurRun M (newtonMatrix V Z) R U b) :
      NewtonRun M n V (j + 1) (applyStep V Z (pathWeight ι (j + 1)) U)
        (a + (stepOps M n + b))

theorem charged_path (M : ℕ → ℕ) {V : Sq ι} (hv : IsUnit V)
    (hn : Fintype.card (Option ι) ≤ n) (j : ℕ)
    (hf : 0 < j → frobSq (seed V) ≤ (301 / 100) ^ 2) :
    NewtonRun M n V j (path V j) (seedOps M n + factOps M n + j * (stepOps M n + factOps M n)) := by
  induction j with
  | zero =>
    obtain ⟨R, U, p, _, _, hu⟩ := schur_factor M (initialGram_posDef hv)
      (show Fintype.card ι ≤ n by rw [Fintype.card_option] at hn; omega)
    rw [path, seed, hu, ← mulVec_mulVec, zero_mul, add_zero]
    exact NewtonRun.seed p
  | succ j ih =>
    have h := hf (by omega)
    have hz := (path_centered hv h j).1
    obtain ⟨R, U, p, _, _, hu⟩ := schur_factor M (newtonMatrix_posDef hv hz.1 hz.2.2.ne') hn
    rw [path, ← applyStep_eq _ hz.1 hu, Nat.succ_mul, ← add_assoc]
    exact NewtonRun.step (ih (fun _ => h)) p

abbrev LiftIndex (n : ℕ) := Option (Fin (n - 3))

def PassesSeed (V : Sq ι) : Prop := frobSq (seed V) ≤ (301 / 100) ^ 2

def Accepted (V : Sq ι) (j : ℕ) : Prop :=
  PassesSeed V ∧ (path V j).z ≤ shiftCap ι

def Halt (V : Sq (LiftIndex n)) (j : ℕ) : Prop :=
  ¬ PassesSeed V ∨ (path V j).z ≤ shiftCap (LiftIndex n) ∨
    2 * ((n : ℝ) - 2) * n < weight n j

/-- Execution on the trial Gram `P`. The stopping index is the *first*
cutoff, certificate, or weight crossing; a certificate wins a simultaneous
crossing. The setup and all solves have charged factorization traces. -/
structure TrialTrace (M : ℕ → ℕ) (n : ℕ) (P R : Sq (LiftIndex n)) (j : ℕ) : Prop where
  gram : Rᵀ * R = P
  setup : SchurRun M P R R⁻¹ (factOps M n)
  run : NewtonRun M n (frame R) j (path (frame R) j)
    (seedOps M n + factOps M n + j * (stepOps M n + factOps M n))
  before : ∀ i < j, ¬Halt (frame R) i
  halt : Halt (frame R) j

theorem trial_trace (M : ℕ → ℕ) (hn : 3 ≤ n) {P : Sq (LiftIndex n)} (hp : P.PosDef) :
    ∃ R j, TrialTrace M n P R j := by
  classical
  have hd : Fintype.card (Option (LiftIndex n)) ≤ n := (dimensions hn).2.trans_le (by omega)
  obtain ⟨R, U, p, hR, rfl, _⟩ := schur_factor M hp
    (show Fintype.card (LiftIndex n) ≤ n by rw [Fintype.card_option] at hd; omega)
  obtain ⟨j, _, _, hj⟩ := first_crossing hn
  have he : ∃ i, Halt (frame R) i := ⟨j, Or.inr (Or.inr hj)⟩
  refine ⟨R, Nat.find he, hR, p, charged_path M (frame_isUnit (isUnit_of_factor hp hR))
    hd _ ?_, fun _ hi => Nat.find_min he hi, Nat.find_spec he⟩
  exact fun hi => of_not_not fun h => Nat.find_min he hi (Or.inl h)

variable {M : ℕ → ℕ} {P R : Sq (LiftIndex n)} {j : ℕ}

theorem TrialTrace.guard (p : TrialTrace M n P R j) (i : ℕ) (hi : i < j) :
    weight n i ≤ 2 * ((n : ℝ) - 2) * n :=
  le_of_not_gt fun h => p.before i hi (Or.inr (Or.inr h))

theorem TrialTrace.count (p : TrialTrace M n P R j) (hn : 3 ≤ n) : j ≤ steps n := by
  cases j with
  | zero => omega
  | succ i => exact steps_bound hn (p.guard i (by omega))

theorem TrialTrace.sound (p : TrialTrace M n P R j) (hp : P.PosDef)
    (ha : Accepted (frame R) j) :
    Certificate (frame R) (path (frame R) j).X (path (frame R) j).z := by
  have hc := path_centered (frame_isUnit (isUnit_of_factor hp p.gram)) ha.1 j
  exact (scaled_feasibility_iff _ _ _).mpr
    ⟨hc.1.1, hc.1.2.1, ha.2, _, hc.1.2.2.le, hc.2.1⟩

theorem TrialTrace.valid (hn : 3 ≤ n) {k : ℕ}
    {B : Matrix (Fin n) (Fin (n - 3)) ℝ} {y : Fin n → ℝ} {x a : Fin (n - 3) → ℝ}
    {r : ℝ} (p : TrialTrace M n (trialGram B y a r k) R j) (hx : Signs x) (ha : Signs a)
    (hr : 0 < r) (hk : 0 < k) (hres : normSq (B *ᵥ x - y) ≤ r ^ 2)
    (hd : hammingDist x a ≤ k) :
    Accepted (frame R) j ∧ Certificate (frame R) (path (frame R) j).X (path (frame R) j).z ∧
      (path (frame R) j).z ≤ 1 / ((n : ℝ) - 2) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hp := trialGram_posDef B y a (r := r) hk'
  obtain ⟨_, hm, ht⟩ := word_comparator p.gram hx ha hr hk' hres (by exact_mod_cast hd)
  rw [wordLift, whiten_rankOne] at hm ht
  have hf : PassesSeed (frame R) := by
    have hu := frame_isUnit (isUnit_of_factor hp p.gram)
    unfold PassesSeed seed
    exact (valid_initial_norm (solve_spec (initialGram_posDef hu) 1) hm ht).trans (by norm_num)
  have hz : (path (frame R) j).z ≤ shiftCap (LiftIndex n) := by
    rcases p.halt with h | h | h
    · exact (h hf).elim
    · exact h
    obtain ⟨i, _, hbefore, hc, _⟩ := trial_within_cap hn hx ha hr hk hres hd p.gram
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (p.before i hij (Or.inr (Or.inl hc.2.2.1))).elim
    · exact hc.2.2.1
    · exact (h.not_ge (hbefore j hji)).elim
  exact ⟨⟨hf, hz⟩, p.sound hp ⟨hf, hz⟩, hz.trans_eq (dimensions hn).1⟩

theorem trialOps_le (M : ℕ → ℕ) (n j : ℕ) :
    (trialOps M n j : ℝ) ≤ 40 * kernel M n * (1 + (j : ℝ)) := by
  unfold trialOps stepOps seedOps gramOps factOps kernel
  push_cast
  have h := Nat.cast_nonneg (α := ℝ) (schurCost M (Nat.clog 2 n))
  have hm := Nat.cast_nonneg (α := ℝ) (M n)
  nlinarith only [h, hm, sq_nonneg (n : ℝ), mul_nonneg h (Nat.cast_nonneg j),
    mul_nonneg hm (Nat.cast_nonneg j)]

/-- Two seed factorizations suffice for the extreme branch. `G` is
the inverse ridge Gram, and only the last column of the solution is used. -/
theorem signed_trace (M : ℕ → ℕ) {p : ℕ} (hd : p + 3 = n) {P : Tail.Lift p} (hp : P.PosDef) :
    ∃ R U S T, SchurRun M P R U (factOps M n) ∧
      let G := U * Uᵀ
      SchurRun M (G ⊙ G) S T (factOps M n) ∧
      let q := T *ᵥ Tᵀ *ᵥ 1
      Tail.estimate (P⁻¹ * diagonal ((P⁻¹ ⊙ P⁻¹)⁻¹ *ᵥ 1) * P⁻¹) =
        (G *ᵥ (q * G.col none)) ∘ some := by
  have hn : Fintype.card (Option (Fin p)) ≤ n := by simp; omega
  obtain ⟨R, U, hr, _, _, hu⟩ := schur_factor M hp hn
  have hg : ((U * Uᵀ) ⊙ (U * Uᵀ)).PosDef := by rw [← hu]; exact hp.inv.hadamard hp.inv
  obtain ⟨S, T, hs, _, _, ht⟩ := schur_factor M hg hn
  refine ⟨R, U, S, T, hr, hs, ?_⟩
  intro q
  rw [hu, ht, ← mulVec_mulVec]
  let G := U * Uᵀ
  have hc : diagonal q *ᵥ G.col none = q * G.col none := funext (mulVec_diagonal _ _)
  rw [← hc, ← col_mul_eq_mulVec_col, ← col_mul_eq_mulVec_col, ← Matrix.mul_assoc _ (diagonal q)]
  rfl

end Trial

def ProductBound (M : ℕ → ℕ) (a : ℝ) : Prop :=
  (fun n => (M n : ℝ)) =O[atTop] (fun n => (n : ℝ) ^ a)

private theorem square_le_power {a x : ℝ} (ha : 2 ≤ a) (hx : 1 ≤ x) : x ^ 2 ≤ x ^ a := by
  simpa using Real.rpow_le_rpow_of_exponent_le hx ha

private theorem schur_bound {M : ℕ → ℕ} {a C : ℝ} (ha : 2 ≤ a) (hc : 0 < C)
    (hm : ∀ j : ℕ, (M (2 ^ j) : ℝ) ≤ C * ((2 : ℝ) ^ j) ^ a) (j : ℕ) :
    (schurCost M j : ℝ) ≤ (4 * C + 3) * ((2 : ℝ) ^ j) ^ a := by
  induction j with
  | zero => simp [schurCost]; linarith
  | succ j ih =>
    rw [schurCost, pow_succ (2 : ℝ) j, Real.mul_rpow (by positivity) (by norm_num)]
    push_cast
    have h1 := square_le_power ha (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := j))
    have h2 := square_le_power ha (by norm_num : (1 : ℝ) ≤ 2)
    have h3 : (0 : ℝ) ≤ ((2 : ℝ) ^ j) ^ a := by positivity
    calc
      _ ≤ (4 * C + 3) * (((2 : ℝ) ^ j) ^ a * 2 ^ 2) := by
        nlinarith [hm j, mul_nonneg hc.le h3]
      _ ≤ _ := by gcongr

theorem kernel_bound {M : ℕ → ℕ} {a : ℝ} (ha : 2 ≤ a) (hm : ProductBound M a) :
    kernel M =O[atTop] (fun n => (n : ℝ) ^ a) := by
  obtain ⟨C, hc, hC⟩ := bound_of_isBigO_nat_atTop hm
  have hp (j : ℕ) : (M (2 ^ j) : ℝ) ≤ C * ((2 : ℝ) ^ j) ^ a := by
    have h := hC (x := 2 ^ j) (by positivity)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h
    push_cast at h
    exact h
  have hsq : (fun n : ℕ => (n : ℝ) ^ 2) =O[atTop] (fun n => (n : ℝ) ^ a) := by
    refine IsBigO.of_bound' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact square_le_power ha (Nat.one_le_cast.mpr hn)
  refine ((show (fun n => (M n : ℝ)) =O[atTop] _ from hm).add hsq).add ?_
  refine IsBigO.of_bound ((4 * C + 3) * 2 ^ a) ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hpad : (2 : ℝ) ^ Nat.clog 2 n ≤ 2 * n := by exact_mod_cast padded_bound hn
  refine (schur_bound ha hc hp (Nat.clog 2 n)).trans ?_
  rw [mul_assoc, ← Real.mul_rpow (by norm_num) (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hpad (by linarith))
    (by positivity)

def denseProduct (n : ℕ) : ℕ := n ^ 2 * (2 * n - 1)

theorem dense_product_bound : ProductBound denseProduct 3 := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards with n
  have h : denseProduct n ≤ 2 * n ^ 3 := by
    unfold denseProduct
    exact (Nat.mul_le_mul_left _ (Nat.sub_le (2 * n) 1)).trans_eq (by ring)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  norm_num
  exact_mod_cast h

/-! ### Real arithmetic behind the product charges

Registers are functions of the input, not values at one chosen input.
Consequently a single straight-line program has to work on the whole input
family. Fan-out, access to constants, transposes and reindexing are free. -/

namespace Circuit

open Matrix ScaledNewton

abbrev Bank (Ω : Type) := Set (Ω → ℝ)

variable {Ω ι κ τ : Type} {S T U : Bank Ω} {k l : ℕ} {x y : Ω → ℝ}

def Known (S : Bank Ω) (x : Ω → ℝ) : Prop := x ∈ S ∨ ∃ c : ℝ, x = fun _ => c

theorem Known.const (S : Bank Ω) (c : ℝ) : Known S (fun _ => c) := Or.inr ⟨c, rfl⟩

theorem Known.mono (h : Known S x) (hs : S ⊆ T) : Known T x := h.imp_left (@hs _)

inductive Gate (S : Bank Ω) : (Ω → ℝ) → Prop
  | add {x y : Ω → ℝ} : Known S x → Known S y → Gate S (fun t => x t + y t)
  | sub {x y : Ω → ℝ} : Known S x → Known S y → Gate S (fun t => x t - y t)
  | mul {x y : Ω → ℝ} : Known S x → Known S y → Gate S (fun t => x t * y t)
  | inv {x : Ω → ℝ} : Known S x → (∀ t, x t ≠ 0) → Gate S (fun t => (x t)⁻¹)
  | sqrt {x : Ω → ℝ} : Known S x → (∀ t, 0 ≤ x t) → Gate S (fun t => √(x t))

private theorem Gate.mono (h : Gate S x) (hs : S ⊆ T) : Gate T x := by
  cases h with
  | add a b => exact .add (a.mono hs) (b.mono hs)
  | sub a b => exact .sub (a.mono hs) (b.mono hs)
  | mul a b => exact .mul (a.mono hs) (b.mono hs)
  | inv a b => exact .inv (a.mono hs) b
  | sqrt a b => exact .sqrt (a.mono hs) b

/-- At most `k` scalar operations, retaining intermediate results for reuse. -/
inductive Program : Bank Ω → ℕ → Bank Ω → Prop
  | idle (S : Bank Ω) (k : ℕ) : Program S k S
  | write {S : Bank Ω} {x : Ω → ℝ} : Gate S x → Program S 1 (insert x S)
  | seq {S T U : Bank Ω} {k l : ℕ} : Program S k T → Program T l U → Program S (k + l) U

theorem Program.incl (h : Program S k T) : S ⊆ T := by
  induction h with
  | idle => exact Set.Subset.rfl
  | write => exact Set.subset_insert _ _
  | seq _ _ ha hb => exact ha.trans hb

theorem Program.weaken (h : Program S k T) (hle : k ≤ l) : Program S l T := by
  simpa only [Nat.add_sub_of_le hle] using h.seq (Program.idle T (l - k))

theorem Program.enlarge (h : Program S k T) (hs : S ⊆ U) :
    ∃ V, Program U k V ∧ T ⊆ V := by
  induction h generalizing U with
  | idle => exact ⟨_, .idle _ _, hs⟩
  | write g => exact ⟨_, .write (g.mono hs), Set.insert_subset_insert hs⟩
  | seq _ _ ha hb =>
    obtain ⟨_, p, hp⟩ := ha hs
    obtain ⟨_, q, hq⟩ := hb hp
    exact ⟨_, p.seq q, hq⟩

private theorem Program.writes (h : Program S k T) :
    ∃ s : Finset (Ω → ℝ), s.card ≤ k ∧ ∀ x ∈ T, x ∉ S → x ∈ s := by
  classical
  induction h with
  | idle => exact ⟨∅, by simp, fun _ hx hn => (hn hx).elim⟩
  | @write S x g =>
    refine ⟨{x}, by simp, fun y hy hn => ?_⟩
    exact Finset.mem_singleton.mpr ((Set.mem_insert_iff.mp hy).resolve_right hn)
  | @seq S T U k l _ _ ha hb =>
    obtain ⟨s, hs, ha⟩ := ha
    obtain ⟨t, ht, hb⟩ := hb
    refine ⟨s ∪ t, (Finset.card_union_le _ _).trans (Nat.add_le_add hs ht), fun x hx hn => ?_⟩
    by_cases hm : x ∈ T
    · exact Finset.mem_union_left _ (ha x hm hn)
    · exact Finset.mem_union_right _ (hb x hx hm)

def Scalar (S : Bank Ω) (k : ℕ) (x : Ω → ℝ) : Prop := ∃ T, Program S k T ∧ Known T x

theorem Known.read (h : Known S x) : Scalar S 0 x := ⟨_, .idle _ _, h⟩

theorem Scalar.weaken (h : Scalar S k x) (hle : k ≤ l) : Scalar S l x := by
  obtain ⟨_, p, a⟩ := h
  exact ⟨_, p.weaken hle, a⟩

private theorem Scalar.binary (op : ℝ → ℝ → ℝ)
    (g : ∀ {R : Bank Ω} {a b}, Known R a → Known R b → Gate R (fun t => op (a t) (b t)))
    (hx : Scalar S k x) (hy : Scalar S l y) :
    Scalar S (k + l + 1) (fun t => op (x t) (y t)) := by
  obtain ⟨_, p, a⟩ := hx
  obtain ⟨_, q, b⟩ := hy
  obtain ⟨_, r, hr⟩ := q.enlarge p.incl
  exact ⟨_, (p.seq r).seq (.write (g (a.mono r.incl) (b.mono hr))),
    Or.inl (Set.mem_insert _ _)⟩

theorem Scalar.add (a : Scalar S k x) (b : Scalar S l y) :
    Scalar S (k + l + 1) (fun t => x t + y t) := binary (· + ·) Gate.add a b

theorem Scalar.sub (a : Scalar S k x) (b : Scalar S l y) :
    Scalar S (k + l + 1) (fun t => x t - y t) := binary (· - ·) Gate.sub a b

theorem Scalar.mul (a : Scalar S k x) (b : Scalar S l y) :
    Scalar S (k + l + 1) (fun t => x t * y t) := binary (· * ·) Gate.mul a b

theorem dot (a b : ι → Ω → ℝ) (ha : ∀ i, Known S (a i)) (hb : ∀ i, Known S (b i))
    (s : Finset ι) :
    Scalar S (2 * s.card - 1) (fun t => ∑ i ∈ s, a i t * b i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Known.const S 0).read
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi]
    simp only [Finset.sum_insert hi]
    have h := (ha i).read.mul (hb i).read
    by_cases he : s = ∅
    · subst s
      simpa using h
    · have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
      exact (h.add ih).weaken (by omega)

theorem tabulate [Fintype ι] (f : ι → Ω → ℝ) (h : ∀ i, Scalar S k (f i)) :
    ∃ T, Program S (Fintype.card ι * k) T ∧ ∀ i, Known T (f i) := by
  classical
  suffices ∀ s : Finset ι, ∃ T, Program S (s.card * k) T ∧ ∀ i ∈ s, Known T (f i) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨_, .idle _ _, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨_, p, hp⟩ := ih
    obtain ⟨_, q, hq⟩ := h i
    obtain ⟨_, r, hr⟩ := q.enlarge p.incl
    rw [Finset.card_insert_of_notMem hi, Nat.succ_mul]
    refine ⟨_, p.seq r, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hq.mono hr
    · exact (hp j hj).mono r.incl

def Entries (S : Bank Ω) (A : Ω → Matrix ι κ ℝ) : Prop :=
  ∀ i j, Known S (fun t => A t i j)

theorem Entries.mono {A : Ω → Matrix ι κ ℝ} (a : Entries S A) (hs : S ⊆ T) :
    Entries T A := fun i j => (a i j).mono hs

theorem Entries.transpose {A : Ω → Matrix ι κ ℝ} (a : Entries S A) :
    Entries S (fun t => (A t)ᵀ) := fun i j => a j i

theorem matrix [Fintype ι] [Fintype κ] (A : Ω → Matrix ι κ ℝ)
    (h : ∀ i j, Scalar S k (fun t => A t i j)) :
    ∃ T, Program S (Fintype.card ι * Fintype.card κ * k) T ∧ Entries T A := by
  obtain ⟨T, p, hp⟩ := tabulate (fun ij : ι × κ => fun t => A t ij.1 ij.2)
    (fun ij => h ij.1 ij.2)
  rw [Fintype.card_prod] at p
  exact ⟨_, p, fun i j => hp (i, j)⟩

/-- This is a circuit bound, not just a numerical growth predicate. Taking
`Ω` to be the pair of input matrices enforces uniformity in their entries. -/
def SquareProduct (n k : ℕ) : Prop :=
  ∀ ⦃Ω : Type⦄ ⦃S : Bank Ω⦄ ⦃A B : Ω → Sq (Fin n)⦄, Entries S A → Entries S B →
    ∃ T, Program S k T ∧ Entries T (fun t => A t * B t)

theorem dense (n : ℕ) : SquareProduct n (denseProduct n) := by
  intro Ω S A B ha hb
  have h := matrix (fun t => A t * B t) (fun i j =>
    dot (fun l t => A t i l) (fun l t => B t l j) (ha i) (fun l => hb l j) Finset.univ)
  simpa only [Finset.card_univ, Fintype.card_fin, denseProduct, sq] using h

/-- Even with arbitrary real constants, every entry of `2A` needs a new
register. In particular a zero tariff cannot implement multiplication. -/
theorem SquareProduct.lower {n : ℕ} (h : SquareProduct n k) : n ^ 2 ≤ k := by
  classical
  let entry := fun ij : Fin n × Fin n => fun A : Sq (Fin n) => A ij.1 ij.2
  let S := Set.range entry
  let out := fun ij : Fin n × Fin n => fun A : Sq (Fin n) => 2 * A ij.1 ij.2
  have ha : Entries S id := fun i j => Or.inl ⟨(i, j), rfl⟩
  have hb : Entries S (fun _ => (2 : ℝ) • (1 : Sq (Fin n))) := fun _ _ => Known.const _ _
  obtain ⟨T, p, hp⟩ := h ha hb
  obtain ⟨s, hs, hw⟩ := p.writes
  have hm (ij : Fin n × Fin n) : out ij ∈ s := by
    have h₀ : Known T (out ij) := by
      simpa only [id_eq, Matrix.mul_smul, mul_one, Matrix.smul_apply, smul_eq_mul, out] using
        hp ij.1 ij.2
    let A : Sq (Fin n) := Matrix.of fun _ _ => 1
    rcases h₀ with ht | ⟨c, hc⟩
    · apply hw _ ht
      rintro ⟨uv, he⟩
      have := congrFun he A
      norm_num [A, entry, out] at this
    · have h₁ := congrFun hc A
      have h₂ := congrFun hc 0
      norm_num [A, out] at h₁ h₂
      linarith
  have hi : Function.Injective out := by
    intro x y he
    by_contra hn
    have := congrFun he (Matrix.of fun i j => if (i, j) = y then (1 : ℝ) else 0)
    simp [out, hn] at this
  have hsub : Finset.univ.image out ⊆ s := Finset.image_subset_iff.mpr fun ij _ => hm ij
  simpa only [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, sq] using (Finset.card_le_card hsub).trans hs

private def padMatrix {n : ℕ} (e : ι ↪ Fin n) (f : κ ↪ Fin n) (A : Matrix ι κ ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (Function.extend e (fun i => Function.extend f (A i) 0) 0)

private theorem Entries.pad {n : ℕ} (e : ι ↪ Fin n) (f : κ ↪ Fin n)
    {A : Ω → Matrix ι κ ℝ} (ha : Entries S A) : Entries S (fun t => padMatrix e f (A t)) := by
  intro i j
  change Known S (fun t => Function.extend e (fun a => Function.extend f (A t a) 0) 0 i j)
  by_cases hi : ∃ a, e a = i
  · obtain ⟨a, rfl⟩ := hi
    simp only [e.injective.extend_apply]
    by_cases hj : ∃ b, f b = j
    · obtain ⟨b, rfl⟩ := hj
      simp only [f.injective.extend_apply]
      exact ha a b
    · simp only [Function.extend_apply' _ _ _ hj]
      exact Known.const _ _
  · simp only [Function.extend_apply' _ _ _ hi]
    exact Known.const _ _

/-- A padded product incurs exactly the square budget, including when the
inner index is empty. Padding, extraction and transposition are just wiring. -/
theorem SquareProduct.rect [Fintype ι] [Fintype κ] [Fintype τ] {n : ℕ}
    (h : SquareProduct n k) (hi : Fintype.card ι ≤ n) (hj : Fintype.card κ ≤ n)
    (hl : Fintype.card τ ≤ n) {A : Ω → Matrix ι κ ℝ} {B : Ω → Matrix κ τ ℝ}
    (ha : Entries S A) (hb : Entries S B) :
    ∃ T, Program S k T ∧ Entries T (fun t => A t * B t) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (hi.trans_eq (Fintype.card_fin n).symm)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (hj.trans_eq (Fintype.card_fin n).symm)
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (hl.trans_eq (Fintype.card_fin n).symm)
  obtain ⟨T, p, hp⟩ := h (ha.pad e f) (hb.pad f g)
  refine ⟨T, p, fun i j => ?_⟩
  have he : (fun t => (A t * B t) i j) =
      fun t => (padMatrix e f (A t) * padMatrix f g (B t)) (e i) (g j) := by
    funext t
    rw [mul_apply, mul_apply]
    apply Fintype.sum_of_injective f f.injective
    · intro l hne
      simp only [padMatrix, of_apply, Function.extend_apply' _ _ _ hne, Pi.zero_apply, mul_zero]
    · intro l
      simp only [padMatrix, of_apply, e.injective.extend_apply, f.injective.extend_apply,
        g.injective.extend_apply]
  rw [he]
  exact hp (e i) (g j)

end Circuit

private theorem product_exists (n : ℕ) : ∃ k, Circuit.SquareProduct n k :=
  ⟨denseProduct n, Circuit.dense n⟩

open Classical in
/-- Least gate budget over genuine real square-product circuits. -/
def productSize (n : ℕ) := Nat.find (product_exists n)

theorem productSize_spec (n : ℕ) : Circuit.SquareProduct n (productSize n) := by
  classical
  exact Nat.find_spec (product_exists n)

theorem productSize_le_dense (n : ℕ) : productSize n ≤ denseProduct n := by
  classical
  exact Nat.find_min' (product_exists n) (Circuit.dense n)

theorem productSize_lower (n : ℕ) : n ^ 2 ≤ productSize n := (productSize_spec n).lower

theorem productSize_bound : ProductBound productSize 3 := by
  refine IsBigO.trans (g := fun n => (denseProduct n : ℝ)) (IsBigO.of_bound' ?_) dense_product_bound
  filter_upwards with n
  simpa only [Real.norm_of_nonneg (Nat.cast_nonneg _)] using
    (Nat.cast_le (α := ℝ)).mpr (productSize_le_dense n)

namespace Circuit

open Matrix ScaledNewton

variable {Ω ι κ : Type} {S T : Bank Ω} {M : ℕ → ℕ} {n k : ℕ}

def Coords (S : Bank Ω) (v : Ω → ι → ℝ) : Prop := ∀ i, Known S (fun t => v t i)

theorem Coords.mono {v : Ω → ι → ℝ} (h : Coords S v) (hs : S ⊆ T) : Coords T v :=
  fun i => (h i).mono hs

structure Loaded (S : Bank Ω) (Z : Ω → Block ι) : Prop where
  X : Entries S (fun t => (Z t).X)
  z : Known S (fun t => (Z t).z)
  s : Known S (fun t => (Z t).s)

theorem Loaded.mono {Z : Ω → Block ι} (h : Loaded S Z) (hs : S ⊆ T) : Loaded T Z :=
  ⟨h.X.mono hs, h.z.mono hs, h.s.mono hs⟩

private theorem Entries.blocks {A : Ω → Sq ι} {B : Ω → Matrix ι κ ℝ} {D : Ω → Sq κ}
    (ha : Entries S A) (hb : Entries S B) (hd : Entries S D) :
    Entries S (fun t => fromBlocks (A t) (B t) 0 (D t)) := by
  rintro (i | i) (j | j)
  · exact ha i j
  · exact hb i j
  · exact Known.const S 0
  · exact hd i j

variable [Fintype ι] [Fintype κ]

theorem rectVec (hi : Fintype.card ι ≤ n) (hj : Fintype.card κ ≤ n)
    {A : Ω → Matrix ι κ ℝ} {b : Ω → κ → ℝ}
    (ha : Entries S A) (hb : Coords S b) :
    ∃ T, Program S (2 * n ^ 2) T ∧ Coords T (fun t => A t *ᵥ b t) := by
  obtain ⟨T, p, h⟩ := tabulate (fun i t => (A t *ᵥ b t) i) (fun i =>
    dot (fun j t => A t i j) (fun j t => b t j) (ha i) hb Finset.univ)
  rw [Finset.card_univ] at p
  refine ⟨T, p.weaken ?_, h⟩
  exact (Nat.mul_le_mul hi ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left 2 hj))).trans_eq (by ring)

theorem matvec (hn : Fintype.card ι ≤ n) {A : Ω → Sq ι} {b : Ω → ι → ℝ}
    (ha : Entries S A) (hb : Coords S b) :
    ∃ T, Program S (2 * n ^ 2) T ∧ Coords T (fun t => A t *ᵥ b t) :=
  rectVec hn hn ha hb

private theorem frob (hn : Fintype.card ι ≤ n) {A : Ω → Sq ι} (ha : Entries S A) :
    Scalar S (2 * n ^ 2) (fun t => frobSq (A t)) := by
  let f := fun ij : ι × ι => fun t => A t ij.2 ij.1
  have h := dot f f (fun ij => ha _ _) (fun ij => ha _ _) Finset.univ
  rw [Finset.card_univ, Fintype.card_prod] at h
  simp only [Fintype.sum_prod_type, f] at h
  simp only [frobSq_eq, sq]
  exact h.weaken ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hn hn)))

private theorem difference {A B : Ω → Matrix ι κ ℝ} (ha : Entries S A) (hb : Entries S B) :
    ∃ T, Program S (Fintype.card ι * Fintype.card κ) T ∧ Entries T (fun t => A t - B t) := by
  simpa only [Nat.mul_one] using matrix (k := 1) (fun t => A t - B t)
    (fun i j => (ha i j).read.sub (hb i j).read)

variable [DecidableEq ι] [DecidableEq κ]

private def FactorProgram (M : ℕ → ℕ) (S : Bank Ω) (k : ℕ) (A : Ω → Sq ι) : Prop :=
  ∃ T R U, Program S k T ∧ Entries T R ∧ Entries T U ∧ ∀ t,
    SchurRun M (A t) (R t) (U t) k ∧ (R t)ᵀ * R t = A t ∧ R t * U t = 1

private theorem factor_leaf (M : ℕ → ℕ) (hn : Fintype.card ι ≤ 1) {A : Ω → Sq ι}
    (ha : Entries S A) (hp : ∀ t, (A t).PosDef) : FactorProgram M S 3 A := by
  have := Fintype.card_le_one_iff_subsingleton.mp hn
  let R := fun t => diagonal fun i => √(A t i i)
  let U := fun t => diagonal fun i => (√(A t i i))⁻¹
  have hr (i j : ι) : Scalar S 1 (fun t => R t i j) := by
    simp only [R, Subsingleton.elim j i, diagonal_apply_eq]
    exact ⟨_, .write (.sqrt (ha i i) (fun t => (hp t).diag_pos.le)), Or.inl (Set.mem_insert _ _)⟩
  obtain ⟨T, p, hR⟩ := matrix R hr
  have hu (i j : ι) : Scalar T 1 (fun t => U t i j) := by
    simp only [U, Subsingleton.elim j i, diagonal_apply_eq]
    have h : Known T (fun t => √(A t i i)) := by simpa only [R, diagonal_apply_eq] using hR i i
    exact ⟨_, .write (.inv h (fun t => (Real.sqrt_pos.mpr (hp t).diag_pos).ne')),
      Or.inl (Set.mem_insert _ _)⟩
  obtain ⟨V, q, hU⟩ := matrix U hu
  have hc := Nat.mul_le_mul hn hn
  refine ⟨V, R, U, (p.seq q).weaken (by omega), hR.mono q.incl, hU,
    fun t => ⟨SchurRun.leaf _ hn, ?_, ?_⟩⟩
  · simp only [R, diagonal_transpose, diagonal_mul_diagonal]
    ext i j
    rw [Subsingleton.elim i j, diagonal_apply_eq, Real.mul_self_sqrt (hp t).diag_pos.le]
  · simp only [R, U, diagonal_mul_diagonal]
    ext i j
    rw [Subsingleton.elim i j, diagonal_apply_eq,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr (hp t).diag_pos).ne', one_apply_eq]

private theorem factor_split (hm : ∀ n, SquareProduct n (M n))
    {A : Ω → Sq ι} {B : Ω → Matrix ι κ ℝ} {D : Ω → Sq κ} {a b c : ℕ}
    (hl : Fintype.card ι ≤ b) (hr : Fintype.card κ ≤ b)
    (hp : ∀ t, (fromBlocks (A t) (B t) (B t)ᵀ (D t)).PosDef)
    (hb : Entries S B) (hd : Entries S D) (left : FactorProgram M S a A)
    (right : ∀ (T : Bank Ω) (P : Ω → Sq κ), Entries T P → (∀ t, (P t).PosDef) →
      FactorProgram M T c P) :
    FactorProgram M S (a + c + 4 * M b + 2 * b ^ 2)
      (fun t => fromBlocks (A t) (B t) (B t)ᵀ (D t)) := by
  obtain ⟨T, R, U, p, hR, hU, hf⟩ := left
  let L := fun t => (U t)ᵀ * B t
  have h := fun t => schur_combine (hp t) (hf t).2.1 (hf t).2.2
  obtain ⟨_, q, hL⟩ := (hm b).rect hl hl hr hU.transpose (hb.mono p.incl)
  obtain ⟨_, r, hG⟩ := (hm b).rect hr hl hr hL.transpose hL
  obtain ⟨_, s, hP⟩ := difference (hd.mono ((p.seq q).seq r).incl) hG
  obtain ⟨_, X, Y, u, hX, hY, hg⟩ := right _ _ hP (fun t => (h t).1)
  have before := ((q.seq r).seq s).seq u
  have between := (r.seq s).seq u
  obtain ⟨_, v, hUL⟩ := (hm b).rect hl hl hr (hU.mono before.incl) (hL.mono between.incl)
  obtain ⟨_, w, hULY⟩ := (hm b).rect hl hr hr hUL (hY.mono v.incl)
  obtain ⟨_, z, hN⟩ := difference (A := fun _ => (0 : Matrix ι κ ℝ))
    (fun _ _ => Known.const _ 0) hULY
  simp only [zero_sub] at hN
  let R' := fun t => fromBlocks (R t) (L t) 0 (X t)
  let U' := fun t => fromBlocks (U t) (-(U t * L t * Y t)) 0 (Y t)
  have after := (v.seq w).seq z
  have hh := (before.seq after).incl
  refine ⟨_, R', U', ((p.seq before).seq after).weaken ?_,
    (hR.mono hh).blocks (hL.mono (between.seq after).incl) (hX.mono after.incl),
    (hU.mono hh).blocks hN (hY.mono after.incl), fun t =>
      ⟨SchurRun.split _ hl hr (hf t).1 (hg t).1, (h t).2 _ _ (hg t).2.1 (hg t).2.2⟩⟩
  rw [sq]
  have := Nat.mul_le_mul hr hr
  have := Nat.mul_le_mul hl hr
  omega

/-- Replay the shape of a Schur trace on an arbitrary *family* of positive
definite matrices. Neither the split nor the program can depend on the
numerical input. Each split uses four actual padded product circuits. -/
private theorem compile_factor (hm : ∀ n, SquareProduct n (M n))
    {A R U : Sq ι} (p : SchurRun M A R U k) :
    ∀ (S : Bank Ω) (P : Ω → Sq ι), Entries S P → (∀ t, (P t).PosDef) →
      FactorProgram M S k P := by
  induction p with
  | leaf _ hn => exact fun _ _ => factor_leaf M hn
  | split _ hl hr _ _ il ir =>
    intro S P he hp
    let A := fun t => (P t).toBlocks₁₁
    let B := fun t => (P t).toBlocks₁₂
    let D := fun t => (P t).toBlocks₂₂
    have hb : Entries S B := fun i j => he (.inl i) (.inr j)
    have hd : Entries S D := fun i j => he (.inr i) (.inr j)
    have ha : Entries S A := fun i j => he (.inl i) (.inl j)
    have hs : (fun t => fromBlocks (A t) (B t) (B t)ᵀ (D t)) = P := by
      funext t
      have ht : (B t)ᵀ = (P t).toBlocks₂₁ := by
        ext i j
        exact Matrix.ext_iff.mpr (isHermitian_iff_isSymm.mp (hp t).isHermitian).eq
          (Sum.inr i) (Sum.inl j)
      rw [ht]
      exact fromBlocks_toBlocks _
    have h := il S A ha (fun t => (hp t).submatrix Sum.inl_injective)
    rw [← hs]
    exact factor_split hm hl hr (fun t => by rw [congrFun hs t]; exact hp t) hb hd h ir
  | reindex e _ ih =>
    intro S P he hp
    let Q := fun t => (P t).submatrix e.symm e.symm
    obtain ⟨T, R, U, r, hR, hU, h⟩ := ih S Q (fun i j => he _ _)
      (fun t => (hp t).submatrix e.symm.injective)
    refine ⟨T, fun t => (R t).submatrix e e, fun t => (U t).submatrix e e, r,
      fun i j => hR _ _, fun i j => hU _ _, fun t => ?_⟩
    have heq : (Q t).submatrix e e = P t := by simp [Q]
    obtain ⟨tr, hr, hu⟩ := h t
    refine ⟨heq ▸ SchurRun.reindex e tr, ?_, ?_⟩
    · rw [transpose_submatrix, submatrix_mul_equiv, hr, heq]
    · rw [submatrix_mul_equiv, hu, submatrix_one_equiv]

theorem factor (hm : ∀ n, SquareProduct n (M n)) (hn : Fintype.card ι ≤ n)
    {A : Ω → Sq ι} (ha : Entries S A) (hp : ∀ t, (A t).PosDef) :
    ∃ T R U, Program S (factOps M n) T ∧ Entries T R ∧ Entries T U ∧ ∀ t,
      SchurRun M (A t) (R t) (U t) (factOps M n) ∧
      (R t)ᵀ * R t = A t ∧ U t = (R t)⁻¹ ∧ (A t)⁻¹ = U t * (U t)ᵀ := by
  obtain ⟨_, _, tr, _⟩ := schur_factor M (A := (1 : Sq ι)) PosDef.one hn
  obtain ⟨T, R, U, p, hR, hU, h⟩ := compile_factor hm tr S A ha hp
  exact ⟨T, R, U, p, hR, hU, fun t =>
    ⟨(h t).1, (h t).2.1, factor_inverse (h t).2.1 (h t).2.2⟩⟩

theorem solve (hm : ∀ n, SquareProduct n (M n)) (hn : Fintype.card ι ≤ n)
    {A : Ω → Sq ι} {b : Ω → ι → ℝ} (ha : Entries S A) (hb : Coords S b)
    (hp : ∀ t, (A t).PosDef) :
    ∃ T, Program S (factOps M n + 4 * n ^ 2) T ∧ Coords T (fun t => (A t)⁻¹ *ᵥ b t) := by
  obtain ⟨_, _, U, p, _, hU, h⟩ := factor hm hn ha hp
  obtain ⟨_, q, hx⟩ := matvec hn hU.transpose (hb.mono p.incl)
  obtain ⟨_, r, hy⟩ := matvec hn (hU.mono q.incl) hx
  refine ⟨_, ((p.seq q).seq r).weaken (by omega), ?_⟩
  have he (t) : (A t)⁻¹ *ᵥ b t = U t *ᵥ (U t)ᵀ *ᵥ b t := by
    rw [(h t).2.2.2, mulVec_mulVec]
  simp_rw [he]
  exact hy

omit [Fintype ι] in
private theorem Coords.diag {v : Ω → ι → ℝ} (h : Coords S v) :
    Entries S (fun t => diagonal (v t)) := by
  intro i j
  by_cases hij : i = j
  · subst j
    simp only [diagonal_apply_eq]
    exact h i
  · simp only [diagonal_apply_ne _ hij]
    exact Known.const S 0

variable {V : Ω → Sq ι} {Z : Ω → Block ι} {μ : Ω → ℝ}

omit [DecidableEq ι] in
private theorem assemble (hm : SquareProduct n (M n)) (hn : Fintype.card (Option ι) ≤ n)
    (hv : Entries S V) (hz : Loaded S Z) (hμ : Known S μ) :
    ∃ T, Program S (4 * M n + 12 * n ^ 2) T ∧
      Entries T (fun t => newtonMatrix (V t) (Z t)) ∧
      Coords T (fun t => newtonRhs (V t) (Z t) (μ t)) ∧
      Entries T (fun t => (Z t).X * V t) ∧ Coords T (fun t => coeff (V t)) := by
  have hi : Fintype.card ι ≤ n := by rw [Fintype.card_option] at hn; omega
  obtain ⟨_, p, hY⟩ := hm.rect hi hi hi hz.X hv
  obtain ⟨_, q, hP⟩ := hm.rect hi hi hi (hv.transpose.mono p.incl) hY
  obtain ⟨_, r, hG⟩ := hm.rect hi hi hi (hY.transpose.mono q.incl) (hY.mono q.incl)
  obtain ⟨_, s, hC⟩ := hm.rect hi hi hi (hv.transpose.mono ((p.seq q).seq r).incl)
    (hv.mono ((p.seq q).seq r).incl)
  have first := ((p.seq q).seq r).seq s
  obtain ⟨U, u, hF⟩ := frob hi (hz.X.mono first.incl)
  have hZ := hz.mono (first.seq u).incl
  have hc : Coords U (fun t => coeff (V t)) := by
    rintro (_ | i)
    · exact Known.const U (Fintype.card ι + (1 : ℝ))
    · exact (hC i i).mono u.incl
  have hcore (i j : Option ι) : Scalar U 2 (fun t => core (V t) (Z t) i j) := by
    cases i <;> cases j
    · simp only [core, of_apply, sq]
      exact hF.read.add (hZ.s.read.mul hZ.s.read)
    · rename_i j
      exact ((hG j j).mono (s.seq u).incl).read.weaken (by decide)
    · rename_i i
      exact ((hG i i).mono (s.seq u).incl).read.weaken (by decide)
    · rename_i i j
      have x := ((hP i j).mono ((r.seq s).seq u).incl).read
      simp only [core, of_apply, Matrix.mul_assoc, sq]
      exact (x.mul x).weaken (by decide)
  have hH (i j) : Scalar U 6 (fun t => newtonMatrix (V t) (Z t) i j) := by
    simp only [newtonMatrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, sq, vecMulVec_apply]
    exact (hcore i j).add ((hZ.z.read.mul hZ.z.read).mul ((hc i).read.mul (hc j).read))
  obtain ⟨W, v, hH'⟩ := matrix (fun t => newtonMatrix (V t) (Z t)) hH
  have hb (i) : Scalar W 4 (fun t => newtonRhs (V t) (Z t) (μ t) i) := by
    have a := (hμ.mono ((first.seq u).seq v).incl).read
    have z := (hZ.z.mono v.incl).read
    simp only [newtonRhs, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sq]
    exact (Known.const _ (rhs i)).read.add ((a.mul (z.mul z)).mul ((hc i).mono v.incl).read)
  obtain ⟨_, w, hb'⟩ := tabulate (fun i t => newtonRhs (V t) (Z t) (μ t) i) hb
  refine ⟨_, (((first.seq u).seq v).seq w).weaken ?_, hH'.mono w.incl, hb',
    hY.mono (((((q.seq r).seq s).seq u).seq v).seq w).incl, hc.mono (v.seq w).incl⟩
  have hs : Fintype.card (Option ι) * Fintype.card (Option ι) ≤ n ^ 2 :=
    (Nat.mul_le_mul hn hn).trans_eq (sq n).symm
  have : n ≤ n ^ 2 := Nat.le_self_pow (by decide) _
  omega

private theorem update (hm : SquareProduct n (M n)) (hn : Fintype.card (Option ι) ≤ n)
    (hz : Loaded S Z) (hμ : Known S μ) (hY : Entries S (fun t => (Z t).X * V t))
    (hc : Coords S (fun t => coeff (V t))) {v : Ω → Option ι → ℝ} (hv : Coords S v) :
    ∃ T, Program S (3 * M n + 15 * n ^ 2) T ∧
      Loaded T (fun t => updateFrom (V t) (Z t) (μ t) (v t)) := by
  have hi : Fintype.card ι ≤ n := by rw [Fintype.card_option] at hn; omega
  have hd : Coords S (fun t => v t ∘ some) := fun i => hv (some i)
  obtain ⟨_, p, hD⟩ := hm.rect hi hi hi hY hd.diag
  obtain ⟨_, q, hB⟩ := hm.rect hi hi hi hD (hY.transpose.mono p.incl)
  have hX := hz.X.mono (p.seq q).incl
  obtain ⟨U, r, hXX⟩ := hm.rect hi hi hi hX hX
  have first := (p.seq q).seq r
  have hZ := hz.mono first.incl
  have hq := hv.mono first.incl
  let F := fun t => updateFrom (V t) (Z t) (μ t) (v t)
  have hA (i j) : Scalar U 4 (fun t => (F t).X i j) := by
    have x := (hZ.X i j).read
    simp only [F, updateFrom, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact x.add (x.sub (((hB i j).mono r.incl).read.add ((hq none).read.mul (hXX i j).read)))
  have hz' : Scalar U (2 * n + 5) (fun t => (F t).z) := by
    have d := dot (fun i t => v t i) (fun i t => coeff (V t) i) hq (hc.mono first.incl) Finset.univ
    rw [Finset.card_univ] at d
    have z := hZ.z.read
    simp only [F, updateFrom, sq]
    exact (z.add (z.sub ((z.mul z).mul ((hμ.mono first.incl).read.sub d)))).weaken (by omega)
  have hs' : Scalar U 4 (fun t => (F t).s) := by
    have s := hZ.s.read
    simp only [F, updateFrom, sq]
    exact s.add (s.sub ((s.mul s).mul (hq none).read))
  obtain ⟨_, a, ha⟩ := matrix (fun t => (F t).X) hA
  obtain ⟨_, b, hb⟩ := hz'
  obtain ⟨_, c, hsc⟩ := hs'
  obtain ⟨_, d, hbd⟩ := b.enlarge a.incl
  obtain ⟨_, e, hce⟩ := c.enlarge (a.seq d).incl
  refine ⟨_, (first.seq ((a.seq d).seq e)).weaken ?_, ha.mono (d.seq e).incl,
    (hb.mono hbd).mono e.incl, hsc.mono hce⟩
  have hs : Fintype.card ι * Fintype.card ι ≤ n ^ 2 := (Nat.mul_le_mul hi hi).trans_eq (sq n).symm
  have h1 : 1 ≤ n := le_trans Fintype.card_pos hn
  have : n ≤ n ^ 2 := Nat.le_self_pow (by decide) _
  omega

private theorem advance (hm : ∀ n, SquareProduct n (M n)) (hn : Fintype.card (Option ι) ≤ n)
    (hv : Entries S V) (hz : Loaded S Z) (hμ : Known S μ)
    (hV : ∀ t, IsUnit (V t)) (hZ : ∀ t, Positive (Z t)) :
    ∃ T, Program S (7 * M n + 31 * n ^ 2 + factOps M n) T ∧
      Entries T (fun t => newtonMatrix (V t) (Z t)) ∧
      Coords T (fun t => newtonRhs (V t) (Z t) (μ t)) ∧
      Coords T (fun t => multiplier (V t) (Z t) (μ t)) ∧
      Loaded T (fun t => newtonStep (V t) (Z t) (μ t)) := by
  obtain ⟨_, p, hH, hb, hY, hc⟩ := assemble (hm n) hn hv hz hμ
  obtain ⟨_, q, hq⟩ := solve hm hn hH hb
    (fun t => newtonMatrix_posDef (hV t) (hZ t).1 (hZ t).2.2.ne')
  have hi := (p.seq q).incl
  obtain ⟨_, r, hu⟩ := update (hm n) hn (hz.mono hi) (hμ.mono hi)
    (hY.mono q.incl) (hc.mono q.incl) (v := fun t => multiplier (V t) (Z t) (μ t)) hq
  refine ⟨_, ((p.seq q).seq r).weaken (by omega), hH.mono (q.seq r).incl,
    hb.mono (q.seq r).incl, hq.mono r.incl, ?_⟩
  simp_rw [fun t => updateFrom_eq (V := V t) (μ t) (hZ t).1] at hu
  exact hu

/-- One scalar program builds (4), solves it, and produces the actual
Newton iterate. The only dimension required is that of the bordered system. -/
theorem newton (hm : ∀ n, SquareProduct n (M n)) (hn : Fintype.card (Option ι) ≤ n)
    (hv : Entries S V) (hz : Loaded S Z) (hμ : Known S μ)
    (hV : ∀ t, IsUnit (V t)) (hZ : ∀ t, Positive (Z t)) :
    ∃ T, Program S (stepOps M n + factOps M n) T ∧
      Entries T (fun t => newtonMatrix (V t) (Z t)) ∧
      Coords T (fun t => newtonRhs (V t) (Z t) (μ t)) ∧
      Coords T (fun t => multiplier (V t) (Z t) (μ t)) ∧
      Loaded T (fun t => newtonStep (V t) (Z t) (μ t)) := by
  obtain ⟨T, p, h⟩ := advance hm hn hv hz hμ hV hZ
  exact ⟨T, p.weaken (by unfold stepOps; omega), h⟩

private theorem start (hm : ∀ n, SquareProduct n (M n)) (hn : Fintype.card (Option ι) ≤ n)
    (hv : Entries S V) (hV : ∀ t, IsUnit (V t)) :
    ∃ T, Program S (seedOps M n + factOps M n) T ∧
      Known T (fun t => frobSq (seed (V t))) ∧ Loaded T (fun t => path (V t) 0) := by
  have hi : Fintype.card ι ≤ n := by rw [Fintype.card_option] at hn; omega
  obtain ⟨T, p, hG⟩ := (hm n).rect hi hi hi hv.transpose hv
  have h (i j) : Scalar T 1 (fun t => initialGram (V t) i j) :=
    (hG i j).read.mul (hG i j).read
  obtain ⟨_, q, hA⟩ := matrix (fun t => initialGram (V t)) h
  obtain ⟨_, r, hq⟩ := solve hm hi hA (b := fun _ => 1) (fun _ => Known.const _ 1)
    (fun t => initialGram_posDef (hV t))
  have hV' := hv.mono ((p.seq q).seq r).incl
  obtain ⟨_, s, hD⟩ := (hm n).rect hi hi hi hV' hq.diag
  obtain ⟨U, u, hB⟩ := (hm n).rect hi hi hi hD (hV'.transpose.mono s.incl)
  let W := fun t => seed (V t)
  have hw : Entries U W := hB
  have ht := dot (fun i t => W t i i) (fun _ _ => 1) (fun i => hw i i)
    (fun _ => Known.const U 1) Finset.univ
  simp only [mul_one, Finset.card_univ] at ht
  have ht' : Scalar U (2 * Fintype.card ι - 1) (fun t => (W t).trace) := ht
  obtain ⟨_, a, hf⟩ := frob hi hw
  obtain ⟨_, b, hs⟩ := (Known.const U (4 + startShift ι)).read.sub ht'
  obtain ⟨_, c, hbc⟩ := b.enlarge a.incl
  have hX (i j) : Scalar U 1 (fun t => (startPoint (W t)).X i j) :=
    (hw i j).read.add (Known.const U ((startShift ι • (1 : Sq ι)) i j)).read
  obtain ⟨_, d, hx⟩ := matrix (fun t => (startPoint (W t)).X) hX
  obtain ⟨_, e, hde⟩ := d.enlarge (a.seq c).incl
  have plan := ((((p.seq q).seq r).seq s).seq u).seq ((a.seq c).seq e)
  refine ⟨_, plan.weaken ?_, hf.mono (c.seq e).incl, ?_⟩
  · have h1 : 1 ≤ n := le_trans Fintype.card_pos hn
    have hs : Fintype.card ι * Fintype.card ι ≤ n ^ 2 :=
      (Nat.mul_le_mul hi hi).trans_eq (sq n).symm
    have : n ≤ n ^ 2 := Nat.le_self_pow (by decide) _
    unfold seedOps
    omega
  · simp only [path]
    exact ⟨hx.mono hde, Known.const _ (startShift ι), (hs.mono hbc).mono e.incl⟩

/-- The seed test is computed even for a rejected seed. For every longer
prefix, all earlier `z` tests are available without rerunning the path. -/
theorem path_program (hm : ∀ n, SquareProduct n (M n)) (hn : Fintype.card (Option ι) ≤ n)
    (hv : Entries S V) (hV : ∀ t, IsUnit (V t)) (j : ℕ)
    (hf : 0 < j → ∀ t, PassesSeed (V t)) :
    ∃ T, Program S (seedOps M n + factOps M n + j * (stepOps M n + factOps M n)) T ∧
      Known T (fun t => frobSq (seed (V t))) ∧ ∀ i ≤ j, Loaded T (fun t => path (V t) i) := by
  induction j with
  | zero =>
    obtain ⟨T, p, h, h₀⟩ := start hm hn hv hV
    rw [zero_mul, add_zero]
    exact ⟨T, p, h, fun i hi => Nat.eq_zero_of_le_zero hi ▸ h₀⟩
  | succ j ih =>
    have h := hf (by omega)
    obtain ⟨_, p, hseed, prev⟩ := ih (fun _ => h)
    obtain ⟨_, q, _, _, _, hnext⟩ := newton hm hn (hv.mono p.incl) (prev j le_rfl)
      (Known.const _ (pathWeight ι (j + 1))) hV (fun t => (path_centered (hV t) (h t) j).1)
    rw [Nat.succ_mul, ← add_assoc]
    refine ⟨_, p.seq q, hseed.mono q.incl, fun i hi => ?_⟩
    rcases hi.eq_or_lt with rfl | hi
    · simpa only [path] using hnext
    · exact (prev _ (by omega)).mono q.incl

end Circuit

/-! ### Cost of the intermediate spectral list -/

def cutoff (n : ℕ) : ℕ := max 4 ⌈(log n) ^ (1 / 10 : ℝ)⌉₊

def listExponent (j : ℕ) : ℝ :=
  (j : ℝ) ^ 2 * log j + (j : ℝ) ^ 8 * log j

def candidates (C n : ℕ) : ℝ := exp (C * listExponent (cutoff n))

private theorem cutoff_bound {n : ℕ} (h : 1 ≤ log n) :
    (cutoff n : ℝ) ≤ 4 * (log n) ^ (1 / 10 : ℝ) := by
  have h1 := Real.one_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 10)
  have h2 := Nat.ceil_lt_add_one (by positivity : 0 ≤ (log n) ^ (1 / 10 : ℝ))
  unfold cutoff
  rw [Nat.cast_max]
  norm_num
  constructor <;> linarith

private theorem listExponent_bound {j : ℕ} (hj : 1 ≤ (j : ℝ)) :
    listExponent j ≤ 4 * (j : ℝ) ^ (17 / 2 : ℝ) := by
  have h1 := Real.log_natCast_nonneg j
  have h2 := Real.log_natCast_le_rpow_div j (by norm_num : (0 : ℝ) < 1 / 2)
  have h3 : (j : ℝ) ^ 2 ≤ (j : ℝ) ^ 8 := pow_le_pow_right₀ hj (by decide)
  unfold listExponent
  rw [← add_mul]
  calc
    _ ≤ ((j : ℝ) ^ 8 + (j : ℝ) ^ 8) * ((j : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) := by gcongr
    _ = _ := by
      rw [show (17 / 2 : ℝ) = 8 + 1 / 2 by norm_num, Real.rpow_add (by linarith)]
      norm_num
      ring

/-- The particular cutoff `J` in Section 1 makes the candidate count
subpolynomial, including the `J^8 log J` term. -/
theorem candidates_le (C : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, candidates C n ≤ (n : ℝ) ^ δ := by
  let D := (C : ℝ) * 4 * (4 : ℝ) ^ (17 / 2 : ℝ)
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 20)).comp log_tendsto
  filter_upwards [eventually_log, eventually_gt_atTop 0, ht.eventually
    (eventually_ge_atTop (D / δ))] with n hl hn h
  have hd : D ≤ (log n) ^ (3 / 20 : ℝ) * δ := (div_le_iff₀ hδ).mp h
  have hj : 1 ≤ (cutoff n : ℝ) := Nat.one_le_cast.mpr
    ((show 1 ≤ 4 by decide).trans (le_max_left _ _))
  rw [candidates, Real.rpow_def_of_pos (by positivity), Real.exp_le_exp]
  calc
    _ ≤ (C : ℝ) * (4 * (cutoff n : ℝ) ^ (17 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left (listExponent_bound hj) (by positivity)
    _ ≤ (C : ℝ) * (4 * (4 * log n ^ (1 / 10 : ℝ)) ^ (17 / 2 : ℝ)) := by
      gcongr
      exact cutoff_bound hl
    _ = D * log n ^ (17 / 20 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity)]
      unfold D
      ring_nf
    _ ≤ (log n ^ (3 / 20 : ℝ) * δ) * log n ^ (17 / 20 : ℝ) := by gcongr
    _ = _ := by
      rw [mul_right_comm, ← Real.rpow_add (by positivity)]
      norm_num

theorem candidates_isBigO (C : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    candidates C =O[atTop] (fun n => (n : ℝ) ^ δ) := by
  refine IsBigO.of_bound' ?_
  filter_upwards [candidates_le C hδ] with n hn
  rw [Real.norm_of_nonneg (by unfold candidates; positivity), Real.norm_of_nonneg (by positivity)]
  exact hn

theorem absorb_log (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (fun n : ℕ => log n ^ k) =O[atTop] (fun n => (n : ℝ) ^ δ) := by
  simpa only [Function.comp_def, Real.rpow_natCast] using
    ((isLittleO_log_rpow_rpow_atTop k hδ).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))).isBigO

private theorem polylog_bound (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (fun n => logFactor n ^ k) =O[atTop] (fun n => (n : ℝ) ^ δ) :=
  (logFactor_bound.pow k).trans (absorb_log k hδ)

/-- In kernel units: candidates times polylogarithmically many rounds,
each charged a logarithm for products and a polylogarithm for scalar work. -/
def spectralUnits (C k n : ℕ) : ℝ :=
  candidates C n * (logFactor n ^ k * (logFactor n + logFactor n ^ k))

theorem spectralUnits_bound (C k : ℕ) :
    spectralUnits C k =O[atTop] (fun n => √(n : ℝ)) := by
  have h₁ := candidates_isBigO C (by norm_num : (0 : ℝ) < 1 / 4)
  have h₂ := polylog_bound k (by norm_num : (0 : ℝ) < 1 / 8)
  have h₃ := logFactor_bound.trans (by
    simpa only [pow_one] using absorb_log 1 (by norm_num : (0 : ℝ) < 1 / 8))
  refine (h₁.mul (h₂.mul (h₃.add h₂))).trans_eventuallyEq ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity), Real.sqrt_eq_rpow]
  norm_num

/-! ### Full operation count -/

def sweepUnits (n : ℕ) : ℝ := 1 + 2 * (Nat.clog 2 (Nat.clog 2 n) : ℝ)

section Squaring

open Matrix ScaledNewton

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Products used after forming the inverse of the tall matrix's Gram. -/
inductive PowerRun (A : Sq ι) : Sq ι → ℕ → Prop
  | one : PowerRun A 1 0
  | input : PowerRun A A 0
  | square {X t} : PowerRun A X t → PowerRun A (X * X) (t + 1)
  | next {X t} : PowerRun A X t → PowerRun A (X * A) (t + 1)

private theorem power_run (A : Sq ι) {k j : ℕ} (h : k ≤ 2 ^ j) :
    ∃ t ≤ 2 * j, PowerRun A (A ^ k) t := by
  induction j generalizing k with
  | zero =>
    rw [pow_zero] at h
    interval_cases k
    · exact ⟨0, le_rfl, by rw [pow_zero]; exact PowerRun.one⟩
    · exact ⟨0, le_rfl, by rw [pow_one]; exact PowerRun.input⟩
  | succ j ih =>
    rw [pow_succ] at h
    obtain ⟨t, ht, hp⟩ := ih (k := k / 2) (by omega)
    by_cases he : k % 2 = 0
    · refine ⟨t + 1, by omega, ?_⟩
      rw [show k = k / 2 * 2 by omega, pow_mul, sq]
      exact hp.square
    · refine ⟨t + 1 + 1, by omega, ?_⟩
      rw [show k = k / 2 * 2 + 1 by omega, pow_succ, pow_mul, sq]
      exact hp.square.next

theorem sweep_power (G : Sq ι) (n : ℕ) :
    ∃ t, PowerRun G⁻¹ (G⁻¹ ^ Nat.clog 2 n) t ∧ 1 + (t : ℝ) ≤ sweepUnits n := by
  obtain ⟨t, ht, h⟩ := power_run G⁻¹ (Nat.le_pow_clog (by decide : 1 < 2) (Nat.clog 2 n))
  exact ⟨t, h, add_le_add_right (by exact_mod_cast ht) _⟩

variable {n p : ℕ}

/-- For every rank, an arbitrary inner inverse `H` of `G²` yields the
canonical least-squares map `G Hᵀ Bᵀ`. Its range lies in the row space,
and its normal equations follow from `ker G² = ker B`. -/
theorem all_rank_center (B : Tail.Mat n p) (H : Tail.Mat p p)
    (h : let G := Bᵀ * B; (G * G) * H * (G * G) = G * G) :
    let G := Bᵀ * B
    let F := G * Hᵀ
    let P := 1 - F * G
    (∀ y, Tail.leastSquares B.toEuclideanLin y = F.toEuclideanLin (Bᵀ.toEuclideanLin y)) ∧
      (∀ i, Tail.kernelColumn B i = P.toEuclideanLin (EuclideanSpace.single i 1)) ∧
      (P = 0 ↔ Function.Injective B.toEuclideanLin) ∧
      (Function.Injective B.toEuclideanLin → F = G⁻¹) := by
  intro G F P
  let E := 1 - H * (G * G)
  have hs : Gᵀ = G := by simp [G]
  have he : (G * G) * E = 0 := by
    change (G * G) * H * (G * G) = G * G at h
    rw [show E = _ from rfl, Matrix.mul_sub, mul_one, ← Matrix.mul_assoc _ H, h, sub_self]
  have hge : G * E = 0 := (conjTranspose_mul_self_mul_eq_zero G E).mp
    (by rw [conjTranspose_eq_transpose_of_trivial, hs, he])
  have hbe : B * E = 0 := (conjTranspose_mul_self_mul_eq_zero B E).mp
    (by rw [conjTranspose_eq_transpose_of_trivial]; exact hge)
  have hnormal : G * F * Bᵀ = Bᵀ := by
    have ht := congrArg Matrix.transpose hbe
    rw [transpose_mul, transpose_zero, show E = _ from rfl, transpose_sub, transpose_one,
      transpose_mul, transpose_mul, hs, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at ht
    rw [show F = _ from rfl, ← Matrix.mul_assoc]
    exact ht.symm
  have hc (y : Tail.Vec n) :
      Tail.leastSquares B.toEuclideanLin y = F.toEuclideanLin (Bᵀ.toEuclideanLin y) := by
    rw [Tail.leastSquares_eq_iff, LinearMap.orthogonal_ker, LinearMap.orthogonal_range,
      LinearMap.mem_ker, LinearMap.mem_range, ← toEuclideanLin_conjTranspose_eq_adjoint,
      conjTranspose_eq_transpose_of_trivial]
    refine ⟨⟨B.toEuclideanLin (Hᵀ.toEuclideanLin (Bᵀ.toEuclideanLin y)), ?_⟩, ?_⟩
    · simp only [F, G, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
    · rw [map_sub, sub_eq_zero]
      simpa only [G, toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply] using
        congrArg (fun A : Tail.Mat p n => A.toEuclideanLin y) hnormal.symm
  have hk (i : Fin p) : Tail.kernelColumn B i = P.toEuclideanLin (EuclideanSpace.single i 1) := by
    simp only [Tail.kernelColumn, hc, P, G, toEuclideanLin, map_sub, toLpLin_one, toLpLin_mul_same,
      LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
  have hu (hi : Function.Injective B.toEuclideanLin) : F * G = 1 := by
    apply (Tail.gram_unit B hi).mul_left_cancel
    change G * (F * G) = G * 1
    rw [← Matrix.mul_assoc, mul_one]
    change G * F * (Bᵀ * B) = G
    rw [← Matrix.mul_assoc _ Bᵀ, hnormal]
  refine ⟨hc, hk, ⟨fun hz => (Tail.all_kernelColumn_zero B).mp fun i => ?_,
    fun hi => sub_eq_zero.mpr (hu hi).symm⟩, fun hi => (Matrix.inv_eq_left_inv (hu hi)).symm⟩
  rw [hk, hz, map_zero, LinearMap.zero_apply]

private theorem longest (hp : 2 ≤ p) (v : Fin p → Tail.Vec p) :
    ∃ i, ∀ j, ‖v j‖ ≤ ‖v i‖ := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖v j‖)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  exact ⟨i, fun j => hi j (Finset.mem_univ _)⟩

private def columns (A : Tail.Mat p p) (i : Fin p) :=
  A.toEuclideanLin (EuclideanSpace.single i 1)

private def lineList (hp : 2 ≤ p) (z : Tail.Vec p) (A : Tail.Mat p p) :=
  Tail.signSweep z (columns A (longest hp (columns A)).choose)

private theorem terminal_eq (B : Tail.Mat n p) (y : Tail.Vec n) (hp : 2 ≤ p) (hn : p ≤ n)
    (H : Tail.Mat p p) (h : let G := Bᵀ * B; (G * G) * H * (G * G) = G * G) :
    let G := Bᵀ * B
    let F := G * Hᵀ
    let P := 1 - F * G
    Tail.terminalList B y = lineList hp (F.toEuclideanLin (Bᵀ.toEuclideanLin y))
      (if P = 0 then F ^ Nat.clog 2 n else P) := by
  classical
  intro G F P
  obtain ⟨hc, hk, hz, hu⟩ := all_rank_center B H h
  rw [Tail.terminalList, dite_eq_left hp, hc]
  unfold Tail.sweepDirection
  dsimp only
  let scan := fun v : Fin p → Tail.Vec p => Tail.signSweep (F.toEuclideanLin (Bᵀ.toEuclideanLin y))
    (v (longest hp v).choose)
  by_cases hi : Function.Injective B.toEuclideanLin
  · rw [ite_eq_left hi, ite_eq_left (hz.mpr hi)]
    exact congrArg scan (show Tail.powerColumn B (Nat.clog 2 (max n p)) =
      columns (F ^ Nat.clog 2 n) by
        rw [max_eq_left hn, show F = (Bᵀ * B)⁻¹ from hu hi]; rfl)
  · rw [ite_eq_right hi, ite_eq_right (mt hz.mp hi)]
    exact congrArg scan (funext hk)

/-- The same largest-column rule as in the detector. On a singular
input, no spectral decomposition or pseudoinverse oracle is needed. -/
theorem terminal_trace (M : ℕ → ℕ) (B : Tail.Mat n p) (y : Tail.Vec n)
    (hp : 2 ≤ p) (hn : p ≤ n) :
    let G := Bᵀ * B
    ∃ H t, InnerRun M (G * G) H (2 * factOps M n) ∧
      let F := G * Hᵀ
      let P := 1 - F * G
      let D := if P = 0 then F ^ Nat.clog 2 n else P
      let v := fun i => D.toEuclideanLin (EuclideanSpace.single i 1)
      PowerRun F (F ^ Nat.clog 2 n) t ∧ t ≤ 2 * Nat.clog 2 (Nat.clog 2 n) ∧
      ∃ i, (∀ j, ‖v j‖ ≤ ‖v i‖) ∧ Tail.terminalList B y =
        Tail.signSweep (F.toEuclideanLin (Bᵀ.toEuclideanLin y)) (v i) := by
  classical
  intro G
  have hg : (G * G).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial, show Gᵀ = G by simp [G]] using
      posSemidef_conjTranspose_mul_self G
  obtain ⟨H, hh, h⟩ := inner_dyadic M (Nat.clog 2 n) _ hg
    (by rw [Fintype.card_fin]; exact hn.trans (Nat.le_pow_clog (by decide) _))
  let F := G * Hᵀ
  let P := 1 - F * G
  obtain ⟨t, ht, hpow⟩ := power_run F (Nat.le_pow_clog (by decide : 1 < 2) (Nat.clog 2 n))
  exact ⟨H, t, hh, hpow, ht, _,
    (longest hp (columns (if P = 0 then F ^ Nat.clog 2 n else P))).choose_spec, terminal_eq B y hp hn H h⟩

end Squaring

/-- `G`, `G²`, the generalized solve, `F`, the projector, dyadic powering,
and one batched product to score the sweep. The quadratic allowance covers
the rank test, vectors, crossings, signs, and reductions over the columns. -/
def sweepOps (M : ℕ → ℕ) (n : ℕ) : ℕ :=
  2 * factOps M n + (5 + 2 * Nat.clog 2 (Nat.clog 2 n)) * M n + 40 * n ^ 2

theorem sweepOps_le (M : ℕ → ℕ) (n : ℕ) :
    (sweepOps M n : ℝ) ≤ 40 * kernel M n * sweepUnits n := by
  unfold sweepOps kernel sweepUnits factOps
  push_cast
  have ht := Nat.cast_nonneg (α := ℝ) (Nat.clog 2 (Nat.clog 2 n))
  have hf := Nat.cast_nonneg (α := ℝ) (schurCost M (Nat.clog 2 n))
  have hm := Nat.cast_nonneg (α := ℝ) (M n)
  linarith only [hm, hf, mul_nonneg ht hm, mul_nonneg ht hf, mul_nonneg ht (sq_nonneg (n : ℝ))]

open BitFirst in
/-- Score the whole completed list of a single sweep by one padded
product, not one full matrix-vector multiplication per candidate. -/
theorem sweep_scores {n p : ℕ} (hn : p < n) (B : Tail.Mat n p) (y : Tail.Vec n)
    (complete : Word p → Word n) (z : Observation n) (ρ : ℝ) :
    let S := Tail.terminalList B y
    let A := Matrix.of (physical ρ z.1)
    let X := Matrix.of fun i (q : S) => signVal (complete q.val i)
    Fintype.card S ≤ n ∧ ∀ q : S,
      cost ρ z (complete q.val) = ∑ i, (z.2 i - (A * X) i q) ^ 2 := by
  intro S A X
  refine ⟨by rw [Fintype.card_coe]; exact (Tail.card_terminalList B y).trans hn, fun q => ?_⟩
  rw [cost_eq_leastSquares]
  rfl

/-- One setup per call, plus the capped path and terminal line sweeps.
The separate constant covers the extreme branch, with no path. -/
def pinUnits (n : ℕ) : ℝ :=
  (calls n : ℝ) * (1 + (steps n : ℝ)) + 2 ^ buckets n * sweepUnits n + 1

def preliminary (n : ℕ) : ℝ := (n : ℝ) ^ 2 * logFactor n

/-- Fixed multiplicative constants per phase are suppressed. The constant
kernel charge includes the preliminary QR, the capped tree (at most `8n`
visits at linear cost), and the final Gram matrix and neighbor comparisons. -/
def fullWork (M : ℕ → ℕ) (C k n : ℕ) : ℝ :=
  preliminary n + kernel M n * (9 + 8 * pinUnits n + spectralUnits C k n)

private theorem sweepUnits_bound : sweepUnits =O[atTop] (fun n => log n) := by
  refine IsBigO.trans (g := logFactor) (IsBigO.of_bound 2 ?_) logFactor_bound
  filter_upwards with n
  have ht : Nat.clog 2 (Nat.clog 2 n) ≤ Nat.clog 2 n :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide : 1 < 2)).le
  have hc : (Nat.clog 2 (Nat.clog 2 n) : ℝ) ≤ Nat.clog 2 n := by exact_mod_cast ht
  unfold sweepUnits logFactor
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  linarith

def unitRate (n : ℕ) : ℝ := √(n : ℝ) * log n ^ 2

private theorem constant_units : (fun _ : ℕ => (1 : ℝ)) =O[atTop] unitRate := by
  refine IsBigO.of_bound' ?_
  filter_upwards [eventually_log, eventually_ge_atTop 1] with n hl hn
  unfold unitRate
  rw [norm_one, Real.norm_of_nonneg (by positivity)]
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hn))
    (one_le_pow₀ hl)

theorem pinUnits_bound : pinUnits =O[atTop] unitRate := by
  have hpath : (fun n => (calls n : ℝ) * (1 + (steps n : ℝ))) =O[atTop] unitRate :=
    (calls_isBigO.mul steps_isBigO).congr_right fun n => by unfold unitRate; ring
  have hsweep : (fun n => (2 : ℝ) ^ buckets n * sweepUnits n) =O[atTop] unitRate := by
    refine (bucket_isBigO.mul sweepUnits_bound).trans (IsBigO.of_bound' ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    unfold unitRate
    rw [← sq, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hn))
  exact (hpath.add hsweep).add constant_units

theorem preliminary_bound :
    preliminary =O[atTop] (fun n : ℕ => (n : ℝ) ^ 2 * log n) :=
  (isBigO_refl (fun n : ℕ => (n : ℝ) ^ 2) atTop).mul logFactor_bound

theorem full_work_bound (C k : ℕ) {M : ℕ → ℕ} {a : ℝ} (ha : 2 ≤ a)
    (hm : ProductBound M a) :
    fullWork M C k =O[atTop] (fun n => (n : ℝ) ^ (a + 1 / 2) * log n ^ 2) := by
  have hs : spectralUnits C k =O[atTop] unitRate := by
    refine (spectralUnits_bound C k).trans (IsBigO.of_bound' ?_)
    filter_upwards [eventually_log] with n hn
    unfold unitRate
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact le_mul_of_one_le_right (Real.sqrt_nonneg _) (one_le_pow₀ hn)
  have h9 : (fun _ : ℕ => (9 : ℝ)) =O[atTop] unitRate := by
    simpa only [mul_one] using constant_units.const_mul_left 9
  have hu := (h9.add (pinUnits_bound.const_mul_left 8)).add hs
  have hp : preliminary =O[atTop] (fun n => (n : ℝ) ^ (a + 1 / 2) * log n ^ 2) := by
    refine preliminary_bound.trans (IsBigO.of_bound' ?_)
    filter_upwards [eventually_log, eventually_ge_atTop 1] with n hl hn
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (square_le_power (by linarith) (Nat.one_le_cast.mpr hn))
      (by nlinarith) (by linarith) (by positivity)
  refine hp.add (((kernel_bound ha hm).mul hu).trans_eventuallyEq ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold unitRate
  rw [Real.rpow_add (by positivity), Real.sqrt_eq_rpow, mul_assoc]

theorem absorb_log_sq {f : ℕ → ℝ} {a δ : ℝ} (hδ : 0 < δ)
    (hf : f =O[atTop] (fun n => (n : ℝ) ^ a * log n ^ 2)) :
    f =O[atTop] (fun n => (n : ℝ) ^ (a + δ)) := by
  refine hf.trans (((isBigO_refl _ _).mul (absorb_log 2 hδ)).trans_eventuallyEq ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.rpow_add (by positivity)]

/-- Half the exponent allowance pays for multiplication and half absorbs
the two logarithms. No particular matrix multiplication exponent is assumed. -/
theorem generic_work (C k : ℕ) {M : ℕ → ℕ} {w ε : ℝ} (hw : 2 ≤ w) (hε : 0 < ε)
    (hm : ProductBound M (w + ε / 2)) :
    fullWork M C k =O[atTop] (fun n => (n : ℝ) ^ (w + 1 / 2 + ε)) := by
  have h := absorb_log_sq (half_pos hε) (full_work_bound C k (by linarith) hm)
  rwa [show w + ε / 2 + 1 / 2 + ε / 2 = w + 1 / 2 + ε by ring] at h

theorem fast_work (C k : ℕ) {M : ℕ → ℕ} {ε : ℝ} (hε : 0 < ε)
    (hm : ProductBound M (9 / 4 + ε / 2)) :
    fullWork M C k =O[atTop] (fun n => (n : ℝ) ^ (11 / 4 + ε)) := by
  simpa only [show (9 / 4 + 1 / 2 : ℝ) = 11 / 4 by norm_num] using
    generic_work C k (by norm_num) hε hm

theorem classical_work (C k : ℕ) {M : ℕ → ℕ}
    (hm : ProductBound M (2.371339 + 0.000061 / 2)) :
    fullWork M C k =O[atTop] (fun n => (n : ℝ) ^ (2.8714 : ℝ)) := by
  simpa only [show (2.371339 + 1 / 2 + 0.000061 : ℝ) = 2.8714 by norm_num] using
    generic_work C k (by norm_num) (by norm_num : (0 : ℝ) < 0.000061) hm

theorem dense_work (C k : ℕ) :
    fullWork denseProduct C k =O[atTop] (fun n => (n : ℝ) ^ (7 / 2 : ℝ) * log n ^ 2) := by
  have h := full_work_bound C k (by norm_num) dense_product_bound
  rwa [show (3 + 1 / 2 : ℝ) = 7 / 2 by norm_num] at h

theorem generic_subcubic (C k : ℕ) {M : ℕ → ℕ} {w ε : ℝ} (hw : 2 ≤ w)
    (hε : 0 < ε) (hε' : w + 1 / 2 + ε < 3) (hm : ProductBound M (w + ε / 2)) :
    fullWork M C k =o[atTop] (fun n => (n : ℝ) ^ 3) := by
  refine (generic_work C k hw hε hm).trans_isLittleO (isLittleO_iff.mpr fun c hc => ?_)
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hε')).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop (1 / c)), eventually_gt_atTop 0]
    with n ht' hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have h : 1 ≤ (n : ℝ) ^ (3 - (w + 1 / 2 + ε)) * c := (div_le_iff₀ hc).mp ht'
  refine (le_mul_of_one_le_right (by positivity : 0 ≤ (n : ℝ) ^ (w + 1 / 2 + ε)) h).trans_eq ?_
  rw [← mul_assoc, ← Real.rpow_add (by positivity),
    show w + 1 / 2 + ε + (3 - (w + 1 / 2 + ε)) = 3 by ring, mul_comm]
  norm_num

theorem fast_subcubic (C k : ℕ) {M : ℕ → ℕ} {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 4)
    (hm : ProductBound M (9 / 4 + ε / 2)) :
    fullWork M C k =o[atTop] (fun n => (n : ℝ) ^ 3) :=
  generic_subcubic C k (by norm_num) hε (by linarith) hm

/-! ### Transferring the count to paths of different lengths -/

structure PinRun (n : ℕ) where
  budget : ℕ
  budget_le : budget ≤ n
  trials : ℕ
  run : TrialRun budget (8 * Nat.clog 2 n + 1) trials
  iterations : Fin trials → ℕ
  guard : ∀ i j, j < iterations i → weight n j ≤ 2 * ((n : ℝ) - 2) * n
  selections : ℕ
  selections_le : selections ≤ 2 ^ buckets n

variable {n C k : ℕ}

def PinRun.units (p : PinRun n) : ℝ :=
  (∑ i, (1 + (p.iterations i : ℝ))) + p.selections * sweepUnits n + 1

theorem PinRun.le_cap (p : PinRun n) (hn : 3 ≤ n) : p.units ≤ pinUnits n := by
  have hi (i : Fin p.trials) : p.iterations i ≤ steps n := by
    cases he : p.iterations i with
    | zero => omega
    | succ j => exact steps_bound hn (p.guard i j (by omega))
  have ht : (p.trials : ℝ) ≤ calls n := by exact_mod_cast calls_bound p.budget_le p.run
  have hs : (p.selections : ℝ) ≤ 2 ^ buckets n := by exact_mod_cast p.selections_le
  have hsum : (∑ i, (1 + (p.iterations i : ℝ))) ≤ (calls n : ℝ) * (1 + (steps n : ℝ)) := by
    calc
      _ ≤ ∑ _ : Fin p.trials, (1 + (steps n : ℝ)) := by
        exact Finset.sum_le_sum fun i _ => add_le_add_right (Nat.cast_le.mpr (hi i)) _
      _ = (p.trials : ℝ) * (1 + (steps n : ℝ)) := by simp [mul_add]
      _ ≤ _ := by gcongr
  have hsw : 0 ≤ sweepUnits n := by unfold sweepUnits; positivity
  unfold PinRun.units pinUnits
  gcongr

section ShiftedBranch

open Matrix ScaledNewton Tail.Shifted

variable {p : ℕ}

private theorem pinned_weights (hd : p + 3 = n) (j : ℕ) :
    pathWeight (Option (Fin p)) j = weight n j ∧
      weightLimit p = 2 * ((n : ℝ) - 2) * n := by
  have hc : (Fintype.card (Option (Fin p)) : ℝ) = n - 2 := by
    rw [← hd, Fintype.card_option, Fintype.card_fin]
    push_cast
    ring
  have hv : barrier (Option (Fin p)) = n := by rw [barrier, hc]; ring
  rw [pathWeight, increment, startShift, weightLimit, hv, hc]
  exact ⟨rfl, rfl⟩

/-- The returned column needs only two matvecs after the final solve. -/
theorem reply_column (R : Tail.Lift p) (Z : Block (Option (Fin p))) :
    Tail.estimate (whiten R⁻¹ (Z.X - Z.z • 1)) =
      (R⁻¹ *ᵥ (Z.X - Z.z • 1) *ᵥ (R⁻¹)ᵀ.col none) ∘ some := by
  rw [← col_mul_eq_mulVec_col, ← col_mul_eq_mulVec_col, ← Matrix.mul_assoc]
  rfl

/-- Link an actual call, including the first stopping index and the rounded
word (or rejection), to the charged factorization and Newton solves. -/
theorem shifted_call_trace (M : ℕ → ℕ) (hn : 3 ≤ n) (B : Tail.Mat n (n - 3))
    (y : Tail.Vec n) (ρ : ℝ) (a : Word (n - 3)) (i : ℕ) (hk : 0 < k) :
    let P := trialGram B (fun l => y l) (Tail.signs a) (radius n ρ i) k
    let c := call B y ρ a k i hk
    ∃ R, TrialTrace M n P R c.2.val ∧ c.1 = reply R c.2.val ∧ c.2.val ≤ steps n := by
  classical
  intro P c
  have hp : P.PosDef := trialGram_posDef _ _ _ (by exact_mod_cast hk)
  obtain ⟨R, j, ht⟩ := trial_trace M hn hp
  let S := (factor_of_posDef hp).choose
  have hs : IsUnit S ∧ Sᵀ * S = P := (factor_of_posDef hp).choose_spec
  have he := factor_path_eq hs.1 (ht.gram.trans hs.2.symm)
  have hh (l : ℕ) : Halt (frame R) l ↔ halt (frame S) l := by
    obtain ⟨hw, hc⟩ := pinned_weights (show n - 3 + 3 = n by omega) l
    rw [Halt, PassesSeed, halt, (he l).1, (he l).2.1, hw, hc]
  have hj : c.2.val = j := by
    change Nat.find (halt_exists (frame S)) = j
    refine le_antisymm (Nat.find_min' _ ((hh j).mp ht.halt)) (le_of_not_gt fun h => ?_)
    exact ht.before _ h ((hh _).mpr (Nat.find_spec _))
  have hc : c.1 = reply S c.2.val := rfl
  rw [hc, hj]
  refine ⟨R, ht, ?_, ht.count hn⟩
  obtain ⟨hf, hz, hm⟩ := he j
  rw [hz] at hm
  simp only [reply, hf, hz, hm]

namespace Circuit

variable {Ω : Type} {S : Bank Ω} {M : ℕ → ℕ}

/-- On each side of a comparison only the existing registers are inherited. -/
def restrict (S : Bank Ω) (P : Ω → Prop) : Bank (Subtype P) :=
  {f | ∃ g ∈ S, f = fun t => g t.val}

theorem Known.restrict {x : Ω → ℝ} (h : Known S x) (P : Ω → Prop) :
    Known (restrict S P) (fun t => x t.val) := by
  rcases h with h | ⟨c, rfl⟩
  · exact Or.inl ⟨_, h, rfl⟩
  · exact Known.const _ _

theorem Entries.restrict {ι κ : Type} {A : Ω → Matrix ι κ ℝ} (h : Entries S A) (P : Ω → Prop) :
    Entries (restrict S P) (fun t => A t.val) := fun i j => (h i j).restrict P

theorem Coords.restrict {ι : Type} {v : Ω → ι → ℝ} (h : Coords S v) (P : Ω → Prop) :
    Coords (restrict S P) (fun t => v t.val) := fun i => (h i).restrict P

theorem Loaded.restrict {ι : Type} {Z : Ω → Block ι} (h : Loaded S Z) (P : Ω → Prop) :
    Loaded (restrict S P) (fun t => Z t.val) :=
  ⟨h.X.restrict P, h.z.restrict P, h.s.restrict P⟩

/-- A finite comparison tree with straight-line segments. The budget is
pointwise; the tree may branch only on comparisons of available registers.
The final word readout charges one comparison with zero per coordinate.
`activate` charges one elementary function per coordinate in the training
branch; this operation is not part of the square multiplication model.
`dispatch` composes trees at the finite output labels of the first tree. -/
inductive Decision : (α : Type) → {Ω : Type} → Bank Ω → (Ω → α) → (Ω → ℕ) → Prop
  | ret {Ω α : Type} {S : Bank Ω} {f : Ω → α} {c : Ω → ℕ}
      (a : α) (h : ∀ t, f t = a) : Decision α S f c
  | read {Ω α : Type} {S : Bank Ω} {f : Ω → α} {c : Ω → ℕ} {p : ℕ} {v : Ω → Fin p → ℝ}
      (hv : Coords S v) (g : Word p → α) (h : ∀ t, f t = g (Tail.rounding (v t)))
      (hc : ∀ t, p ≤ c t) : Decision α S f c
  | seq {Ω α : Type} {S T : Bank Ω} {f : Ω → α} {c : Ω → ℕ} {k : ℕ}
      (prog : Program S k T) (hc : ∀ t, k ≤ c t)
      (rest : Decision α T f (fun t => c t - k)) : Decision α S f c
  | activate {Ω α : Type} {S : Bank Ω} {f : Ω → α} {c : Ω → ℕ} {p : ℕ} {v : Ω → Fin p → ℝ}
      (hv : Coords S v) (hc : ∀ t, p ≤ c t)
      (rest : Decision α (S ∪ Set.range (fun i t => Real.tanh (v t i))) f
        (fun t => c t - p)) : Decision α S f c
  | test {Ω α : Type} {S : Bank Ω} {f : Ω → α} {c : Ω → ℕ} {x y : Ω → ℝ}
      (hx : Known S x) (hy : Known S y) (hc : ∀ t, 1 ≤ c t)
      (yes : Decision α (restrict S (fun t => x t ≤ y t))
        (fun t => f t.val) (fun t => c t.val - 1))
      (no : Decision α (restrict S (fun t => ¬x t ≤ y t))
        (fun t => f t.val) (fun t => c t.val - 1)) : Decision α S f c
  | dispatch {Ω α β : Type} [Fintype β] {S : Bank Ω} {f : Ω → α} {c d : Ω → ℕ} {g : Ω → β × ℕ}
      (first : Decision _ S g d) (hc : ∀ t, d t ≤ c t)
      (rest : ∀ b, Decision α (restrict S (fun t => (g t).1 = b))
        (fun t => f t.val) (fun t => c t.val - d t.val)) : Decision α S f c

private theorem append {m : ℕ} {B : Ω → Tail.Mat m p} {y : Ω → Fin m → ℝ}
    (hb : Entries S B) (hy : Coords S y) :
    ∃ T, Program S m T ∧ Entries T (fun t => appendMinus (B t) (y t)) := by
  have h (i) : Scalar S 1 (fun t => -y t i) := by
    simpa only [zero_sub] using (Known.const S 0).read.sub (hy i).read
  obtain ⟨T, q, hq⟩ := tabulate (fun i t => -y t i) h
  rw [Fintype.card_fin, Nat.mul_one] at q
  refine ⟨T, q, ?_⟩
  rintro i (_ | j)
  · exact hq i
  · exact (hb i j).mono q.incl

private theorem gram (hm : SquareProduct n (M n)) (hd : p + 3 = n)
    {B : Ω → Tail.Mat n p} {y : Ω → Fin n → ℝ} {a : Ω → Fin p → ℝ}
    (hb : Entries S B) (hy : Coords S y) (ha : Coords S a) (r k : ℝ) :
    ∃ T, Program S (2 * M n + 5 * n ^ 2) T ∧
      Entries T (fun t => trialGram (B t) (y t) (a t) r k) := by
  have hi : Fintype.card (Option (Fin p)) ≤ n := by simp; omega
  obtain ⟨_, b, hB⟩ := append hb hy
  obtain ⟨_, d, hD⟩ := append (B := fun _ => (1 : Sq (Fin p)))
    (fun _ _ => Known.const _ _) (ha.mono b.incl)
  have hC := hB.mono d.incl
  obtain ⟨_, u, hU⟩ := hm.rect hi (Fintype.card_fin n).le hi hC.transpose hC
  obtain ⟨T, v, hV⟩ := hm.rect hi (show Fintype.card (Fin p) ≤ n by simp; omega) hi
    (hD.transpose.mono u.incl) (hD.mono u.incl)
  let e : Option (Fin p) → ℝ := Pi.single none 1
  have h (i j) : Scalar T 4 (fun t => trialGram (B t) (y t) (a t) r k i j) :=
    (((Known.const T (r ^ 2)⁻¹).read.mul ((hU i j).mono v.incl).read).add
      ((Known.const T (4 * k)⁻¹).read.mul (hV i j).read)).add
        (Known.const T (vecMulVec e e i j)).read
  obtain ⟨_, w, hw⟩ := matrix (fun t => trialGram (B t) (y t) (a t) r k) h
  refine ⟨_, ((((b.seq d).seq u).seq v).seq w).weaken ?_, hw⟩
  have hs := (Nat.mul_le_mul hi hi).trans_eq (sq n).symm
  have : 2 * n ≤ n ^ 2 := by nlinarith
  omega

private def index (R : Tail.Lift p) := (stop (frame R)).val

private def result (R : Tail.Lift p) := (reply R (index R), index R)

private theorem index_le {R : Tail.Lift p} {i : ℕ} (h : halt (frame R) i) : index R ≤ i := by
  classical
  exact Nat.find_min' (halt_exists (frame R)) h

private theorem index_bound (hd : p + 3 = n) (R : Tail.Lift p) : index R ≤ steps n := by
  obtain ⟨i, hi, _, hw⟩ := first_crossing (show 3 ≤ n by omega)
  obtain ⟨he, hl⟩ := pinned_weights hd i
  exact (index_le (R := R) (Or.inr (Or.inr (by rw [he, hl]; exact hw)))).trans hi

private theorem result_eq {R V : Tail.Lift p} (hv : IsUnit V) (he : Rᵀ * R = Vᵀ * V) :
    result R = result V := by
  have h := factor_path_eq hv he
  have hh (i) : halt (frame R) i ↔ halt (frame V) i := by
    rw [halt, halt, (h i).1, (h i).2.1]
  have hi : index R = index V := le_antisymm
    (index_le ((hh _).mpr (stop_spec _))) (index_le ((hh _).mp (stop_spec _)))
  obtain ⟨hf, hz, hm⟩ := h (index V)
  rw [hz] at hm
  simp only [result, hi, reply, hf, hz, hm]

private theorem column (hd : p + 3 = n) {R : Ω → Tail.Lift p}
    {Z : Ω → Block (Option (Fin p))} (hu : Entries S (fun t => (R t)⁻¹)) (hz : Loaded S Z) :
    ∃ T, Program S (5 * n ^ 2) T ∧ Coords T (fun t =>
      Tail.estimate (whiten (R t)⁻¹ ((Z t).X - (Z t).z • 1))) := by
  have hi : Fintype.card (Option (Fin p)) ≤ n := by simp; omega
  have he : Entries S (fun t => (Z t).z • (1 : Tail.Lift p)) := by
    intro i j
    by_cases h : i = j
    · subst j
      simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one]
      exact hz.z
    · simp only [Matrix.smul_apply, one_apply_ne h, smul_zero]
      exact Known.const _ _
  obtain ⟨_, a, ha⟩ := difference hz.X he
  obtain ⟨_, b, hb⟩ := matvec hi ha (b := fun t => ((R t)⁻¹)ᵀ.col none)
    (fun i => (hu none i).mono a.incl)
  obtain ⟨_, c, hc⟩ := matvec hi (hu.mono (a.seq b).incl) hb
  refine ⟨_, ((a.seq b).seq c).weaken ?_, ?_⟩
  · have := (Nat.mul_le_mul hi hi).trans_eq (sq n).symm
    omega
  · simp_rw [reply_column]
    exact fun i => hc (some i)

private theorem hit (hd : p + 3 = n) {R : Ω → Tail.Lift p} {cost : Ω → ℕ} {i : ℕ}
    (hu : Entries S (fun t => (R t)⁻¹)) (hz : Loaded S (fun t => path (frame (R t)) i))
    (hf : ∀ t, PassesSeed (frame (R t))) (hi : ∀ t, i ≤ index (R t))
    (ha : ∀ t, (path (frame (R t)) i).z ≤ shiftCap (Option (Fin p)))
    (hc : ∀ t, 5 * n ^ 2 + p ≤ cost t) :
    Decision _ S (fun t => result (R t)) cost := by
  obtain ⟨_, q, hq⟩ := column hd hu hz
  refine .seq q (fun t => by have := hc t; omega) (.read hq (fun x => (some x, i)) ?_
    (fun t => by have := hc t; omega))
  intro t
  have h : index (R t) = i := le_antisymm (index_le (.inr (.inl (ha t)))) (hi t)
  simp only [result, h, reply]
  rw [ite_eq_left]
  exact ⟨hf t, ha t⟩

private theorem walk (hm : ∀ n, SquareProduct n (M n)) (hd : p + 3 = n)
    {R : Ω → Tail.Lift p} {cost : Ω → ℕ} (fuel i : ℕ)
    (hu : Entries S (fun t => (R t)⁻¹)) (hz : Loaded S (fun t => path (frame (R t)) i))
    (hr : ∀ t, IsUnit (R t)) (hf : ∀ t, PassesSeed (frame (R t)))
    (hi : ∀ t, i ≤ index (R t)) (hupp : ∀ t, index (R t) < i + fuel)
    (hc : ∀ t, 6 * n ^ 2 + (index (R t) - i) * (stepOps M n + factOps M n) ≤ cost t) :
    Decision _ S (fun t => result (R t)) cost := by
  have hs : p + 1 ≤ n ^ 2 := by nlinarith
  induction fuel generalizing Ω i with
  | zero =>
    exact .ret (none, 0) fun t => by have := hi t; have := hupp t; omega
  | succ fuel ih =>
    let P := fun t => (path (frame (R t)) i).z ≤ shiftCap (Option (Fin p))
    refine .test hz.z (Known.const S (shiftCap (Option (Fin p))))
      (fun t => by have := hc t; omega) ?_ ?_
    · exact hit hd (R := fun t : Subtype P => R t.val) (hu.restrict P) (hz.restrict P)
        (fun t => hf t.val) (fun t => hi t.val) (fun t => t.property)
        (fun t => by have := hc t.val; omega)
    let Q := fun t => ¬P t
    by_cases hw : weightLimit p < pathWeight (Option (Fin p)) i
    · refine .ret (none, i) fun t => ?_
      have h : index (R t.val) = i := le_antisymm (index_le (.inr (.inr hw))) (hi t.val)
      simp only [result, h, reply]
      rw [ite_eq_right]
      exact fun a => t.property a.2
    have hnext (t : Subtype Q) : i + 1 ≤ index (R t.val) := by
      refine (hi t.val).lt_of_ne fun he => ?_
      have hh : halt (frame (R t.val)) i := he.symm ▸ stop_spec (frame (R t.val))
      exact hh.elim (fun h => h (hf t.val)) (fun h => h.elim t.property hw)
    have hc' (t : Subtype Q) :
        6 * n ^ 2 + (index (R t.val) - (i + 1)) * (stepOps M n + factOps M n) +
          (stepOps M n + factOps M n) ≤ cost t.val := by
      rw [add_assoc, ← Nat.succ_mul, show (index (R t.val) - (i + 1)).succ =
        index (R t.val) - i by have := hnext t; omega]
      exact hc _
    have hn : Fintype.card (Option (Option (Fin p))) ≤ n := by simp; omega
    have hV (t : Subtype Q) := frame_isUnit (hr t.val)
    obtain ⟨_, q, _, _, _, hq⟩ := advance hm hn (V := fun t : Subtype Q => frame (R t.val))
      (hu.restrict Q).transpose (hz.restrict Q)
      (Known.const _ (pathWeight (Option (Fin p)) (i + 1))) hV
      (fun t => (path_centered (hV t) (hf t.val) i).1)
    refine .seq q (fun t => by have := hc' t; unfold stepOps at this; omega) ?_
    refine ih (i := i + 1) (R := fun t : Subtype Q => R t.val)
      ((hu.restrict Q).mono q.incl) ?_ (fun t => hr t.val) (fun t => hf t.val) hnext
      (fun t => by have := hupp t.val; omega) ?_
    · simpa only [path] using hq
    · intro t
      have h := hc' t
      unfold stepOps at h ⊢
      omega

/-- Uniform comparison tree for the actual adaptive trial. Both output
components and the pointwise gate budget use the detector's first stop,
including immediate rejection. The inputs may vary jointly and arbitrarily. -/
theorem call_program (hm : ∀ n, SquareProduct n (M n)) (hd : p + 3 = n)
    {B : Ω → Tail.Mat n p} {y : Ω → Tail.Vec n} {a : Ω → Word p}
    (hb : Entries S B) (hy : Coords S (fun t i => y t i)) (ha : Coords S (fun t => Tail.signs (a t)))
    (ρ : ℝ) (i : ℕ) (hk : 0 < k) :
    let out := fun t => call (B t) (y t) ρ (a t) k i hk
    Decision _ S (fun t => ((out t).1, (out t).2.val)) (fun t => trialOps M n (out t).2.val) := by
  intro out
  let P := fun t => trialGram (B t) (fun l => y t l) (Tail.signs (a t)) (radius n ρ i) k
  have hp (t) : (P t).PosDef := trialGram_posDef _ _ _ (by exact_mod_cast hk)
  have hn : Fintype.card (Option (Option (Fin p))) ≤ n := by simp; omega
  obtain ⟨_, u, hP⟩ := gram (hm n) hd hb hy ha (radius n ρ i) k
  obtain ⟨T, R, U, v, _, hU, hR⟩ := factor hm
    (show Fintype.card (Option (Fin p)) ≤ n by simp; omega) hP hp
  have hr (t) := isUnit_of_factor (hp t) (hR t).2.1
  have he : (fun t => ((out t).1, (out t).2.val)) = fun t => result (R t) := by
    funext t
    have h := (factor_of_posDef (hp t)).choose_spec
    exact (result_eq h.1 ((hR t).2.1.trans h.2.symm)).symm
  have he' (t) : (out t).2.val = index (R t) := congrArg Prod.snd (congrFun he t)
  rw [he]
  simp_rw [he']
  have hu : Entries T (fun t => (R t)⁻¹) := by
    rw [← show U = fun t => (R t)⁻¹ from funext fun t => (hR t).2.2.1]
    exact hU
  obtain ⟨_, w, hf, hz⟩ := start hm hn (V := fun t => frame (R t)) hu.transpose
    (fun t => frame_isUnit (hr t))
  have hs : 1 ≤ n ^ 2 := by nlinarith
  refine .seq ((u.seq v).seq w) (fun t => by unfold trialOps gramOps; omega) ?_
  refine .test hf (Known.const _ ((301 / 100) ^ 2)) (fun t => by unfold trialOps gramOps; omega) ?_ ?_
  · let A := fun t => PassesSeed (frame (R t))
    refine walk hm hd (R := fun t : Subtype A => R t.val) (steps n + 1) 0
      ((hu.mono w.incl).restrict A) (hz.restrict A) (fun t => hr t.val) (fun t => t.property)
      (fun _ => Nat.zero_le _) (fun t => by have := index_bound hd (R t.val); omega) ?_
    intro t
    simp only [trialOps, gramOps, Nat.sub_zero]
    omega
  · refine .ret (none, 0) fun t => ?_
    have h : index (R t.val) = 0 := Nat.eq_zero_of_le_zero (index_le (.inl t.property))
    simp only [result, h, reply]
    rw [ite_eq_right]
    exact fun a => t.property a.1

def trialSum (M : ℕ → ℕ) (n : ℕ) (js : List (Iterations p)) : ℕ :=
  ((js.map Subtype.val).map (trialOps M n)).sum

/-- Composition over the two counters, branching only on the computed
reply. The charge is the sum over the actual list of stopping indices. -/
theorem run_program (hm : ∀ n, SquareProduct n (M n)) (hd : p + 3 = n)
    {B : Ω → Tail.Mat n p} {y : Ω → Tail.Vec n}
    (hb : Entries S B) (hy : Coords S (fun t i => y t i))
    (ρ : ℝ) (fuel : ℕ) (a : Word p) (k i : ℕ) :
    Decision _ S (fun t => (run (B t) (y t) ρ fuel a k i).1)
      (fun t => trialSum M n (run (B t) (y t) ρ fuel a k i).2) := by
  induction fuel generalizing Ω a k i with
  | zero => exact .ret a (fun _ => rfl)
  | succ fuel ih =>
    by_cases h : Tail.smallBucketCount n / 4 < k ∧ i ≤ radiusCap n
    · have hk : 0 < k := by omega
      refine .dispatch (call_program hm hd (y := y) (a := fun _ => a) hb hy
        (fun _ => Known.const _ _) ρ i hk) ?_ ?_
      · intro t
        simp only [run, dite_eq_left h, trialSum, List.map_cons, List.sum_cons]
        exact Nat.le_add_right _ _
      · intro w
        let P := fun t => (call (B t) (y t) ρ a k i hk).1 = w
        have he (t : Subtype P) : (call (B t.val) (y t.val) ρ a k i hk).1 = w := t.property
        have nextRun := ih (B := fun t : Subtype P => B t.val) (y := fun t => y t.val)
          (hb.restrict P) (fun j => (hy j).restrict P)
        cases w with
        | none =>
          simp only [run, dite_eq_left h, he, trialSum, List.map_cons, List.sum_cons,
            Nat.add_sub_cancel_left]
          exact nextRun a k (i + 1)
        | some b =>
          simp only [run, dite_eq_left h, he, trialSum, List.map_cons, List.sum_cons,
            Nat.add_sub_cancel_left]
          exact nextRun b (k / 2) i
    · exact .ret a fun t => by rw [run, dite_eq_right h]

end Circuit

private theorem shifted_trials (B : Tail.Mat n p) (y : Tail.Vec n) (ρ : ℝ)
    (f : ℕ) (a : Word p) (k j : ℕ) :
    TrialRun k (radiusCap n + 1 - j) (run B y ρ f a k j).2.length := by
  induction f generalizing a k j with
  | zero => exact TrialRun.stop _ _
  | succ f ih =>
    rw [run]
    split
    · rename_i h
      have he : radiusCap n + 1 - j = radiusCap n - j + 1 := by omega
      have hk : 1 < k := by unfold Tail.smallBucketCount at h; omega
      dsimp only
      cases (call B y ρ a k j (by omega)).1 with
      | none =>
        rw [he]
        have hnext := ih a k (j + 1)
        rw [show radiusCap n + 1 - (j + 1) = radiusCap n - j by omega] at hnext
        exact TrialRun.reject hnext
      | some b =>
        have hnext := ih b (k / 2) j
        rw [he] at hnext ⊢
        exact TrialRun.accept hk hnext
    · exact TrialRun.stop _ _

/-- The empty selection is unused. Its slot pays for the full-channel
sweep, which the branch performs in addition to the bucket sweeps. -/
theorem all_sweeps_le (n : ℕ) : (Tail.selections (buckets n)).card + 1 ≤ 2 ^ buckets n := by
  have h : Tail.selections (buckets n) ⊂ Finset.univ := by
    refine (Finset.ssubset_iff_of_subset (Finset.subset_univ _)).mpr
      ⟨∅, Finset.mem_univ _, ?_⟩
    simp only [Tail.selections, Finset.mem_powersetCard, Finset.card_empty]
    unfold buckets
    omega
  simpa using Finset.card_lt_card h

/-- The list and the path lengths come from the same two-counter execution. -/
def shiftedBranch (hd : p + 3 = n) (B : Tail.Mat n p) (y : Tail.Vec n) (ρ : ℝ) (a : Word p) :
    Finset (Word p) × PinRun n :=
  let r := run B y ρ (calls n) a p 0
  (Tail.terminalList B y ∪ Tail.bucketList B y r.1 (partition p n),
   { budget := p
     budget_le := by omega
     trials := r.2.length
     run := shifted_trials B y ρ (calls n) a p 0
     iterations := fun i => (r.2.get i).val
     guard := fun i j hj => by
       obtain ⟨hw, hc⟩ := pinned_weights hd j
       rw [← hw, ← hc]
       exact (r.2.get i).property j hj
     selections := (Tail.selections (buckets n)).card + 1
     selections_le := all_sweeps_le n })

theorem shiftedBranch_spec (hd : p + 3 = n) (B : Tail.Mat n p) (y : Tail.Vec n)
    (ρ : ℝ) (a : Word p) :
    let out := shiftedBranch hd B y ρ a
    out.1 = branch B y ρ a ∧
      List.ofFn out.2.iterations = (run B y ρ (calls n) a p 0).2.map Subtype.val ∧
      out.2.units ≤ pinUnits n := by
  refine ⟨rfl, ?_, PinRun.le_cap _ (by omega)⟩
  exact List.ofFn_getElem_eq_map (run B y ρ (calls n) a p 0).2 Subtype.val

def shiftedPins (A : Tail.Mat (3 + p) (3 + p)) (v : Tail.Vec (3 + p)) (ρ : ℝ)
    (a : Word 3 → Word p) : Finset (Word (3 + p)) × (Word 3 → PinRun (3 + p)) :=
  let outputs := fun c => shiftedBranch (Nat.add_comm p 3) (A.submatrix id (Fin.natAdd 3))
    (Tail.pinData A v c) ρ (a c)
  (Tail.pinUnion fun c => (outputs c).1, fun c => (outputs c).2)

end ShiftedBranch

namespace Circuit

/-! ### Composing comparison trees on restricted input families -/

variable {Ω Ψ α β ι κ : Type} {S T U : Bank Ω} {R : Bank Ψ} {i j : ℕ}
  {f : Ω → α} {c d : Ω → ℕ}

private def Feeds (S : Bank Ω) (R : Bank Ψ) (e : Ψ → Ω) : Prop :=
  ∀ ⦃x⦄, Known S x → Known R (fun t => x (e t))

private theorem feeds_of {e : Ψ → Ω} (h : ∀ x ∈ S, Known R (fun t => x (e t))) :
    Feeds S R e := by
  rintro x (hx | ⟨_, rfl⟩)
  · exact h x hx
  · exact Known.const _ _

private theorem Feeds.branch {e : Ψ → Ω} (h : Feeds S R e) (P : Ω → Prop) :
    Feeds (restrict S P) (restrict R (fun t => P (e t)))
      (fun t => ⟨e t.val, t.property⟩) := by
  apply feeds_of
  rintro _ ⟨x, hx, rfl⟩
  exact (h (Or.inl hx)).restrict _

private theorem Gate.pull {x : Ω → ℝ} {e : Ψ → Ω} (p : Gate S x) (h : Feeds S R e) :
    Gate R (fun t => x (e t)) := by
  cases p with
  | add a b => exact .add (h a) (h b)
  | sub a b => exact .sub (h a) (h b)
  | mul a b => exact .mul (h a) (h b)
  | inv a hn => exact .inv (h a) fun t => hn (e t)
  | sqrt a hn => exact .sqrt (h a) fun t => hn (e t)

private theorem Program.pull {e : Ψ → Ω} (p : Program S i T) (h : Feeds S R e) :
    ∃ V, Program R i V ∧ Feeds T V e := by
  induction p generalizing R with
  | idle => exact ⟨_, .idle _ _, h⟩
  | @write S x g =>
    refine ⟨_, .write (g.pull h), feeds_of ?_⟩
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · exact Or.inl (Set.mem_insert _ _)
    · exact (h (Or.inl hy)).mono (Set.subset_insert _ _)
  | seq _ _ ha hb =>
    obtain ⟨_, a, h₁⟩ := ha h
    obtain ⟨_, b, h₂⟩ := hb h₁
    exact ⟨_, a.seq b, h₂⟩

private theorem Decision.transport (p : Decision α S f c) :
    ∀ {Ψ β : Type} {R : Bank Ψ} {d : Ψ → ℕ} (e : Ψ → Ω) (g : α → β),
      Feeds S R e → (∀ t, c (e t) ≤ d t) → Decision β R (fun t => g (f (e t))) d := by
  induction p with
  | ret a h =>
    intro _ _ _ _ e g _ _
    exact .ret (g a) fun t => congrArg g (h (e t))
  | read hv label h hc =>
    intro _ _ _ _ e g he hd
    exact .read (fun i => he (hv i)) (g ∘ label) (fun t => congrArg g (h (e t)))
      (fun t => (hc _).trans (hd t))
  | seq p hc _ ih =>
    intro _ _ _ _ e g he hd
    obtain ⟨_, q, hq⟩ := p.pull he
    exact .seq q (fun t => (hc _).trans (hd t))
      (ih e g hq fun t => Nat.sub_le_sub_right (hd t) _)
  | @activate Ω α S f c p v hv hc _ ih =>
    intro _ _ _ _ e g he hd
    refine .activate (v := fun t => v (e t)) (fun i => he (hv i))
      (fun t => (hc _).trans (hd t))
      (ih e g (feeds_of ?_) fun t => Nat.sub_le_sub_right (hd t) _)
    rintro x (hx | ⟨i, rfl⟩)
    · exact (he (Or.inl hx)).mono Set.subset_union_left
    · exact Or.inl (Or.inr ⟨i, rfl⟩)
  | test hx hy hc _ _ iy ino =>
    intro _ _ _ _ e g he hd
    exact .test (he hx) (he hy) (fun t => (hc _).trans (hd t))
      (iy _ g (he.branch _) fun t => Nat.sub_le_sub_right (hd t.val) _)
      (ino _ g (he.branch _) fun t => Nat.sub_le_sub_right (hd t.val) _)
  | dispatch _ hc _ first rest =>
    intro _ _ _ _ e g he hd
    exact .dispatch (first e id he fun _ => le_rfl) (fun t => (hc _).trans (hd t))
      fun b => rest b _ g (he.branch _) fun t => Nat.sub_le_sub_right (hd t.val) _

theorem Decision.weaken (p : Decision α S f c) (h : ∀ t, c t ≤ d t) :
    Decision α S f d := p.transport id id (fun _ hx => hx) h

theorem Decision.map (p : Decision α S f c) (g : α → β) :
    Decision β S (fun t => g (f t)) c :=
  p.transport id g (fun _ hx => hx) (fun _ => le_rfl)

theorem Decision.under (p : Decision α S f c) (P : Ω → Prop) :
    Decision α (restrict S P) (fun t => f t.val) (fun t => c t.val) :=
  p.transport Subtype.val id (fun _ hx => hx.restrict P) (fun _ => le_rfl)

theorem Decision.follow [Fintype α] {g : Ω → β} (p : Decision α S f c)
    (rest : ∀ a, Decision β (restrict S (fun t => f t = a))
      (fun t => g t.val) (fun t => d t.val)) :
    Decision β S g (fun t => c t + d t) := by
  refine .dispatch (p.map fun a => (a, 0)) (fun _ => Nat.le_add_right _ _) fun a => ?_
  simpa only [Nat.add_sub_cancel_left] using rest a

theorem Decision.bind [Fintype α] (p : Decision α S f c)
    (g : α → Ω → β) (q : ∀ a, Decision β S (g a) d) :
    Decision β S (fun t => g (f t) t) (fun t => c t + d t) := by
  refine p.follow fun a => ?_
  have he (t : {t // f t = a}) : f t.val = a := t.property
  simp_rw [he]
  exact (q a).under _

theorem Decision.combine [Fintype α] {γ : Type} {g : Ω → β}
    (p : Decision α S f c) (q : Decision β S g d) (h : α → β → γ) :
    Decision γ S (fun t => h (f t) (g t)) (fun t => c t + d t) :=
  p.bind (fun a t => h a (g t)) (fun a => q.map (h a))

/-- Only the outcomes of these comparisons, not the values of the real
registers, determine the finite label. This includes masks with ties. -/
theorem tests [Nonempty α] (s : Finset ι) (x y : ι → Ω → ℝ)
    (hx : ∀ i ∈ s, Known S (x i)) (hy : ∀ i ∈ s, Known S (y i))
    (h : ∀ u v, (∀ i ∈ s, x i u ≤ y i u ↔ x i v ≤ y i v) → f u = f v) :
    Decision α S f (fun _ => s.card) := by
  classical
  induction s using Finset.induction_on generalizing Ω with
  | empty =>
    by_cases he : Nonempty Ω
    · exact .ret (f he.some) fun _ => h _ _ (by simp)
    · exact .ret (Classical.arbitrary α) fun t => (he ⟨t⟩).elim
  | @insert i s hi ih =>
    have side (P : Ω → Prop) (hp : ∀ u v, P u → P v → (x i u ≤ y i u ↔ x i v ≤ y i v)) :
        Decision α (restrict S P) (fun t => f t.val) (fun _ => s.card) := by
      refine ih (fun j t => x j t.val) (fun j t => y j t.val)
        (fun j hj => (hx _ (Finset.mem_insert_of_mem hj)).restrict P)
        (fun j hj => (hy _ (Finset.mem_insert_of_mem hj)).restrict P) ?_
      refine fun u v huv => h _ _ fun j hj => ?_
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hp _ _ u.property v.property
      · exact huv _ hj
    rw [Finset.card_insert_of_notMem hi]
    exact .test (hx i (Finset.mem_insert_self _ _)) (hy i (Finset.mem_insert_self _ _))
      (fun _ => by omega) (side _ fun _ _ => iff_of_true) (side _ fun _ _ => iff_of_false)

/-- A segment can leave registers live for a continuation. Unlike a product
circuit, it can branch. Its semantics is given by the original `Decision`
rules, in particular it cannot perform a division at a zero pivot. -/
structure Segment (S : Bank Ω) (k : ℕ) (T : Bank Ω) : Prop where
  incl : S ⊆ T
  run : ∀ {α : Type} {f : Ω → α} {c : Ω → ℕ}, Decision α T f c →
    Decision α S f (fun t => k + c t)

theorem Program.segment (p : Program S i T) : Segment S i T := by
  refine ⟨p.incl, fun {_ _ _} q => .seq p (fun _ => Nat.le_add_right _ _) ?_⟩
  simpa only [Nat.add_sub_cancel_left] using q

theorem Segment.seq (p : Segment S i T) (q : Segment T j U) : Segment S (i + j) U := by
  refine ⟨p.incl.trans q.incl, fun {_ _ _} a => ?_⟩
  simpa only [Nat.add_assoc] using p.run (q.run a)

theorem Segment.weaken (p : Segment S i T) (h : i ≤ j) : Segment S j T :=
  ⟨p.incl, fun {_ _ _} a => (p.run a).weaken fun _ => Nat.add_le_add_right h _⟩

theorem Known.reciprocal {x : Ω → ℝ} (hx : Known S x) :
    Segment S 3 (insert (fun t => (x t)⁻¹) S) := by
  let W := insert (fun t => x t * x t) S
  have hw := Program.write (Gate.mul hx hx)
  have h (P : Ω → Prop) : Feeds S (Circuit.restrict W P) Subtype.val :=
    fun _ hy => (hy.mono hw.incl).restrict P
  refine ⟨Set.subset_insert _ _, ?_⟩
  intro α f c rest
  refine .seq hw (fun _ => by omega) (.test (Or.inl (Set.mem_insert _ _))
    (Known.const W 0) (fun _ => by omega) ?_ ?_)
  · let P := fun t => x t * x t ≤ 0
    refine rest.transport Subtype.val id (feeds_of ?_) (fun _ => by omega)
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · have hz (t : Subtype P) : x t.val = 0 :=
        by_contra fun hn => (mul_self_pos.mpr hn).not_ge t.property
      simp only [hz, inv_zero]
      exact Known.const _ _
    · exact h P (Or.inl hy)
  · let P := fun t => ¬x t * x t ≤ 0
    have hn (t : Subtype P) : x t.val ≠ 0 := fun he => t.property (by simp [he])
    have hi := Program.write (Gate.inv (h P hx) hn)
    refine .seq hi (fun _ => by omega) (rest.transport Subtype.val id
      (feeds_of ?_) (fun _ => by omega))
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl | hy
    · exact Or.inl (Set.mem_insert _ _)
    · exact (h P (Or.inl hy)).mono hi.incl

private theorem reciprocals [Fintype ι] {v : Ω → ι → ℝ} (hv : Coords S v) :
    ∃ T, Segment S (Fintype.card ι * 3) T ∧ Coords T (fun t i => (v t i)⁻¹) := by
  classical
  suffices ∀ s : Finset ι, ∃ T, Segment S (s.card * 3) T ∧
      ∀ i ∈ s, Known T (fun t => (v t i)⁻¹) by
    simpa only [Coords, Finset.card_univ, Finset.mem_univ, forall_true_left] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨_, (Program.idle _ _).segment, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨T, p, h⟩ := ih
    have q := ((hv i).mono p.incl).reciprocal
    rw [Finset.card_insert_of_notMem hi, Nat.succ_mul]
    refine ⟨_, p.seq q, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact Or.inl (Set.mem_insert _ _)
    · exact (h _ hj).mono q.incl

/-! ### Generalized elimination for terminal sweeps, including singular data -/

open Matrix ScaledNewton

variable {M : ℕ → ℕ} [Fintype ι] [Fintype κ]

private def InnerProgram (S : Bank Ω) (k : ℕ) (A : Ω → Sq ι) : Prop :=
  ∃ T H, Segment S k T ∧ Entries T H ∧ ∀ t, A t * H t * A t = A t

private theorem inner_join [DecidableEq ι] [DecidableEq κ] (hm : SquareProduct n (M n))
    {A : Ω → Sq ι} {B : Ω → Matrix ι κ ℝ} {D : Ω → Sq κ}
    (hl : Fintype.card ι ≤ n) (hr : Fintype.card κ ≤ n)
    (hp : ∀ t, (fromBlocks (A t) (B t) (B t)ᵀ (D t)).PosSemidef)
    (hb : Entries S B) (hd : Entries S D) (left : InnerProgram S i A)
    (right : ∀ (T : Bank Ω) (P : Ω → Sq κ), Entries T P → (∀ t, (P t).PosSemidef) →
      InnerProgram T j P) :
    InnerProgram S (i + j + 8 * M n + 4 * n ^ 2) (fun t => fromBlocks (A t) (B t) (B t)ᵀ (D t)) := by
  obtain ⟨_, H, a, hH, h⟩ := left
  have hh (t) := inner_combine (hp t) (h t)
  let L := fun t => (H t)ᵀ * B t
  have hB := hb.mono a.incl
  obtain ⟨_, b, hL⟩ := hm.rect hl hl hr hH.transpose hB
  obtain ⟨_, c, hG⟩ := hm.rect hr hl hr (hB.transpose.mono b.incl) hL
  obtain ⟨_, d, hP⟩ := difference (hd.mono (a.seq (b.seq c).segment).incl) hG
  obtain ⟨_, K, r, hK, hk⟩ := right _ _ hP (fun t => (hh t).1)
  have mid := (c.seq d).segment.seq r
  have first := b.segment.seq mid
  have hL' := hL.mono mid.incl
  obtain ⟨_, u, hLK⟩ := hm.rect hl hr hr hL' hK
  obtain ⟨_, v, hKL⟩ := hm.rect hr hr hl (hK.mono u.incl) (hL'.transpose.mono u.incl)
  obtain ⟨_, w, hLKL⟩ := hm.rect hl hr hl (hLK.mono v.incl)
    (hL'.transpose.mono (u.seq v).incl)
  have mult := (u.seq v).seq w
  have hH' := hH.mono (first.seq mult.segment).incl
  obtain ⟨_, e, hTop⟩ := matrix (k := 1) (fun t => H t + L t * K t * (L t)ᵀ)
    (fun i j => (hH' i j).read.add (hLKL i j).read)
  obtain ⟨_, f, hRight⟩ := difference (A := fun _ => (0 : Matrix ι κ ℝ))
    (fun _ _ => Known.const _ 0) (hLK.mono ((v.seq w).seq e).incl)
  obtain ⟨_, g, hLeft⟩ := difference (A := fun _ => (0 : Matrix κ ι ℝ))
    (fun _ _ => Known.const _ 0) (hKL.mono ((w.seq e).seq f).incl)
  simp only [zero_sub] at hRight hLeft
  have last := ((mult.seq e).seq f).seq g
  refine ⟨_, fun t => fromBlocks (H t + L t * K t * (L t)ᵀ) (-(L t * K t))
    (-(K t * (L t)ᵀ)) (K t), ((a.seq first).seq last.segment).weaken ?_, ?_,
    fun t => (hh t).2 _ (hk t)⟩
  · rw [sq]
    have := Nat.mul_le_mul hl hl
    have := Nat.mul_le_mul hl hr
    have := Nat.mul_le_mul hr hl
    have := Nat.mul_le_mul hr hr
    omega
  · rintro (i | i) (j | j)
    · exact (hTop i j).mono (f.seq g).incl
    · exact (hRight i j).mono g.incl
    · exact hLeft i j
    · exact (hK i j).mono last.incl

private theorem inner_dyadic_program [DecidableEq ι] (hm : ∀ n, SquareProduct n (M n))
    (l : ℕ) (hi : Fintype.card ι ≤ 2 ^ l) {A : Ω → Sq ι}
    (ha : Entries S A) (hp : ∀ t, (A t).PosSemidef) : InnerProgram S (2 * schurCost M l) A := by
  induction l generalizing ι S with
  | zero =>
    rw [pow_zero] at hi
    have := Fintype.card_le_one_iff_subsingleton.mp hi
    obtain ⟨_, p, h⟩ := reciprocals (v := fun t i => A t i i) (fun i => ha i i)
    refine ⟨_, _, p.weaken (by rw [schurCost]; omega), h.diag, fun t => ?_⟩
    ext i j
    rw [Subsingleton.elim i j, mul_apply, Fintype.sum_subsingleton _ j,
      mul_diagonal, mul_inv_mul_cancel]
  | succ l ih =>
    obtain ⟨_, _, e, hl, hr, _⟩ := split_layout (A := (1 : Sq ι)) isHermitian_one hi
    let P := fun t => (A t).submatrix e e
    have hP (t) : (P t).PosSemidef := (hp t).submatrix e
    have he : (fun t => fromBlocks (P t).toBlocks₁₁ (P t).toBlocks₁₂
        (P t).toBlocks₁₂ᵀ (P t).toBlocks₂₂) = P := by
      funext t
      have ht : (P t).toBlocks₁₂ᵀ = (P t).toBlocks₂₁ := Matrix.ext fun i j =>
        Matrix.ext_iff.mpr (isHermitian_iff_isSymm.mp (hP t).isHermitian).eq (Sum.inr i) (Sum.inl j)
      rw [ht, fromBlocks_toBlocks]
    have h : InnerProgram S (2 * schurCost M (l + 1)) P := by
      rw [← he, schurCost, show 2 * (2 * schurCost M l + 4 * M (2 ^ l) + 2 * (2 ^ l) ^ 2) =
        2 * schurCost M l + 2 * schurCost M l + 8 * M (2 ^ l) + 4 * (2 ^ l) ^ 2 by ring]
      exact inner_join (hm _) hl hr (fun t => by rw [congrFun he t]; exact hP t)
        (fun _ _ => ha _ _) (fun _ _ => ha _ _) (ih hl (fun _ _ => ha _ _)
          fun t => (hP t).submatrix Sum.inl) (fun _ _ => ih hr)
    obtain ⟨_, H, p, hH, h⟩ := h
    refine ⟨_, fun t => (H t).submatrix e.symm e.symm, p, fun _ _ => hH _ _, fun t => ?_⟩
    have hb : (P t).submatrix e.symm e.symm = A t := by simp [P]
    rw [← hb, submatrix_mul_equiv, submatrix_mul_equiv, h t]

private theorem power [DecidableEq ι] (hm : SquareProduct n (M n))
    (hi : Fintype.card ι ≤ n) {A : Ω → Sq ι} (ha : Entries S A)
    {l j : ℕ} (hj : j ≤ 2 ^ l) :
    ∃ T, Program S (2 * l * M n) T ∧ Entries T (fun t => A t ^ j) := by
  induction l generalizing j with
  | zero =>
    rw [pow_zero] at hj
    interval_cases j
    · simp only [pow_zero]
      exact ⟨_, .idle _ _, fun _ _ => Known.const _ _⟩
    · simp only [pow_one]
      exact ⟨_, .idle _ _, ha⟩
  | succ l ih =>
    rw [pow_succ] at hj
    obtain ⟨_, p, hx⟩ := ih (j := j / 2) (by omega)
    obtain ⟨_, q, hy⟩ := hm.rect hi hi hi hx hx
    rw [Nat.mul_succ, add_mul, two_mul (M n)]
    by_cases he : j % 2 = 0
    · rw [show j = j / 2 * 2 by omega]
      simp only [pow_mul, sq]
      exact ⟨_, (p.seq q).weaken (by omega), hy⟩
    · obtain ⟨_, r, hz⟩ := hm.rect hi hi hi hy (ha.mono (p.seq q).incl)
      rw [show j = j / 2 * 2 + 1 by omega]
      simp only [pow_succ _ (j / 2 * 2), pow_mul, sq]
      exact ⟨_, ((p.seq q).seq r).weaken (by omega), hz⟩

/-! ### Crossings and largest-column selection -/

variable {p : ℕ}

private theorem chosen_eq {P Q : α → Prop} (hP : ∃ a, P a) (hQ : ∃ a, Q a)
    (he : ∀ a, P a ↔ Q a) : hP.choose = hQ.choose := by
  have : P = Q := funext fun a => propext (he a)
  subst Q
  rfl

open Tail (signSweep crossing beforeCrossings atParameter rounding)

private theorem sweep_congr {z v y w : Tail.Vec p}
    (hz : ∀ i, 0 ≤ z i ↔ 0 ≤ y i) (hp : ∀ i, 0 ≤ v i ↔ 0 ≤ w i)
    (hn : ∀ i, v i ≤ 0 ↔ w i ≤ 0)
    (hc : ∀ i j, crossing z v i ≤ crossing z v j ↔ crossing y w i ≤ crossing y w j)
    (ht : ∀ i j, 0 ≤ z j + crossing z v i * v j ↔ 0 ≤ y j + crossing y w i * w j) :
    signSweep z v = signSweep y w := by
  have he (i) : v i = 0 ↔ w i = 0 := by rw [le_antisymm_iff, hn, hp, le_antisymm_iff]
  have hl (i) : v i < 0 ↔ w i < 0 := by rw [← not_le, hp, not_le]
  have hg (i) : 0 < v i ↔ 0 < w i := by rw [← not_le, hn, not_le]
  have hb : beforeCrossings z v = beforeCrossings y w := by
    funext i
    simp only [beforeCrossings, he, hl, hz]
  have ha (i) : atParameter z v (crossing z v i) = atParameter y w (crossing y w i) := by
    funext j
    simp only [atParameter, he, hl, hg, hz, hc]
  have hr (i) : rounding (fun j => (z + crossing z v i • v) j) =
      rounding (fun j => (y + crossing y w i • w) j) := by
    funext j
    change decide (0 ≤ z j + crossing z v i * v j) = decide (0 ≤ y j + crossing y w i * w j)
    simp only [ht]
  simp only [signSweep, hb, hg, ha, hr]

private theorem sweep_masks {z v : Ω → Tail.Vec p}
    (hz : Coords S (fun t i => z t i)) (hv : Coords S (fun t i => v t i))
    (hc : Coords S (fun t => crossing (z t) (v t)))
    (ht : ∀ i j, Known S (fun t => z t j + crossing (z t) (v t) i * v t j)) :
    Decision _ S (fun t => signSweep (z t) (v t)) (fun _ => 3 * p + 2 * p ^ 2) := by
  let I := Fin p ⊕ Fin p ⊕ Fin p ⊕ (Fin p × Fin p) ⊕ (Fin p × Fin p)
  let x : I → Ω → ℝ
    | .inl _ => fun _ => 0
    | .inr (.inl _) => fun _ => 0
    | .inr (.inr (.inl i)) => fun t => v t i
    | .inr (.inr (.inr (.inl ij))) => fun t => crossing (z t) (v t) ij.1
    | .inr (.inr (.inr (.inr _))) => fun _ => 0
  let y : I → Ω → ℝ
    | .inl i => fun t => z t i
    | .inr (.inl i) => fun t => v t i
    | .inr (.inr (.inl _)) => fun _ => 0
    | .inr (.inr (.inr (.inl ij))) => fun t => crossing (z t) (v t) ij.2
    | .inr (.inr (.inr (.inr ij))) => fun t => z t ij.2 + crossing (z t) (v t) ij.1 * v t ij.2
  rw [show 3 * p + 2 * p ^ 2 = (Finset.univ : Finset I).card by simp [I]; ring]
  refine tests Finset.univ x y ?_ ?_ ?_
  · rintro (i | i | i | ij | ij) _
    exacts [Known.const S 0, Known.const S 0, hv i, hc ij.1, Known.const S 0]
  · rintro (i | i | i | ij | ij) _
    exacts [hz i, hv i, Known.const S 0, hc ij.2, ht ij.1 ij.2]
  · intro a b h
    have he (i) := h i (Finset.mem_univ _)
    exact sweep_congr (fun i => he (.inl i)) (fun i => he (.inr (.inl i)))
      (fun i => he (.inr (.inr (.inl i))))
      (fun i j => he (.inr (.inr (.inr (.inl (i, j))))))
      (fun i j => he (.inr (.inr (.inr (.inr (i, j))))))

/-- Directly tabulate the signs at each crossing. The zero-slope convention
uses the guarded reciprocal. Ties with opposite slopes retain both labels. -/
theorem signSweep_program {z v : Ω → Tail.Vec p}
    (hz : Coords S (fun t i => z t i)) (hv : Coords S (fun t i => v t i)) :
    Decision _ S (fun t => signSweep (z t) (v t)) (fun _ => 8 * p + 4 * p ^ 2) := by
  obtain ⟨T, a, hi⟩ := reciprocals hv
  have hx (i) : Scalar T 2 (fun t => crossing (z t) (v t) i) := by
    simp only [crossing, div_eq_mul_inv, ← zero_sub (z _ _)]
    exact ((Known.const T 0).read.sub ((hz i).mono a.incl).read).mul (hi i).read
  obtain ⟨U, b, hc⟩ := tabulate _ hx
  have first := a.seq b.segment
  let Y := fun t => Matrix.of fun i j => z t j + crossing (z t) (v t) i * v t j
  obtain ⟨_, d, hd⟩ := matrix (k := 2) Y fun i j =>
    ((hz j).mono first.incl).read.add ((hc i).read.mul ((hv j).mono first.incl).read)
  have plan := first.seq d.segment
  have masks := sweep_masks (z := z) (v := v) (hz.mono plan.incl) (hv.mono plan.incl)
    (fun i => (hc i).mono d.incl) hd
  refine (plan.run masks).weaken fun _ => ?_
  rw [Fintype.card_fin]
  exact le_of_eq (by ring)

private theorem column_entry (A : Tail.Mat p p) (i j : Fin p) : columns A i j = A j i := by
  change (A *ᵥ Pi.single i 1) j = _
  rw [mulVec_single_one]
  rfl

private theorem longest_program (hp : 2 ≤ p) {A : Ω → Tail.Mat p p} (ha : Entries S A) :
    Decision _ S (fun t => (longest hp (columns (A t))).choose) (fun _ => 3 * p ^ 2) := by
  have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  let w := fun i t => ‖columns (A t) i‖ ^ 2
  have hw (i) : Scalar S (2 * p) (w i) := by
    have h := dot (fun j t => A t j i) (fun j t => A t j i) (fun j => ha j i)
      (fun j => ha j i) Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at h
    simp only [w, EuclideanSpace.real_norm_sq_eq, column_entry]
    simp only [sq]
    exact h.weaken (Nat.sub_le _ _)
  obtain ⟨T, q, hq⟩ := tabulate w hw
  have pick : Decision _ T (fun t => (longest hp (columns (A t))).choose)
      (fun _ => (Finset.univ : Finset (Fin p × Fin p)).card) := by
    refine tests _ (fun ij => w ij.1) (fun ij => w ij.2) (fun _ _ => hq _) (fun _ _ => hq _) ?_
    intro u v h
    apply chosen_eq
    intro i
    refine forall_congr' fun j => ?_
    simpa only [w, sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)] using h (j, i) (Finset.mem_univ _)
  refine (q.segment.run pick).weaken fun _ => ?_
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  exact le_of_eq (by ring)

private theorem lineList_program (hp : 2 ≤ p) {A : Ω → Tail.Mat p p} {z : Ω → Tail.Vec p}
    (ha : Entries S A) (hz : Coords S (fun t i => z t i)) :
    Decision _ S (fun t => lineList hp (z t) (A t))
      (fun _ => 3 * p ^ 2 + (8 * p + 4 * p ^ 2)) := by
  refine (longest_program hp ha).follow (d := fun _ => 8 * p + 4 * p ^ 2) fun i => ?_
  let P := fun t => (longest hp (columns (A t))).choose = i
  have he (t : Subtype P) : (longest hp (columns (A t.val))).choose = i := t.property
  simp only [lineList, he]
  refine signSweep_program (z := fun t : Subtype P => z t.val)
    (v := fun t => columns (A t.val) i) (hz.restrict P) ?_
  intro j
  simp only [column_entry]
  exact (ha j i).restrict P

def terminalOps (M : ℕ → ℕ) (n : ℕ) : ℕ :=
  2 * factOps M n + (4 + 2 * Nat.clog 2 (Nat.clog 2 n)) * M n + 23 * n ^ 2

private theorem select_line (hp : 2 ≤ p) {P D : Ω → Tail.Mat p p} {z : Ω → Tail.Vec p}
    (hP : Entries S P) (hD : Entries S D) (hf : Known S (fun t => frobSq (P t)))
    (hz : Coords S (fun t i => z t i)) :
    Decision _ S (fun t => lineList hp (z t) (if P t = 0 then D t else P t))
      (fun _ => 1 + (3 * p ^ 2 + (8 * p + 4 * p ^ 2))) := by
  refine .test hf (Known.const _ 0) (fun _ => Nat.le_add_right _ _) ?_ ?_
  · have he (t : {t // frobSq (P t) ≤ 0}) : P t.val = 0 :=
      frobSq_zero.mp (le_antisymm t.property (frobSq_nonneg _))
    simp only [ite_eq_left (he _), Nat.add_sub_cancel_left]
    exact (lineList_program (z := z) hp hD hz).under _
  · have he (t : {t // ¬frobSq (P t) ≤ 0}) : P t.val ≠ 0 :=
      fun h => t.property (frobSq_zero.mpr h).le
    simp only [ite_eq_right (he _), Nat.add_sub_cancel_left]
    exact (lineList_program (z := z) hp hP hz).under _

/-- One tree computes the specified terminal list on every matrix of the
given shape. In particular no full-rank assumption is made on a bucket. -/
theorem terminalList_program (hm : ∀ n, SquareProduct n (M n)) (hn : p ≤ n)
    {B : Ω → Tail.Mat n p} {y : Ω → Tail.Vec n}
    (hb : Entries S B) (hy : Coords S (fun t i => y t i)) :
    Decision _ S (fun t => Tail.terminalList (B t) (y t)) (fun _ => terminalOps M n) := by
  by_cases hp : 2 ≤ p
  · have hi : Fintype.card (Fin p) ≤ n := (Fintype.card_fin p).le.trans hn
    let G := fun t => (B t)ᵀ * B t
    obtain ⟨_, a, hG⟩ := (hm n).rect hi (Fintype.card_fin n).le hi hb.transpose hb
    obtain ⟨_, b, hG₂⟩ := (hm n).rect hi hi hi hG hG
    have hg (t) : (G t * G t).PosSemidef := by
      simpa only [conjTranspose_eq_transpose_of_trivial, show (G t)ᵀ = G t by simp [G]] using
        posSemidef_conjTranspose_mul_self (G t)
    obtain ⟨_, H, r, hH, h⟩ := inner_dyadic_program hm (Nat.clog 2 n)
      (hi.trans (Nat.le_pow_clog (by decide) _)) hG₂ hg
    have before := b.segment.seq r
    let F := fun t => G t * (H t)ᵀ
    let P := fun t => 1 - F t * G t
    obtain ⟨_, u, hF⟩ := (hm n).rect hi hi hi (hG.mono before.incl) hH.transpose
    obtain ⟨_, v, hFG⟩ := (hm n).rect hi hi hi hF (hG.mono (before.seq u.segment).incl)
    obtain ⟨_, w, hP⟩ := difference (A := fun _ => (1 : Tail.Mat p p)) (fun _ _ => Known.const _ _) hFG
    obtain ⟨_, x, hD⟩ := power (hm n) hi (hF.mono (v.seq w).incl)
      (Nat.le_pow_clog (by decide : 1 < 2) (Nat.clog 2 n))
    have middle := (v.seq w).seq x
    have first := (a.segment.seq before).seq (u.seq middle).segment
    obtain ⟨_, m, hm₁⟩ := rectVec hi (Fintype.card_fin n).le (hb.transpose.mono first.incl)
      (hy.mono first.incl)
    obtain ⟨_, l, hz⟩ := matvec hi (hF.mono (middle.seq m).incl) hm₁
    have hP' := hP.mono ((x.seq m).seq l).incl
    obtain ⟨_, q, hf⟩ := frob hi hP'
    have last := (m.seq l).seq q
    let z := fun t => (F t).toEuclideanLin ((B t)ᵀ.toEuclideanLin (y t))
    have out := select_line (z := z) (P := P) hp (hP'.mono q.incl) (hD.mono last.incl) hf
      (hz.mono q.incl)
    simp_rw [fun t => terminal_eq (B t) (y t) hp hn (H t) (h t)]
    refine ((first.seq last.segment).run out).weaken fun _ => ?_
    rw [terminalOps, factOps, Fintype.card_fin, add_mul, sq p, sq n]
    have := Nat.mul_le_mul hn hn
    have : n ≤ n * n := Nat.le_mul_of_pos_right _ (by omega)
    omega
  · exact .ret Finset.univ fun _ => by rw [Tail.terminalList, dite_eq_right hp]

/-! ### The actual bucket calls and the eight pin assignments -/

theorem biUnion {τ : Type} [Fintype α] [DecidableEq α] (s : Finset τ)
    (f : τ → Ω → Finset α) (c : τ → Ω → ℕ) (h : ∀ i ∈ s, Decision _ S (f i) (c i)) :
    Decision _ S (fun t => s.biUnion fun i => f i t) (fun t => ∑ i ∈ s, c i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .ret ∅ (fun _ => by simp)
  | @insert i s hi ih =>
    simp only [Finset.biUnion_insert, Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).combine
      (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj)) (· ∪ ·)

def lineOps (M : ℕ → ℕ) (n : ℕ) := 3 * n ^ 2 + terminalOps M n

def lineCount (n : ℕ) := (Tail.selections (buckets n)).card + 1

private theorem bucket_program (hm : ∀ n, SquareProduct n (M n)) (hn : p ≤ n)
    {B : Ω → Tail.Mat n p} {y : Ω → Tail.Vec n}
    (hb : Entries S B) (hy : Coords S (fun t i => y t i)) (a : Word p) (s : Finset (Fin p)) :
    Decision _ S (fun t => (Tail.terminalList (Tail.subchannel (B t) s)
      (Tail.remainingData (B t) (y t) a s)).image (Tail.completeWord a s))
      (fun _ => lineOps M n) := by
  have hr (i) : Scalar S (3 * n) (fun t => Tail.remainingData (B t) (y t) a s i) := by
    have h := dot (fun j t => B t i j) (fun j _ => Tail.sign (a j))
      (hb i) (fun _ => Known.const _ _) sᶜ
    have : sᶜ.card ≤ p := by simpa using sᶜ.card_le_univ
    exact ((hy i).read.sub h).weaken (by have := i.isLt; omega)
  obtain ⟨T, q, hq⟩ := tabulate _ hr
  have hs : s.card ≤ p := by simpa using s.card_le_univ
  have ht := terminalList_program hm (hs.trans hn)
    (B := fun t => Tail.subchannel (B t) s)
    (y := fun t => Tail.remainingData (B t) (y t) a s) (fun i j => (hb _ _).mono q.incl) hq
  refine (q.segment.run (ht.map fun w => w.image (Tail.completeWord a s))).weaken fun _ => ?_
  rw [Fintype.card_fin, lineOps]
  exact le_of_eq (by ring)

private theorem buckets_program (hm : ∀ n, SquareProduct n (M n)) (hn : p ≤ n)
    {B : Ω → Tail.Mat n p} {y : Ω → Tail.Vec n}
    (hb : Entries S B) (hy : Coords S (fun t i => y t i)) (a : Word p) :
    Decision _ S (fun t => Tail.bucketList (B t) (y t) a (Tail.Shifted.partition p n))
      (fun _ => (Tail.selections (buckets n)).card * lineOps M n) := by
  let table := fun I t =>
    let s := Tail.freeSet (Tail.Shifted.partition p n) I
    (Tail.terminalList (Tail.subchannel (B t) s) (Tail.remainingData (B t) (y t) a s)).image
      (Tail.completeWord a s)
  have h := biUnion (Tail.selections (buckets n)) table (fun _ _ => lineOps M n)
    (fun I _ => bucket_program hm hn (y := y) hb hy a (Tail.freeSet _ I))
  simp only [Finset.sum_const, smul_eq_mul] at h
  exact h

open Tail.Shifted in
/-- The adaptive part is charged at its actual stopping lengths. Each
completed branch pays for the full-channel sweep as well as all buckets. -/
theorem shiftedBranch_program (hm : ∀ n, SquareProduct n (M n)) (hd : p + 3 = n)
    {B : Ω → Tail.Mat n p} {y : Ω → Tail.Vec n}
    (hb : Entries S B) (hy : Coords S (fun t i => y t i)) (ρ : ℝ) (a : Word p) :
    Decision _ S (fun t => branch (B t) (y t) ρ a) (fun t =>
      trialSum M n (run (B t) (y t) ρ (calls n) a p 0).2 + lineCount n * lineOps M n) := by
  let r := fun t => run (B t) (y t) ρ (calls n) a p 0
  have hn : p ≤ n := by omega
  have steps := run_program hm hd (y := y) hb hy ρ (calls n) a p 0
  refine steps.follow (d := fun _ => lineCount n * lineOps M n) fun b => ?_
  let P := fun t => (r t).1 = b
  have he (t : Subtype P) : (run (B t.val) (y t.val) ρ (calls n) a p 0).1 = b := t.property
  change Decision _ (restrict S P) (fun t => Tail.terminalList (B t.val) (y t.val) ∪
    Tail.bucketList (B t.val) (y t.val) (run (B t.val) (y t.val) ρ (calls n) a p 0).1
      (partition p n)) _
  simp_rw [he]
  have full := terminalList_program hm hn (y := y) hb hy
  have subs := buckets_program hm hn (y := y) hb hy b
  refine ((full.combine subs (· ∪ ·)).under P).weaken fun _ => ?_
  rw [lineCount, Nat.succ_mul, add_comm]
  exact Nat.add_le_add_left (Nat.le_add_left _ _) _

open Tail.Shifted in
theorem trialSum_le (M : ℕ → ℕ) (hd : p + 3 = n) (B : Tail.Mat n p) (y : Tail.Vec n)
    (ρ : ℝ) (a : Word p) :
    trialSum M n (run B y ρ (calls n) a p 0).2 ≤ calls n * trialOps M n (steps n) := by
  let r := (shiftedBranch hd B y ρ a).2
  have hi (i : Fin r.trials) : r.iterations i ≤ steps n := by
    cases he : r.iterations i with
    | zero => omega
    | succ j => exact steps_bound (by omega) (r.guard i j (by omega))
  rw [trialSum, ← (shiftedBranch_spec hd B y ρ a).2.1, List.map_ofFn, Fin.sum_ofFn]
  calc
    _ ≤ ∑ _ : Fin r.trials, trialOps M n (steps n) := by
      refine Finset.sum_le_sum fun i _ => ?_
      unfold trialOps
      exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_right _ (hi i)) _) _
    _ = r.trials * trialOps M n (steps n) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (calls_bound r.budget_le r.run)

private theorem signed_column (G : Tail.Lift p) :
    let q := (G ⊙ G)⁻¹ *ᵥ (1 : Option (Fin p) → ℝ)
    Tail.estimate (G * diagonal q * G) = (G *ᵥ (q * G.col none)) ∘ some := by
  intro q
  have hc : diagonal q *ᵥ G.col none = q * G.col none := funext (mulVec_diagonal _ _)
  rw [← hc, ← col_mul_eq_mulVec_col, ← col_mul_eq_mulVec_col, ← Matrix.mul_assoc _ (diagonal q)]
  rfl

/-- Section 6: compute only the last column of the signed solution. The
two factorizations fit in the setup and seed charge of a zero-step trial. -/
theorem signedWord_program (hm : ∀ n, SquareProduct n (M n)) (hd : p + 3 = n)
    {B : Ω → Tail.Mat n p} {y : Ω → Tail.Vec n} {ρ : ℝ} (hρ : 0 < ρ)
    (hb : Entries S B) (hy : Coords S (fun t i => y t i)) :
    Decision _ S (fun t => Tail.signedWord (B t) (y t) hρ) (fun _ => trialOps M n 0) := by
  have hi : Fintype.card (Option (Fin p)) ≤ n := by simp; omega
  let P := fun t => Tail.ridgeGram (Tail.design (B t) (y t)) ρ
  have hp (t) : (P t).PosDef := Tail.ridge_posDef _ hρ
  obtain ⟨_, a, hC⟩ := append hb hy
  obtain ⟨T, b, hG⟩ := (hm n).rect hi (Fintype.card_fin n).le hi hC.transpose hC
  have h (i j) : Scalar T 1 (fun t => P t i j) :=
    (hG i j).read.add (Known.const T ((ρ⁻¹ • (1 : Tail.Lift p)) i j)).read
  obtain ⟨_, c, hP⟩ := matrix P h
  obtain ⟨_, _, _, d, _, hU, hr⟩ := factor hm hi hP hp
  obtain ⟨V, e, hF⟩ := (hm n).rect hi hi hi hU hU.transpose
  have hI : Entries V (fun t => (P t)⁻¹) := by
    simp_rw [fun t => (hr t).2.2.2]
    exact hF
  obtain ⟨_, f, hA⟩ := matrix (k := 1) (fun t => (P t)⁻¹ ⊙ (P t)⁻¹)
    fun i j => (hI i j).read.mul (hI i j).read
  obtain ⟨_, g, hq⟩ := solve hm hi hA (b := fun _ => 1) (fun _ => Known.const _ 1)
    (fun t => (hp t).inv.hadamard (hp t).inv)
  have hI' := hI.mono (f.seq g).incl
  let q := fun t => ((P t)⁻¹ ⊙ (P t)⁻¹)⁻¹ *ᵥ (1 : Option (Fin p) → ℝ)
  obtain ⟨_, u, hu⟩ := tabulate (fun i t => q t i * (P t)⁻¹ i none)
    fun i => (hq i).read.mul (hI' i none).read
  obtain ⟨_, v, hv⟩ := matvec hi (hI'.mono u.incl)
    (b := fun t => q t * (P t)⁻¹.col none) hu
  have plan := ((((a.seq b).seq c).seq d).seq e).seq (((f.seq g).seq u).seq v)
  refine (plan.segment.run (c := fun _ => p) ?_).weaken (fun _ => ?_)
  · refine .read (fun i => hv (some i)) id (fun t => ?_) (fun _ => le_rfl)
    simp only [Tail.signedWord, Tail.signedSolve_formula, signed_column]
    rfl
  · have := (Nat.mul_le_mul hi hi).trans_eq (sq n).symm
    have : n ≤ n ^ 2 := Nat.le_self_pow (by decide) _
    unfold trialOps gramOps seedOps
    omega

def branchOps (M : ℕ → ℕ) (n : ℕ) :=
  calls n * trialOps M n (steps n) + lineCount n * lineOps M n

private theorem extremeBranch_program (hm : ∀ n, SquareProduct n (M n)) (hd : p + 3 = n)
    {B : Ω → Tail.Mat n p} {y : Ω → Tail.Vec n} {ρ : ℝ} (hρ : 0 < ρ)
    (hb : Entries S B) (hy : Coords S (fun t i => y t i)) :
    Decision _ S (fun t => Tail.extremeBranch (B t) (y t) hρ) (fun _ => branchOps M n) := by
  have word := signedWord_program hm hd hρ (y := y) hb hy
  have sweep := terminalList_program hm (show p ≤ n by omega) (y := y) hb hy
  refine (word.combine sweep insert).weaken fun _ => Nat.add_le_add ?_ ?_
  · refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by unfold calls; omega))
    simp only [trialOps, zero_mul, add_zero]
    omega
  · exact (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (by unfold lineCount; omega))

private theorem pin_data {A : Ω → Tail.Mat (3 + p) (3 + p)} {v : Ω → Tail.Vec (3 + p)}
    (ha : Entries S A) (hv : Coords S (fun t i => v t i)) (c : Word 3) :
    ∃ T, Program S (6 * (3 + p)) T ∧ Coords T (fun t i => Tail.pinData (A t) (v t) c i) := by
  have h (i) : Scalar S 6 (fun t => Tail.pinData (A t) (v t) c i) := by
    have d := dot (fun j t => A t i (Fin.castAdd p j)) (fun j _ => Tail.sign (c j))
      (fun j => ha i _) (fun _ => Known.const _ _) Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at d
    exact (hv i).read.sub d
  obtain ⟨_, q, hq⟩ := tabulate _ h
  rw [Fintype.card_fin, mul_comm] at q
  exact ⟨_, q, hq⟩

private theorem eight_pins (F : Ω → Word 3 → Finset (Word p)) (k : ℕ)
    (h : ∀ c, Decision _ S (fun t => F t c) (fun _ => k)) :
    Decision _ S (fun t => Tail.pinUnion (F t)) (fun _ => 8 * k) := by
  have out := biUnion Finset.univ (fun c t => (F t c).image (Fin.append c))
    (fun _ _ => k) (fun c _ => (h c).map fun w => w.image (Fin.append c))
  simp only [Finset.sum_const, Finset.card_univ, Tail.card_pins, smul_eq_mul] at out
  exact out

private theorem one_pin (hm : ∀ n, SquareProduct n (M n)) {ρ : ℝ} (hρ : 0 < ρ)
    {A : Ω → Tail.Mat (3 + p) (3 + p)} {v : Ω → Tail.Vec (3 + p)}
    (ha : Entries S A) (hv : Coords S (fun t i => v t i)) (c : Word 3) (a : Word p) :
    Decision _ S (fun t =>
      let B := (A t).submatrix id (Fin.natAdd 3)
      let y := Tail.pinData (A t) (v t) c
      if ((3 + p : ℕ) : ℝ) ^ 6 < Real.logb 2 ρ then Tail.extremeBranch B y hρ
      else Tail.Shifted.branch B y ρ a) (fun _ => 6 * (3 + p) + branchOps M (3 + p)) := by
  let B := fun t => (A t).submatrix id (Fin.natAdd 3)
  let y := fun t => Tail.pinData (A t) (v t) c
  obtain ⟨T, r, hr⟩ := pin_data (v := v) ha hv c
  have hb : Entries T B := fun i j => (ha i (Fin.natAdd 3 j)).mono r.incl
  refine r.segment.run ?_
  by_cases he : ((3 + p : ℕ) : ℝ) ^ 6 < Real.logb 2 ρ
  · simp only [ite_eq_left he]
    exact extremeBranch_program hm (Nat.add_comm p 3) hρ (y := y) hb hr
  · simp only [ite_eq_right he]
    have h := shiftedBranch_program hm (Nat.add_comm p 3) (y := y) hb hr ρ a
    exact h.weaken fun t =>
      Nat.add_le_add_right (trialSum_le M (Nat.add_comm p 3) (B t) (y t) ρ a) _

private theorem all_pins (hm : ∀ n, SquareProduct n (M n)) {ρ : ℝ} (hρ : 0 < ρ)
    (A : Ω → Tail.Mat (3 + p) (3 + p)) (v : Ω → Tail.Vec (3 + p)) (a : Word 3 → Word p)
    (ha : Entries S A) (hv : Coords S (fun t i => v t i)) :
    Decision _ S (fun t => if ((3 + p : ℕ) : ℝ) ^ 6 < Real.logb 2 ρ then
      Tail.extremeList (A t) (v t) hρ else Tail.Shifted.pinned ρ (A t) (v t) a)
      (fun _ => 8 * (6 * (3 + p) + branchOps M (3 + p))) := by
  let F := fun t c =>
    let B := (A t).submatrix id (Fin.natAdd 3)
    let y := Tail.pinData (A t) (v t) c
    if ((3 + p : ℕ) : ℝ) ^ 6 < Real.logb 2 ρ then Tail.extremeBranch B y hρ
    else Tail.Shifted.branch B y ρ (a c)
  have out := eight_pins (S := S) F (6 * (3 + p) + branchOps M (3 + p)) fun c =>
    one_pin hm hρ (A := A) (v := v) ha hv c (a c)
  by_cases h : ((3 + p : ℕ) : ℝ) ^ 6 < Real.logb 2 ρ
  · simp only [ite_eq_left h, F] at out ⊢
    exact out
  · simp only [ite_eq_right h, F] at out ⊢
    exact out

/-- The only input registers are the physical channel entries and data. -/
def inputs (n : ℕ) : Bank (Observation n) :=
  Set.range (fun ij : Fin n × Fin n => fun z => z.1 ij.1 ij.2) ∪
    Set.range (fun i : Fin n => fun z => z.2 i)

theorem channel (n : ℕ) : Entries (inputs n) (fun z => Matrix.of z.1) :=
  fun i j => Or.inl (Or.inl ⟨(i, j), rfl⟩)

theorem data (n : ℕ) : Coords (inputs n) (fun z => z.2) :=
  fun i => Or.inl (Or.inr ⟨i, rfl⟩)

theorem normalize (n : ℕ) (ρ : ℝ) :
    ∃ T, Program (inputs n) (2 * n ^ 2) T ∧
      Entries T (fun z => Matrix.of (BitFirst.unitDesign z.1)) ∧
      Coords T (fun z => BitFirst.scaledData ρ z.2) := by
  obtain ⟨T, q, hq⟩ := matrix (k := 1) (fun z : Observation n => Matrix.of (BitFirst.unitDesign z.1))
    fun i j => (Known.const _ (√(n : ℝ))⁻¹).read.mul ((channel n) i j).read
  obtain ⟨_, r, hr⟩ := tabulate (fun i (z : Observation n) => BitFirst.scaledData ρ z.2 i)
    fun i => (Known.const T (√ρ)⁻¹).read.mul (((data n) i).mono q.incl).read
  refine ⟨_, (q.seq r).weaken ?_, hq.mono r.incl, hr⟩
  simp only [Fintype.card_fin, Nat.mul_one, ← sq]
  have : n ≤ n ^ 2 := Nat.le_self_pow (by decide) _
  omega

def pinnedOps (M : ℕ → ℕ) (n : ℕ) := 2 * n ^ 2 + 8 * (6 * n + branchOps M n)

/-- For fixed dimension, SNR and discrete starts this single decision tree
returns exactly the list used by the detector, for every observation. -/
theorem pinnedList_program (hm : ∀ n, SquareProduct n (M n)) (ρ : ℝ) (a : Word 3 → Word p) :
    Decision _ (inputs (3 + p)) (fun z => Tail.pinnedList ρ z a)
      (fun _ => pinnedOps M (3 + p)) := by
  by_cases hρ : 0 < ρ
  · obtain ⟨T, q, hA, hv⟩ := normalize (3 + p) ρ
    have ha : Entries T (fun z => Tail.scaledChannel z.1) := by
      intro i j
      change Known T (fun z => z.1 i j / √((3 + p : ℕ) : ℝ))
      simp only [div_eq_inv_mul]
      exact hA i j
    simp only [Tail.pinnedList, dite_eq_left hρ]
    exact q.segment.run (all_pins (S := T) hm hρ (fun z => Tail.scaledChannel z.1)
      (fun z => Tail.scaledData ρ z.2) a ha hv)
  · exact .ret ∅ fun z => by rw [Tail.pinnedList, dite_eq_right hρ]

theorem pinnedList_card (ρ : ℝ) (z : Observation (3 + p)) (a : Word 3 → Word p)
    (x : Word (3 + p)) :
    (insert x (Tail.pinnedList ρ z a)).card ≤ 8 * lineCount (3 + p) * (3 + p) := by
  have h : (Tail.pinnedList ρ z a).card ≤ 8 * (lineCount (3 + p) * (p + 2)) := by
    unfold Tail.pinnedList
    split
    · split
      · exact (Tail.card_extremeList _ _ _).trans
          (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by unfold lineCount; omega)))
      · apply Tail.card_pinUnion
        intro c
        refine (Finset.card_union_le _ _).trans ((Nat.add_le_add
          (Tail.card_terminalList _ _) (Tail.card_bucketList _ _ _ _)).trans ?_)
        rw [lineCount, Nat.succ_mul, add_comm]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega)
    · simp
  refine (Finset.card_insert_le _ _).trans ?_
  rw [← mul_assoc] at h
  exact (Nat.add_le_add h (show 1 ≤ 8 * lineCount (3 + p) by unfold lineCount; omega)).trans_eq
    (by ring)

end Circuit

/-- A count trace, not an assumption that all paths attain the caps. The
spectral width and depth are explicit limits of the arithmetic model. -/
structure Run (n C k : ℕ) where
  visits : ℕ
  visits_le : visits ≤ 8 * n
  pins : Fin 8 → PinRun n
  width : ℕ
  width_le : (width : ℝ) ≤ candidates C n
  rounds : ℕ
  rounds_le : (rounds : ℝ) ≤ logFactor n ^ k

def Run.work (r : Run n C k) (M : ℕ → ℕ) : ℝ :=
  preliminary n + (r.visits : ℝ) * n + kernel M n *
    (1 + (∑ i, (r.pins i).units) +
      r.width * ((r.rounds : ℝ) * (logFactor n + logFactor n ^ k)))

def PinRun.bill (p : PinRun n) (M : ℕ → ℕ) : ℝ :=
  (∑ i, (trialOps M n (p.iterations i) : ℝ)) +
    p.selections * (sweepOps M n : ℝ) + kernel M n

theorem PinRun.bill_le (p : PinRun n) (M : ℕ → ℕ) :
    p.bill M ≤ 40 * kernel M n * p.units := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => trialOps_le M n (p.iterations i))
  rw [← Finset.mul_sum] at h
  have ht := mul_le_mul_of_nonneg_left (sweepOps_le M n) (Nat.cast_nonneg p.selections)
  have hk : 0 ≤ kernel M n := by unfold kernel; positivity
  unfold PinRun.bill PinRun.units
  linarith only [h, ht, hk]

theorem trialSum_le_bill {p : ℕ} (M : ℕ → ℕ) (hd : p + 3 = n)
    (B : Tail.Mat n p) (y : Tail.Vec n) (ρ : ℝ) (a : Word p) :
    (Circuit.trialSum M n (Tail.Shifted.run B y ρ (calls n) a p 0).2 : ℝ) ≤
      (shiftedBranch hd B y ρ a).2.bill M := by
  rw [PinRun.bill, Circuit.trialSum, ← (shiftedBranch_spec hd B y ρ a).2.1, List.map_ofFn,
    Fin.sum_ofFn, Nat.cast_sum]
  refine le_trans ?_ (le_add_of_nonneg_right (by unfold kernel; positivity))
  exact le_add_of_nonneg_right (by positivity)

/-- Bill all eight adaptive runs while returning exactly the shifted list. -/
theorem shiftedPins_spec {p : ℕ} (M : ℕ → ℕ) (A : Tail.Mat (3 + p) (3 + p))
    (v : Tail.Vec (3 + p)) (ρ : ℝ) (a : Word 3 → Word p) :
    let out := shiftedPins A v ρ a
    out.1 = Tail.Shifted.pinned ρ A v a ∧
      (∑ c, (out.2 c).bill M) ≤ 8 * (40 * kernel M (3 + p) * pinUnits (3 + p)) := by
  intro out
  have h (c : Word 3) : (out.2 c).bill M ≤ 40 * kernel M (3 + p) * pinUnits (3 + p) :=
    ((out.2 c).bill_le M).trans (mul_le_mul_of_nonneg_left
      ((out.2 c).le_cap (by omega)) (by unfold kernel; positivity))
  exact ⟨rfl, by simpa [Word] using Finset.sum_le_sum (s := Finset.univ) (fun c _ => h c)⟩

/-- Charge the observed sequence of first stopping indices, not a
deterministic cap or a separately supplied measurable trace. -/
theorem measurable_shiftedBranch_bill {p : ℕ} (M : ℕ → ℕ) (hd : p + 3 = n)
    (ρ : ℝ) (a : Word p) :
    Measurable fun t : Tail.Mat n p × Tail.Vec n => (shiftedBranch hd t.1 t.2 ρ a).2.bill M := by
  let pay := fun js : List ℕ => (js.map fun j => (trialOps M n j : ℝ)).sum
  have he (t : Tail.Mat n p × Tail.Vec n) :
      (shiftedBranch hd t.1 t.2 ρ a).2.bill M =
        pay ((Tail.Shifted.run t.1 t.2 ρ (calls n) a p 0).2.map Subtype.val) +
          ((Tail.selections (buckets n)).card + 1 : ℕ) * (sweepOps M n : ℝ) + kernel M n := by
    rw [PinRun.bill, ← (shiftedBranch_spec hd t.1 t.2 ρ a).2.1]
    simp only [pay, List.map_ofFn, Fin.sum_ofFn, Function.comp_apply]
    rfl
  simp_rw [he]
  exact ((Tail.Shifted.measurable_run_trace ρ (calls n) a p 0 pay).add
    measurable_const).add measurable_const

private theorem measurable_pinned_sum {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {A : Ω → Tail.Mat (3 + p) (3 + p)} {v : Ω → Tail.Vec (3 + p)} {a : Ω → Word 3 → Word p}
    (ha : Measurable A) (hv : Measurable v) (hw : Measurable a)
    (f : Word p → Tail.Mat (3 + p) p × Tail.Vec (3 + p) → ℝ) (hf : ∀ b, Measurable (f b)) :
    Measurable fun t => ∑ c, f (a t c)
      ((A t).submatrix id (Fin.natAdd 3), Tail.pinData (A t) (v t) c) := by
  have hB : Measurable fun t => (A t).submatrix id (Fin.natAdd 3) :=
    Matrix.measurable_iff.mpr fun _ _ => ha.eval_matrix
  refine Finset.measurable_sum _ fun c _ => ?_
  have hy := (Tail.measurable_pinData c).comp (ha.prodMk hv)
  exact Tail.measurable_switch ((measurable_pi_apply c).comp hw)
    (fun b t => f b ((A t).submatrix id (Fin.natAdd 3), Tail.pinData (A t) (v t) c))
    (fun b => (hf b).comp (hB.prodMk hy))

theorem measurable_shiftedPins_bill {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (M : ℕ → ℕ) (ρ : ℝ) {A : Ω → Tail.Mat (3 + p) (3 + p)} {v : Ω → Tail.Vec (3 + p)}
    {a : Ω → Word 3 → Word p} (ha : Measurable A) (hv : Measurable v) (hw : Measurable a) :
    Measurable fun t => ∑ c, ((shiftedPins (A t) (v t) ρ (a t)).2 c).bill M :=
  measurable_pinned_sum ha hv hw
    (fun b u => (shiftedBranch (Nat.add_comm p 3) u.1 u.2 ρ b).2.bill M)
    (measurable_shiftedBranch_bill M (Nat.add_comm p 3) ρ)

/-- Extra work on rejection only. The constant kernel charge includes the
Gram product for pair comparisons; the quick test does not pay for it. -/
def Run.bill (r : Run n C k) (M : ℕ → ℕ) : ℝ :=
  (r.visits : ℝ) * n + (∑ i, (r.pins i).bill M) +
    kernel M n * (1 + r.width * ((r.rounds : ℝ) * (logFactor n + logFactor n ^ k)))

theorem Run.preliminary_le (r : Run n C k) (M : ℕ → ℕ) : preliminary n ≤ r.work M := by
  refine le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right ?_)
  unfold kernel PinRun.units sweepUnits logFactor
  positivity

theorem Run.bill_le (r : Run n C k) (M : ℕ → ℕ) : r.bill M ≤ 40 * r.work M := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (r.pins i).bill_le M)
  rw [← Finset.mul_sum] at h
  have h0 : 0 ≤ (r.visits : ℝ) * n +
      kernel M n * (1 + r.width * ((r.rounds : ℝ) * (logFactor n + logFactor n ^ k))) := by
    unfold logFactor kernel
    positivity
  have hp : 0 ≤ preliminary n := by unfold preliminary logFactor; positivity
  unfold Run.bill Run.work
  linarith

theorem Run.le_cap (r : Run n C k) (M : ℕ → ℕ) (hn : 3 ≤ n) :
    r.work M ≤ fullWork M C k n := by
  have hk : 0 ≤ kernel M n := by unfold kernel; positivity
  have hv : (r.visits : ℝ) * n ≤ 8 * kernel M n := by
    have h : (r.visits : ℝ) ≤ 8 * n := by exact_mod_cast r.visits_le
    have hs : (n : ℝ) ^ 2 ≤ kernel M n := by
      unfold kernel
      linarith [Nat.cast_nonneg (α := ℝ) (M n),
        Nat.cast_nonneg (α := ℝ) (schurCost M (Nat.clog 2 n))]
    nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n)]
  have hp : (∑ i, (r.pins i).units) ≤ 8 * pinUnits n := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (r.pins i).le_cap hn)
  have ht : (r.width : ℝ) * (r.rounds * (logFactor n + logFactor n ^ k)) ≤
      spectralUnits C k n := by
    have h : 0 ≤ logFactor n := by unfold logFactor; positivity
    unfold spectralUnits
    exact mul_le_mul r.width_le (mul_le_mul_of_nonneg_right r.rounds_le (by positivity))
      (by positivity) (by unfold candidates; positivity)
  unfold Run.work fullWork
  linarith [mul_le_mul_of_nonneg_left hp hk, mul_le_mul_of_nonneg_left ht hk]

theorem preliminary_nonneg (n : ℕ) : 0 ≤ preliminary n := by
  unfold preliminary logFactor
  positivity

theorem preliminary_le (M : ℕ → ℕ) (C k n : ℕ) : preliminary n ≤ fullWork M C k n := by
  apply le_add_of_nonneg_right
  unfold kernel pinUnits sweepUnits spectralUnits candidates logFactor
  positivity

open MeasureTheory

abbrev Work := ∀ n : ℕ, ℝ → Observation n → ℝ
abbrev Event := ∀ n : ℕ, ℝ → Set (Observation n)

/-- The implementation interface: constant charges per indicated kernel
group, a preliminary path, and a trace for each expensive execution. -/
structure Accounting (M : ℕ → ℕ) (C k : ℕ) (work : Work) (extra : Event) : Prop where
  measurable : ∀ n ρ, Measurable (work n ρ)
  measurable_extra : ∀ n ρ, MeasurableSet (extra n ρ)
  charges : ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop, ∀ ρ : ℝ, 0 < ρ → ∀ z,
    0 ≤ work n ρ z ∧
    (z ∉ extra n ρ → work n ρ z ≤ D * preliminary n) ∧
    (z ∈ extra n ρ → ∃ r : Run n C k, work n ρ z ≤ D * r.work M)

variable {M : ℕ → ℕ} {work : Work} {extra : Event}

abbrev Traces (C k : ℕ) := ∀ n : ℕ, ℝ → Observation n → Run n C k

/-! ### Scoring subsets without a full matvec for each word -/

section Subsets

open BitFirst

variable {m : ℕ}

def flipSites (x : Word n) (S : Finset (Fin n)) : Word n :=
  fun i => if i ∈ S then !(x i) else x i

theorem flipSites_errors (x : Word n) (S : Finset (Fin n)) : errors (flipSites x S) x = S := by
  ext i
  by_cases hi : i ∈ S <;> simp [errors, flipSites, hi]

theorem flipSites_recover (x y : Word n) : flipSites x (errors y x) = y := by
  funext i
  cases hx : x i <;> cases hy : y i <;> simp [flipSites, errors, hx, hy]

def subsetScore (G : Fin n → Fin n → ℝ) (d : Vec n) (x : Word n)
    (S : Finset (Fin n)) : ℝ :=
  (∑ i ∈ S, signVal (x i) * d i) +
    ∑ i ∈ S, ∑ j ∈ S, signVal (x i) * signVal (x j) * G i j

/-- Only `G` restricted to `S × S` and the linear term on `S` are read.
The same formula handles empty, singleton and two-sign moves. -/
theorem subset_score (A : Design m n) (v : Vec m) (x : Word n) (S : Finset (Fin n)) :
    leastSquares A v (flipSites x S) - leastSquares A v x =
      4 * subsetScore (gram A) (applyAT A (v - predict A x)) x S := by
  let u := fun r => ∑ i ∈ S, A r i * signVal (x i)
  let e := v - predict A x
  have hr (r : Fin m) : v r - predict A (flipSites x S) r = e r + 2 * u r := by
    have h : predict A x r - predict A (flipSites x S) r = 2 * u r := by
      unfold predict applyA u
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine (Finset.sum_subset (Finset.subset_univ S) ?_).symm.trans ?_
      · intro i _ hi
        simp [flipSites, hi]
      · refine Finset.sum_congr rfl fun i hi => ?_
        simp only [flipSites, ite_eq_left hi, signVal_not]
        ring
    change _ = v r - predict A x r + _
    linarith
  have hl : (∑ r, e r * u r) = ∑ i ∈ S, signVal (x i) * applyAT A e i := by
    simp only [u, applyAT, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hq : (∑ r, u r ^ 2) =
      ∑ i ∈ S, ∑ j ∈ S, signVal (x i) * signVal (x j) * gram A i j := by
    simp only [u, gram, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [subsetScore, ← hl, ← hq, leastSquares, leastSquares, sqNorm, sqNorm,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  change (v r - predict A (flipSites x S) r) ^ 2 - e r ^ 2 = _
  rw [hr]
  ring

theorem score_order (A : Design m n) (v : Vec m) (x : Word n) (S T : Finset (Fin n)) :
    leastSquares A v (flipSites x S) ≤ leastSquares A v (flipSites x T) ↔
      subsetScore (gram A) (applyAT A (v - predict A x)) x S ≤
        subsetScore (gram A) (applyAT A (v - predict A x)) x T := by
  rw [← sub_le_sub_iff_right (leastSquares A v x), subset_score, subset_score,
    mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 4)]

/-- The apparently exponential filter in `subcube` is exactly a scan
over the retained sites. The minimizer statement also covers ties. -/
theorem local_scan (A : Design m n) (v : Vec m) (x : Word n) (a : ℝ) (L : ℕ) :
    let S := retain (field A v x) (near A v x a) L
    let f := subsetScore (gram A) (applyAT A (v - predict A x)) x
    S.card ≤ L ∧ localList A v x a L = S.powerset.image (flipSites x) ∧
      ∃ T ∈ S.powerset, localCheck A v x a L = flipSites x T ∧
        ∀ U ∈ S.powerset, f T ≤ f U := by
  intro S f
  have he : localList A v x a L = S.powerset.image (flipSites x) := by
    ext y
    rw [localList, mem_subcube, Finset.mem_image]
    exact ⟨fun h => ⟨_, Finset.mem_powerset.mpr h, flipSites_recover x y⟩, by
      rintro ⟨U, hu, rfl⟩
      rw [flipSites_errors]
      exact Finset.mem_powerset.mp hu⟩
  obtain ⟨ht, hmin⟩ := localCheck_spec A v x a L
  rw [he, Finset.mem_image] at ht
  obtain ⟨T, ht, hT⟩ := ht
  refine ⟨by unfold S; rw [retain_card]; exact min_le_left _ _, he, T, ht, hT.symm, fun U hU => ?_⟩
  rw [← score_order, hT]
  exact hmin _ (by rw [he]; exact Finset.mem_image_of_mem _ hU)

/-- Computing a restricted Gram costs at most `2 n k²`; evaluating one
quadratic on each subset costs at most `8 (1+k)²` per mask. -/
def localOps (n k : ℕ) := 2 * n * k ^ 2 + 8 * (1 + k) ^ 2 * 2 ^ k

theorem localOps_le (hn : 1 < n) (hk : k ≤ Nat.clog 2 n) :
    localOps n k ≤ 18 * n * (1 + Nat.clog 2 n) ^ 2 ∧
      localOps n k ≤ 18 * (1 + Nat.clog 2 n) * n ^ 2 := by
  have hl : 1 + Nat.clog 2 n ≤ n := by
    have h : n ≤ 2 ^ (n - 1) := by
      have := Nat.lt_pow_self (n := n - 1) (by decide : 1 < 2)
      omega
    have := Nat.clog_le_of_le_pow h
    omega
  have h₁ : localOps n k ≤ 18 * n * (1 + Nat.clog 2 n) ^ 2 := by
    calc
      _ ≤ 2 * n * (1 + Nat.clog 2 n) ^ 2 + 8 * (1 + Nat.clog 2 n) ^ 2 * (2 * n) := by
        unfold localOps
        have hp := (Nat.pow_le_pow_right (by decide : 0 < 2) hk).trans (padded_bound hn)
        gcongr
        omega
      _ = _ := by ring
  refine ⟨h₁, h₁.trans ?_⟩
  rw [sq, sq]
  nlinarith only [Nat.mul_le_mul_left (18 * n * (1 + Nat.clog 2 n)) hl]

end Subsets

namespace Circuit

/-! ### Scoring a computed list and preserving the detector's tie rule -/

open BitFirst Matrix

variable {Ω α : Type} {S : Bank Ω} {M : ℕ → ℕ} {p b m : ℕ}

private theorem Known.minimum {x y : Ω → ℝ} (hx : Known S x) (hy : Known S y) :
    Segment S 1 (insert (fun t => min (x t) (y t)) S) := by
  refine ⟨Set.subset_insert _ _, ?_⟩
  intro α f c rest
  refine .test hx hy (fun _ => Nat.le_add_right _ _) ?_ ?_
  · let P := fun t => x t ≤ y t
    refine rest.transport Subtype.val id (feeds_of ?_) (fun _ => by omega)
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · have he (t : Subtype P) : min (x t.val) (y t.val) = x t.val := min_eq_left t.property
      simp only [he]
      exact hx.restrict P
    · exact Known.restrict (Or.inl hz) P
  · let P := fun t => ¬x t ≤ y t
    refine rest.transport Subtype.val id (feeds_of ?_) (fun _ => by omega)
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · have he (t : Subtype P) : min (x t.val) (y t.val) = y t.val :=
        min_eq_right (le_of_not_ge t.property)
      simp only [he]
      exact hy.restrict P
    · exact Known.restrict (Or.inl hz) P

theorem minimum (f : Ω → α → ℝ) {s : Finset α} (hs : s.Nonempty)
    (hf : ∀ i ∈ s, Known S (fun t => f t i)) :
    ∃ T, Segment S s.card T ∧ Known T (fun t => s.inf' hs (f t)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s hi ih =>
    have hx := hf i (Finset.mem_insert_self _ _)
    rcases s.eq_empty_or_nonempty with rfl | h
    · exact ⟨_, (Program.idle _ _).segment, hx⟩
    obtain ⟨T, q, hq⟩ := ih h fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have r := (hx.mono q.incl).minimum hq
    rw [Finset.card_insert_of_notMem hi]
    simp only [Finset.inf'_insert h]
    exact ⟨_, q.seq r, Or.inl (Set.mem_insert _ _)⟩

/-- One pass for the minimum value and one to determine all its ties.
The chosen label is determined by that set, even for repeated scores. -/
theorem min_image [Nonempty α] (f : Ω → α → ℝ) {s : Finset α} (hs : s.Nonempty)
    (hf : ∀ i ∈ s, Known S (fun t => f t i)) :
    Decision _ S (fun t => (Finset.exists_min_image s (f t) hs).choose) (fun _ => 2 * s.card) := by
  obtain ⟨_, q, hq⟩ := minimum f hs hf
  rw [two_mul]
  refine q.run (tests s (fun i t => f t i) (fun _ t => s.inf' hs (f t))
    (fun i hi => (hf i hi).mono q.incl) (fun _ _ => hq) ?_)
  intro u v h
  apply chosen_eq
  intro i
  refine and_congr_right fun hi => ?_
  rw [← Finset.le_inf'_iff hs, ← Finset.le_inf'_iff hs]
  exact h i hi

private theorem squared {u : Ω → Vec n} (hu : Coords S u) :
    Scalar S (2 * n) (fun t => sqNorm (u t)) := by
  have h := dot (fun i t => u t i) (fun i t => u t i) hu hu Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at h
  simp only [sqNorm, sq]
  exact h.weaken (Nat.sub_le _ _)

theorem physical_program (n : ℕ) (ρ : ℝ) :
    ∃ T, Program (inputs n) (n ^ 2) T ∧ Entries T (fun z => Matrix.of (physical ρ z.1)) := by
  obtain ⟨_, q, hq⟩ := matrix (k := 1) (fun z : Observation n => Matrix.of (physical ρ z.1))
    fun i j => (Known.const _ (√(ρ / n))).read.mul ((channel n) i j).read
  simp only [Fintype.card_fin, mul_one, ← sq] at q
  exact ⟨_, q, hq⟩

private theorem score_batch (hm : SquareProduct n m) {A : Ω → Design n n} {v : Ω → Vec n}
    (ha : Entries S (fun t => Matrix.of (A t))) (hv : Coords S v)
    (s : Finset (Word n)) (hs : s.card ≤ n) :
    ∃ T, Program S (m + 3 * n ^ 2) T ∧
      ∀ x ∈ s, Known T (fun t => leastSquares (A t) (v t) x) := by
  let X := Matrix.of fun i (x : s) => signVal (x.val i)
  have hi : Fintype.card s ≤ n := by rwa [Fintype.card_coe]
  obtain ⟨T, q, hq⟩ := hm.rect (Fintype.card_fin n).le (Fintype.card_fin n).le hi
    ha (B := fun _ => X) (fun _ _ => Known.const _ _)
  have h (x : s) : Scalar T (3 * n) (fun t => leastSquares (A t) (v t) x.val) := by
    let e := fun t => v t - predict (A t) x.val
    obtain ⟨_, a, he⟩ := tabulate (k := 1) (fun i t => e t i) fun i =>
      ((hv i).mono q.incl).read.sub (hq i x).read
    obtain ⟨_, b, hb⟩ := squared (u := e) he
    rw [Fintype.card_fin, Nat.mul_one] at a
    exact ⟨_, (a.seq b).weaken (by omega), hb⟩
  obtain ⟨_, r, hr⟩ := tabulate _ h
  refine ⟨_, (q.seq r).weaken ?_, fun x hx => hr ⟨x, hx⟩⟩
  exact Nat.add_le_add_left ((Nat.mul_le_mul_right _ hi).trans_eq (by ring)) _

private theorem score_batches (hm : SquareProduct n m) {A : Ω → Design n n} {v : Ω → Vec n}
    (ha : Entries S (fun t => Matrix.of (A t))) (hv : Coords S v)
    (s : Finset (Word n)) (hs : s.card ≤ b * n) :
    ∃ T, Program S (b * (m + 3 * n ^ 2)) T ∧
      ∀ x ∈ s, Known T (fun t => leastSquares (A t) (v t) x) := by
  induction b generalizing s with
  | zero =>
    simp only [zero_mul, Nat.le_zero, Finset.card_eq_zero] at hs
    exact ⟨_, .idle _ _, by simp [hs]⟩
  | succ b ih =>
    obtain ⟨u, hu, he⟩ := Finset.exists_subset_card_eq (min_le_right n s.card)
    rw [Nat.succ_mul] at hs ⊢
    obtain ⟨_, q, hq⟩ := ih (s \ u) (by rw [Finset.card_sdiff_of_subset hu]; omega)
    obtain ⟨_, a, ha'⟩ := score_batch hm ha hv u (by omega)
    obtain ⟨_, r, hr⟩ := a.enlarge q.incl
    refine ⟨_, q.seq r, fun x hx => ?_⟩
    by_cases h : x ∈ u
    · exact (ha' _ h).mono hr
    · exact (hq _ (Finset.mem_sdiff.mpr ⟨hx, h⟩)).mono r.incl

def select (ρ : ℝ) (z : Observation n) (x : Word n) (s : Finset (Word n)) :=
  (Finset.exists_min_image (insert x s) (cost ρ z) (Finset.insert_nonempty _ _)).choose

theorem select_program (hm : SquareProduct n m) (ρ : ℝ) (x : Word n) (s : Finset (Word n))
    (hs : (insert x s).card ≤ b * n) :
    Decision _ (inputs n) (fun z => select ρ z x s) (fun _ => n ^ 2 + b * (m + 5 * n ^ 2)) := by
  obtain ⟨_, q, hq⟩ := physical_program n ρ
  obtain ⟨T, r, hr⟩ := score_batches hm (A := fun z => physical ρ z.1) hq
    ((data n).mono q.incl) _ hs
  have h (y) (hy : y ∈ insert x s) : Known T (fun z => cost ρ z y) := by
    simp_rw [cost_eq_leastSquares]
    exact hr _ hy
  have pick := min_image (cost ρ) (Finset.insert_nonempty x s) h
  refine (q.segment.run (r.segment.run pick)).weaken fun _ => Nat.add_le_add_left ?_ _
  have hl := hs.trans (Nat.mul_le_mul_left b (Nat.le_self_pow (by decide : 2 ≠ 0) n))
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hl) _).trans_eq (by ring)

theorem select_pinned_program (hm : ∀ n, SquareProduct n (M n)) (ρ : ℝ)
    (a : Word 3 → Word p) (x : Word (3 + p)) :
    Decision _ (inputs (3 + p)) (fun z => select ρ z x (Tail.pinnedList ρ z a)) (fun _ =>
      pinnedOps M (3 + p) + ((3 + p) ^ 2 + 8 * lineCount (3 + p) * (M (3 + p) + 5 * (3 + p) ^ 2))) := by
  refine (pinnedList_program hm ρ a).follow fun s => ?_
  let P := fun z => Tail.pinnedList ρ z a = s
  have he (t : Subtype P) : Tail.pinnedList ρ t.val a = s := t.property
  simp_rw [he]
  by_cases hs : (insert x s).card ≤ 8 * lineCount (3 + p) * (3 + p)
  · exact (select_program (hm _) ρ x s hs).under P
  · exact .ret x fun t => (hs (he t ▸ pinnedList_card ρ t.val a x)).elim

theorem residual (hm : m ≤ n) {A : Ω → Design m n} {v : Ω → Vec m} {u : Ω → Vec n}
    (ha : Entries S (fun t => Matrix.of (A t))) (hv : Coords S v) (hu : Coords S u) :
    ∃ T, Program S (3 * n ^ 2) T ∧ Coords T (fun t => v t - applyA (A t) (u t)) := by
  obtain ⟨_, q, hq⟩ := rectVec ((Fintype.card_fin m).le.trans hm) (Fintype.card_fin n).le ha hu
  obtain ⟨_, r, hr⟩ := tabulate (k := 1) (fun i t => v t i - applyA (A t) (u t) i)
    fun i => ((hv i).mono q.incl).read.sub (hq i).read
  rw [Fintype.card_fin, Nat.mul_one] at r
  have : n ≤ n ^ 2 := Nat.le_self_pow (by decide) _
  exact ⟨_, (q.seq r).weaken (by omega), hr⟩

private theorem gradient (hm : m ≤ n) {A : Ω → Design m n} {v : Ω → Vec m} {u : Ω → Vec n}
    (ha : Entries S (fun t => Matrix.of (A t))) (hv : Coords S v) (hu : Coords S u) :
    ∃ T, Program S (5 * n ^ 2) T ∧ Coords T (fun t => v t - applyA (A t) (u t)) ∧
      Coords T (fun t => applyAT (A t) (v t - applyA (A t) (u t))) := by
  obtain ⟨_, q, he⟩ := residual hm ha hv hu
  obtain ⟨_, r, hr⟩ := rectVec (Fintype.card_fin n).le ((Fintype.card_fin m).le.trans hm)
    (ha.transpose.mono q.incl) he
  exact ⟨_, (q.seq r).weaken (by omega), he.mono r.incl, hr⟩

private def neighbors (x : Word n) : Finset (Word n) :=
  insert x (Finset.univ.filter fun y => hammingDist x y ≤ 2)

private theorem neighbors_error {x y : Word n} (hy : y ∈ neighbors x) :
    (errors y x).card ≤ 2 := by
  change hammingDist y x ≤ 2
  rw [hammingDist_comm]
  rcases Finset.mem_insert.mp hy with rfl | hy
  · simp
  · exact (Finset.mem_filter.mp hy).2

private theorem neighbors_card (hn : 0 < n) (x : Word n) : (neighbors x).card ≤ 3 * n ^ 2 := by
  let masks := fun j => Finset.powersetCard j (Finset.univ : Finset (Fin n))
  refine le_trans (b := ((Finset.range 3).biUnion masks).card)
    (Finset.card_le_card_of_injOn (fun y => errors y x) ?_ ?_) ?_
  · intro y hy
    exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le (neighbors_error hy)),
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
  · intro y _ w _ he
    exact (flipSites_recover x y).symm.trans
      ((congrArg (flipSites x) he).trans (flipSites_recover x w))
  · refine Finset.card_biUnion_le.trans (le_trans (b := ∑ _ ∈ Finset.range 3, n ^ 2) ?_ (by simp))
    refine Finset.sum_le_sum fun j hj => ?_
    rw [show masks j = _ from rfl, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right hn
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))

private theorem pair_score {G : Ω → Design n n} {d : Ω → Vec n}
    (hG : Entries S (fun t => Matrix.of (G t))) (hd : Coords S d) (x : Word n)
    (s : Finset (Fin n)) (hs : s.card ≤ 2) :
    Scalar S 11 (fun t => subsetScore (G t) (d t) x s) := by
  have a := dot (fun i _ => signVal (x i)) (fun i t => d t i) (fun _ => Known.const _ _) hd s
  have b := dot (fun ij : Fin n × Fin n => fun _ => signVal (x ij.1) * signVal (x ij.2))
    (fun ij t => G t ij.1 ij.2) (fun _ => Known.const _ _) (fun ij => hG ij.1 ij.2)
    (s ×ˢ s)
  simp only [Finset.sum_product, Finset.card_product] at b
  exact (a.add b).weaken (by have := Nat.mul_le_mul hs hs; omega)

def finish (ρ : ℝ) (z : Observation n) (x : Word n) :=
  select ρ z x (Finset.univ.filter fun y => hammingDist x y ≤ 2)

/-- A single Gram product and two matvecs suffice for the entire
Hamming ball, including ties, without scanning the ambient hypercube. -/
theorem finish_program (hm : SquareProduct n m) (hn : 0 < n) (ρ : ℝ) (x : Word n) :
    Decision _ (inputs n) (fun z => finish ρ z x) (fun _ => m + 45 * n ^ 2) := by
  let A := fun z : Observation n => physical ρ z.1
  let d := fun z => applyAT (A z) (z.2 - predict (A z) x)
  let f := fun z y => subsetScore (BitFirst.gram (A z)) (d z) x (errors y x)
  have hs : (neighbors x).Nonempty := Finset.insert_nonempty _ _
  have he (z) : finish ρ z x = (Finset.exists_min_image (neighbors x) (f z) hs).choose := by
    apply chosen_eq
    intro y
    refine and_congr_right fun _ => forall_congr' fun w => forall_congr' fun _ => ?_
    have h := score_order (A z) z.2 x (errors y x) (errors w x)
    rw [flipSites_recover, flipSites_recover] at h
    rw [cost_eq_leastSquares, cost_eq_leastSquares]
    exact h
  obtain ⟨_, q, hq⟩ := physical_program n ρ
  obtain ⟨_, r, _, hd⟩ := gradient le_rfl (A := A) (u := fun _ => symbols x) hq
    ((data n).mono q.incl) (fun _ => Known.const _ _)
  have hA := hq.mono r.incl
  obtain ⟨T, u, hG⟩ := hm hA.transpose hA
  have h (y : neighbors x) : Scalar T 11 (fun z => f z y.val) :=
    pair_score (G := fun z => BitFirst.gram (A z)) (d := d) hG (hd.mono u.incl) x _
      (neighbors_error y.property)
  obtain ⟨_, v, hv⟩ := tabulate _ h
  have pick := min_image f hs (fun y hy => hv ⟨y, hy⟩)
  simp_rw [he]
  refine ((((q.seq r).seq u).seq v).segment.run pick).weaken fun _ => ?_
  rw [Fintype.card_coe]
  have := neighbors_card hn x
  omega

def tailOps (M : ℕ → ℕ) (n : ℕ) :=
  pinnedOps M n + (n ^ 2 + 8 * lineCount n * (M n + 5 * n ^ 2)) + (M n + 45 * n ^ 2)

/-- The expensive pinned fallback, with the already computed incumbent
and starts as discrete arguments. No statistical condition on the input. -/
theorem tail_program (hm : ∀ n, SquareProduct n (M n)) (ρ : ℝ)
    (a : Word 3 → Word p) (x : Word (3 + p)) :
    Decision _ (inputs (3 + p))
      (fun z => finish ρ z (select ρ z x (Tail.pinnedList ρ z a))) (fun _ => tailOps M (3 + p)) := by
  exact (select_pinned_program hm ρ a x).bind (fun y z => finish ρ z y)
    (finish_program (hm _) (by omega) ρ)

theorem tailOps_le (M : ℕ → ℕ) (C k n : ℕ) : (tailOps M n : ℝ) ≤ 40 * fullWork M C k n := by
  have hk : 0 ≤ kernel M n := by unfold kernel; positivity
  have h₀ : (M n : ℝ) + 48 * (n : ℝ) ^ 2 + 48 * n ≤ 96 * kernel M n := by
    have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      exact_mod_cast (Nat.le_self_pow (by decide : 2 ≠ 0) n)
    unfold kernel
    linarith [Nat.cast_nonneg (α := ℝ) (M n), Nat.cast_nonneg (α := ℝ) (schurCost M (Nat.clog 2 n))]
  have h₁ := mul_le_mul_of_nonneg_left (trialOps_le M n (steps n)) (Nat.cast_nonneg (α := ℝ) (calls n))
  have hl : lineOps M n + (M n + 5 * n ^ 2) ≤ sweepOps M n := by
    unfold lineOps terminalOps sweepOps
    simp only [add_mul]
    omega
  have hc : (lineCount n : ℝ) ≤ 2 ^ buckets n := by exact_mod_cast all_sweeps_le n
  have h₂ := mul_le_mul hc ((Nat.cast_le.mpr hl).trans (sweepOps_le M n)) (by positivity)
    (by positivity)
  have h₃ : 0 ≤ kernel M n * spectralUnits C k n := by
    unfold spectralUnits candidates logFactor
    positivity
  unfold tailOps pinnedOps branchOps fullWork pinUnits
  push_cast at h₂ ⊢
  linarith only [h₀, h₁, h₂, h₃, hk, preliminary_nonneg n]

end Circuit

/-- A shared pass over each of the two training trajectories takes
`14 J + 24` steps. Charge training and validation scores for the whole
menu, the extra incumbent, and the parallel candidate on the training rows. -/
def trainUnits (J : ℕ) : ℕ :=
  48 + 8 * (J + (4 * J + 80)) + 12 * (14 * J + 24) + 10 * (14 * J + 26)

/-- The warm word is supplied (e.g. constant). In the local band reserve
the restricted Gram and mask scan; these do not run on the quick path. -/
def frontOps (n : ℕ) (ρ : ℝ) : ℕ :=
  let L := Nat.clog 2 n
  let J := 1 + Nat.clog 2 L
  let T := min J ⌈ρ ^ (1 / 4 : ℝ)⌉₊
  let K := 4 * J + 80 + if (n : ℝ) ^ (9 / 10 : ℝ) < ρ then 2 * L + 4 else 0
  let scan := if 4 * (L : ℝ) / 3 ≤ ρ ∧ ρ < 6 * L then 18 * (1 + L) else 0
  (if 1 < n ∧ ρ ≤ (L : ℝ) / 8 then trainUnits J else 64 + 8 * (T + K) + scan) * n ^ 2

theorem frontOps_le (n : ℕ) (ρ : ℝ) : (frontOps n ρ : ℝ) ≤ 800 * preliminary n := by
  have hl : Nat.clog 2 (Nat.clog 2 n) ≤ Nat.clog 2 n :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide : 1 < 2)).le
  rw [preliminary, logFactor, mul_comm ((n : ℝ) ^ 2), ← mul_assoc]
  suffices frontOps n ρ ≤ 800 * (1 + Nat.clog 2 n) * n ^ 2 by exact_mod_cast this
  unfold frontOps
  apply Nat.mul_le_mul_right
  split
  · rename_i h
    have := Nat.clog_pos (by decide : 1 < 2) h.1
    unfold trainUnits
    by_cases he : Nat.clog 2 n = 1
    · rw [he, Nat.clog_of_right_le_one le_rfl]; decide
    · omega
  · split_ifs <;> omega

open Classical in
def chargedWork (M : ℕ → ℕ) (runs : Traces C k) (extra : Event) : Work :=
  fun n ρ z => (frontOps n ρ : ℝ) + if z ∈ extra n ρ then (runs n ρ z).bill M else 0

theorem charged_quick (runs : Traces C k) {ρ : ℝ} {z : Observation n}
    (hz : z ∉ extra n ρ) : chargedWork M runs extra n ρ z = frontOps n ρ := by
  rw [chargedWork, ite_eq_right hz, add_zero]

/-- For the displayed trace charges the accounting hypotheses are consequences
of measurability alone. No expectation or worst-case estimate is an input. -/
theorem charged_accounting (runs : Traces C k)
    (hr : ∀ n ρ, Measurable fun z => (runs n ρ z).bill M)
    (he : ∀ n ρ, MeasurableSet (extra n ρ)) :
    Accounting M C k (chargedWork M runs extra) extra := by
  refine ⟨fun n ρ => measurable_const.add (Measurable.ite (he n ρ) (hr n ρ) measurable_const), he,
    840, by norm_num, Eventually.of_forall fun n ρ _ z => ?_⟩
  have h := frontOps_le n ρ
  by_cases hz : z ∈ extra n ρ
  · rw [chargedWork, ite_eq_left hz]
    refine ⟨?_, fun h => (h hz).elim, fun _ => ⟨runs n ρ z, ?_⟩⟩
    · unfold Run.bill PinRun.bill kernel logFactor
      positivity
    · linarith [(runs n ρ z).bill_le M, (runs n ρ z).preliminary_le M]
  · rw [charged_quick runs hz]
    exact ⟨Nat.cast_nonneg _, fun _ => by linarith [preliminary_nonneg n],
      fun h => (hz h).elim⟩

theorem Accounting.bounds (h : Accounting M C k work extra) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop, ∀ ρ : ℝ, 0 < ρ → ∀ z,
      ‖work n ρ z‖ ≤ D * fullWork M C k n ∧
      ‖work n ρ z‖ ≤ D * preliminary n +
        (extra n ρ).indicator (fun _ => D * fullWork M C k n) z := by
  obtain ⟨D, hD, hb⟩ := h.charges
  refine ⟨D, hD, ?_⟩
  filter_upwards [hb, eventually_ge_atTop 3] with n hn hn3
  intro ρ hρ z
  obtain ⟨h0, hquick, hfull⟩ := hn ρ hρ z
  rw [Real.norm_of_nonneg h0]
  by_cases hz : z ∈ extra n ρ
  · obtain ⟨r, hr⟩ := hfull hz
    have hu := hr.trans (mul_le_mul_of_nonneg_left (r.le_cap M hn3) hD.le)
    rw [Set.indicator_of_mem hz]
    exact ⟨hu, hu.trans (le_add_of_nonneg_left (mul_nonneg hD.le (preliminary_nonneg n)))⟩
  · rw [Set.indicator_of_notMem hz, add_zero]
    exact ⟨(hquick hz).trans (mul_le_mul_of_nonneg_left (preliminary_le M C k n) hD.le),
      hquick hz⟩

theorem Accounting.worst_case (h : Accounting M C k work extra)
    {f : ℕ → ℝ} (hf : fullWork M C k =O[atTop] f) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n in atTop, ∀ ρ : ℝ, 0 < ρ → ∀ z, ‖work n ρ z‖ ≤ A * ‖f n‖ := by
  obtain ⟨D, hD, hb⟩ := h.bounds
  obtain ⟨B, hB, hf'⟩ := hf.exists_pos
  refine ⟨D * B, mul_pos hD hB, ?_⟩
  filter_upwards [hb, isBigOWith_iff.mp hf'] with n hn hfn
  intro ρ hρ z
  rw [mul_assoc]
  exact (hn ρ hρ z).1.trans (mul_le_mul_of_nonneg_left
    ((Real.le_norm_self _).trans hfn) hD.le)

/-! ### Gaussian mean work -/

/-- Push the uniform sign prior and the independent standard normal channel
and noise through the actual observation map of the model. -/
def observationLaw (n : ℕ) (ρ : ℝ) : Measure (Observation n) :=
  ((PMF.uniformOfFintype (Word n)).toMeasure.prod
    ((channelLaw n).prod (normalVec n))).map fun s =>
      (s.2.1, observe ρ s.2.1 s.1 s.2.2)

instance (n : ℕ) (ρ : ℝ) : IsProbabilityMeasure (observationLaw n ρ) := by
  have hs : Measurable signVal := measurable_of_finite _
  have h : Measurable fun s : Word n × Channel n × Vec n =>
      (s.2.1, observe ρ s.2.1 s.1 s.2.2) := by unfold observe signal; fun_prop
  unfold observationLaw
  exact (Measure.isProbabilityMeasure_map_iff h.aemeasurable).mpr inferInstance

/-- The statistical input concerns *frequency*, uniformly in SNR; it is
not an assumption on the expectation of the cost or on detection risk. -/
def GaussianFrequency (extra : Event) : Prop :=
  ∃ A b : ℝ, 0 < A ∧ 0 < b ∧ ∀ᶠ n in atTop, ∀ ρ : ℝ, 0 < ρ →
    (observationLaw n ρ).real (extra n ρ) ≤ A * exp (-b * (n : ℝ) ^ (9 / 10 : ℝ))

theorem negligible_extra {a b : ℝ} (hb : 0 < b) {f : ℕ → ℝ}
    (hf : f =O[atTop] (fun n => (n : ℝ) ^ a)) :
    (fun n : ℕ => exp (-b * (n : ℝ) ^ (9 / 10 : ℝ)) * f n) =o[atTop] (fun _ => (1 : ℝ)) := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 10)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h := (isLittleO_exp_neg_mul_rpow_atTop hb (-a / (9 / 10))).comp_tendsto ht
  refine (h.mul_isBigO hf).congr' (EventuallyEq.refl _ _) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply]
  rw [← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity),
    show (9 / 10 : ℝ) * (-a / (9 / 10)) + a = 0 by ring, Real.rpow_zero]

theorem event_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : Set Ω} {g : Ω → ℝ} {u v : ℝ} (he : MeasurableSet E) (hg : Measurable g)
    (h : ∀ z, ‖g z‖ ≤ u + E.indicator (fun _ => v) z) :
    Integrable g μ ∧ ‖∫ z, g z ∂μ‖ ≤ u + μ.real E * v := by
  have hi := (integrable_const (μ := μ) u).add ((integrable_const v).indicator he)
  have ha := ae_of_all μ h
  refine ⟨hi.mono' hg.aestronglyMeasurable ha, (norm_integral_le_of_norm_le hi ha).trans_eq ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) ((integrable_const _).indicator he),
    integral_const, integral_indicator_const _ he]
  simp [smul_eq_mul]

def meanWork (work : Work) (n : ℕ) (ρ : ℝ) : ℝ := ∫ z, work n ρ z ∂observationLaw n ρ

private theorem expected_of_envelope {a D : ℝ} (ha : 2 ≤ a) (hm : ProductBound M a)
    (hmeas : ∀ n ρ, Measurable (work n ρ)) (he : ∀ n ρ, MeasurableSet (extra n ρ))
    (hg : GaussianFrequency extra) (hD : 0 < D)
    (hcost : ∀ᶠ n in atTop, ∀ ρ : ℝ, 0 < ρ → ∀ z,
      ‖work n ρ z‖ ≤ D * preliminary n +
        (extra n ρ).indicator (fun _ => D * fullWork M C k n) z) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, ∀ ρ : ℝ, 0 < ρ →
      Integrable (work n ρ) (observationLaw n ρ) ∧
      ‖meanWork work n ρ‖ ≤ K * ((n : ℝ) ^ 2 * log n) := by
  obtain ⟨A, b, hA, hb, hfreq⟩ := hg
  have hw := absorb_log_sq (by norm_num : (0 : ℝ) < 1 / 2) (full_work_bound C k ha hm)
  have h1 : (fun _ : ℕ => (1 : ℝ)) =O[atTop] (fun n => (n : ℝ) ^ 2 * log n) := by
    refine IsBigO.of_bound' ?_
    filter_upwards [eventually_log, eventually_ge_atTop 1] with n hl hn
    rw [norm_one, Real.norm_of_nonneg (by positivity)]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (Nat.one_le_cast.mpr hn)) hl
  have hbudget := (preliminary_bound.const_mul_left D).add
    (((negligible_extra hb hw).isBigO.trans h1).const_mul_left (A * D))
  obtain ⟨K, hK, hbudget'⟩ := hbudget.exists_pos
  refine ⟨K, hK, ?_⟩
  filter_upwards [hfreq, hcost, isBigOWith_iff.mp hbudget', eventually_log] with n hf hc hu hl
  intro ρ hρ
  have hf0 := (preliminary_nonneg n).trans (preliminary_le M C k n)
  obtain ⟨hi, he⟩ := event_integral (μ := observationLaw n ρ) (he n ρ) (hmeas n ρ) (hc ρ hρ)
  refine ⟨hi, he.trans ?_⟩
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ 2 * log n)] at hu
  refine le_trans ?_ ((Real.le_norm_self _).trans hu)
  linarith [mul_le_mul_of_nonneg_right (hf ρ hρ) (mul_nonneg hD.le hf0)]

theorem expected_work_uniform {a : ℝ} (ha : 2 ≤ a) (hm : ProductBound M a)
    (h : Accounting M C k work extra) (hg : GaussianFrequency extra) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, ∀ ρ : ℝ, 0 < ρ →
      Integrable (work n ρ) (observationLaw n ρ) ∧
      ‖meanWork work n ρ‖ ≤ K * ((n : ℝ) ^ 2 * log n) := by
  obtain ⟨D, hD, hcost⟩ := h.bounds
  refine expected_of_envelope (C := C) (k := k) ha hm h.measurable h.measurable_extra hg hD ?_
  filter_upwards [hcost] with n hc using fun ρ hρ z => (hc ρ hρ z).2

/-- In particular the SNR may vary arbitrarily with the dimension. -/
theorem expected_work {a : ℝ} (ha : 2 ≤ a) (hm : ProductBound M a)
    (h : Accounting M C k work extra) (hg : GaussianFrequency extra)
    {ρ : ℕ → ℝ} (hρ : ∀ᶠ n in atTop, 0 < ρ n) :
    (fun n => meanWork work n (ρ n)) =O[atTop] (fun n => (n : ℝ) ^ 2 * log n) := by
  obtain ⟨K, hK, hu⟩ := expected_work_uniform ha hm h hg
  refine IsBigO.of_bound K ?_
  filter_upwards [hu, hρ] with n hn hp
  exact (hn _ hp).2.trans (mul_le_mul_of_nonneg_left (Real.le_norm_self _) hK.le)

/-! ### Probability of failing the quick tests at truth -/

open BitFirst
open ProbabilityTheory (mgf mgf_map mgf_pos_iff measure_ge_le_exp_mul_mgf
  stdGaussian map_pi_eq_stdGaussian stdGaussian_map)
open scoped RealInnerProductSpace

private theorem prod_fiber_bound {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Set (α × β)} {b : ℝ} (hs : MeasurableSet S)
    (h : ∀ x, ν.real (Prod.mk x ⁻¹' S) ≤ b) : (μ.prod ν).real S ≤ b := by
  have hi : Integrable (S.indicator (1 : α × β → ℝ)) (μ.prod ν) :=
    (integrable_const (1 : ℝ)).indicator hs
  rw [← integral_indicator_one hs, integral_prod _ hi]
  refine (integral_mono hi.integral_prod_left (integrable_const b) fun x => ?_).trans_eq (by simp)
  change (∫ y, (Prod.mk x ⁻¹' S).indicator (1 : β → ℝ) y ∂ν) ≤ b
  rw [integral_indicator_one (hs.preimage measurable_prodMk_left)]
  exact h x

theorem noise_norm_tail (n : ℕ) :
    (normalVec n).real {w | 3 * (n : ℝ) / 2 ≤ sqNorm w} ≤ exp (-(n : ℝ) / 40) := by
  have h := GaussianTails.norm_sq_upper n (3 * n / 2)
  have he : (normalVec n).map (WithLp.toLp 2) = stdGaussian (GaussianTails.Vec n) :=
    map_pi_eq_stdGaussian
  rw [← he, measureReal_def, Measure.map_apply (by fun_prop)
    (measurableSet_le measurable_const (by fun_prop))] at h
  simp only [Set.preimage_ofPred_eq, EuclideanSpace.real_norm_sq_eq] at h
  refine h.trans ?_
  rw [← Real.exp_log (by positivity : 0 < √2), ← Real.exp_nat_mul, ← Real.exp_add,
    Real.log_sqrt (by norm_num), Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left (Real.log_two_lt_d9.le) (Nat.cast_nonneg n)]

private theorem projection_mgf (a : Vec n) (t : ℝ) :
    mgf (projection a) (normalVec n) t = exp (sqNorm a * t ^ 2 / 2) := by
  have he : projection a =
      (fun w : GaussianTails.Vec n => ⟪WithLp.toLp 2 a, w⟫) ∘ WithLp.toLp 2 := by
    funext w
    simp [projection, PiLp.inner_apply, mul_comm]
  rw [he, ← mgf_map (by fun_prop) (by fun_prop), normalVec, map_pi_eq_stdGaussian,
    GaussianTails.inner_mgf, EuclideanSpace.real_norm_sq_eq]
  rfl

private theorem projection_upper {a : Vec n} (ha : sqNorm a ≤ 2) {ρ : ℝ} (hρ : 0 < ρ) :
    (normalVec n).real {w | √ρ / 3 ≤ projection a w} ≤ exp (-ρ / 36) := by
  have hp : 0 < mgf (projection a) (normalVec n) (√ρ / 6) := by rw [projection_mgf]; positivity
  refine (measure_ge_le_exp_mul_mgf _ (by positivity) (mgf_pos_iff.mp hp)).trans ?_
  rw [projection_mgf, ← Real.exp_add, Real.exp_le_exp]
  nlinarith only [Real.sq_sqrt hρ.le, mul_le_mul_of_nonneg_right ha (sq_nonneg √ρ)]

theorem projection_two_sided {a : Vec n} (ha : sqNorm a ≤ 2) {ρ : ℝ} (hρ : 0 < ρ) :
    (normalVec n).real {w | √ρ / 3 ≤ |projection a w|} ≤ 2 * exp (-ρ / 36) := by
  have hn : sqNorm (-a) ≤ 2 := by simpa [sqNorm] using ha
  rw [two_mul]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add (projection_upper ha hρ) (projection_upper hn hρ)))
  intro w hw
  have he : projection (-a) w = -projection a w := by simp [projection, Finset.sum_neg_distrib]
  change √ρ / 3 ≤ projection a w ∨ √ρ / 3 ≤ projection (-a) w
  rw [he]
  exact le_abs.mp hw

/-- Only columns of bounded norm are tested here. The first-ball restricted
Gram event supplies that bound; we do not condition the noise on success. -/
def noiseException (n : ℕ) (ρ : ℝ) : Set (Channel n × Vec n) :=
  {s | 3 * (n : ℝ) / 2 ≤ sqNorm s.2} ∪ ⋃ i : Fin n,
    {s | sqNorm (column i (unitDesign s.1)) ≤ 2 ∧
      √ρ / 3 ≤ |projection (column i (unitDesign s.1)) s.2|}

theorem noiseException_bound (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ((channelLaw n).prod (normalVec n)).real (noiseException n ρ) ≤
      exp (-(n : ℝ) / 40) + n * (2 * exp (-ρ / 36)) := by
  apply prod_fiber_bound
  · unfold noiseException
    apply MeasurableSet.union
    · exact measurableSet_le measurable_const (by fun_prop)
    apply MeasurableSet.iUnion
    intro i
    simp only [Set.ofPred_and]
    apply MeasurableSet.inter
    · exact measurableSet_le (by unfold column unitDesign; fun_prop) measurable_const
    · exact measurableSet_le measurable_const (by unfold projection column unitDesign; fun_prop)
  intro H
  rw [noiseException, Set.preimage_union, Set.preimage_iUnion]
  refine (measureReal_union_le _ _).trans (add_le_add (noise_norm_tail n) ?_)
  refine (measureReal_iUnion_fintype_le _).trans ?_
  rw [← show (∑ _ : Fin n, 2 * exp (-ρ / 36)) = n * (2 * exp (-ρ / 36)) by simp]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases ha : sqNorm (column i (unitDesign H)) ≤ 2
  · exact (measureReal_mono (fun _ hw => hw.2)).trans (projection_two_sided ha hρ)
  · simp [ha, (Real.exp_pos _).le]

/-! ### From the first ball to the observable trigger -/

abbrev Warm := ∀ n : ℕ, ℝ → Detector n

/-- The inexpensive test in `paper/paper.tex`, §5. The middle test is the
one-flip comparison in score form, so no Gram matrix need be computed. -/
def QuickPass (ρ : ℝ) (z : Observation n) (p : Word n) : Prop :=
  let A := unitDesign z.1
  let v := scaledData ρ z.2
  cost ρ z p ≤ 3 * n / 2 ∧ (∀ i, 0 ≤ signVal (p i) * field A v p i) ∧
    (ρ / n < 1 → ∀ i, |applyAT A (v - predict A p) i| ≤ 1 / 3)

/-- Both the parallel update and the final checks share a residual, one
transposed matvec and the precomputed squared column lengths. -/
theorem quick_matvec {ρ : ℝ} (hρ : 0 < ρ) (z : Observation n) (p : Word n) :
    let A := unitDesign z.1
    let v := scaledData ρ z.2
    let e := v - applyA A (symbols p)
    let g := applyAT A e
    let s := fun i => sqNorm (column i A) * signVal (p i) + g i
    parallel A v p = (fun i => hard (s i)) ∧
      (QuickPass ρ z p ↔ ρ * sqNorm e ≤ 3 * n / 2 ∧ (∀ i, 0 ≤ signVal (p i) * s i) ∧
        (ρ / n < 1 → ∀ i, |g i| ≤ 1 / 3)) := by
  intro A v e g s
  have hd (i : Fin n) : sqNorm (column i A) = gram A i i := by simp [sqNorm, column, gram, sq]
  have hs : s = field A v p := funext fun i =>
    congrArg (fun t => t * signVal (p i) + g i) (hd i)
  rw [hs]
  refine ⟨rfl, ?_⟩
  simp only [QuickPass, cost_normalized hρ]
  exact Iff.rfl

theorem QuickPass.local_min {ρ : ℝ} (hρ : 0 < ρ) {z : Observation n} {p : Word n}
    (h : QuickPass ρ z p) (i : Fin n) : cost ρ z p ≤ cost ρ z (toggle i p) := by
  rw [cost_normalized hρ, cost_normalized hρ]
  apply mul_le_mul_of_nonneg_left _ hρ.le
  rw [← sub_nonneg, leastSquares_toggle, mul_assoc]
  exact mul_nonneg (by norm_num) (h.2.1 i)

def quickReject (warm : Warm) : Event := fun n ρ =>
  if max ((n : ℝ) ^ (9 / 10 : ℝ)) ((n : ℝ) / cutoff n) ≤ ρ then
    {z | ¬QuickPass ρ z (parallelDetector ρ (warm n ρ) true z)}
  else ∅

theorem measurable_quickPass (ρ : ℝ) {p : Observation n → Word n} (hp : Measurable p) :
    MeasurableSet {z | QuickPass ρ z (p z)} := by
  simp only [QuickPass, Set.ofPred_and, Set.ofPred_forall]
  refine MeasurableSet.inter (measurableSet_le ?_ measurable_const)
    (MeasurableSet.inter (MeasurableSet.iInter fun i => measurableSet_le measurable_const ?_)
      (MeasurableSet.iInter fun _ => MeasurableSet.iInter fun i =>
        measurableSet_le ?_ measurable_const))
  · unfold cost signal
    fun_prop
  · unfold field applyAT gram predict applyA unitDesign scaledData
    fun_prop
  · unfold applyAT predict applyA unitDesign scaledData
    fun_prop

theorem measurable_quickReject {warm : Warm} (hw : ∀ n ρ, Measurable (warm n ρ))
    (n : ℕ) (ρ : ℝ) : MeasurableSet (quickReject warm n ρ) := by
  rw [quickReject]
  split
  · exact (measurable_quickPass ρ (measurable_parallelDetector ρ (hw n ρ) true)).compl
  · exact MeasurableSet.empty

namespace Circuit

/-! ### The matrix-vector front end and the observable rejection test -/

variable {Ω : Type} {S : Bank Ω} {m : ℕ} {A : Ω → Design m n} {v : Ω → Vec m}

theorem labels {u : Ω → Vec n} (hu : Coords S u) :
    Decision _ S (fun t => rounded (u t)) (fun _ => n) := by
  refine .read hu id (fun t => ?_) (fun _ => le_rfl)
  funext i
  by_cases h : 0 ≤ u t i <;> simp [rounded, hard, Tail.rounding, h]

private theorem linear_start (hm : m ≤ n) (ha : Entries S (fun t => Matrix.of (A t)))
    (hv : Coords S v) (T : ℕ) :
    ∃ U, Program S (T * (8 * n ^ 2)) U ∧ Coords U (fun t => linearStart (A t) (v t) T) := by
  induction T with
  | zero => exact ⟨_, .idle _ _, fun _ => Known.const _ 0⟩
  | succ T ih =>
    obtain ⟨_, q, hq⟩ := ih
    obtain ⟨U, r, _, hg⟩ := gradient hm (ha.mono q.incl) (hv.mono q.incl) hq
    obtain ⟨_, a, hu⟩ := tabulate (k := 2)
      (fun i t => linearStep (A t) (v t) (linearStart (A t) (v t) T) i)
      fun i => ((hq i).mono r.incl).read.add
        ((Known.const U (1 / 16)).read.mul (hg i).read)
    rw [Fintype.card_fin] at a
    rw [Nat.succ_mul]
    have : n ≤ n ^ 2 := Nat.le_self_pow (by decide) _
    refine ⟨_, (q.seq (r.seq a)).weaken (by omega), ?_⟩
    simp only [linearStart, Function.iterate_succ_apply']
    exact hu

theorem score_word (hm : m ≤ n) (ha : Entries S (fun t => Matrix.of (A t)))
    (hv : Coords S v) (x : Word n) :
    Scalar S (5 * n ^ 2) (fun t => leastSquares (A t) (v t) x) := by
  obtain ⟨_, q, he⟩ := residual hm ha hv (u := fun _ => symbols x) (fun _ => Known.const _ _)
  obtain ⟨_, r, hr⟩ := squared he
  have : n ≤ n ^ 2 := Nat.le_self_pow (by decide) _
  exact ⟨_, (q.seq r).weaken (by omega), hr⟩

private theorem better_program (hm : m ≤ n) (hn : 0 < n)
    (ha : Entries S (fun t => Matrix.of (A t))) (hv : Coords S v) (x y : Word n) :
    Decision _ S (fun t => better (A t) (v t) x y) (fun _ => 11 * n ^ 2) := by
  obtain ⟨_, q, hx⟩ := score_word hm ha hv x
  obtain ⟨_, r, hy⟩ := score_word hm (ha.mono q.incl) (hv.mono q.incl) y
  have : 0 < n ^ 2 := by positivity
  refine .seq (q.seq r) (fun _ => by omega) (.test (hx.mono r.incl) hy (fun _ => by omega)
    (.ret x fun t => ?_) (.ret y fun t => ?_))
  · exact ite_eq_left t.property
  · exact ite_eq_right t.property

/-- Only the diagonal is formed on the quick path, at two operations
per channel entry. No square product certificate is needed here. -/
theorem column_norms (hm : m ≤ n) (ha : Entries S (fun t => Matrix.of (A t))) :
    ∃ T, Program S (2 * n ^ 2) T ∧ Coords T (fun t i => BitFirst.gram (A t) i i) := by
  have h (i) : Scalar S (2 * n) (fun t => BitFirst.gram (A t) i i) := by
    have d := dot (fun j t => A t j i) (fun j t => A t j i) (fun j => ha j i)
      (fun j => ha j i) Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at d
    exact d.weaken (by omega)
  obtain ⟨_, q, hq⟩ := tabulate _ h
  rw [Fintype.card_fin] at q
  exact ⟨_, q.weaken (le_of_eq (by ring)), hq⟩

theorem field_program (hm : m ≤ n) (ha : Entries S (fun t => Matrix.of (A t)))
    (hv : Coords S v) (hd : Coords S (fun t i => BitFirst.gram (A t) i i)) (x : Word n) :
    ∃ T, Program S (7 * n ^ 2) T ∧ Coords T (fun t => field (A t) (v t) x) ∧
      Coords T (fun t => v t - predict (A t) x) ∧
      Coords T (fun t => applyAT (A t) (v t - predict (A t) x)) := by
  obtain ⟨U, q, he, hg⟩ := gradient hm ha hv (u := fun _ => symbols x) (fun _ => Known.const _ _)
  obtain ⟨_, r, hr⟩ := tabulate (k := 2) (fun i t => field (A t) (v t) x i)
    fun i => (((hd i).mono q.incl).read.mul (Known.const U (signVal (x i))).read).add (hg i).read
  rw [Fintype.card_fin] at r
  have : n ≤ n ^ 2 := Nat.le_self_pow (by decide) _
  exact ⟨_, (q.seq r).weaken (by omega), hr, he.mono r.incl, hg.mono r.incl⟩

private theorem parallel_program (hm : m ≤ n) (ha : Entries S (fun t => Matrix.of (A t)))
    (hv : Coords S v) (hd : Coords S (fun t i => BitFirst.gram (A t) i i)) (K : ℕ) (x : Word n) :
    Decision _ S (fun t => (parallel (A t) (v t))^[K] x) (fun _ => K * (8 * n ^ 2)) := by
  have step (y : Word n) : Decision _ S (fun t => parallel (A t) (v t) y)
      (fun _ => 8 * n ^ 2) := by
    obtain ⟨_, q, hq, _⟩ := field_program hm ha hv hd y
    have : n ≤ n ^ 2 := Nat.le_self_pow (by decide) _
    exact (q.segment.run (labels hq)).weaken fun _ => by omega
  induction K with
  | zero => exact .ret x fun _ => rfl
  | succ K ih =>
    rw [Nat.succ_mul]
    simp only [Function.iterate_succ_apply']
    exact ih.bind (fun y t => parallel (A t) (v t) y) step

theorem candidate_program (hm : m ≤ n) (hn : 0 < n)
    (ha : Entries S (fun t => Matrix.of (A t))) (hv : Coords S v)
    (w : Word n) (T K : ℕ) :
    Decision _ S (fun t => candidate (A t) (v t) w T K)
      (fun _ => (14 + 8 * (T + K)) * n ^ 2) := by
  obtain ⟨_, q, hq⟩ := linear_start hm ha hv T
  have init := (q.segment.run (labels hq)).bind (fun y t => better (A t) (v t) y w)
    (fun y => better_program hm hn ha hv y w)
  obtain ⟨_, r, hd⟩ := column_norms hm ha
  have step (x) := r.segment.run (parallel_program hm (ha.mono r.incl) (hv.mono r.incl) hd K x)
  have plan := init.bind (fun y t => (parallel (A t) (v t))^[K] y) step
  refine plan.weaken fun _ => ?_
  have : n ≤ n ^ 2 := Nat.le_self_pow (by decide) _
  linarith

open Classical in
def passed (ρ : ℝ) (z : Observation n) (x : Word n) : Bool := decide (QuickPass ρ z x)

private theorem quick_tests {S : Bank (Observation n)} (ρ : ℝ) (x : Word n)
    (hc : Known S (fun z => cost ρ z x))
    (hm : Coords S (fun z i => signVal (x i) * field (unitDesign z.1) (scaledData ρ z.2) x i))
    (hg : Coords S (fun z => applyAT (unitDesign z.1)
      (scaledData ρ z.2 - predict (unitDesign z.1) x))) :
    Decision _ S (fun z => passed ρ z x) (fun _ => 1 + 3 * n) := by
  let I := Option (Fin n ⊕ Fin n ⊕ Fin n)
  let g := fun z : Observation n => applyAT (unitDesign z.1)
    (scaledData ρ z.2 - predict (unitDesign z.1) x)
  let m := fun (z : Observation n) i => signVal (x i) * field (unitDesign z.1) (scaledData ρ z.2) x i
  let l : I → Observation n → ℝ
    | none => fun z => cost ρ z x
    | some (.inl _) => fun _ => 0
    | some (.inr (.inl _)) => fun _ => -(1 / 3)
    | some (.inr (.inr i)) => fun z => g z i
  let r : I → Observation n → ℝ
    | none => fun _ => 3 * n / 2
    | some (.inl i) => fun z => m z i
    | some (.inr (.inl i)) => fun z => g z i
    | some (.inr (.inr _)) => fun _ => 1 / 3
  rw [show 1 + 3 * n = (Finset.univ : Finset I).card by simp [I]; omega]
  refine tests Finset.univ l r ?_ ?_ ?_
  · rintro (_ | (i | i | i)) _
    exacts [hc, Known.const S 0, Known.const S (-(1 / 3)), hg i]
  · rintro (_ | (i | i | i)) _
    exacts [Known.const S _, hm i, hg i, Known.const S _]
  · intro u v h
    have he (i) := h i (Finset.mem_univ _)
    have hc : cost ρ u x ≤ 3 * n / 2 ↔ cost ρ v x ≤ 3 * n / 2 := he none
    have hm (i) : 0 ≤ m u i ↔ 0 ≤ m v i := he (some (.inl i))
    have hl (i) : -(1 / 3) ≤ g u i ↔ -(1 / 3) ≤ g v i := he (some (.inr (.inl i)))
    have hr (i) : g u i ≤ 1 / 3 ↔ g v i ≤ 1 / 3 := he (some (.inr (.inr i)))
    have hp : QuickPass ρ u x ↔ QuickPass ρ v x := by
      change (cost ρ u x ≤ 3 * n / 2 ∧ (∀ i, 0 ≤ m u i) ∧
        (ρ / n < 1 → ∀ i, |g u i| ≤ 1 / 3)) ↔ _
      simp only [hc, hm, abs_le, hl, hr, QuickPass]
      rfl
    unfold passed
    exact decide_eq_decide.mpr hp

private theorem passed_program (hn : 0 < n) {ρ : ℝ} (hρ : 0 < ρ) (x : Word n)
    {S : Bank (Observation n)} (ha : Entries S (fun z => Matrix.of (unitDesign z.1)))
    (hv : Coords S (fun z => scaledData ρ z.2)) :
    Decision _ S (fun z => passed ρ z x) (fun _ => 17 * n ^ 2) := by
  obtain ⟨_, q, hd⟩ := column_norms le_rfl ha
  obtain ⟨U, r, hf, he, hg⟩ := field_program le_rfl (ha.mono q.incl) (hv.mono q.incl) hd x
  obtain ⟨T, a, hc⟩ := (Known.const U ρ).read.mul (squared he)
  have hcost : Known T (fun z => cost ρ z x) := by
    simp_rw [cost_normalized hρ]
    exact hc
  obtain ⟨_, b, hb⟩ := tabulate (k := 1)
    (fun i (z : Observation n) => signVal (x i) * field (unitDesign z.1) (scaledData ρ z.2) x i)
    fun i => (Known.const T _).read.mul ((hf i).mono a.incl).read
  have h := quick_tests ρ x (hcost.mono b.incl) hb (hg.mono (a.seq b).incl)
  refine (((q.seq r).seq (a.seq b)).segment.run h).weaken fun _ => ?_
  rw [Fintype.card_fin]
  have : n ≤ n ^ 2 := Nat.le_self_pow (by decide) _
  omega

private theorem clog_eighth (hn : 1 < n) : (Nat.clog 2 n : ℝ) / 8 < (n : ℝ) ^ (9 / 10 : ℝ) := by
  have h := Real.log_lt_log (by positivity) (show (2 : ℝ) ^ (Nat.clog 2 n - 1) < n by
    exact_mod_cast Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hn)
  rw [Real.log_pow, Nat.cast_sub (Nat.clog_pos (by decide) hn), Nat.cast_one] at h
  have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn.le
  linarith only [h, Real.log_natCast_le_rpow_div n (by norm_num : (0 : ℝ) < 9 / 10),
    Real.one_le_rpow hn' (by norm_num : (0 : ℝ) ≤ 9 / 10), Real.log_two_lt_d9,
    mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) (Nat.clog 2 n))]

def probe (ρ : ℝ) (w : Word n) (z : Observation n) :=
  let x := parallelDetector ρ (fun _ => w) true z
  (x, passed ρ z x)

/-- The same tree returns the incumbent on both branches. The quick
path needs only scalar operations and matvecs, not an `M n` oracle. -/
theorem probe_program (hn : 1 < n) {ρ : ℝ} (hρ : 0 < ρ) (w : Word n) :
    Decision _ (inputs n) (probe ρ w) (fun _ => frontOps n ρ) := by
  let L := Nat.clog 2 n
  let J := 1 + Nat.clog 2 L
  let T := min J ⌈ρ ^ (1 / 4 : ℝ)⌉₊
  let K := 4 * J + 80 + if (n : ℝ) ^ (9 / 10 : ℝ) < ρ then 2 * L + 4 else 0
  obtain ⟨_, q, ha, hv⟩ := normalize n ρ
  have word := candidate_program le_rfl (by omega : 0 < n) ha hv w T K
  have plan := word.bind (fun x z => (x, passed ρ z x))
    fun x => (passed_program (by omega) hρ x ha hv).map (Prod.mk x)
  unfold probe
  simp only [parallelDetector, true_and]
  refine (q.segment.run plan).weaken fun _ => ?_
  rw [show 2 * n ^ 2 + ((14 + 8 * (T + K)) * n ^ 2 + 17 * n ^ 2) =
    (33 + 8 * (T + K)) * n ^ 2 by ring]
  unfold frontOps
  apply Nat.mul_le_mul_right
  split
  · rename_i h
    have he := not_lt.mpr (h.2.trans (clog_eighth hn).le)
    simp only [K, ite_eq_right he, trainUnits, T, J, L]
    omega
  · unfold K T J L
    omega

end Circuit

/-- Channel-only estimates from `paper/paper.tex`, §2, for one fixed starting
time and one level. They make no reference to a return decision or work. -/
structure FirstBall (H : Channel n) (x : Word n) (T₀ : ℕ) (a : ℝ) : Prop where
  gain : ∀ v, sqNorm (applyA (unitDesign H) v) ≤ 9 * sqNorm v
  dual_gain : ∀ v, sqNorm (applyAT (unitDesign H) v) ≤ 9 * sqNorm v
  bias : length₂ (linearStart (unitDesign H) (predict (unitDesign H) x) T₀ - symbols x) ≤
    a * √n / 16
  separation : ∀ y, budget n 128 < (errors y x).card →
    (a * √n) ^ 2 ≤ sqNorm (applyA (unitDesign H) (errorVector x y))
  restricted : RestrictedGram (unitDesign H) (budget n 128) (tolerance 128)

variable {ρ a : ℝ} {T₀ T : ℕ} {H : Channel n} {x : Word n} {w : Vec n}

private theorem scaled_noise_small (hρ : 0 < ρ) (hw : sqNorm w ≤ 3 * n / 2)
    (hq : 1 ≤ ρ ^ (1 / 4 : ℝ)) (ha : 16 ≤ a * ρ ^ (1 / 4 : ℝ))
    (ht : T ≤ ⌈ρ ^ (1 / 4 : ℝ)⌉₊) :
    length₂ (scaledData ρ w) ≤ a * √n / 8 ∧
      3 * T * length₂ (scaledData ρ w) / 16 ≤ a * √n / 16 := by
  let q := ρ ^ (1 / 4 : ℝ)
  have hq0 : 0 < q := by unfold q; positivity
  have hq2 : √ρ = q ^ 2 := by
    rw [Real.sqrt_eq_rpow, show q = _ from rfl, ← Real.rpow_mul_natCast hρ.le]
    norm_num
  have hT : (T : ℝ) ≤ 2 * q := by
    have h := (Nat.cast_le (α := ℝ)).mpr ht
    linarith [Nat.ceil_lt_add_one hq0.le]
  have hη : length₂ (scaledData ρ w) ≤ 2 * √n / q ^ 2 := by
    have h : length₂ w ≤ 2 * √n := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [length₂_sq, mul_pow, Real.sq_sqrt (by positivity)]
      linarith [sqNorm_nonneg w]
    unfold length₂ scaledData
    rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (by positivity), hq2, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right h (sq_nonneg _)
  have he : q * length₂ (scaledData ρ w) ≤ a * √n / 8 := by
    refine (mul_le_mul_of_nonneg_left hη hq0.le).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ q * √n)]
  have hn := length₂_nonneg (scaledData ρ w)
  exact ⟨(le_mul_of_one_le_left hn hq).trans he,
    by linarith [mul_le_mul_of_nonneg_right hT hn, mul_nonneg hq0.le hn]⟩

theorem FirstBall.entry (hg : FirstBall H x T₀ a) (hn : 0 < n) (hρ : 0 < ρ) (ha : 0 < a)
    (hw : sqNorm w ≤ 3 * n / 2) (hq : 1 ≤ ρ ^ (1 / 4 : ℝ)) (haq : 16 ≤ a * ρ ^ (1 / 4 : ℝ))
    (ht : T₀ ≤ T) (ht' : T ≤ ⌈ρ ^ (1 / 4 : ℝ)⌉₊) (warm : Word n) :
    let A := unitDesign H
    let v := predict A x + scaledData ρ w
    (errors (better A v (rounded (linearStart A v T)) warm) x).card ≤ budget n 128 := by
  intro A v
  obtain ⟨hη, hT⟩ := scaled_noise_small hρ hw hq haq ht'
  have he : length₂ (linearStart A v T - symbols x) ≤ a * √n / 8 := by
    refine (linearStart_error hg.dual_gain x (scaledData ρ w) ht).trans ?_
    linarith [hg.bias]
  refine entry_of_residual (v := v) (z := linearStart A v T) hg.gain hg.separation ?_ ?_
  · have hr : leastSquares A v x = sqNorm (scaledData ρ w) := by
      rw [leastSquares, show v = _ from rfl, add_sub_cancel_left]
    rw [hr, ← length₂_sq, ← length₂_sq]
    linarith only [pow_le_pow_left₀ (length₂_nonneg _) he 2,
      pow_le_pow_left₀ (length₂_nonneg _) hη 2, sq_pos_of_pos (by positivity : 0 < a * √n)]
  · unfold better
    split
    · exact le_rfl
    · exact le_of_not_ge (by assumption)

theorem FirstBall.quick (hg : FirstBall H x T₀ a) (hw : (H, w) ∉ noiseException n ρ)
    (hn : 0 < n) (hk : 2 ≤ budget n 128) (ha : 0 < a) (hρ : 0 < ρ)
    (hr : (n : ℝ) ^ (9 / 10 : ℝ) < ρ) (hq : 1 ≤ ρ ^ (1 / 4 : ℝ))
    (haq : 16 ≤ a * ρ ^ (1 / 4 : ℝ))
    (ht : T₀ ≤ min (1 + Nat.clog 2 (Nat.clog 2 n)) ⌈ρ ^ (1 / 4 : ℝ)⌉₊) (warm : Detector n) :
    let z : Observation n := (H, observe ρ H x w)
    parallelDetector ρ warm true z = x ∧ QuickPass ρ z x := by
  intro z
  let A := unitDesign H
  let η := scaledData ρ w
  have hnoise : sqNorm w ≤ 3 * n / 2 := le_of_not_ge fun h => hw (Or.inl h)
  have hdiag (i : Fin n) : 0.99 ≤ gram A i i ∧ gram A i i ≤ 2 := by
    have h := hg.restricted.diagonal (by omega) i
    simp only [centered, ↓reduceIte] at h
    have hs := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 0.01 ^ 2)).mp
      (rate_lt_quarter (l := 128) le_rfl)
    change 0.99 ≤ gram (unitDesign H) i i ∧ gram (unitDesign H) i i ≤ 2
    constructor <;> nlinarith
  have hc (i : Fin n) : |applyAT A η i| ≤ 1 / 3 := by
    have hcol : sqNorm (column i A) ≤ 2 := by simpa [sqNorm, column, gram, sq] using (hdiag i).2
    have hu : |projection (column i A) w| < √ρ / 3 :=
      lt_of_not_ge fun h => hw (Or.inr (Set.mem_iUnion.mpr ⟨i, hcol, h⟩))
    have he : applyAT A η i = (√ρ)⁻¹ * projection (column i A) w := by
      simp only [applyAT, η, scaledData, Pi.smul_apply, smul_eq_mul, projection, column,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [he, abs_mul, abs_of_pos (by positivity : 0 < (√ρ)⁻¹), inv_mul_le_iff₀ (by positivity)]
    linarith
  have hm : StrongOutside A (predict A x + η) x ∅ 0.01 := by
    refine strong_of_noise _ _ _ _ (fun i => (hdiag i).1) ?_
    intro i _
    cases hx : x i <;> simp only [signVal, Bool.false_eq_true, ↓reduceIte] <;>
      linarith [abs_le.mp (hc i)]
  constructor
  · have he := hg.entry hn hρ ha hnoise hq haq ht (min_le_right _ _) (warm z)
    have hf : parallel A (predict A x + η) x = x := by
      funext i
      exact hard_eq_of_pos (lt_of_lt_of_le (by norm_num) (hm i (by simp)))
    simp only [parallelDetector, z, hr, and_self, ↓reduceIte, scaled_observe hρ, candidate]
    exact (bounded_exact (Nat.le_pow_clog (by decide : 1 < 2) n) hk hg.restricted he
      (by simp : (∅ : Finset (Fin n)).card ≤ 1) hm _).trans hf
  · simp only [QuickPass, z, scaled_observe hρ, add_sub_cancel_left]
    refine ⟨?_, fun i => (by norm_num : (0 : ℝ) ≤ 0.01).trans (hm i (by simp)), fun _ => hc⟩
    simpa [cost, observe, sqNorm] using hnoise

/-- A finite-dimensional bound for the observable rejection probability.
The warm start may depend on the entire observation. -/
theorem quickReject_bound {warm : Warm} (hw : ∀ n ρ, Measurable (warm n ρ))
    (hn : 0 < n) (hk : 2 ≤ budget n 128) (ha : 0 < a) (hρ : 0 < ρ)
    (hr : (n : ℝ) ^ (9 / 10 : ℝ) < ρ) (hq : 1 ≤ ρ ^ (1 / 4 : ℝ))
    (haq : 16 ≤ a * ρ ^ (1 / 4 : ℝ))
    (ht : T₀ ≤ min (1 + Nat.clog 2 (Nat.clog 2 n)) ⌈ρ ^ (1 / 4 : ℝ)⌉₊)
    {p : ℝ} (hg : ∀ x, (channelLaw n).real {H | ¬FirstBall H x T₀ a} ≤ p) :
    (observationLaw n ρ).real (quickReject warm n ρ) ≤
      p + (exp (-(n : ℝ) / 40) + n * (2 * exp (-ρ / 36))) := by
  have hm : Measurable fun s : Word n × Channel n × Vec n =>
      (s.2.1, observe ρ s.2.1 s.1 s.2.2) := by unfold observe signal; fun_prop
  have he := measurable_quickReject hw n ρ
  rw [observationLaw, map_measureReal_apply hm he]
  refine prod_fiber_bound (he.preimage hm) fun x => ?_
  let G := {H : Channel n | ¬FirstBall H x T₀ a}
  refine (measureReal_mono (s₂ := (G ×ˢ Set.univ) ∪ noiseException n ρ) ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add ?_ (noiseException_bound n hρ)))
  · rintro ⟨H, w⟩ hz
    by_cases h : FirstBall H x T₀ a
    · right
      by_contra hw'
      obtain ⟨hdet, hp⟩ := h.quick hw' hn hk ha hρ hr hq haq ht (warm n ρ)
      change (H, observe ρ H x w) ∈ quickReject warm n ρ at hz
      rw [quickReject] at hz
      split at hz
      · exact hz (hdet.symm ▸ hp)
      · exact hz
    · exact Or.inl ⟨h, Set.mem_univ w⟩
  · rw [measureReal_prod_prod, probReal_univ, mul_one]
    exact hg x

/-- A channel-only event at fixed constants before sampling noise or
choosing SNR. Established below in `FirstBall.tail`. -/
def FirstBallTail : Prop :=
  ∃ (T₀ : ℕ) (a A b : ℝ), 0 < a ∧ 0 < A ∧ 0 < b ∧ ∀ᶠ n in atTop, ∀ x,
    (channelLaw n).real {H | ¬FirstBall H x T₀ a} ≤ A * exp (-b * n)

namespace FirstBall

open scoped InnerProduct InnerProductSpace

abbrev Eucl := GaussianTails.Vec
abbrev Rows (n : ℕ) := Fin n → Eucl n

def asRows (H : Channel n) : Rows n := fun i => WithLp.toLp 2 (H i)

def normalized (G : Rows n) : Eucl n →L[ℝ] Eucl n :=
  (√n)⁻¹ • GaussianTails.channel G

theorem asRows_law (n : ℕ) :
    MeasurePreserving asRows (channelLaw n) (GaussianTails.rows n n) :=
  measurePreserving_pi (fun _ : Fin n => normalVec n) (fun _ => stdGaussian (Eucl n))
    (f := fun _ => WithLp.toLp 2) fun _ => ⟨by fun_prop, map_pi_eq_stdGaussian⟩

private theorem normalized_apply (H : Channel n) (v : Vec n) :
    normalized (asRows H) (WithLp.toLp 2 v) = WithLp.toLp 2 (applyA (unitDesign H) v) := by
  ext i
  change (√n)⁻¹ * ⟪WithLp.toLp 2 v, WithLp.toLp 2 (H i)⟫ = _
  simp [applyA, unitDesign, PiLp.inner_apply, Finset.mul_sum, mul_assoc]

private theorem normalized_adjoint (H : Channel n) (v : Vec n) :
    ((normalized (asRows H))†) (WithLp.toLp 2 v) =
      WithLp.toLp 2 (applyAT (unitDesign H) v) := by
  apply ext_inner_left ℝ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right, ← WithLp.toLp_ofLp 2 u, normalized_apply]
  simpa only [PiLp.inner_apply, Real.inner_apply, WithLp.ofLp_toLp, projection, mul_comm]
    using (projection_adjoint (unitDesign H) (WithLp.ofLp u) v).symm

private theorem gain_of_norm {A : Eucl n →L[ℝ] Eucl n} (ha : ‖A‖ ≤ 3) (v : Eucl n) :
    ‖A v‖ ^ 2 ≤ 9 * ‖v‖ ^ 2 := by
  have h := (A.le_opNorm v).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  nlinarith only [pow_le_pow_left₀ (norm_nonneg _) h 2]

private theorem norm_iff (hn : 0 < n) (G : Rows n) :
    ‖normalized G‖ ≤ 3 ↔ ‖GaussianTails.channel G‖ ≤ √n * 3 := by
  rw [normalized, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]

/-- The usual triangle inequality on a half-net loses a factor two. Testing
against a dual unit vector instead only loses `1 - (1/2)^2/2 = 7/8`. -/
private theorem net_witness (L : Eucl n →L[ℝ] Eucl n) (h : √n * 3 < ‖L‖)
    {S : Finset (Eucl n)} (hu : ∀ x ∈ S, ‖x‖ = 1)
    (hc : ∀ x : Eucl n, ‖x‖ = 1 → ∃ y ∈ S, ‖x - y‖ ≤ 1 / 2) :
    ∃ y ∈ S, n * (21 / 8 : ℝ) ^ 2 ≤ ‖L y‖ ^ 2 := by
  have he : ∃ x : Eucl n, ‖x‖ = 1 ∧ √n * 3 < ‖(L†) x‖ := by
    by_contra! hh
    have hle : ‖L†‖ ≤ √n * 3 := ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) hh
    rw [LinearIsometryEquiv.norm_map] at hle
    exact h.not_ge hle
  obtain ⟨x, hx, hL⟩ := he
  let v := NormedSpace.normalize ((L†) x)
  have hv : ‖v‖ = 1 :=
    NormedSpace.norm_normalize (norm_pos_iff.mp (lt_of_le_of_lt (by positivity) hL))
  obtain ⟨y, hy, hd⟩ := hc v hv
  have hinner : 7 / 8 ≤ ⟪v, y⟫ := by
    have ht := pow_le_pow_left₀ (norm_nonneg _) hd 2
    rw [norm_sub_sq_real, hv, hu _ hy] at ht
    linarith
  have hlo : √n * (21 / 8) ≤ ‖L y‖ := by
    have ht : ‖(L†) x‖ * ⟪v, y⟫ ≤ ‖L y‖ := by
      rw [← real_inner_smul_left, show ‖(L†) x‖ • v = (L†) x from NormedSpace.norm_smul_normalize _,
        ContinuousLinearMap.adjoint_inner_left]
      simpa [hx] using real_inner_le_norm x (L y)
    linarith only [ht, mul_le_mul hL.le hinner (by norm_num) (norm_nonneg _)]
  refine ⟨y, hy, ?_⟩
  simpa only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] using
    pow_le_pow_left₀ (by positivity) hlo 2

theorem operator_tail (hn : 0 < n) :
    (GaussianTails.rows n n).real {G | 3 < ‖normalized G‖} ≤ exp (-(n : ℝ) / 4) := by
  obtain ⟨S, hc, hu, hnet⟩ := GaussianTails.sphere_net n (ε := 1 / 2) (by norm_num)
  norm_num at hc
  let a := n * (21 / 8 : ℝ) ^ 2
  let E := fun x : Eucl n => {G : Rows n | a ≤ ‖GaussianTails.channel G x‖ ^ 2}
  have hm : mgf (fun x => ‖x‖ ^ 2) (stdGaussian (Eucl n)) (3 / 8) = 2 ^ n := by
    rw [GaussianTails.norm_sq_mgf n (by norm_num : (2 : ℝ) * (3 / 8) < 1), ← Real.sqrt_inv]
    norm_num
  have ht : 0 < mgf (fun x => ‖x‖ ^ 2) (stdGaussian (Eucl n)) (3 / 8) := by rw [hm]; positivity
  have hpt (x) (hx : x ∈ S) :
      (GaussianTails.rows n n).real (E x) ≤ exp (-(3 / 8) * a) * 2 ^ n := by
    have hb := measure_ge_le_exp_mul_mgf a (by norm_num : (0 : ℝ) ≤ 3 / 8) (mgf_pos_iff.mp ht)
    rw [hm, ← GaussianTails.map_channel_unit n (hu x hx), measureReal_def, Measure.map_apply
      (GaussianTails.measurable_channel_apply x) (measurableSet_le measurable_const (by fun_prop))]
      at hb
    exact hb
  refine (measureReal_mono (s₂ := ⋃ x ∈ S, E x) ?_ (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le S E).trans ((Finset.sum_le_sum hpt).trans ?_))
  · intro G hG
    change 3 < ‖normalized G‖ at hG
    obtain ⟨y, hy, h⟩ := net_witness (GaussianTails.channel G) (n := n)
      (lt_of_not_ge fun h => hG.not_ge ((norm_iff hn G).mpr h)) hu hnet
    exact Set.mem_iUnion₂.mpr ⟨y, hy, h⟩
  rw [Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 5), ← Real.exp_log (by norm_num : (0 : ℝ) < 2),
    ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  unfold a
  linarith only [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left Real.log_five_lt_d9.le (Nat.cast_nonneg n),
    Nat.cast_nonneg (α := ℝ) n]

/-! The support union is weighted by `(3q)^|U|`, so it costs at most
`exp(3nq)` by the binomial formula. This leaves room for a fine `q`-net
and avoids rounding the support size in a Stirling estimate. -/

private theorem ray_tail (hn : 0 < n) {v : Eucl n} (hv : ‖v‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1) :
    (GaussianTails.rows n n).real {G | t < |‖normalized G v‖ ^ 2 - 1|} ≤
      2 * exp (-(t ^ 2 / 8) * n) := by
  have he : (normalVec n).map (WithLp.toLp 2) = stdGaussian (Eucl n) := map_pi_eq_stdGaussian
  have hu : (stdGaussian (Eucl n)).real {v | n * (1 + t) ≤ ‖v‖ ^ 2} ≤
      exp (-(t ^ 2 / 8) * n) := by
    rw [← he, measureReal_def, Measure.map_apply (by fun_prop)
      (measurableSet_le measurable_const (by fun_prop))]
    simp only [Set.preimage_ofPred_eq, EuclideanSpace.real_norm_sq_eq]
    exact sqNorm_upper n ht ht'.le
  have hl : (stdGaussian (Eucl n)).real {v | ‖v‖ ^ 2 ≤ n * (1 - t)} ≤
      exp (-(t ^ 2 / 8) * n) := by
    rw [← he, measureReal_def, Measure.map_apply (by fun_prop)
      (measurableSet_le (by fun_prop) measurable_const)]
    simp only [Set.preimage_ofPred_eq, EuclideanSpace.real_norm_sq_eq]
    exact sqNorm_lower n ht ht'
  rw [← GaussianTails.map_channel_unit n hv, measureReal_def, Measure.map_apply
    (GaussianTails.measurable_channel_apply v) (measurableSet_le measurable_const (by fun_prop))] at hu
  rw [← GaussianTails.map_channel_unit n hv, measureReal_def, Measure.map_apply
    (GaussianTails.measurable_channel_apply v) (measurableSet_le (by fun_prop) measurable_const)] at hl
  rw [two_mul]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add hu hl))
  intro G hG
  change n * (1 + t) ≤ ‖GaussianTails.channel G v‖ ^ 2 ∨
    ‖GaussianTails.channel G v‖ ^ 2 ≤ n * (1 - t)
  by_contra! h
  change t < |‖normalized G v‖ ^ 2 - 1| at hG
  apply hG.not_ge
  rw [normalized, smul_apply, norm_smul, Real.norm_of_nonneg (by positivity),
    mul_pow, inv_pow, Real.sq_sqrt (by positivity), abs_le]
  constructor <;> field_simp <;> linarith

private def AlmostIsometry (A : Eucl n →L[ℝ] Eucl n) (U : Submodule ℝ (Eucl n)) (δ : ℝ) :=
  ∀ x ∈ U, ‖x‖ = 1 → |‖A x‖ ^ 2 - 1| ≤ δ

private theorem plane_tail (hn : 0 < n) (U : Submodule ℝ (Eucl n)) {q t : ℝ}
    (hq : 0 < q) (ht : 18 * q ≤ t) (ht' : t < 1) :
    (GaussianTails.rows n n).real {G | ‖normalized G‖ ≤ 3 ∧
      ¬AlmostIsometry (normalized G) U (2 * t)} ≤
      (1 + 2 / q) ^ Module.finrank ℝ U * (2 * exp (-(t ^ 2 / 8) * n)) := by
  obtain ⟨S, hS, hu, hc⟩ := GaussianTails.subspace_net U hq
  let E := fun y : Eucl n => {G : Rows n | t < |‖normalized G y‖ ^ 2 - 1|}
  have hpt (y) (hy : y ∈ S) := ray_tail hn (hu y hy) (by linarith : 0 ≤ t) ht'
  refine (measureReal_mono (s₂ := ⋃ y ∈ S, E y) ?_ (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le S E).trans ((Finset.sum_le_sum hpt).trans ?_))
  · rintro G ⟨hop, hbad⟩
    by_contra h
    apply hbad
    intro x hx hx'
    obtain ⟨y, hy, hd⟩ := hc x hx hx'
    have htest : |‖normalized G y‖ ^ 2 - 1| ≤ t :=
      le_of_not_gt fun hh => h (Set.mem_iUnion₂.mpr ⟨y, hy, hh⟩)
    have hdiff := ((normalized G).le_opNorm (x - y)).trans
      (mul_le_mul hop hd (norm_nonneg _) (by norm_num))
    rw [map_sub] at hdiff
    have hsum : ‖normalized G x‖ + ‖normalized G y‖ ≤ 6 := by
      have h₁ := (normalized G).le_opNorm x
      have h₂ := (normalized G).le_opNorm y
      rw [hx'] at h₁
      rw [hu y hy] at h₂
      linarith
    have hb := mul_le_mul ((abs_norm_sub_norm_le _ _).trans hdiff) hsum
      (by positivity) (by positivity)
    rw [← abs_of_nonneg (by positivity : 0 ≤ ‖normalized G x‖ + ‖normalized G y‖),
      ← abs_mul] at hb
    rw [abs_le] at hb htest ⊢
    constructor <;> linarith
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hS (by positivity)

private def supportPlane (U : Finset (Fin n)) : Submodule ℝ (Eucl n) :=
  Submodule.span ℝ (↑(U.image fun i => EuclideanSpace.single i (1 : ℝ)) : Set (Eucl n))

private def mask (U : Finset (Fin n)) (x : Vec n) : Eucl n :=
  WithLp.toLp 2 (fun i => if i ∈ U then x i else 0)

private theorem mask_mem (U : Finset (Fin n)) (x : Vec n) : mask U x ∈ supportPlane U := by
  have he : mask U x = ∑ i ∈ U, x i • EuclideanSpace.single i (1 : ℝ) := by
    ext i
    by_cases hi : i ∈ U <;> simp [mask, Pi.single_apply, hi]
  rw [he]
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
    (Submodule.subset_span (Finset.mem_image.mpr ⟨i, hi, rfl⟩))

private theorem mask_sq (U : Finset (Fin n)) (x : Vec n) :
    ‖mask U x‖ ^ 2 = ∑ i ∈ U, x i ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, mask, ite_pow, Finset.sum_ite_mem]

private theorem restricted_inner (H : Channel n) (U : Finset (Fin n)) (z y : Vec n) :
    let A := normalized (asRows H)
    ⟪A (mask U y), A (mask U z)⟫ - ⟪mask U y, mask U z⟫ =
      ∑ i ∈ U, restrictedAction (unitDesign H) U z i * y i := by
  intro A
  have he (i : Fin n) (hi : i ∈ U) :
      applyAT (unitDesign H) (applyA (unitDesign H) (WithLp.ofLp (mask U z))) i - z i =
        restrictedAction (unitDesign H) U z i := by
    simp only [applyAT, applyA, mask, WithLp.ofLp_toLp, mul_ite, mul_zero, Finset.sum_ite_mem,
      Finset.univ_inter, Finset.mul_sum, restrictedAction, centered, gram, sub_mul,
      Finset.sum_sub_distrib, Finset.sum_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', hi, ↓reduceIte, mul_assoc]
    rw [Finset.sum_comm]
  rw [← ContinuousLinearMap.adjoint_inner_right, ← inner_sub_right]
  unfold A mask
  rw [normalized_apply, normalized_adjoint, PiLp.inner_apply]
  change (∑ i, (applyAT (unitDesign H) (applyA (unitDesign H) (WithLp.ofLp (mask U z))) i -
    (if i ∈ U then z i else 0)) * (if i ∈ U then y i else 0)) = _
  simp only [mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [ite_eq_left hi, he i hi]

private theorem AlmostIsometry.inner_le {A : Eucl n →L[ℝ] Eucl n}
    {U : Submodule ℝ (Eucl n)} {δ : ℝ} (h : AlmostIsometry A U δ)
    {x y : Eucl n} (hx : x ∈ U) (hy : y ∈ U) :
    ⟪A x, A y⟫ - ⟪x, y⟫ ≤ δ * ‖x‖ * ‖y‖ := by
  have hq (u) (hu : u ∈ U) : |‖A u‖ ^ 2 - ‖u‖ ^ 2| ≤ δ * ‖u‖ ^ 2 := by
    by_cases hu0 : u = 0
    · simp [hu0]
    have hb := mul_le_mul_of_nonneg_left
      (h (NormedSpace.normalize u) (U.smul_mem _ hu) (NormedSpace.norm_normalize hu0))
      (sq_nonneg ‖u‖)
    rw [← abs_of_nonneg (sq_nonneg ‖u‖), ← abs_mul, mul_sub, mul_one, ← mul_pow,
      ← Real.norm_of_nonneg (norm_nonneg u), ← norm_smul, ← map_smul,
      NormedSpace.norm_smul_normalize] at hb
    simpa [mul_comm δ] using hb
  by_cases hx0 : x = 0
  · simp [hx0]
  by_cases hy0 : y = 0
  · simp [hy0]
  let u := NormedSpace.normalize x
  let v := NormedSpace.normalize y
  have hu : u ∈ U := U.smul_mem _ hx
  have hv : v ∈ U := U.smul_mem _ hy
  have hb : ⟪A u, A v⟫ - ⟪u, v⟫ ≤ δ := by
    have hp := (abs_le.mp (hq _ (U.add_mem hu hv))).2
    have hm := (abs_le.mp (hq _ (U.sub_mem hu hv))).1
    rw [map_add, norm_add_sq_real, norm_add_sq_real] at hp
    rw [map_sub, norm_sub_sq_real, norm_sub_sq_real] at hm
    have hu' : ‖u‖ = 1 := NormedSpace.norm_normalize hx0
    have hv' : ‖v‖ = 1 := NormedSpace.norm_normalize hy0
    rw [hu', hv'] at hp hm
    linarith only [hp, hm]
  have he (u v : Eucl n) :
      ⟪A (‖x‖ • u), A (‖y‖ • v)⟫ - ⟪‖x‖ • u, ‖y‖ • v⟫ =
        ‖x‖ * ‖y‖ * (⟪A u, A v⟫ - ⟪u, v⟫) := by
    simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  have hi := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ ‖x‖ * ‖y‖)
  rw [← he, show ‖x‖ • u = x from NormedSpace.norm_smul_normalize _,
    show ‖y‖ • v = y from NormedSpace.norm_smul_normalize _] at hi
  exact hi.trans_eq (by ring)

private theorem restricted_of_planes {l : ℕ}
    (hg : ∀ U : Finset (Fin n), U.card ≤ 2 * budget n l →
      AlmostIsometry (normalized (asRows H)) (supportPlane U) (tolerance l)) :
    RestrictedGram (unitDesign H) (budget n l) (tolerance l) := by
  intro U hU z
  let y := restrictedAction (unitDesign H) U z
  have hb := (hg U hU).inner_le (mask_mem U y) (mask_mem U z)
  rw [restricted_inner, show (∑ i ∈ U, restrictedAction (unitDesign H) U z i * y i) =
    ‖mask U y‖ ^ 2 by rw [mask_sq]; simp only [sq, y]] at hb
  have hy : ‖mask U y‖ ≤ tolerance l * ‖mask U z‖ := by
    by_cases h : ‖mask U y‖ = 0
    · rw [h]; unfold tolerance; positivity
    apply le_of_mul_le_mul_left _ ((norm_nonneg _).lt_of_ne (Ne.symm h))
    linarith only [hb]
  simpa only [mul_pow, mask_sq, y] using pow_le_pow_left₀ (norm_nonneg _) hy 2

private theorem support_weight {u l : ℕ} (hl : 128 ≤ l) (hu : u ≤ 2 * budget n l) :
    (1 + 2 / fraction l) ^ u * (2 * exp (-((tolerance l / 2) ^ 2 / 8) * n)) ≤
    (3 * fraction l) ^ u * (2 * exp (-(4 * fraction l) * n)) := by
  have hl' : (128 : ℝ) ≤ l := by exact_mod_cast hl
  have hq := fraction_pos l
  have hq' : fraction l ≤ 1 := div_le_self zero_le_one (one_le_pow₀ (by norm_num))
  have h1 : 1 + 2 / fraction l ≤ 3 * fraction l * exp (2 * l) := by
    have he : (fraction l)⁻¹ = exp (l * log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      simp [fraction]
    have he' : (fraction l)⁻¹ * (fraction l)⁻¹ ≤ exp (2 * l) := by
      rw [he, ← Real.exp_add, Real.exp_le_exp]
      linarith [mul_le_mul_of_nonneg_left (show log 2 ≤ 1 by linarith [Real.log_two_lt_d9])
        (Nat.cast_nonneg l)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ 3 * fraction l))
    field_simp
    linarith
  have hu' : (u : ℝ) ≤ 2 * (n * fraction l) := by
    have h : (u : ℝ) ≤ 2 * budget n l := by exact_mod_cast hu
    linarith [budget_le n l]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 u)
    (by positivity : 0 ≤ 2 * exp (-((tolerance l / 2) ^ 2 / 8) * n))).trans ?_
  rw [mul_pow, mul_assoc, mul_left_comm (exp _ ^ u), ← Real.exp_nat_mul, ← Real.exp_add]
  gcongr
  rw [tolerance, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  linarith only [show 0 ≤ n * fraction l by positivity, mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg l),
    mul_le_mul_of_nonneg_right hl' (by positivity : 0 ≤ n * fraction l)]

theorem restricted_tail (hn : 0 < n) {l : ℕ} (hl : 128 ≤ l) :
    (channelLaw n).real {H | ‖normalized (asRows H)‖ ≤ 3 ∧
      ¬RestrictedGram (unitDesign H) (budget n l) (tolerance l)} ≤
      2 * exp (-fraction l * n) := by
  let E := fun U : Finset (Fin n) => {G : Rows n | U.card ≤ 2 * budget n l ∧
    ‖normalized G‖ ≤ 3 ∧ ¬AlmostIsometry (normalized G) (supportPlane U) (tolerance l)}
  let F := (Finset.univ : Finset (Fin n)).powerset
  have hq := fraction_pos l
  have ht : 18 * fraction l ≤ tolerance l / 2 := by
    have hl' : (128 : ℝ) ≤ l := by exact_mod_cast hl
    have hq' : fraction l ≤ 1 := div_le_self zero_le_one (one_le_pow₀ (by norm_num))
    unfold tolerance
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hl' hq.le]
  have ht' : tolerance l / 2 < 1 := by
    have h := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 0.01 ^ 2)).mp (rate_lt_quarter hl)
    nlinarith
  have hb (U : Finset (Fin n)) (_hU : U ∈ F) :
      (GaussianTails.rows n n).real (E U) ≤
        (3 * fraction l) ^ U.card * (2 * exp (-(4 * fraction l) * n)) := by
    by_cases hu : U.card ≤ 2 * budget n l
    · have hdim : Module.finrank ℝ (supportPlane U) ≤ U.card :=
        (finrank_span_finset_le_card _).trans Finset.card_image_le
      have h := plane_tail hn (supportPlane U) hq ht ht'
      rw [show 2 * (tolerance l / 2) = tolerance l by ring] at h
      refine (measureReal_mono fun _ h => h.2).trans (h.trans (le_trans ?_ (support_weight hl hu)))
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hdim) (by positivity)
    · simp [E, hu]; positivity
  have hsub : {H | ‖normalized (asRows H)‖ ≤ 3 ∧
      ¬RestrictedGram (unitDesign H) (budget n l) (tolerance l)} ⊆
      asRows ⁻¹' ⋃ U ∈ F, E U := by
    rintro H ⟨hop, hbad⟩
    by_contra h
    exact hbad (restricted_of_planes fun U hu => of_not_not fun hh => h (Set.mem_iUnion₂.mpr
      ⟨U, Finset.mem_powerset.mpr (Finset.subset_univ _), hu, hop, hh⟩))
  refine (ENNReal.toReal_mono (measure_ne_top _ _) ((measure_mono hsub).trans
    ((asRows_law n).measure_preimage_le _))).trans
    ((measureReal_biUnion_finset_le F E).trans ((Finset.sum_le_sum hb).trans ?_))
  have hsum := Real.prod_one_add_le_exp_sum (Finset.univ : Finset (Fin n))
    (f := fun _ => 3 * fraction l) (fun _ => by positivity)
  rw [Finset.prod_one_add] at hsum
  simp only [Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right hsum (by positivity)).trans_eq ?_
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

/-! ### Fixed-time bias without a limiting spectral law

On a fixed codimension-`r` plane a net gives some positive lower gain `d`.
The damped power sends a subspace of codimension at most `r` into that plane.
On this preimage it is small by the energy estimate; on the orthogonal
complement it is nonexpansive. Only a Gaussian projection of rank at most
`r` remains to be controlled. -/

private def damp (A : Eucl n →L[ℝ] Eucl n) : Eucl n →L[ℝ] Eucl n :=
  1 - (1 / 16 : ℝ) • (A†).comp A

private theorem damp_apply (A : Eucl n →L[ℝ] Eucl n) (x : Eucl n) :
    damp A x = x - (1 / 16 : ℝ) • (A†) (A x) := rfl

private theorem bias_identity (H : Channel n) (x : Word n) (T : ℕ) :
    (damp (normalized (asRows H)) ^ T) (WithLp.toLp 2 (symbols x)) =
      WithLp.toLp 2 (symbols x - linearStart (unitDesign H) (predict (unitDesign H) x) T) := by
  induction T with
  | zero => simp [linearStart]
  | succ T ih =>
    rw [pow_succ', mul_apply_eq_comp, damp_apply, ih, normalized_apply,
      normalized_adjoint, ← WithLp.toLp_smul, ← WithLp.toLp_sub, applyA_sub]
    simp only [linearStart, Function.iterate_succ_apply', linearStep,
      show applyA (unitDesign H) (symbols x) = predict (unitDesign H) x by rfl]
    abel_nf

private theorem contraction {A : Eucl n →L[ℝ] Eucl n} (ha : ‖A‖ ≤ 3) (x : Eucl n) :
    ‖damp A x‖ ^ 2 + ‖A x‖ ^ 2 / 16 ≤ ‖x‖ ^ 2 := by
  have ht : ‖A†‖ ≤ 3 := (ContinuousLinearMap.adjoint.norm_map A).le.trans ha
  rw [damp_apply, norm_sub_sq_real, real_inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq, norm_smul,
    Real.norm_of_nonneg (by norm_num)]
  linarith only [gain_of_norm ht (A x), sq_nonneg ‖A x‖]

private theorem energy {A : Eucl n →L[ℝ] Eucl n} (ha : ‖A‖ ≤ 3) (T : ℕ) (x : Eucl n) :
    ‖(damp A ^ T) x‖ ^ 2 + T * ‖A ((damp A ^ T) x)‖ ^ 2 / 16 ≤ ‖x‖ ^ 2 := by
  induction T with
  | zero => simp
  | succ T ih =>
    let y := (damp A ^ T) x
    have ht : ‖A†‖ ≤ 3 := (ContinuousLinearMap.adjoint.norm_map A).le.trans ha
    have he : A (damp A y) = damp (A†) (A y) := by
      rw [damp_apply, damp_apply, map_sub, map_smul, ContinuousLinearMap.adjoint_adjoint]
    have hd : ‖A (damp A y)‖ ^ 2 ≤ ‖A y‖ ^ 2 := by
      rw [he]
      exact (le_add_of_nonneg_right (by positivity)).trans (contraction ht (A y))
    rw [pow_succ' (damp A), mul_apply_eq_comp, Nat.cast_succ]
    linarith only [ih, contraction ha y, hd, mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg T)]

private theorem bias_slice {A : Eucl n →L[ℝ] Eucl n} (ha : ‖A‖ ≤ 3)
    (U : Submodule ℝ (Eucl n)) {d β : ℝ} (hd : 0 < d) (hβ : 0 < β)
    (hgain : ∀ v ∈ U, d * ‖v‖ ≤ ‖A v‖) (hT : 64 ≤ T * β ^ 2 * d ^ 2) :
    ∃ V : Submodule ℝ (Eucl n), Module.finrank ℝ V ≤ Module.finrank ℝ Uᗮ ∧
      ∀ x, ‖(damp A ^ T) x‖ ≤ β / 2 * ‖x‖ + ‖V.starProjection x‖ := by
  let B := damp A ^ T
  let Q := Uᗮ.orthogonalProjectionOnto.toLinearMap.comp B.toLinearMap
  let W := LinearMap.ker Q
  have hdim : Module.finrank ℝ Wᗮ ≤ Module.finrank ℝ Uᗮ := by
    have h := Q.finrank_range_add_finrank_ker
    have hw := W.finrank_add_finrank_orthogonal
    have hr : Module.finrank ℝ (LinearMap.range Q) ≤ Module.finrank ℝ Uᗮ :=
      (LinearMap.range Q).finrank_le
    unfold W at *
    omega
  have hsmall (v : Eucl n) (hv : v ∈ W) : ‖B v‖ ≤ β / 2 * ‖v‖ := by
    have hu : B v ∈ U := by
      have he : Uᗮ.orthogonalProjectionOnto (B v) = 0 := hv
      simpa only [Submodule.orthogonalProjectionOnto_eq_zero_iff,
        Submodule.orthogonal_orthogonal] using he
    have hT' : 0 < T := Nat.pos_of_ne_zero fun h => by norm_num [h] at hT
    apply le_of_sq_le_sq _ (by positivity)
    apply le_of_mul_le_mul_left _ (by positivity : 0 < T * d ^ 2)
    linarith only [energy ha T v, sq_nonneg ‖B v‖,
      mul_le_mul_of_nonneg_right hT (sq_nonneg ‖v‖),
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hgain _ hu) 2)
        (Nat.cast_nonneg T)]
  refine ⟨Wᗮ, hdim, fun x => ?_⟩
  have hlarge (v : Eucl n) : ‖B v‖ ≤ ‖v‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    exact (le_add_of_nonneg_right (by positivity)).trans (energy ha T v)
  have he : B x = B (W.starProjection x) + B (Wᗮ.starProjection x) := by
    rw [Submodule.starProjection_orthogonal_val, ← map_add, add_sub_cancel]
  refine (congrArg norm he).le.trans ((norm_add_le _ _).trans
    (add_le_add ?_ (hlarge _)))
  exact (hsmall _ (W.orthogonalProjectionOnto x).property).trans
    (mul_le_mul_of_nonneg_left (W.norm_starProjection_apply_le x) (by positivity))

private theorem bias_rotates (e : Eucl n ≃ₗᵢ[ℝ] Eucl n) (G : Rows n) (T : ℕ) (x : Eucl n) :
    (damp (normalized (e ∘ G)) ^ T) (e x) = e ((damp (normalized G) ^ T) x) := by
  have h (v : Eucl n) : normalized (e ∘ G) (e v) = normalized G v := by
    ext i
    change (√n)⁻¹ * ⟪e v, e (G i)⟫ = (√n)⁻¹ * ⟪v, G i⟫
    rw [e.inner_map_map]
  have ht (v : Eucl n) : ((normalized (e ∘ G))†) v = e (((normalized G)†) v) := by
    apply ext_inner_left ℝ
    intro y
    obtain ⟨u, rfl⟩ := e.surjective y
    rw [e.inner_map_map, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right, h]
  induction T with
  | zero => simp
  | succ T ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, damp_apply, damp_apply,
      h, ht, map_sub, map_smul]

private theorem continuous_normalized (n : ℕ) : Continuous (normalized (n := n)) := by
  let L : Rows n →ₗ[ℝ] (Eucl n →L[ℝ] Eucl n) :=
    { toFun := GaussianTails.channel
      map_add' := by
        intro G H
        ext x i
        change ⟪x, G i + H i⟫ = ⟪x, G i⟫ + ⟪x, H i⟫
        rw [inner_add_right]
      map_smul' := by
        intro c G
        ext x i
        change ⟪x, c • G i⟫ = c * ⟪x, G i⟫
        rw [real_inner_smul_right] }
  exact L.continuous_of_finiteDimensional.const_smul (√n)⁻¹

private theorem bias_fiber {β : ℝ} (T : ℕ) (x g : Eucl n) (hg : g ≠ 0) :
    (GaussianTails.rows n n).real {G | β * ‖x‖ < ‖(damp (normalized G) ^ T) x‖} ≤
    (GaussianTails.rows n n).real {G | β * ‖g‖ < ‖(damp (normalized G) ^ T) g‖} := by
  by_cases hx : x = 0
  · simp [hx, measureReal_nonneg]
  let u := NormedSpace.normalize x
  let v := NormedSpace.normalize g
  let e := (Submodule.span ℝ ({u - v} : Set (Eucl n)))ᗮ.reflection
  have he : e u = v := Submodule.reflection_sub
    ((NormedSpace.norm_normalize hx).trans (NormedSpace.norm_normalize hg).symm)
  have hp : MeasurePreserving (fun G => e ∘ G) (GaussianTails.rows n n) (GaussianTails.rows n n) :=
    measurePreserving_pi (fun _ : Fin n => stdGaussian (Eucl n)) (fun _ => stdGaussian (Eucl n))
      (f := fun _ => e) fun _ => ⟨e.continuous.measurable, stdGaussian_map _⟩
  have hn {y : Eucl n} (hy : y ≠ 0) (B : Eucl n →L[ℝ] Eucl n) :
      β * ‖y‖ < ‖B y‖ ↔ β < ‖B (NormedSpace.normalize y)‖ := by
    rw [NormedSpace.normalize, map_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      lt_inv_mul_iff₀ (norm_pos_iff.mpr hy), mul_comm ‖y‖]
  refine ENNReal.toReal_mono (measure_ne_top _ _) ((measure_mono ?_).trans
    (hp.measure_preimage_le _))
  intro G hG
  change β * ‖g‖ < ‖(damp (normalized (e ∘ G)) ^ T) g‖
  rw [hn hg]
  change β < ‖(damp (normalized (e ∘ G)) ^ T) v‖
  rw [← he, bias_rotates, e.norm_map]
  exact (hn hx _).mp hG

private theorem slice_factor {γ : ℝ} (hγ : 0 < γ) {u r : ℕ} (hur : u + r = n)
    (hr : n * γ / 2 ≤ r) :
    let d := exp (-(16 / γ))
    (1 + 2 / d) ^ u * (exp (n / 2) * (d + 3 * d) ^ n) ≤ exp (-(n : ℝ)) := by
  intro d
  have hd : 0 < d := Real.exp_pos _
  have hd' : d ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hc : 1 + 2 / d ≤ 3 / d := by
    rw [le_div_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
    linarith
  have hsum : (u : ℝ) + r = n := by exact_mod_cast hur
  have hratio : 8 * n ≤ r * (16 / γ) := by
    rw [← mul_div_assoc, le_div_iff₀ hγ]
    linarith
  have hlog : log d = -(16 / γ) := Real.log_exp _
  rw [show d + 3 * d = 4 * d by ring]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc u)
    (by positivity : 0 ≤ exp (n / 2) * (4 * d) ^ n)).trans ?_
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_div (by norm_num) hd.ne',
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_mul (by norm_num) hd.ne',
    hlog, Real.log_exp, Real.log_exp]
  linarith only [hratio, hsum, congrArg (· * (16 / γ)) hsum, Nat.cast_nonneg (α := ℝ) r,
    Nat.cast_nonneg (α := ℝ) n,
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3))
      (Nat.cast_nonneg u),
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4))
      (Nat.cast_nonneg n)]

private theorem fixed_plane (hn : 0 < n) {γ : ℝ} (hγ : 0 < γ) (hc : γ ≤ 1 / 4)
    (hsize : 2 ≤ n * γ) :
    let d := exp (-(16 / γ))
    ∃ U : Submodule ℝ (Eucl n), (Module.finrank ℝ Uᗮ : ℝ) ≤ n * γ ∧
      (GaussianTails.rows n n).real {G | ‖normalized G‖ ≤ 3 ∧
        ∃ v ∈ U, ‖normalized G v‖ < d * ‖v‖} ≤ exp (-(n : ℝ)) := by
  intro d
  let r := ⌊n * γ⌋₊
  have hr : (r : ℝ) ≤ n * γ := Nat.floor_le (by positivity)
  have hr' : n * γ / 2 ≤ r := by
    have h : n * γ < (r : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hrn : r ≤ n := by
    apply Nat.cast_le (α := ℝ) |>.mp
    linarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg n), Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank
    (show n - r ≤ Module.finrank ℝ (Eucl n) by rw [finrank_euclideanSpace_fin]; omega)
  let U := Submodule.span ℝ (Set.range f)
  have hu : Module.finrank ℝ U + r = n := by
    rw [show U = _ from rfl, finrank_span_eq_card hf, Fintype.card_fin]
    omega
  have hdim := U.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at hdim
  have hd : 0 < d := Real.exp_pos _
  refine ⟨U, by rwa [show Module.finrank ℝ Uᗮ = r by omega], ?_⟩
  refine (measureReal_mono ?_).trans ((GaussianTails.subspace_smallBall n U
    (by norm_num : (0 : ℝ) ≤ 3) hd hd).trans (slice_factor hγ hu hr'))
  rintro G ⟨hop, v, hv, h⟩
  refine ⟨(norm_iff hn G).mp hop, v, hv, ?_⟩
  rw [normalized, smul_apply, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_lt_iff₀ (by positivity), ← mul_assoc] at h
  exact h

private theorem bias_on_gaussian {γ β : ℝ} (hc : γ ≤ 1 / 4) (hβ : 0 < β)
    (hs : 512 * γ ≤ β ^ 2) (A : Eucl n →L[ℝ] Eucl n)
    (V : Submodule ℝ (Eucl n)) (hv : (Module.finrank ℝ V : ℝ) ≤ n * γ)
    (h : ∀ x, ‖A x‖ ≤ β / 2 * ‖x‖ + ‖V.starProjection x‖) :
    (stdGaussian (Eucl n)).real {g | ‖g‖ ^ 2 ≤ n * (1 / 4 : ℝ) ^ 2 ∨ β * ‖g‖ < ‖A g‖} ≤
      2 * exp (-γ * n) := by
  have hl : exp (n / 2) * (1 / 4 : ℝ) ^ n ≤ exp (-γ * n) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_pow, Real.log_div one_ne_zero (by norm_num), Real.log_one,
      Real.log_exp, Real.log_exp]
    have he : 1 ≤ log 4 := (Real.le_log_iff_exp_le (by norm_num)).mpr
      (by linarith [Real.exp_one_lt_d9])
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg n), Nat.cast_nonneg (α := ℝ) n]
  have hp : exp (-(n * β ^ 2 / 64) / 4) * √2 ^ Module.finrank ℝ V ≤ exp (-γ * n) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_pow, Real.log_sqrt (by norm_num), Real.log_exp, Real.log_exp]
    linarith only [hv, mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n),
      Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ V),
      mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (Module.finrank ℝ V))]
  rw [two_mul]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add
    ((GaussianTails.norm_sq_lower n (by norm_num : (0 : ℝ) < 1 / 4)).trans hl)
    ((GaussianTails.projected_upper V _).trans hp)))
  rintro g (hg | hg)
  · exact Or.inl hg
  by_cases hx : ‖g‖ ^ 2 ≤ n * (1 / 4 : ℝ) ^ 2
  · exact Or.inl hx
  refine Or.inr ?_
  have hh : β / 2 * ‖g‖ ≤ ‖V.starProjection g‖ := by linarith [h g]
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_left (not_le.mp hx).le (sq_nonneg β)])
    (pow_le_pow_left₀ (by positivity) hh 2)

/-- Average the fixed direction over an auxiliary Gaussian. The small-norm
alternative includes zero, so no regularity of the random subspace is needed. -/
private theorem bias_average {β b : ℝ} (hb : 0 ≤ b) (T : ℕ) (x : Eucl n) (D : Set (Rows n))
    (h : ∀ G ∉ D, (stdGaussian (Eucl n)).real {g | ‖g‖ ^ 2 ≤ n * (1 / 4 : ℝ) ^ 2 ∨
        β * ‖g‖ < ‖(damp (normalized G) ^ T) g‖} ≤ b) :
    (GaussianTails.rows n n).real {G | β * ‖x‖ < ‖(damp (normalized G) ^ T) x‖} ≤
      (GaussianTails.rows n n).real D + b := by
  let μ := GaussianTails.rows n n
  let ν := stdGaussian (Eucl n)
  let E := {z : Eucl n × Rows n | ‖z.1‖ ^ 2 ≤ n * (1 / 4 : ℝ) ^ 2 ∨
    β * ‖z.1‖ < ‖(damp (normalized z.2) ^ T) z.1‖}
  have he : MeasurableSet E := by
    have hA := continuous_normalized n
    have ht : Continuous (fun G : Rows n => (normalized G)†) :=
      ContinuousLinearMap.adjoint.continuous.comp hA
    have hd : Continuous (fun G : Rows n => damp (normalized G)) :=
      continuous_const.sub ((ht.clm_comp hA).const_smul (1 / 16 : ℝ))
    have h₁ : Measurable (fun z : Eucl n × Rows n => ‖z.1‖ ^ 2) := by fun_prop
    have h₂ : Measurable (fun z : Eucl n × Rows n => β * ‖z.1‖) := by fun_prop
    have h₃ : Continuous (fun z : Eucl n × Rows n => ‖(damp (normalized z.2) ^ T) z.1‖) :=
      (((hd.comp continuous_snd).pow T).clm_apply continuous_fst).norm
    exact (measurableSet_le h₁ measurable_const).union (measurableSet_lt h₂ h₃.measurable)
  have hl : μ.real {G | β * ‖x‖ < ‖(damp (normalized G) ^ T) x‖} ≤ (ν.prod μ).real E := by
    refine GaussianTails.fiber_lower he fun g => ?_
    by_cases hg : g = 0
    · refine measureReal_mono fun _ _ => Or.inl ?_
      simp [hg]
    exact (bias_fiber (β := β) T x g hg).trans (measureReal_mono fun _ hh => Or.inr hh)
  let F := toMeasurable μ D
  let S := E ∩ (Set.univ ×ˢ Fᶜ)
  have hm : MeasurableSet S :=
    he.inter (MeasurableSet.univ.prod (measurableSet_toMeasurable _ _).compl)
  have hu : (ν.prod μ).real S ≤ b := by
    have h' := GaussianTails.tube_inter (μ := ν) (ν := μ) hm Set.univ (b := b) (by
      intro G
      by_cases hG : G ∈ F
      · simp [S, hG, hb]
      exact (measureReal_mono fun _ hg => hg.1).trans
        (h G fun hg => hG (subset_toMeasurable _ _ hg)))
    simpa using h'
  refine hl.trans ((measureReal_mono (s₂ := (Set.univ ×ˢ F) ∪ S) ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add ?_ hu)))
  · intro z hz
    by_cases hG : z.2 ∈ F
    · exact Or.inl ⟨trivial, hG⟩
    · exact Or.inr ⟨hz, trivial, hG⟩
  · rw [measureReal_prod_prod, probReal_univ, one_mul, measureReal_def, measure_toMeasurable]
    exact le_rfl

/-- Uniform over fixed directions, with one iteration count independent
of dimension. This avoids assuming a spectral limit or concentration law. -/
theorem bias_tail {β : ℝ} (hβ : 0 < β) :
    ∃ (T : ℕ) (γ : ℝ), 0 < γ ∧ γ ≤ 1 / 4 ∧ ∀ᶠ n : ℕ in atTop, ∀ x : Word n,
      (channelLaw n).real {H | β * √n <
        length₂ (linearStart (unitDesign H) (predict (unitDesign H) x) T - symbols x)} ≤
        4 * exp (-γ * n) := by
  let γ := min (β ^ 2 / 512) (1 / 4)
  let d := exp (-(16 / γ))
  have hg : 0 < γ := lt_min (by positivity) (by norm_num)
  have hc : γ ≤ 1 / 4 := min_le_right _ _
  have hs : 512 * γ ≤ β ^ 2 := by linarith [show γ ≤ β ^ 2 / 512 from min_le_left _ _]
  have hd : 0 < d := Real.exp_pos _
  obtain ⟨T, hT⟩ := exists_nat_ge (64 / (β ^ 2 * d ^ 2))
  rw [div_le_iff₀ (by positivity), ← mul_assoc] at hT
  refine ⟨T, γ, hg, hc, ?_⟩
  filter_upwards [eventually_gt_atTop 0, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (2 / γ))] with n hn hsize
  intro x
  obtain ⟨U, hu, hbad⟩ := fixed_plane hn hg hc ((div_le_iff₀ hg).mp hsize)
  let D := {G : Rows n | 3 < ‖normalized G‖} ∪
    {G | ‖normalized G‖ ≤ 3 ∧ ∃ v ∈ U, ‖normalized G v‖ < d * ‖v‖}
  let v := WithLp.toLp 2 (symbols x)
  have hnorm : ‖v‖ = √n := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
    simp [v, symbols]
  have hsub : {H | β * √n < length₂
        (linearStart (unitDesign H) (predict (unitDesign H) x) T - symbols x)} ⊆
      asRows ⁻¹' {G | β * ‖v‖ < ‖(damp (normalized G) ^ T) v‖} := by
    intro H h
    change β * ‖v‖ < ‖(damp (normalized (asRows H)) ^ T) v‖
    rw [hnorm, show v = _ from rfl, bias_identity, WithLp.toLp_sub, norm_sub_rev,
      ← WithLp.toLp_sub]
    exact h
  refine (ENNReal.toReal_mono (measure_ne_top _ _) ((measure_mono hsub).trans
    ((asRows_law n).measure_preimage_le _))).trans
    ((bias_average (β := β) (by positivity : 0 ≤ 2 * exp (-γ * n)) T v D ?_).trans ?_)
  · intro G hG
    have hop : ‖normalized G‖ ≤ 3 := le_of_not_gt fun h => hG (Or.inl h)
    have hgain : ∀ y ∈ U, d * ‖y‖ ≤ ‖normalized G y‖ := fun y hy =>
      le_of_not_gt fun h => hG (Or.inr ⟨hop, y, hy, h⟩)
    obtain ⟨V, hv, he⟩ := bias_slice hop U hd hβ hgain hT
    exact bias_on_gaussian hc hβ hs _ V ((Nat.cast_le.mpr hv).trans hu) he
  · have hD := (measureReal_union_le _ _).trans (add_le_add (operator_tail hn) hbad)
    have he₁ : exp (-(n : ℝ) / 4) ≤ exp (-γ * n) := by
      rw [Real.exp_le_exp]
      linarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n)]
    have he₂ : exp (-(n : ℝ)) ≤ exp (-γ * n) := by
      rw [Real.exp_le_exp]
      linarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n), Nat.cast_nonneg (α := ℝ) n]
    exact (add_le_add_left hD _).trans (by linarith only [he₁, he₂])

def separationScale : ℝ := exp (-3) * √(fraction 128)

theorem separation_pos : 0 < separationScale :=
  mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (fraction_pos 128))

theorem separation_tail (hn : 0 < n) (x : Word n) :
    (channelLaw n).real {H | ¬∀ y, budget n 128 < (errors y x).card →
      (separationScale * √n) ^ 2 ≤ sqNorm (applyA (unitDesign H) (errorVector x y))} ≤
        exp (-(n : ℝ)) := by
  let v := fun y => WithLp.toLp 2 (errorVector x y)
  let δ := exp (-3)
  have hd : 0 < δ := Real.exp_pos _
  let E := {G : Rows n | ∃ y, ‖GaussianTails.channel G (v y)‖ < √n * δ * ‖v y‖}
  have hsub : {H | ¬∀ y, budget n 128 < (errors y x).card →
      (separationScale * √n) ^ 2 ≤ sqNorm (applyA (unitDesign H) (errorVector x y))} ⊆
      asRows ⁻¹' E := by
    intro H hbad
    by_contra h
    apply hbad
    intro y hy
    have hm : n * fraction 128 ≤ ‖v y‖ ^ 2 := by
      change _ ≤ length₂ (errorVector x y) ^ 2
      rw [length₂_sq, show sqNorm (errorVector x y) = (errors y x).card from
        errorVector_norm _ _ (Finset.subset_univ _)]
      exact le_of_not_gt fun hlt => hy.not_ge (Nat.le_floor hlt.le)
    have ht : δ * ‖v y‖ ≤ ‖normalized (asRows H) (v y)‖ := by
      rw [normalized, smul_apply, norm_smul, Real.norm_of_nonneg (by positivity),
        le_inv_mul_iff₀ (by positivity), ← mul_assoc]
      exact le_of_not_gt fun he => h ⟨y, he⟩
    change _ ≤ sqNorm (applyA (unitDesign H) (errorVector x y))
    rw [← length₂_sq, length₂, ← normalized_apply]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) ht 2)
    change (δ * √(fraction 128) * √n) ^ 2 ≤ _
    simp only [mul_pow, Real.sq_sqrt (fraction_pos 128).le, Real.sq_sqrt (Nat.cast_nonneg n)]
    linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg δ)]
  refine (ENNReal.toReal_mono (measure_ne_top _ _) ((measure_mono hsub).trans
    ((asRows_law n).measure_preimage_le _))).trans ((GaussianTails.finite_gain n v hd).trans ?_)
  rw [show Fintype.card (Word n) = 2 ^ n by simp [Word], Nat.cast_pow, Nat.cast_ofNat,
    ← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow,
    show log δ = -3 from Real.log_exp _, Real.log_exp, Real.log_exp]
  linarith only [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg n),
    Nat.cast_nonneg (α := ℝ) n]

theorem tail : FirstBallTail := by
  let a := separationScale
  have ha : 0 < a := separation_pos
  obtain ⟨T, γ, hγ, hc, hb⟩ := bias_tail (show 0 < a / 16 by positivity)
  let b := min γ (fraction 128)
  refine ⟨T, a, 8, b, ha, by norm_num, lt_min hγ (fraction_pos _), ?_⟩
  filter_upwards [hb, eventually_gt_atTop 0] with n hbn hn
  intro x
  let E := {G : Rows n | 3 < ‖normalized G‖}
  let B := {H : Channel n | a / 16 * √n <
    length₂ (linearStart (unitDesign H) (predict (unitDesign H) x) T - symbols x)}
  let S := {H : Channel n | ¬∀ y, budget n 128 < (errors y x).card →
    (a * √n) ^ 2 ≤ sqNorm (applyA (unitDesign H) (errorVector x y))}
  let R := {H : Channel n | ‖normalized (asRows H)‖ ≤ 3 ∧
    ¬RestrictedGram (unitDesign H) (budget n 128) (tolerance 128)}
  have hsub : {H | ¬FirstBall H x T a} ⊆ (asRows ⁻¹' E ∪ B) ∪ (S ∪ R) := by
    intro H h
    by_cases hop : ‖normalized (asRows H)‖ ≤ 3
    · by_cases hb' : H ∈ B
      · exact Or.inl (Or.inr hb')
      by_cases hs : H ∈ S
      · exact Or.inr (Or.inl hs)
      refine Or.inr (Or.inr ⟨hop, fun hr => h ⟨?_, ?_, ?_, of_not_not hs, hr⟩⟩)
      · intro u
        have h' := gain_of_norm hop (WithLp.toLp 2 u)
        rw [normalized_apply, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at h'
        exact h'
      · intro u
        have h' := gain_of_norm ((ContinuousLinearMap.adjoint.norm_map _).le.trans hop)
          (WithLp.toLp 2 u)
        rw [normalized_adjoint, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at h'
        exact h'
      · rw [show a * √n / 16 = a / 16 * √n by ring]
        exact le_of_not_gt hb'
    · exact Or.inl (Or.inl (lt_of_not_ge hop))
  have he : (channelLaw n).real (asRows ⁻¹' E) ≤ exp (-(n : ℝ) / 4) :=
    (ENNReal.toReal_mono (measure_ne_top _ _) ((asRows_law n).measure_preimage_le E)).trans
      (operator_tail hn)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add ((measureReal_union_le _ _).trans (add_le_add he (hbn x)))
      ((measureReal_union_le _ _).trans (add_le_add (separation_tail hn x)
        (restricted_tail hn (l := 128) le_rfl)))).trans ?_))
  have hd {u : ℝ} (hu : b ≤ u) : exp (-u * n) ≤ exp (-b * n) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hu) (Nat.cast_nonneg n))
  have hbg : b ≤ γ := min_le_left _ _
  have h₁ := hd (hbg.trans hc)
  have h₂ := hd (hbg.trans (hc.trans (by norm_num : (1 : ℝ) / 4 ≤ 1)))
  rw [show -(1 / 4 : ℝ) * n = -(n : ℝ) / 4 by ring] at h₁
  rw [neg_one_mul] at h₂
  linarith only [h₁, h₂, hd hbg, hd (show b ≤ fraction 128 from min_le_right _ _)]

end FirstBall

private theorem cutoff_strict :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (9 / 10 : ℝ) < (n : ℝ) / cutoff n := by
  have h := ((isLittleO_log_rpow_rpow_atTop (1 / 10)
    (by norm_num : (0 : ℝ) < 1 / 10)).comp_tendsto
      (tendsto_natCast_atTop_atTop (R := ℝ))).bound (by norm_num : (0 : ℝ) < 1 / 8)
  filter_upwards [eventually_log, eventually_gt_atTop 0, h] with n hl hn hb
  simp only [Function.comp_apply, Real.norm_of_nonneg (by positivity :
    0 ≤ (log n) ^ (1 / 10 : ℝ)), Real.norm_of_nonneg (by positivity :
    0 ≤ (n : ℝ) ^ (1 / 10 : ℝ))] at hb
  have hj : (cutoff n : ℝ) < (n : ℝ) ^ (1 / 10 : ℝ) := by
    linarith [cutoff_bound hl, Real.rpow_pos_of_pos (by positivity : 0 < (n : ℝ)) (1 / 10)]
  have hj0 : 0 < (cutoff n : ℝ) := by unfold cutoff; positivity
  rw [lt_div_iff₀ hj0]
  refine (mul_lt_mul_of_pos_left hj (by positivity :
    0 < (n : ℝ) ^ (9 / 10 : ℝ))).trans_eq ?_
  rw [← Real.rpow_add (by positivity)]
  norm_num

private theorem quick_thresholds (T₀ : ℕ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ budget n 128 ∧ ∀ ρ : ℝ, (n : ℝ) ^ (9 / 10 : ℝ) < ρ →
      1 ≤ ρ ^ (1 / 4 : ℝ) ∧ 16 ≤ a * ρ ^ (1 / 4 : ℝ) ∧
      T₀ ≤ min (1 + Nat.clog 2 (Nat.clog 2 n)) ⌈ρ ^ (1 / 4 : ℝ)⌉₊ := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 10)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [(clog_tendsto.comp clog_tendsto).eventually (eventually_ge_atTop T₀),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (2 / fraction 128)),
    ht.eventually (eventually_ge_atTop (max 1 (max (16 / a) (T₀ : ℝ))))] with n hj hk hq
  refine ⟨Nat.le_floor (by simpa using (div_le_iff₀ (fraction_pos 128)).mp hk), fun ρ hρ => ?_⟩
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp (hq.trans
    (Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg n) _) hρ.le
      (by norm_num : (0 : ℝ) ≤ 1 / 4)))
  obtain ⟨h₂, h₃⟩ := max_le_iff.mp h₂
  exact ⟨h₁, (div_le_iff₀' ha).mp h₂, le_min (hj.trans (Nat.le_add_left _ _))
    (Nat.cast_le.mp (h₃.trans (Nat.le_ceil _)))⟩

private theorem noise_decay {b : ℝ} (hb : b ≤ 1 / 72) :
    ∀ᶠ n : ℕ in atTop, ∀ ρ : ℝ, (n : ℝ) ^ (9 / 10 : ℝ) ≤ ρ →
      n * (2 * exp (-ρ / 36)) ≤ 2 * exp (-b * (n : ℝ) ^ (9 / 10 : ℝ)) := by
  have hn : (fun n : ℕ => (n : ℝ)) =O[atTop] (fun n => (n : ℝ) ^ (1 : ℝ)) := by
    simp only [Real.rpow_one]
    exact isBigO_refl _ _
  filter_upwards [(negligible_extra (by norm_num : (0 : ℝ) < 1 / 72) hn).bound
    zero_lt_one] with n hu
  rw [Real.norm_of_nonneg (by positivity), norm_one, mul_one] at hu
  intro ρ hρ
  let t := (n : ℝ) ^ (9 / 10 : ℝ)
  have he : exp (-ρ / 36) ≤ exp (-(1 / 72) * t) * exp (-b * t) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith only [hρ, mul_le_mul_of_nonneg_right hb (by unfold t; positivity : 0 ≤ t)]
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_right hu (Real.exp_pos (-b * t)).le]

theorem FirstBallTail.frequency (h : FirstBallTail) {warm : Warm}
    (hw : ∀ n ρ, Measurable (warm n ρ)) : GaussianFrequency (quickReject warm) := by
  obtain ⟨T₀, a, A, b, ha, hA, hb, hg⟩ := h
  let c := min b (1 / 72)
  have hc : 0 < c := lt_min hb (by norm_num)
  have hc' : c ≤ 1 / 72 := min_le_right _ _
  refine ⟨A + 3, c, by positivity, hc, ?_⟩
  filter_upwards [hg, cutoff_strict, quick_thresholds T₀ ha, noise_decay hc',
    eventually_ge_atTop 1] with n hG hcut hq hnoise hn
  intro ρ hρ
  by_cases hstart : max ((n : ℝ) ^ (9 / 10 : ℝ)) ((n : ℝ) / cutoff n) ≤ ρ
  · have hr := hcut.trans_le ((le_max_right _ _).trans hstart)
    obtain ⟨h₁, h₂, h₃⟩ := hq.2 ρ hr
    refine (quickReject_bound hw hn hq.1 ha hρ hr h₁ h₂ h₃ hG).trans ?_
    have ht : (n : ℝ) ^ (9 / 10 : ℝ) ≤ n :=
      Real.rpow_le_self_of_one_le (Nat.one_le_cast.mpr hn) (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left ht hc.le
    have h₄ : exp (-b * n) ≤ exp (-c * (n : ℝ) ^ (9 / 10 : ℝ)) := by
      rw [Real.exp_le_exp]
      linarith [mul_le_mul_of_nonneg_right (show c ≤ b from min_le_left _ _) (Nat.cast_nonneg n)]
    have h₅ : exp (-(n : ℝ) / 40) ≤ exp (-c * (n : ℝ) ^ (9 / 10 : ℝ)) := by
      rw [Real.exp_le_exp]
      linarith [mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg n), Nat.cast_nonneg (α := ℝ) n]
    linarith only [mul_le_mul_of_nonneg_left h₄ hA.le, h₅, hnoise ρ hr.le]
  · rw [quickReject, ite_eq_right hstart, measureReal_empty]
    positivity

theorem quick_frequency {warm : Warm} (hw : ∀ n ρ, Measurable (warm n ρ)) :
    GaussianFrequency (quickReject warm) :=
  FirstBall.tail.frequency hw

/-- A measurable budget even when a branch trace is not known to be
measurable. The cap for expensive kernels is reserved only on rejection. -/
def reservedWork (M : ℕ → ℕ) (C k : ℕ) (warm : Warm) : Work :=
  fun n ρ z => (frontOps n ρ : ℝ) +
    (quickReject warm n ρ).indicator (fun _ => 40 * fullWork M C k n) z

theorem charged_le_reserved (M : ℕ → ℕ) (runs : Traces C k) (warm : Warm) (hn : 3 ≤ n)
    (ρ : ℝ) (z : Observation n) :
    chargedWork M runs (quickReject warm) n ρ z ≤ reservedWork M C k warm n ρ z := by
  rw [chargedWork, reservedWork]
  by_cases hz : z ∈ quickReject warm n ρ
  · rw [ite_eq_left hz, Set.indicator_of_mem hz]
    exact add_le_add_right (((runs n ρ z).bill_le M).trans
      (mul_le_mul_of_nonneg_left ((runs n ρ z).le_cap M hn) (by norm_num))) _
  · rw [ite_eq_right hz, Set.indicator_of_notMem hz]

theorem reserved_bounds (M : ℕ → ℕ) (C k : ℕ) (warm : Warm) (n : ℕ) (ρ : ℝ)
    (z : Observation n) :
    ‖reservedWork M C k warm n ρ z‖ ≤ 840 * fullWork M C k n ∧
    ‖reservedWork M C k warm n ρ z‖ ≤ 800 * preliminary n +
      (quickReject warm n ρ).indicator (fun _ => 800 * fullWork M C k n) z := by
  have h := frontOps_le n ρ
  have h₁ := preliminary_le M C k n
  have h₂ := preliminary_nonneg n
  have hf := h₂.trans h₁
  rw [reservedWork]
  by_cases hz : z ∈ quickReject warm n ρ
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, Real.norm_of_nonneg (by positivity)]
    constructor <;> linarith
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, add_zero,
      Real.norm_of_nonneg (by positivity)]
    constructor <;> linarith

theorem mean_reserved (C k : ℕ) {u : ℝ} (hu : 2 ≤ u) (hm : ProductBound M u)
    {warm : Warm} (hw : ∀ n ρ, Measurable (warm n ρ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, ∀ ρ : ℝ, 0 < ρ →
      Integrable (reservedWork M C k warm n ρ) (observationLaw n ρ) ∧
      ‖meanWork (reservedWork M C k warm) n ρ‖ ≤ K * ((n : ℝ) ^ 2 * log n) :=
  expected_of_envelope (C := C) (k := k) hu hm
    (fun n ρ => measurable_const.add (measurable_const.indicator (measurable_quickReject hw n ρ)))
    (measurable_quickReject hw) (quick_frequency hw) (by norm_num : (0 : ℝ) < 800)
    (Eventually.of_forall fun n ρ _ z => (reserved_bounds M C k warm n ρ z).2)

theorem GaussianFrequency.mono {F : Event} (h : GaussianFrequency extra)
    (hf : ∀ᶠ n in atTop, ∀ ρ : ℝ, 0 < ρ → F n ρ ⊆ extra n ρ) :
    GaussianFrequency F := by
  obtain ⟨A, b, ha, hb, hu⟩ := h
  refine ⟨A, b, ha, hb, ?_⟩
  filter_upwards [hu, hf] with n hn hF
  exact fun ρ hρ => (measureReal_mono (hF ρ hρ)).trans (hn ρ hρ)

/-- Measured trace charges on the actual Gaussian experiment. In particular
one may instantiate `hm` by `dense_product_bound` or a fast product bound. -/
theorem mean_charged_of_firstBall {u : ℝ} (hu : 2 ≤ u) (hm : ProductBound M u)
    {warm : Warm} (hw : ∀ n ρ, Measurable (warm n ρ)) (hg : FirstBallTail)
    (runs : Traces C k) (hr : ∀ n ρ, Measurable fun z => (runs n ρ z).bill M) :
    let work := chargedWork M runs (quickReject warm)
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, ∀ ρ : ℝ, 0 < ρ →
      Integrable (work n ρ) (observationLaw n ρ) ∧
      ‖meanWork work n ρ‖ ≤ K * ((n : ℝ) ^ 2 * log n) :=
  expected_work_uniform hu hm (charged_accounting runs hr (measurable_quickReject hw))
    (hg.frequency hw)

end MimoAllSNR.Complexity
